use crate::project::{module_file, Manifest, Result, Target};
use std::env;
use std::ffi::OsString;
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{self, Command, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

struct ProofRun<'a> {
    root: &'a Path,
    manifest: &'a Manifest,
    lean_dir: PathBuf,
    source_roots: Vec<PathBuf>,
    attempts: PathBuf,
    build: PathBuf,
    lean_path: OsString,
}

impl<'a> ProofRun<'a> {
    fn new(root: &'a Path, manifest: &'a Manifest) -> Result<Self> {
        let lean_dir = root.join(&manifest.lean_dir);
        if !lean_dir.is_dir() {
            return Err(format!("Lean directory does not exist: {}", lean_dir.display()).into());
        }
        let source_roots = manifest
            .source_roots
            .iter()
            .map(|p| lean_dir.join(p))
            .collect();
        let parent = match &manifest.attempts_dir {
            Some(path) => root.join(path),
            None => lean_dir.join("attempts"),
        };
        let id = format!(
            "{}-{}",
            SystemTime::now().duration_since(UNIX_EPOCH)?.as_nanos(),
            process::id()
        );
        fs::create_dir_all(&parent)?;
        let attempts = parent.join(id);
        fs::create_dir(&attempts)?;
        let build = attempts.join(".proof-build");
        fs::create_dir(&build)?;
        let mut paths = vec![build.clone()];
        if let Some(existing) = env::var_os("LEAN_PATH") {
            paths.extend(env::split_paths(&existing));
        }
        Ok(Self {
            root,
            manifest,
            lean_dir,
            source_roots,
            attempts,
            build,
            lean_path: env::join_paths(paths)?,
        })
    }

    fn lean(&self, log: &File) -> io::Result<Command> {
        // Use the project's Elan toolchain for both compilation and verification.
        let mut cmd = Command::new("lean");
        cmd.current_dir(&self.lean_dir)
            .env("LEAN_PATH", &self.lean_path)
            .stdout(log.try_clone()?)
            .stderr(log.try_clone()?);
        Ok(cmd)
    }

    fn compile(&self, source_root: &Path, module: &str, log: &File) -> Result<()> {
        let object = self.build.join(module_file(module, "olean"));
        if object.is_file() {
            return Ok(());
        }
        fs::create_dir_all(object.parent().unwrap())?;
        let source = source_root.join(module_file(module, "lean"));
        let status = self
            .lean(log)?
            .arg("--root")
            .arg(source_root)
            .arg("-o")
            .arg(&object)
            .arg(&source)
            .stdin(Stdio::null())
            .status()
            .map_err(|e| format!("Could not run Lean for {}: {e}", source.display()))?;
        if !status.success() {
            let _ = fs::remove_file(object);
            return Err(format!("Lean rejected {} ({status})", source.display()).into());
        }
        Ok(())
    }

    fn prepare_import(&self, module: &str, log: &File) -> Result<PathBuf> {
        let file = module_file(module, "lean");
        let source_root = self
            .source_roots
            .iter()
            .find(|dir| dir.join(&file).is_file())
            .ok_or_else(|| {
                format!("Cannot find Lean module {module} in the project's source_roots")
            })?;
        self.compile(source_root, module, log)?;
        Ok(source_root.join(file))
    }

    fn attempt(&self, target: &Target, manuscript: &str, log: &File) -> Result<()> {
        let source = target.source.as_ref().unwrap_or(&self.manifest.manuscript);
        let included = target
            .source
            .as_ref()
            .map(|p| {
                fs::read_to_string(self.root.join(p))
                    .map_err(|e| format!("Could not read {}: {e}", p.display()))
            })
            .transpose()?;
        let statement = target
            .statement(included.as_deref().unwrap_or(manuscript))
            .ok_or_else(|| {
                format!(
                    "Cannot locate {} in a {} environment in {}",
                    target.label,
                    target.environment,
                    source.display()
                )
            })?;
        let mut inputs = vec![self.root.join(&self.manifest.manuscript)];
        if target.source.is_some() {
            inputs.push(self.root.join(source));
        }
        inputs.extend(self.manifest.context.iter().map(|p| self.root.join(p)));
        for module in target.imports() {
            inputs.push(self.prepare_import(module, log)?);
        }
        let reading = inputs
            .iter()
            .map(|p| p.strip_prefix(self.root).unwrap_or(p).display().to_string())
            .collect::<Vec<_>>()
            .join("\n");
        let module = target.module();
        let proof = format!("{}.{module}", self.manifest.proof_namespace);
        let candidate = self.attempts.join(module_file(module, "lean"));
        let prompt = format!(
            "Attempt a Lean 4 proof of target {id} ({label}).
Read the manuscript, context and formal sources below in this research project.
{reading}

Manuscript statement:
{statement}

Return one raw Lean source file starting with 'import {goal_module}'. Prove precisely
'theorem {proof} : {goal} := by ...'. Use project lemmas and add proved helpers as needed.
Derive every conclusion from the stated hypotheses. The compiled imports and earlier verified
targets from this run are in {build}. You can try lean --stdin with LEAN_PATH pointing there.
If the goal differs from the manuscript, record the discrepancy. Mark any remaining obligation
with sorry and a Lean comment explaining the gap. It will be reported as incomplete.",
            id = target.id,
            label = target.label,
            goal_module = target.goal_module,
            goal = target.goal,
            build = self.build.display()
        );

        let mut codex = crate::codex_exec();
        codex
            .current_dir(self.root)
            .env("LEAN_PATH", &self.lean_path)
            .arg("--output-last-message")
            .arg(&candidate)
            .arg("-")
            .stdout(Stdio::null())
            .stderr(log.try_clone()?);
        run_with_input(codex, &prompt, "Codex generation")?;
        let response = fs::read_to_string(&candidate)
            .map_err(|e| format!("Could not read the generated {}: {e}", candidate.display()))?;
        if response.trim().is_empty() {
            return Err("Codex returned an empty proof attempt".into());
        }
        if let Some(body) = response
            .trim()
            .split_once('\n')
            .filter(|(fence, _)| matches!(fence.trim_end(), "```lean" | "```lean4" | "```"))
            .and_then(|(_, rest)| rest.strip_suffix("\n```"))
        {
            fs::write(&candidate, format!("{body}\n"))?;
        }
        self.compile(&self.attempts, module, log)?;

        // Audit a fresh declaration of the exact trusted goal outside the generated source.
        let check = format!(
            r#"import {goal_module}
import {module}
import Lean.Elab.Command
import Lean.Util.CollectAxioms

private theorem checkedResult : {goal} := {proof}

open Lean Elab Command in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let extra := (← Lean.collectAxioms ``checkedResult).filter fun n => !allowed.contains n
  unless extra.isEmpty do
    throwError m!"Proof depends on additional axioms: {{extra.toList}}"
"#,
            goal_module = target.goal_module,
            goal = target.goal
        );
        let mut lean = self.lean(log)?;
        lean.arg("--stdin");
        let result = run_with_input(lean, &check, "Lean proof verification");
        if result.is_err() {
            fs::remove_file(self.build.join(module_file(module, "olean")))?;
        }
        result
    }
}

fn run_with_input(mut cmd: Command, input: &str, operation: &str) -> Result<()> {
    let mut child = cmd
        .stdin(Stdio::piped())
        .spawn()
        .map_err(|e| format!("{operation}: {e}"))?;
    let sent = child.stdin.take().unwrap().write_all(input.as_bytes());
    let status = child.wait()?;
    if !status.success() {
        return Err(format!("{operation} failed ({status})").into());
    }
    sent?;
    Ok(())
}

pub fn generate(root: &Path, manifest: &Manifest, targets: &[Target]) -> Result<()> {
    let path = root.join(&manifest.manuscript);
    let manuscript =
        fs::read_to_string(&path).map_err(|e| format!("Could not read {}: {e}", path.display()))?;
    for note in &manifest.context {
        crate::input_file(root, note)?;
    }
    let run = ProofRun::new(root, manifest)?;
    println!("Proof attempts: {}", run.attempts.display());
    let mut incomplete = Vec::new();
    for target in targets {
        let module = target.module();
        let log_path = run.attempts.join(module_file(module, "log"));
        fs::create_dir_all(log_path.parent().unwrap())?;
        let mut log = File::create(&log_path)?;
        eprintln!(
            "Attempting {} ({}). Log: {}",
            target.id,
            target.label,
            log_path.display()
        );
        match run.attempt(target, &manuscript, &log) {
            Ok(()) => {
                writeln!(log, "Verified against {}", target.goal)?;
                println!(
                    "{}: verified ({})",
                    target.id,
                    module_file(module, "lean").display()
                );
            }
            Err(error) => {
                writeln!(log, "{error}")?;
                eprintln!(
                    "{}: incomplete. {error}. See {}",
                    target.id,
                    log_path.display()
                );
                incomplete.push(target.id.as_str());
            }
        }
    }
    if !incomplete.is_empty() {
        return Err(format!("Incomplete proofs: {}", incomplete.join(", ")).into());
    }
    Ok(())
}
