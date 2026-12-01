mod project;
mod proofs;

use clap::{Parser, Subcommand};
use project::Result;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{self, Command, Stdio};

#[derive(Parser)]
#[command(
    version,
    about = "Proofs, computations and literature for a selected research project"
)]
struct Cli {
    /// Research project directory (defaults to the current directory).
    #[arg(long, global = true, default_value = ".", value_name = "DIR")]
    project: PathBuf,
    #[command(subcommand)]
    action: Action,
}

#[derive(Subcommand)]
enum Action {
    /// Generate and check each configured proof separately, or just one target ID.
    Prove {
        target: Option<String>,
        /// List the project's target IDs and formal goals.
        #[arg(long)]
        list: bool,
    },
    /// Check a Lean source file.
    Check { file: PathBuf },
    /// Run a GAP search script.
    Search { script: PathBuf },
    /// Find and compare sources for a conjecture.
    Literature {
        conjecture: String,
        /// Use a project file with literature-search instructions.
        #[arg(long, value_name = "FILE")]
        prompt: Option<PathBuf>,
    },
}

const LITERATURE_PROMPT: &str = "\
Use up to three web searches to find up to two papers or textbooks relevant to the conjecture.
Open each source you cite. Give its title, URL, and a section, page, or result label.
Compare its hypotheses and conclusion with the conjecture. Explain whether it supports the
claim, gives a counterexample, or establishes a related result. Keep the report under 200 words.";

fn main() {
    match execute(Cli::parse()) {
        Ok(code) => process::exit(code),
        Err(error) => {
            eprintln!("{error}");
            process::exit(1);
        }
    }
}

fn execute(cli: Cli) -> Result<i32> {
    let root = cli
        .project
        .canonicalize()
        .map_err(|e| format!("Could not open project {}: {e}", cli.project.display()))?;
    if !root.is_dir() {
        return Err(format!("Project path is not a directory: {}", root.display()).into());
    }
    match cli.action {
        Action::Prove { target, list } => {
            let manifest = project::Manifest::load(&root)?;
            let targets = manifest.select(target.as_deref())?;
            if list {
                for t in targets {
                    println!("{}\t{}\t{}", t.id, t.label, t.goal);
                }
            } else {
                proofs::generate(&root, &manifest, targets)?;
            }
            Ok(0)
        }
        Action::Check { file } => {
            let path = input_file(&root, &file)?;
            run(Command::new("lean").arg(&path), path.parent().unwrap())
        }
        Action::Search { script } => {
            let path = input_file(&root, &script)?;
            run(
                Command::new("gap")
                    .args(["-q", "-A", "-r", "--quitonbreak"])
                    .arg(path),
                &root,
            )
        }
        Action::Literature { conjecture, prompt } => {
            if conjecture.trim().is_empty() {
                return Err("Supply a nonempty conjecture for the literature search".into());
            }
            let instructions = match prompt {
                Some(file) => fs::read_to_string(input_file(&root, &file)?)?,
                None => LITERATURE_PROMPT.to_owned(),
            };
            run(
                codex_exec()
                    .args(["-c", r#"web_search="live""#, "--"])
                    .arg(format!("{instructions}\nConjecture\n{conjecture}")),
                &root,
            )
        }
    }
}

fn codex_exec() -> Command {
    let mut command = Command::new("codex");
    command.args([
        "exec",
        "--sandbox",
        "read-only",
        "--ephemeral",
        "--skip-git-repo-check",
    ]);
    command
}

fn input_file(root: &Path, file: &Path) -> Result<PathBuf> {
    let path = root.join(file);
    if !path.is_file() {
        return Err(format!("Could not find input file {}", path.display()).into());
    }
    Ok(path)
}

fn run(command: &mut Command, directory: &Path) -> Result<i32> {
    let status = command
        .current_dir(directory)
        .stdin(Stdio::null())
        .status()
        .map_err(|e| {
            format!(
                "Could not run {}: {e}",
                command.get_program().to_string_lossy()
            )
        })?;
    Ok(status.code().unwrap_or(1))
}
