use serde::Deserialize;
use std::collections::HashSet;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

pub type Result<T> = std::result::Result<T, Box<dyn Error>>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    pub manuscript: PathBuf,
    #[serde(default)]
    pub context: Vec<PathBuf>,
    #[serde(default = "here")]
    pub lean_dir: PathBuf,
    #[serde(default = "default_roots")]
    pub source_roots: Vec<PathBuf>,
    pub attempts_dir: Option<PathBuf>,
    #[serde(default = "default_namespace")]
    pub proof_namespace: String,
    pub targets: Vec<Target>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Target {
    pub id: String,
    pub environment: String,
    pub label: String,
    pub source: Option<PathBuf>,
    pub goal_module: String,
    pub goal: String,
    pub output_module: Option<String>,
    #[serde(default)]
    pub libraries: Vec<String>,
}

fn here() -> PathBuf {
    PathBuf::from(".")
}

fn default_roots() -> Vec<PathBuf> {
    vec![here()]
}

fn default_namespace() -> String {
    "Generated".into()
}

// These names are used both in Lean source and as module paths.
fn lean_name(name: &str) -> bool {
    name.split('.').all(|segment| {
        let mut chars = segment.chars();
        chars.next().is_some_and(|c| c == '_' || c.is_alphabetic())
            && chars.all(|c| c == '_' || c == '\'' || c.is_alphanumeric())
    })
}

pub fn module_file(module: &str, extension: &str) -> PathBuf {
    module
        .split('.')
        .collect::<PathBuf>()
        .with_extension(extension)
}

impl Manifest {
    pub fn load(root: &Path) -> Result<Self> {
        let path = root.join("project.toml");
        let text = fs::read_to_string(&path).map_err(|e| match e.kind() {
            std::io::ErrorKind::NotFound => format!(
                "Missing {}. Select a research project with --project DIR or run from its directory.",
                path.display()
            ),
            _ => format!("Could not read {}: {e}", path.display()),
        })?;
        let manifest: Self =
            toml::from_str(&text).map_err(|e| format!("Invalid {}: {e}", path.display()))?;
        manifest
            .validate()
            .map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(manifest)
    }

    fn validate(&self) -> Result<()> {
        if self.targets.is_empty() || self.source_roots.is_empty() {
            return Err(
                "proof generation needs at least one target and one Lean source root".into(),
            );
        }
        if !lean_name(&self.proof_namespace) {
            return Err(format!("Invalid Lean namespace {:?}", self.proof_namespace).into());
        }
        let mut ids = HashSet::new();
        let mut outputs = HashSet::new();
        let mut inputs = HashSet::new();
        for target in &self.targets {
            if target.id.trim().is_empty()
                || target.environment.trim().is_empty()
                || target.label.trim().is_empty()
            {
                return Err("Each target needs a nonempty id, environment and label".into());
            }
            if !ids.insert(&target.id) {
                return Err(format!("Duplicate target id {:?}", target.id).into());
            }
            let module = target.module();
            if !outputs.insert(module) {
                return Err(format!(
                    "Duplicate output module {module}. Set distinct output_module values."
                )
                .into());
            }
            for name in target.imports().chain([module, target.goal.as_str()]) {
                if !lean_name(name) {
                    return Err(
                        format!("Invalid Lean name {name:?} in target {:?}", target.id).into(),
                    );
                }
            }
            inputs.extend(target.imports());
        }
        if let Some(name) = outputs.intersection(&inputs).next() {
            return Err(format!(
                "Output module {name} shadows an input. Choose another output_module."
            )
            .into());
        }
        Ok(())
    }

    pub fn select(&self, id: Option<&str>) -> Result<&[Target]> {
        let Some(id) = id else {
            return Ok(&self.targets);
        };
        self.targets
            .iter()
            .find(|t| t.id == id)
            .map(std::slice::from_ref)
            .ok_or_else(|| {
                let ids = self
                    .targets
                    .iter()
                    .map(|t| t.id.as_str())
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("Unknown proof target {id:?}. Available targets: {ids}").into()
            })
    }
}

impl Target {
    pub fn module(&self) -> &str {
        self.output_module
            .as_deref()
            .unwrap_or_else(|| self.goal.rsplit('.').next().unwrap())
    }

    pub fn imports(&self) -> impl Iterator<Item = &str> {
        self.libraries
            .iter()
            .map(String::as_str)
            .chain(std::iter::once(self.goal_module.as_str()))
    }

    pub fn statement<'a>(&self, tex: &'a str) -> Option<&'a str> {
        let begin = format!(r"\begin{{{}}}", self.environment);
        let end = format!(r"\end{{{}}}", self.environment);
        let label = format!(r"\label{{{}}}", self.label);
        tex.split(&begin)
            .skip(1)
            .filter_map(|block| block.split_once(&end))
            .map(|(body, _)| body.trim())
            .find(|body| body.contains(&label))
    }
}
