#![cfg(unix)]

use std::env;
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use tempfile::tempdir;

fn write(path: &Path, text: &str) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, text).unwrap();
}

fn executable(bin: &Path, name: &str, body: &str) {
    let path = bin.join(name);
    write(&path, &format!("#!/bin/sh\nset -eu\n{body}\n"));
    fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
}

fn generator(bin: &Path) {
    executable(
        bin,
        "codex",
        r#"
out=
skip_git=
last=
while [ "$#" -gt 0 ]; do
  last=$1
  case "$1" in
    --output-last-message) shift; out=$1 ;;
    --skip-git-repo-check) skip_git=yes ;;
  esac
  shift
done
test "$skip_git" = yes
if [ -z "$out" ]; then
  printf '%s\n' "$PWD" "$last"
else
  cat > "$out.prompt"
  cp "replies/${out##*/}" "$out"
fi"#,
    );
}

fn cli(cwd: &Path, bin: &Path) -> Command {
    let mut paths = vec![bin.to_owned()];
    paths.extend(env::split_paths(&env::var_os("PATH").unwrap()));
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_finite-groups"));
    cmd.current_dir(cwd)
        .env("PATH", env::join_paths(paths).unwrap());
    cmd
}

fn ok(output: Output) -> String {
    assert!(
        output.status.success(),
        "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

fn run_dir(stdout: &str) -> PathBuf {
    stdout
        .lines()
        .find_map(|s| s.strip_prefix("Proof attempts: "))
        .unwrap()
        .into()
}

// These are two ordinary research folders outside the tool checkout and its Git repository.
fn projects(parent: &Path) -> (PathBuf, PathBuf) {
    let first = parent.join("algebra notes");
    write(
        &first.join("project.toml"),
        r#"
manuscript = "draft/article.tex"
context = ["notebook.md"]
lean_dir = "formal"
source_roots = ["src", "goals"]
attempts_dir = "results/proofs"
proof_namespace = "Paper.Checked"

[[targets]]
id = "power-law"
label = "claim:double"
environment = "claim"
libraries = ["Data.Base", "Data.More"]
goal_module = "PowerGoal"
goal = "Formal.Power"
output_module = "Draft.Power"

[[targets]]
id = "other"
label = "con:other"
environment = "consequence"
libraries = ["Data.Base", "Data.More"]
goal_module = "PowerGoal"
goal = "Formal.Other"
"#,
    );
    write(
        &first.join("draft/article.tex"),
        r"
\begin{claim}Double the unit.\label{claim:double}\end{claim}
\begin{consequence}\label{con:other}Add the unit.\end{consequence}",
    );
    write(&first.join("notebook.md"), "Use natural numbers.");
    write(
        &first.join("formal/src/Data/Base.lean"),
        "def Data.unit : Nat := 1\n",
    );
    write(
        &first.join("formal/src/Data/More.lean"),
        "import Data.Base\ndef Data.two := Data.unit + 1\n",
    );
    write(&first.join("formal/goals/PowerGoal.lean"), "import Data.More\ndef Formal.Power : Prop := Data.two = 2\ndef Formal.Other : Prop := Data.unit = 1\n");
    write(
        &first.join("replies/Power.lean"),
        "import PowerGoal\ntheorem Paper.Checked.Draft.Power : Formal.Power := rfl\n",
    );
    write(
        &first.join("replies/Other.lean"),
        "import PowerGoal\ntheorem Paper.Checked.Other : Formal.Other := rfl\n",
    );

    let second = parent.join("geometry");
    write(
        &second.join("project.toml"),
        r#"
manuscript = "book.tex"

[[targets]]
id = "reflexivity"
label = "lem:equal"
environment = "namedlemma"
source = "chapters/equality.tex"
goal_module = "Chapter.Goals"
goal = "Geometry.Reflexive"
"#,
    );
    write(&second.join("book.tex"), r"\input{chapters/equality}");
    write(
        &second.join("chapters/equality.tex"),
        r"\begin{namedlemma}\label{lem:equal}Equality is reflexive.\end{namedlemma}",
    );
    write(
        &second.join("Chapter/Goals.lean"),
        "def Geometry.Reflexive : Prop := ∀ n : Nat, n = n\n",
    );
    write(&second.join("replies/Reflexive.lean"), "import Chapter.Goals\ntheorem Generated.Reflexive : Geometry.Reflexive := by intro n; rfl\n");
    (first, second)
}

#[test]
fn same_binary_routes_every_command_to_two_independent_projects() {
    let tmp = tempdir().unwrap();
    let (first, second) = projects(tmp.path());
    let bin = tmp.path().join("bin");
    generator(&bin);
    executable(
        &bin,
        "lean",
        r#"
case "$1" in
  --stdin) cat >/dev/null ;;
  --root) test -f "$5"; : > "$4" ;;
  *) cat "$1" ;;
esac"#,
    );
    executable(
        &bin,
        "gap",
        r#"for file in "$@"; do :; done; pwd; cat "$file""#,
    );

    for (project, id, result, text) in [
        (&first, "power-law", "Draft/Power", "Double the unit."),
        (
            &second,
            "reflexivity",
            "Reflexive",
            "Equality is reflexive.",
        ),
    ] {
        let listing = ok(cli(tmp.path(), &bin)
            .args(["prove", "--list", "--project"])
            .arg(project)
            .output()
            .unwrap());
        assert!(listing.starts_with(id));
        let stdout = ok(cli(tmp.path(), &bin)
            .arg("--project")
            .arg(project)
            .args(["prove", id])
            .output()
            .unwrap());
        let run = run_dir(&stdout);
        assert!(run.starts_with(project));
        assert!(stdout.contains(&format!("{id}: verified")));
        assert!(
            fs::read_to_string(run.join(format!("{result}.lean.prompt")))
                .unwrap()
                .contains(text)
        );
        assert!(run.join(format!("{result}.log")).exists());
        assert!(!run.join("Other.lean").exists());

        write(&project.join(format!("{id}/search.g")), id);
        write(&project.join(format!("{id}/check.lean")), id);
        let mut search = cli(tmp.path(), &bin);
        let output = ok(search
            .arg("--project")
            .arg(project)
            .args(["search", &format!("{id}/search.g")])
            .output()
            .unwrap());
        assert_eq!(output, format!("{}\n{id}", project.display()));
        assert_eq!(
            ok(cli(project, &bin)
                .args(["check", &format!("{id}/check.lean")])
                .output()
                .unwrap()),
            id
        );
        write(&project.join("reading.txt"), "Consult the project notes.");
        let output = ok(cli(tmp.path(), &bin)
            .arg("--project")
            .arg(project)
            .args(["literature", id, "--prompt", "reading.txt"])
            .output()
            .unwrap());
        assert_eq!(
            output,
            format!(
                "{}\nConsult the project notes.\nConjecture\n{id}\n",
                project.display()
            )
        );
    }
    let unknown = cli(&second, &bin)
        .args(["prove", "power-law"])
        .output()
        .unwrap();
    assert!(!unknown.status.success());
    assert!(String::from_utf8_lossy(&unknown.stderr).contains("Available targets: reflexivity"));
    assert!(!cli(&second, &bin)
        .arg("literature")
        .output()
        .unwrap()
        .status
        .success());
}

#[test]
#[ignore = "requires Lean 4 on PATH"]
fn lean_verifies_each_projects_own_propositions() {
    let tmp = tempdir().unwrap();
    let (first, second) = projects(tmp.path());
    let bin = tmp.path().join("bin");
    generator(&bin);
    let valid = ok(cli(tmp.path(), &bin)
        .arg("--project")
        .arg(&first)
        .arg("prove")
        .output()
        .unwrap());
    assert!(valid.contains("power-law: verified") && valid.contains("other: verified"));
    assert!(ok(cli(&second, &bin).arg("prove").output().unwrap()).contains("reflexivity: verified"));

    write(
        &first.join("replies/Power.lean"),
        "import PowerGoal\ntheorem Paper.Checked.Draft.Power : True := True.intro\n",
    );
    let wrong = cli(&first, &bin).arg("prove").output().unwrap();
    assert!(!wrong.status.success());
    let stdout = String::from_utf8(wrong.stdout).unwrap();
    assert!(stdout.contains("other: verified"));
    let run = run_dir(&stdout);
    assert!(fs::read_to_string(run.join("Draft/Power.log"))
        .unwrap()
        .contains("Type mismatch"));
    assert!(!run.join(".proof-build/Draft/Power.olean").exists());
    assert!(run_dir(&valid)
        .join(".proof-build/Draft/Power.olean")
        .exists());

    for (bad_proof, message) in [
        ("theorem Generated.Reflexive : Geometry.Reflexive := by sorry", "sorryAx"),
        ("axiom assumed : Geometry.Reflexive\ntheorem Generated.Reflexive : Geometry.Reflexive := assumed", "[assumed]"),
    ] {
        write(&second.join("replies/Reflexive.lean"), &format!("import Chapter.Goals\n{bad_proof}\n"));
        let bad = cli(&second, &bin).arg("prove").output().unwrap();
        assert!(!bad.status.success());
        let run = run_dir(&String::from_utf8(bad.stdout).unwrap());
        assert!(fs::read_to_string(run.join("Reflexive.log")).unwrap().contains(message));
    }
}
