# Finite-groups research CLI

Use one directory per research project. Run `finite-groups` from that directory
or select it with `--project DIR`. The project can live anywhere on disk. To use
the CLI across projects, install it with `cargo install --path .` from this checkout.

## Commands

| Command | Operation |
| --- | --- |
| `prove --list` | List the selected project's proof target IDs, manuscript labels, and Lean goals. |
| `prove [TARGET]` | Generate and verify one proof per configured target, or just the named one. |
| `check FILE.lean` | Run Lean on a given source file using its directory for toolchain selection. |
| `search SCRIPT.g` | Run a GAP script with the selected project as its working directory. |
| `literature "CONJECTURE"` | Ask Codex to search for sources and compare them with the supplied conjecture. Use `--prompt FILE` for custom instructions. |

File arguments are relative to the selected project. Only `prove` requires a
`project.toml`. Proof generation uses Lean 4 and a signed-in Codex CLI.
Literature search uses the same Codex login. GAP searches use GAP on your path.

From the tool checkout, select the included manuscript with `--project real-classes-complete`.

```sh
cargo run -- --project real-classes-complete prove --list
cargo run -- --project real-classes-complete prove
cargo run -- --project real-classes-complete prove B
```

The project's manifest selects Theorem A, Corollary B and Theorem C. Each gets
its own generation session and verification result.

## Set up another research thread

Put a `project.toml` in the research directory. For example, a manuscript in
`paper/article.tex` with a formal goal in `formal/Algebra/Goals.lean` can use this manifest.

```toml
manuscript = "paper/article.tex"
context = ["notes/current.md"]
lean_dir = "formal"

[[targets]]
id = "prime-order"
environment = "theorem"
label = "thm:prime-order"
libraries = ["Algebra.Definitions"]
goal_module = "Algebra.Goals"
goal = "MyPaper.PrimeOrder"
```

Run `finite-groups prove prime-order` inside that directory. Add additional
`[[targets]]` tables in the order you want them attempted. Each target identifies
a labeled LaTeX environment and a Lean declaration of type `Prop`. Keep that
formal goal in sync with the mathematical statement.

- `context` lists optional project files such as research notes. A target can set
  `source` to the file containing its statement when the manuscript uses LaTeX includes.
- `lean_dir` defaults to the project root. `source_roots` defaults to `["."]`
  relative to `lean_dir`. List local supporting modules in `libraries` in
  dependency order. A dotted module name such as `Algebra.Definitions` resolves
  to `Algebra/Definitions.lean` in those roots. Installed Lean dependencies are
  available through `LEAN_PATH`, including when running under `lake env`.
- By default a goal `MyPaper.PrimeOrder` generates `PrimeOrder.lean` with a
  theorem named `Generated.PrimeOrder`. Use a target's `output_module` or the
  project's `proof_namespace` to choose other names.

Each run has a fresh directory under `<lean_dir>/attempts/`. Set `attempts_dir`
relative to the project to choose a different location. The directory contains
the returned Lean sources, per-target logs and a private `.proof-build/` for
compiled modules. Lean independently checks each proof against its configured
goal and audits transitive axioms. A proof relying on `sorry` or an extra axiom
is incomplete. The remaining targets still run, and the command exits nonzero
if any selected target is incomplete.

## Development

The CLI conventions are in [AGENTS.md](AGENTS.md). Run `cargo test` for the
project and command tests. With Lean 4 on your path, run
`cargo test -- --include-ignored` to include kernel verification.
