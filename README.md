# Finite-group conjecture prototype

The prototype checks whether an element conjugate to its inverse has square `1` in an abelian group. GAP searches the SmallGroups catalogue. Lean proves the theorem from the group laws in Lean 4 core. Both use the conjugation convention `x^g = g⁻¹ * x * g`.

## Replay

Run from the repository root with Cargo, GAP with SmallGrp, and Lean 4 on `PATH`. Tested with Cargo 1.94.1, GAP 4.14.0, SmallGrp 1.5.4, and Lean 4.19.0 with Lake 5.0.0.

```sh
cargo --version
gap --version
lean --version
lake --version
```

Run the files directly.

```sh
gap -q -A -r --quitonbreak gap/search.g
lean lean/Broken.lean  # Expected exit status 1
lean lean/Fixed.lean
```

Run the same checks through the Rust CLI.

```sh
cargo run --quiet -- search
cargo run --quiet -- lean-broken  # Expected exit status 1
cargo run --quiet -- lean-fixed
```

GAP visits 144 catalogue entries of orders 1–32 and checks all 1,018 elements in the 55 abelian groups. It finds no abelian counterexample. The unrestricted run stops at `SmallGroup(6, 1)`, isomorphic to `S₃`. In the tested run, `x = (1,2,3)` and `g = (2,3)` give `x^g = x⁻¹ = x² = (1,3,2)`.

In `lean/Broken.lean`, Lean rejects `exact h` because the existential conjugacy hypothesis has a different type from the goal `x * x = 1`. `lean/Fixed.lean` has the same theorem statement with a repaired proof body. It uses commutativity to simplify `g⁻¹ * x * g` to `x`. A fresh Lean process accepts the proof, and `#print axioms` reports an empty dependency list.

## Literature search

Start with a conjecture in plain language. The `literature` command runs Codex with live web search and asks it to compare up to two sources with that text. It reuses the active Codex CLI login. Sign in with ChatGPT to use your subscription. [Codex authentication](https://developers.openai.com/codex/auth)

```sh
codex login status
cargo run --quiet -- literature "Every group of prime order is cyclic."
```

With no argument, `literature` uses the demo’s abelian-group conjecture. You can write a Lean statement when you are ready to formalize the conjecture.
