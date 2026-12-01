import Counterexample

namespace Manuscript
open RealClasses

/-- Theorem C for the explicit group. The unique representatives make the three
counts multiplicities of conjugacy classes. -/
def TheoremC : Prop :=
  Card (fun _ : G => True) 10240 ∧ Card InP (2^11) ∧
  (∀ h x, InP (conjugate h x) ↔ InP x) ∧
  (∀ x : G, x = mul (norm x.u x.z) (gen x.q)) ∧
  (∀ i j : Q, mul (gen i) (gen j) = gen (i+j)) ∧
  (∀ n, RealSize n ↔ n = 1 ∨ n = 5 ∨ n = 16) ∧
  (∀ x, Real x → ∃ i : Fin 20, Conj x (rep i) ∧ ∀ j, Conj x (rep j) → j = i) ∧
  (∀ i, Real (rep i) ∧ Card (Conj (rep i)) (repSize i)) ∧
  ((List.ofFn repSize).count 1 = 4 ∧ (List.ofFn repSize).count 5 = 12 ∧
    (List.ofFn repSize).count 16 = 4) ∧
  (InP witness ∧ centralP witness ∧ witness ≠ one ∧
    mul witness witness = one ∧ auto 1 witness ≠ witness) ∧
  (∀ i x, Real x → ¬ centralP x → conjP x (auto i x))

end Manuscript
