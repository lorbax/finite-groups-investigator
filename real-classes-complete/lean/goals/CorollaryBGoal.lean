import OddComplement

namespace Manuscript
open Count OddOrbit Extension RealClassLengths General StructureProof

/-- Corollary B. In the split model, G = P × Q means that Q acts trivially on P. -/
def CorollaryB : Prop :=
  ∀ {P Q : Type} [Group P] [Group Q] (s : Acts Q P) {k L : Nat},
    Card (fun _ : P => True) (2^k) → Card (fun _ : Q => True) L → L % 2 = 1 →
    FixedIntersection s →
    ((∀ n, RealSize s n → PP n) ↔
      (∀ q x, s.act q x = x) ∨ (CentralReals (P := P) ∧ CommonOdd (VectorSize s)))

end Manuscript
