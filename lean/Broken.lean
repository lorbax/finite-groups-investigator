set_option warningAsError true

namespace FiniteGroups

universe u

class AbelianGroup (G : Type u) extends Mul G, OfNat G 1 where
  inv : G → G
  mul_assoc : ∀ a b c : G, (a * b) * c = a * (b * c)
  one_mul : ∀ a : G, 1 * a = a
  mul_one : ∀ a : G, a * 1 = a
  inv_mul : ∀ a : G, inv a * a = 1
  mul_inv : ∀ a : G, a * inv a = 1
  mul_comm : ∀ a b : G, a * b = b * a

open AbelianGroup
local postfix:max "⁻¹" => AbelianGroup.inv

theorem square_eq_one_of_conjugate_inverse {G : Type u} [AbelianGroup G]
    (x : G) (h : ∃ g : G, g⁻¹ * x * g = x⁻¹) :
    x * x = 1 := by
  exact h

end FiniteGroups
