import Std

set_option warningAsError true

namespace RealClasses

abbrev E := BitVec 4
abbrev U := BitVec 5   -- (a,u): one high bit and four low bits
abbrev Z := BitVec 6   -- (t,z): two high bits and four low bits
abbrev Q := Fin 5

-- Polynomial basis 1,L,L²,L³, with L⁴ = 1+L+L²+L³.
def step (x : E) : E :=
  (x <<< 1) ^^^ (if x.getLsbD 3 then 15 else 0)

def fm (x y : E) : E :=
  (if y.getLsbD 0 then x else 0) ^^^
  (if y.getLsbD 1 then step x else 0) ^^^
  (if y.getLsbD 2 then step (step x) else 0) ^^^
  (if y.getLsbD 3 then step (step (step x)) else 0)

def sq (x : E) : E := fm x x

-- Constant coefficient in the GF(4)-basis (1,L), with c = L+L⁴ = 13.
def proj (x : E) : BitVec 2 :=
  (BitVec.ofBool (x.getLsbD 3)) ++
    (BitVec.ofBool (x.getLsbD 0 ^^ x.getLsbD 2))

-- Central correction in the multiplication on P. XOR is field addition.
def f (x y : U) : Z :=
  let u := x.setWidth 4
  let v := y.setWidth 4
  let uv := fm u v
  (proj (fm u (sq (sq v)))) ++
    ((if x.getLsbD 4 then v else 0) ^^^ fm 13 (sq (sq (sq uv))))

def scale (i : Q) (x : E) : E := (Nat.repeat step i.val) x

def A (i : Q) (u : U) : U := u.extractLsb' 4 1 ++ scale i (u.setWidth 4)
def B (i : Q) (z : Z) : Z := z.extractLsb' 4 2 ++ scale i (z.setWidth 4)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- The fixed field of x ↦ x⁴ is encoded by two bits, with basis 1,c.
def incl (s : BitVec 2) : E :=
  (if s.getLsbD 0 then 1 else 0) ^^^ (if s.getLsbD 1 then 13 else 0)

theorem fieldCheck :
    (∀ x y z : E, fm (fm x y) z = fm x (fm y z)) ∧
    (∀ x y : E, fm x y = fm y x) ∧ (∀ x : E, fm x 1 = x) ∧
    (∀ x y z : E, fm x (y ^^^ z) = fm x y ^^^ fm x z) ∧
    (∀ x : E, x ≠ 0 → ∃ y, fm x y = 1) ∧
    (∀ x : E, sq (sq x) = x ↔ ∃ t, incl t = x) ∧
    (∀ t, proj (incl t) = t) ∧
    (∀ x y, proj (x ^^^ y) = proj x ^^^ proj y) ∧
    (∀ t x, incl (proj (fm (incl t) x)) = fm (incl t) (incl (proj x))) ∧
    (∀ x : E, step x = fm 2 x) := by decide +kernel

theorem fieldObstruction : ∀ (a b : Bool) (r : E),
    (if a then 1#4 else 0#4) ^^^ 13#4 =
      (if a then r else 0#4) ^^^ (if b then 1#4 else 0#4) →
    r ^^^ sq (sq r) ≠ 1#4 := by decide +kernel

private theorem fmR : ∀ x y z : E, fm x (y ^^^ z) = fm x y ^^^ fm x z :=
  fieldCheck.2.2.2.1
private theorem fmL (x y z : E) : fm (x ^^^ y) z = fm x z ^^^ fm y z := by
  rw [fieldCheck.2.1 (x ^^^ y) z, fmR, fieldCheck.2.1 z x, fieldCheck.2.1 z y]
private theorem sqX : ∀ x y : E, sq (x ^^^ y) = sq x ^^^ sq y := by decide +kernel
private theorem prX : ∀ x y : E, proj (x ^^^ y) = proj x ^^^ proj y := by decide +kernel
private theorem pickL : ∀ (a b : Bool) (z : E), (if a ^^ b then z else 0) =
    (if a then z else 0) ^^^ (if b then z else 0) := by decide +kernel
private theorem pickR : ∀ (a : Bool) (x y : E), (if a then x ^^^ y else 0) =
    (if a then x else 0) ^^^ (if a then y else 0) := by decide +kernel
private theorem catX (s t : BitVec 2) (x y : E) :
    ((s ++ x : Z) ^^^ (t ++ y : Z)) = (s ^^^ t) ++ (x ^^^ y) := BitVec.xor_append

theorem fL (x y z : U) : f (x ^^^ y) z = f x z ^^^ f y z := by
  simp only [f, BitVec.setWidth_xor, BitVec.getLsbD_xor, fmL, sqX, fmR, prX, pickL,
    catX]
  congr 1 <;> ac_rfl
theorem fR (x y z : U) : f x (y ^^^ z) = f x y ^^^ f x z := by
  simp only [f, BitVec.setWidth_xor, sqX, fmR, prX, pickR, catX]
  congr 1 <;> ac_rfl
theorem f0L : ∀ x : U, f 0#5 x = 0#6 := by decide +kernel
theorem f0R : ∀ x : U, f x 0#5 = 0#6 := by decide +kernel
theorem A0 : ∀ x : U, A 0 x = x := by decide +kernel
theorem B0 : ∀ x : Z, B 0 x = x := by decide +kernel
theorem Az : ∀ i : Q, A i 0#5 = 0#5 := by decide +kernel
theorem Bz : ∀ i : Q, B i 0#6 = 0#6 := by decide +kernel
theorem Aadd : ∀ i j : Q, ∀ x : U, A (i+j) x = A i (A j x) := by decide +kernel
theorem Badd : ∀ i j : Q, ∀ x : Z, B (i+j) x = B i (B j x) := by decide +kernel
theorem Ax : ∀ i : Q, ∀ x y : U, A i (x ^^^ y) = A i x ^^^ A i y := by decide +kernel
theorem Bx : ∀ i : Q, ∀ x y : Z, B i (x ^^^ y) = B i x ^^^ B i y := by decide +kernel
theorem Bf : ∀ i : Q, ∀ x y : U, B i (f x y) = f (A i x) (A i y) := by decide +kernel
theorem qa : ∀ i j k : Q, (i+j)+k=i+(j+k) := by decide
theorem qn : ∀ i : Q, i+(-i)=0 := by decide
theorem nq : ∀ i : Q, (-i)+i=0 := by decide

-- G is the split extension of P by the additive group Fin 5.
structure G where
  q : Q
  u : U
  z : Z
deriving DecidableEq

def mul (x y : G) : G :=
  ⟨x.q + y.q, x.u ^^^ A x.q y.u, x.z ^^^ B x.q y.z ^^^ f x.u (A x.q y.u)⟩
def one : G := ⟨0,0#5,0#6⟩
def inv (x : G) : G := ⟨-x.q, A (-x.q) x.u, B (-x.q) (x.z ^^^ f x.u x.u)⟩

theorem assoc (x y z : G) : mul (mul x y) z = mul x (mul y z) := by
  simp only [mul, G.mk.injEq, qa, Aadd, Badd, Ax, Bx, fL, fR, Bf]
  exact ⟨by trivial, by ac_rfl, by ac_rfl⟩
theorem oneMul (x : G) : mul one x = x := by
  cases x; simp [mul, one, A0, B0, f0L]
theorem mulOne (x : G) : mul x one = x := by
  cases x; simp [mul, one, Az, Bz, f0R]
theorem mulInv (x : G) : mul x (inv x) = one := by
  simp only [mul, inv, one, G.mk.injEq, ← Aadd, ← Badd, qn, A0, B0, BitVec.xor_self]
  refine ⟨by trivial, by trivial, ?_⟩
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_self]
theorem invMul (x : G) : mul (inv x) x = one := by
  simp only [mul, inv, one, G.mk.injEq, nq, BitVec.xor_self, Bx, Bf]
  refine ⟨by trivial, by trivial, ?_⟩
  calc
    _ = (B (-x.q) x.z ^^^ B (-x.q) x.z) ^^^
        (f (A (-x.q) x.u) (A (-x.q) x.u) ^^^ f (A (-x.q) x.u) (A (-x.q) x.u)) := by ac_rfl
    _ = _ := by simp

def norm (u : U) (z : Z) : G := ⟨0,u,z⟩
-- The lemma rightConj below identifies this with the paper's convention.
def conjugate (h x : G) : G := mul (mul h x) (inv h)
def Conj (x y : G) : Prop := ∃ h, conjugate h x = y
def Real (x : G) : Prop := Conj x (inv x)
def shift (u v : U) : Z := f v u ^^^ f u v
def imageOf (q : Q) (v u : U) (z : Z) : G :=
  norm (A q u) (B q z ^^^ shift (A q u) v)

theorem normalConj (h : G) (u : U) (z : Z) :
    conjugate h (norm u z) = imageOf h.q h.u u z := by
  have move : mul h (norm u z) = mul (imageOf h.q h.u u z) h := by
    simp only [mul, norm, imageOf, shift, G.mk.injEq, Fin.add_zero, Fin.zero_add, A0, B0]
    refine ⟨by trivial, BitVec.xor_comm .., ?_⟩
    symm
    calc
      _ = (h.z ^^^ B h.q z ^^^ f h.u (A h.q u)) ^^^
          (f (A h.q u) h.u ^^^ f (A h.q u) h.u) := by ac_rfl
      _ = _ := by simp
  rw [conjugate, move, assoc, mulInv, mulOne]

theorem invInv (x : G) : inv (inv x) = x := by
  calc
    _ = mul (inv (inv x)) (mul (inv x) x) := by rw [invMul, mulOne]
    _ = x := by rw [← assoc, invMul, oneMul]

theorem rightConj (x y : G) :
    Conj x y ↔ ∃ h, mul (mul (inv h) x) h = y := by
  constructor <;> rintro ⟨h, hh⟩ <;> refine ⟨inv h, ?_⟩ <;>
    simpa only [conjugate, invInv] using hh

theorem conjugateQ (h x : G) : (conjugate h x).q = x.q :=
  (by decide : ∀ i j : Q, (i+j)+(-i)=j) h.q x.q

theorem invNorm (u : U) (z : Z) :
    inv (norm u z) = norm u (z ^^^ f u u) := by
  have nz : -(0 : Q) = 0 := by decide
  simp only [inv, norm, nz, A0, B0]

theorem real_iff (x : G) :
    Real x ↔ x.q = 0 ∧ (x.u = 0#5 ∨ x.u = 16#5) := by
  constructor
  · rintro ⟨h, eq⟩
    have hq : x.q = -x.q := (conjugateQ h x).symm.trans (congrArg G.q eq)
    have hx := (by decide : ∀ i : Q, i = -i → i = 0) x.q hq
    refine ⟨hx, ?_⟩
    obtain ⟨q,u,z⟩ := x
    change q = 0 at hx
    subst q
    change conjugate h (norm u z) = inv (norm u z) at eq
    rw [normalConj, invNorm] at eq
    have hu := congrArg G.u eq
    change A h.q u = u at hu
    have hfix : ∀ i u, A i u = u → i = 0 ∨ u = 0#5 ∨ u = 16#5 := by decide +kernel
    rcases hfix h.q u hu with h0 | hu'
    · have hz := congrArg G.z eq
      change B h.q z ^^^ shift (A h.q u) h.u = z ^^^ f u u at hz
      rw [h0, A0, B0, BitVec.xor_right_inj] at hz
      exact (by decide +kernel :
        ∀ u v, shift u v = f u u → u = 0#5 ∨ u = 16#5) u h.u hz
    · exact hu'
  · obtain ⟨q,u,z⟩ := x
    rintro ⟨hq,hu⟩
    change q = 0 at hq
    subst q
    have hf : f u u = 0#6 := by
      rcases hu with h | h <;> change u = _ at h <;> subst u <;> decide +kernel
    refine ⟨one, ?_⟩
    change conjugate one (norm u z) = inv (norm u z)
    rw [invNorm, hf, BitVec.xor_zero, conjugate, oneMul]
    exact mulOne _

def flag (a : Bool) : U := if a then 16 else 0
def pt (a : Bool) (t : BitVec 2) (z : E) : G := norm (flag a) (t ++ z)

theorem ptReal (a t z) : Real (pt a t z) := by
  apply (real_iff _).2
  cases a <;> simp [pt,norm,flag]

theorem params {x : G} (hx : Real x) : ∃ a t z, x = pt a t z := by
  obtain ⟨q,u,w⟩ := x
  obtain ⟨hq,hu⟩ := (real_iff _).1 hx
  change q = 0 at hq
  subst q
  have hw := (by decide +kernel :
    ∀ w : Z, w = w.extractLsb' 4 2 ++ w.setWidth 4) w
  rcases hu with h | h
  · change u = 0#5 at h; subst u
    exact ⟨false,_,_,congrArg (norm 0#5) hw⟩
  · change u = 16#5 at h; subst u
    exact ⟨true,_,_,congrArg (norm 16#5) hw⟩

theorem conjPt (h : G) (a t z) :
    conjugate h (pt a t z) =
      pt a t (scale h.q z ^^^ (if a then h.u.setWidth 4 else 0#4)) := by
  have af : ∀ i a, A i (flag a) = flag a := by decide +kernel
  have sf : ∀ a v, shift (flag a) v =
      0#2 ++ (if a then v.setWidth 4 else 0#4) := by decide +kernel
  have bt : ∀ (i : Q) (t : BitVec 2) (z : E), B i (t ++ z) = t ++ scale i z :=
    by decide +kernel
  have xx : ∀ (t : BitVec 2) (z w : E),
      (t ++ z) ^^^ (0#2 ++ w) = t ++ (z ^^^ w) := by decide +kernel
  simp only [pt, normalConj, imageOf, af, sf, bt, xx]

def row (a : Bool) (z : E) : List E :=
  if a then List.ofFn (fun i : Fin 16 => BitVec.ofFin i)
  else if z = 0#4 then [0#4] else List.ofFn (fun i : Q => scale i z)

def sizeAt (a : Bool) (z : E) : Nat :=
  if a then 16 else if z = 0#4 then 1 else 5

-- Cardinality means an exhaustive list without repetitions.
def Card {T : Type} (S : T → Prop) (n : Nat) : Prop :=
  ∃ l : List T, l.Nodup ∧ (∀ y, y ∈ l ↔ S y) ∧ l.length = n

theorem cardUnique {T : Type} {S : T → Prop} {m n : Nat}
    (hm : Card S m) (hn : Card S n) : m = n := by
  obtain ⟨l,dl,ml,rfl⟩ := hm
  obtain ⟨r,dr,mr,rfl⟩ := hn
  exact ((List.perm_ext_iff_of_nodup dl dr).2
    (fun x => (ml x).trans (mr x).symm)).length_eq

theorem mapNodup {T V : Type} {l : List T} {g : T → V}
    (hd : l.Nodup) (inj : ∀ i j, g i = g j → i = j) : (l.map g).Nodup :=
  List.pairwise_map.mpr (hd.imp (fun hne he => hne (inj _ _ he)))

theorem rowMem : ∀ (a : Bool) (z w : E),
    w ∈ row a z ↔ ∃ (i : Q) (v : E), w = scale i z ^^^ (if a then v else 0#4) :=
  by decide +kernel

theorem rowClass (a t z) (y : G) :
    y ∈ (row a z).map (pt a t) ↔ Conj (pt a t z) y := by
  have ext4 : ∀ v : E, (v.setWidth 5).setWidth 4 = v := by decide +kernel
  constructor
  · intro hy
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
    obtain ⟨i,v,hv⟩ := (rowMem a z w).1 hw
    refine ⟨⟨i,v.setWidth 5,0⟩, ?_⟩
    rw [conjPt, hv]
    simp only [ext4]
  · rintro ⟨h,rfl⟩
    rw [conjPt]
    exact List.mem_map.mpr ⟨_, (rowMem ..).2 ⟨h.q,h.u.setWidth 4,rfl⟩, rfl⟩

theorem classCard (a t z) : Card (Conj (pt a t z)) (sizeAt a z) := by
  have rd : ∀ a z, (row a z).Nodup ∧ (row a z).length = sizeAt a z := by decide +kernel
  have inj : ∀ a t z w, pt a t z = pt a t w → z = w := by decide +kernel
  exact ⟨_, mapNodup (rd a z).1 (inj a t), rowClass a t z,
    (List.length_map ..).trans (rd a z).2⟩

def RealSize (n : Nat) : Prop := ∃ x : G, Real x ∧ Card (Conj x) n

theorem realSizes (n : Nat) : RealSize n ↔ n = 1 ∨ n = 5 ∨ n = 16 := by
  constructor
  · rintro ⟨x,hr,hc⟩
    obtain ⟨a,t,z,rfl⟩ := params hr
    rw [cardUnique hc (classCard a t z)]
    by_cases hz : z = 0#4 <;> cases a <;> simp [sizeAt, hz]
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, ptReal false 0 0, classCard false 0 0⟩
    · exact ⟨_, ptReal false 0 1, classCard false 0 1⟩
    · exact ⟨_, ptReal true 0 0, classCard true 0 0⟩

-- The kernel of the projection to Fin 5 occupies indices 0 through 2047.
def InP (x : G) : Prop := x.q = 0
def indexOf (x : G) : Nat := 2048*x.q.val + 64*x.u.toNat + x.z.toNat
def atIndex (n : Nat) : G :=
  ⟨Fin.ofNat 5 (n/2048), BitVec.ofNat 5 (n/64), BitVec.ofNat 6 n⟩

theorem idxBound (x : G) : indexOf x < 10240 := by
  have hq := x.q.isLt
  have hu : x.u.toNat < 32 := x.u.isLt
  have hz : x.z.toNat < 64 := x.z.isLt
  unfold indexOf; omega

theorem idxP (x : G) : indexOf x < 2048 ↔ InP x := by
  have hu : x.u.toNat < 32 := x.u.isLt
  have hz : x.z.toNat < 64 := x.z.isLt
  change (2048*x.q.val+64*x.u.toNat+x.z.toNat < 2048) ↔ x.q = 0
  constructor
  · intro h; apply Fin.ext; change x.q.val = 0; omega
  · intro h; rw [h]; change 2048*0+64*x.u.toNat+x.z.toNat < 2048; omega

theorem idxAt {i : Nat} (hi : i < 10240) : indexOf (atIndex i) = i := by
  change 2048*((i/2048)%5) + 64*((i/64)%32) + i%64 = i
  omega

theorem atIdx (x : G) : atIndex (indexOf x) = x := by
  obtain ⟨q,u,z⟩ := x
  have hq := q.isLt
  have hu : u.toNat < 32 := u.isLt
  have hz : z.toNat < 64 := z.isLt
  simp only [atIndex, indexOf, G.mk.injEq]
  refine ⟨Fin.ext ?_, BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
  · change ((2048*q.val+64*u.toNat+z.toNat)/2048)%5 = q.val; omega
  · change ((2048*q.val+64*u.toNat+z.toNat)/64)%32 = u.toNat; omega
  · change (2048*q.val+64*u.toNat+z.toNat)%64 = z.toNat; omega

theorem indexCard {n : Nat} (hn : n ≤ 10240) : Card (fun x => indexOf x < n) n := by
  let g (i : Fin n) := atIndex i.val
  refine ⟨(List.finRange n).map g, mapNodup (List.nodup_finRange n) ?_, ?_, by simp⟩
  · intro i j h; apply Fin.ext
    have hi := idxAt (Nat.lt_of_lt_of_le i.isLt hn)
    have hj := idxAt (Nat.lt_of_lt_of_le j.isLt hn)
    exact hi.symm.trans ((congrArg indexOf h).trans hj)
  · intro x; constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      change indexOf (atIndex i.val) < n
      rw [idxAt (Nat.lt_of_lt_of_le i.isLt hn)]
      exact i.isLt
    · intro hx
      exact List.mem_map.mpr ⟨⟨indexOf x,hx⟩, List.mem_finRange _, atIdx x⟩

theorem groupOrder : Card (fun _ : G => True) 10240 := by
  simpa only [iff_true_intro (idxBound _)] using (indexCard (n := 10240) (by decide))
theorem sylowOrder : Card InP 2048 := by
  simpa only [idxP] using (indexCard (n := 2048) (by decide))

theorem normalKernel (h x : G) : InP (conjugate h x) ↔ InP x := by
  simp only [InP, conjugateQ]
theorem quotientMap (x y : G) : (mul x y).q = x.q+y.q := rfl
def gen (i : Q) : G := ⟨i,0#5,0#6⟩
theorem quotientOnto (i : Q) : ∃ x : G, x.q = i := ⟨gen i,rfl⟩

theorem kernelSubgroup : InP one ∧
    (∀ x y, InP x → InP y → InP (mul x y)) ∧ (∀ x, InP x → InP (inv x)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro x y hx hy; change x.q + y.q = 0; rw [hx,hy]; rfl
  · intro x hx; change -x.q = 0; rw [hx]; decide

def auto (i : Q) (x : G) := conjugate (gen i) x

theorem autoNorm (i u z) : auto i (norm u z) = norm (A i u) (B i z) := by
  simp only [auto, normalConj, gen, imageOf, shift, f0L, f0R, BitVec.xor_zero]

theorem autoMul (i : Q) (x y : G) :
    auto i (mul x y) = mul (auto i x) (auto i y) := by
  let h := gen i
  change mul (mul h (mul x y)) (inv h) =
    mul (mul (mul h x) (inv h)) (mul (mul h y) (inv h))
  simp only [assoc, ← assoc (inv h) h, invMul, oneMul]

def centralP (x : G) : Prop := ∀ h, InP h → conjugate h x = x
def conjP (x y : G) : Prop := ∃ h, InP h ∧ conjugate h x = y

theorem centralRow (t z) : centralP (pt false t z) := by
  intro h hh
  rw [conjPt, show h.q = 0 from hh]
  change pt false t (z ^^^ 0#4) = _
  rw [BitVec.xor_zero]

theorem stable (i : Q) (x : G) (hr : Real x) (hn : ¬ centralP x) :
    conjP x (auto i x) := by
  obtain ⟨a,t,z,rfl⟩ := params hr
  cases a with
  | false => exact (hn (centralRow t z)).elim
  | true =>
    refine ⟨norm ((z ^^^ scale i z).setWidth 5) 0,rfl,?_⟩
    rw [auto, conjPt, conjPt]
    apply congrArg (pt true t)
    exact (by decide +kernel : ∀ (i : Q) (z : E),
      scale 0 z ^^^ ((z ^^^ scale i z).setWidth 5).setWidth 4 =
      scale i z ^^^ (0#5).setWidth 4) i z

def witness := pt false 0 1

theorem orderFive : (∀ x, InP x → Nat.repeat (auto 1) 5 x = x) ∧
    (∀ i : Fin 5, i ≠ 0 → Nat.repeat (auto 1) i.val witness ≠ witness) := by
  constructor
  · rintro ⟨q,u,z⟩ hq; change q=0 at hq; subst q
    change auto 1 (auto 1 (auto 1 (auto 1 (auto 1 (norm u z))))) = _
    simp only [autoNorm, ← Aadd, ← Badd]
    change norm (A 0 u) (B 0 z) = _
    rw [A0,B0]; rfl
  · decide +kernel

theorem movedInvolution : InP witness ∧ centralP witness ∧ witness ≠ one ∧
    mul witness witness = one ∧ auto 1 witness ≠ witness :=
  ⟨rfl, centralRow 0 1, by decide, by decide, by decide⟩
theorem noncentralWitness : Real (pt true 0 0) ∧ ¬ centralP (pt true 0 0) := by
  refine ⟨ptReal .., fun h => ?_⟩
  exact (by decide : conjugate (norm 1 0) (pt true 0 0) ≠ pt true 0 0)
    (h (norm 1 0) rfl)

-- For each t the representatives have z = 0,1,12,13 (central in P),
-- followed by the noncentral representative with z = 0.
def repFlag (i : Fin 20) : Bool := i.val % 5 == 4
def repZ (i : Fin 20) : E :=
  match i.val % 5 with | 1 => 1 | 2 => 12 | 3 => 13 | _ => 0
def rep (i : Fin 20) := pt (repFlag i) (BitVec.ofNat 2 (i.val/5)) (repZ i)
def repSize (i : Fin 20) := sizeAt (repFlag i) (repZ i)

theorem representatives (x : G) (hx : Real x) :
    ∃ i : Fin 20, Conj x (rep i) ∧ ∀ j, Conj x (rep j) → j=i := by
  obtain ⟨a,t,z,rfl⟩ := params hx
  simp only [← rowClass]
  exact (by decide +kernel : ∀ a t z, ∃ i : Fin 20,
    rep i ∈ (row a z).map (pt a t) ∧
    ∀ j, rep j ∈ (row a z).map (pt a t) → j=i) a t z

theorem repCorrect (i : Fin 20) : Real (rep i) ∧ Card (Conj (rep i)) (repSize i) :=
  ⟨ptReal .., classCard ..⟩

theorem multiplicities :
    (List.ofFn repSize).count 1 = 4 ∧ (List.ofFn repSize).count 5 = 12 ∧
    (List.ofFn repSize).count 16 = 4 := by decide +kernel

theorem splitForm (x : G) : x = mul (norm x.u x.z) (gen x.q) := by
  cases x; simp [mul, norm, gen, A0, B0, f0R]
theorem splitMap (i j : Q) : mul (gen i) (gen j) = gen (i+j) := by
  simp [mul, gen, Az, Bz, f0L]
theorem autoInv (i u z) : auto (-i) (auto i (norm u z)) = norm u z ∧
    auto i (auto (-i) (norm u z)) = norm u z := by
  simp only [autoNorm, ← Aadd, ← Badd, nq, qn, A0, B0, and_self]

theorem counterexample :
    (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
    (∀ x, mul one x = x ∧ mul x one = x ∧
        mul (inv x) x = one ∧ mul x (inv x) = one) ∧
    (InP one ∧ (∀ x y, InP x → InP y → InP (mul x y)) ∧
        (∀ x, InP x → InP (inv x))) ∧
    (∀ x y, (mul x y).q = x.q+y.q) ∧ (∀ i : Q, ∃ x : G, x.q = i) ∧
    Card (fun _ : G => True) 10240 ∧ Card InP (2^11) ∧
    (10240 = 2^11 * 5 ∧ ¬ 2^12 ∣ 10240) ∧
    (∀ h x, InP (conjugate h x) ↔ InP x) ∧
    RealSize (2^4) ∧ RealSize (5^1) ∧ ¬ ∃ n, RealSize n ∧ 10 ∣ n := by
  refine ⟨assoc, fun x => ⟨oneMul x, mulOne x, invMul x, mulInv x⟩,
    kernelSubgroup, quotientMap, quotientOnto, groupOrder, sylowOrder, by decide, normalKernel,
    (realSizes 16).2 (Or.inr (Or.inr rfl)),
    (realSizes 5).2 (Or.inr (Or.inl rfl)), ?_⟩
  rintro ⟨n,hr,hd⟩
  rcases (realSizes n).1 hr with rfl | rfl | rfl <;> omega

#print axioms fieldCheck
#print axioms assoc
#print axioms rightConj
#print axioms realSizes
#print axioms counterexample
#print axioms representatives
#print axioms multiplicities
#print axioms stable
#print axioms orderFive
#print axioms movedInvolution
#print axioms noncentralWitness
end RealClasses
