import CorollaryBGoal

/-!
In the split model the direct product alternative means that Q fixes P pointwise.
The two auxiliary arguments below establish the common odd prime for the vector
orbits and detect a nontrivial odd action on P through its real classes.
-/

open Count OddOrbit OddReal ProductProof SizeProof Extension RealClassLengths
open SplitExtension General StructureProof

namespace RealClassProofs
namespace CorollaryBProof

variable {P Q X Y : Type} [Group P] [Group Q]

private theorem splitCard {A : X → Prop} {n} (h : Card A n) (B : X → Prop) :
    ∃ i j, Card (fun x => A x ∧ B x) i ∧
      Card (fun x => A x ∧ ¬ B x) j ∧ i + j = n := by
  classical
  obtain ⟨l, hl, mem, rfl⟩ := h
  let f := fun x => decide (B x)
  refine ⟨_, _, ⟨l.filter f, hl.filter _, fun x => by simp [f, mem], rfl⟩,
    ⟨l.filter (fun x => !f x), hl.filter _, fun x => by simp [f, mem], rfl⟩, ?_⟩
  simpa using (List.filter_append_perm f l).length_eq

private theorem positiveCard {A : X → Prop} {n} (a : Card A n) {x} (hx : A x) :
    0 < n := by
  obtain ⟨l, _, ml, rfl⟩ := a
  exact List.length_pos_of_mem ((ml x).2 hx)

private theorem fullCard {A B : X → Prop} {m n} (a : Card A m) (b : Card B n)
    (sub : ∀ x, A x → B x) (le : n ≤ m) {x} (hx : B x) : A x := by
  classical
  apply Classical.byContradiction
  intro ha
  obtain ⟨l, hl, ml, rfl⟩ := a
  obtain ⟨r, _, mr, rfl⟩ := b
  have nd := List.nodup_cons.mpr ⟨fun h => ha ((ml x).1 h), hl⟩
  have := nd.length_le_of_subset (l₂ := r) (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (mr _).2 hx
    · exact (mr y).2 (sub y ((ml y).1 hy)))
  simp only [List.length_cons] at this
  omega

private abbrev Orbit (a : Q → X → X) (x y : X) := ∃ q, a q x = y

private theorem projectionDvd (a : Q → X → X) (unit : ∀ x, a 1 x = x)
    (comp : ∀ g h x, a (g*h) x = a g (a h x)) (x : X) (f : X → Y)
    (compat : ∀ g i j, f i = f j → f (a g i) = f (a g j))
    {m n} (hc : Card (Orbit a x) n)
    (hf : Card (fun y => ∃ q, f (a q x) = y) m) : m ∣ n := by
  let A := Orbit a x
  have move (g : Q) {i : X} : A i → A (a g i) := by
    rintro ⟨h, rfl⟩
    exact ⟨g*h, comp g h x⟩
  have undoA (g : Q) (i : X) : a g⁻¹ (a g i) = i := by rw [← comp, Group.invMul, unit]
  obtain ⟨k, _, hk, _, _⟩ := splitCard hc (fun i => f i = f x)
  refine ⟨k, num hc (cardFibres (F := fun y i => A i ∧ f i = y) hf ?_ ?_ ?_)⟩
  · rintro y ⟨g, rfl⟩
    apply cardMap (a g) hk
    · intro i j _ _ e
      simpa only [undoA] using congrArg (a g⁻¹) e
    · intro i
      constructor
      · rintro ⟨hi, he⟩
        refine ⟨a g⁻¹ i, ⟨move g⁻¹ hi, ?_⟩, ?_⟩
        · simpa only [undoA] using compat g⁻¹ _ _ he
        · rw [← comp, Group.mulInv, unit]
      · rintro ⟨j, ⟨hj, he⟩, rfl⟩
        exact ⟨move g hj, compat g _ _ he⟩
  · exact fun _ _ _ _ _ hi hj => hi.2.symm.trans hj.2
  · intro i
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨_, ⟨q, rfl⟩, ⟨q, rfl⟩, rfl⟩
    · rintro ⟨_, _, hi, _⟩
      exact hi

/-- The diagonal orbit projects onto each orbit with constant fibre size.
Coprime orbit sizes therefore force the diagonal orbit to fill their product. -/
private theorem independent (s : Acts Q P) {L} (hq : Card (fun _ : Q => True) L)
    {x y : P} {m n} (hx : Card (Orbit s.act x) m) (hy : Card (Orbit s.act y) n)
    (cop : m.Coprime n) {u v} (hu : Orbit s.act x u) (hv : Orbit s.act y v) :
    ∃ q, s.act q x = u ∧ s.act q y = v := by
  let a (q : Q) (w : P × P) := (s.act q w.1, s.act q w.2)
  have unit (w) : a 1 w = w := by simp [a, s.unit]
  have comp (q r w) : a (q*r) w = a q (a r w) := by simp [a, s.comp]
  obtain ⟨k, hk⟩ := rangeFinite (fun q => a q (x,y)) hq
  have dm := projectionDvd a unit comp (x,y) Prod.fst
    (fun q _ _ e => congrArg (s.act q) e) hk hx
  have dn := projectionDvd a unit comp (x,y) Prod.snd
    (fun q _ _ e => congrArg (s.act q) e) hk hy
  let B (w : P × P) := Orbit s.act x w.1 ∧ Orbit s.act y w.2
  have hb : Card B (m*n) := by
    apply cardFibres (F := fun i (w : P × P) => w.1 = i ∧ Orbit s.act y w.2) hx
    · intro i _
      apply cardMap (Prod.mk i) hy
      · exact fun _ _ _ _ h => congrArg Prod.snd h
      · rintro ⟨j,w⟩
        exact ⟨fun ⟨e, hw⟩ => ⟨w, hw, congrArg (fun t => (t,w)) e.symm⟩,
          fun ⟨t, ht, e⟩ => e ▸ ⟨rfl, ht⟩⟩
    · exact fun _ _ _ _ _ hi hj => hi.1.symm.trans hj.1
    · exact fun w => ⟨fun ⟨h,h'⟩ => ⟨w.1,h,rfl,h'⟩, fun ⟨_,h,e,h'⟩ => ⟨e ▸ h,h'⟩⟩
  have pos := positiveCard hk (x := (x,y)) ⟨1,unit _⟩
  obtain ⟨q, eq⟩ := fullCard hk hb (by
    rintro _ ⟨q,rfl⟩
    exact ⟨⟨q,rfl⟩,⟨q,rfl⟩⟩)
    (Nat.le_of_dvd pos (cop.mul_dvd_of_dvd_of_dvd dm dn)) (x := (u,v)) ⟨hu,hv⟩
  exact ⟨q, congrArg Prod.fst eq, congrArg Prod.snd eq⟩

private theorem squareProduct {x y : P} (c : Central x) (xx : x*x=1) (yy : y*y=1) :
    (x*y)*(x*y) = 1 := by
  calc
    _ = x*(y*x)*y := by simp only [Group.assoc]
    _ = x*(x*y)*y := by rw [c y]
    _ = (x*x)*(y*y) := by simp only [Group.assoc]
    _ = 1 := by simp [xx, yy]

/-- If the orbits of x and y are independent, their products fill the orbit of
x*y. Independence of x and x*y then makes every translate (a*x) stabilize the
odd-sized orbit of y, forcing each a in the orbit of x to equal x. -/
private theorem singletonOrbit (s : Acts Q P) {L} (hq : Card (fun _ : Q => True) L)
    {x y : P} (cx : Central x) (xx : x*x=1) {m n k}
    (hx : Card (Orbit s.act x) m) (hy : Card (Orbit s.act y) n)
    (hz : Card (Orbit s.act (x*y)) k) (odd : n%2=1)
    (hxy : m.Coprime n) (hxz : m.Coprime k) : m=1 := by
  have self : Orbit s.act x x := ⟨1,s.unit x⟩
  apply (onlyIff hx self).2
  intro a ha
  obtain ⟨q, hq'⟩ := ha
  have aa : a*a=1 := by rw [← hq', ← s.hom, xx, actOne]
  have dd := squareProduct cx xx aa
  rw [cx a] at dd
  apply Classical.byContradiction
  intro ne
  have free (b : P) (h : (a*x)*b = b) : False := by
    have e : a*x = 1 := cancR (h.trans (Group.oneMul _).symm)
    exact ne (cancR (e.trans xx.symm))
  obtain ⟨l, hl, mem, len⟩ := hy
  have even := evenPairs (fun b => (a*x)*b)
    (fun b => by rw [← Group.assoc, dd, Group.oneMul]) free l hl (by
      intro b hb
      obtain ⟨r, hr, hr'⟩ := independent s hq hx ⟨l,hl,mem,len⟩ hxy self ((mem b).1 hb)
      have hz' : Orbit s.act (x*y) (x*b) := ⟨r, by rw [s.hom, hr, hr']⟩
      obtain ⟨t, ht, ht'⟩ := independent s hq hx hz hxz ⟨q,hq'⟩ hz'
      apply (mem _).2
      refine ⟨t, ?_⟩
      have ex : x*(x*y)=y := by rw [← Group.assoc, xx, Group.oneMul]
      calc
        s.act t y = s.act t (x*(x*y)) := congrArg (s.act t) ex.symm
        _ = a*(x*b) := by rw [s.hom, ht, ht']
        _ = (a*x)*b := (Group.assoc ..).symm)
  omega

private theorem coprimePowers {p q : Nat} (hp : Prime p) (hq : Prime q) (ne : p ≠ q)
    (i j : Nat) : (p^i).Coprime (q^j) := by
  have cop : p.Coprime q := by
    rcases hp.2 _ (Nat.gcd_dvd_left p q) with h | h
    · exact h
    · have d : p ∣ q := h ▸ Nat.gcd_dvd_right p q
      rcases hq.2 p d with e | e
      · have := hp.1; omega
      · exact (ne e).elim
  exact (cop.pow_left i).pow_right j

private theorem commonVectorPrime (s : Acts Q P) {L} (hq : Card (fun _ : Q => True) L)
    (ho : L%2=1) (pure : ∀ n, VectorSize s n → PP n) : CommonOdd (VectorSize s) := by
  classical
  by_cases ex : ∃ m, VectorSize s m ∧ m ≠ 1
  · obtain ⟨m, hm, nonone⟩ := ex
    obtain ⟨p,i,hp,rfl⟩ := pure m hm
    have oddx := oddDivisor ho (vectorDivides s hq hm)
    have dp : p ∣ p^i := by
      cases i with
      | zero => simp at nonone
      | succ i => rw [Nat.pow_succ]; exact Nat.dvd_mul_left ..
    refine ⟨p,hp,fun h => ?_,?_⟩
    · have := Nat.dvd_iff_mod_eq_zero.mp (Nat.dvd_trans h dp)
      omega
    · intro n hn
      by_cases one : n=1
      · exact ⟨0, by simpa using one⟩
      obtain ⟨q,j,hq',rfl⟩ := pure n hn
      by_cases eq : p=q
      · exact ⟨j, by rw [eq]⟩
      have oddy := oddDivisor ho (vectorDivides s hq hn)
      obtain ⟨x,cx,xx,hx⟩ := hm
      obtain ⟨y,cy,yy,hy⟩ := hn
      obtain ⟨k,hk⟩ := rangeFinite (fun g => s.act g (x*y)) hq
      obtain ⟨r,t,hr,rfl⟩ := pure k ⟨_,centralProduct cx cy,squareProduct cx xx yy,hk⟩
      have cop := coprimePowers hp hq' eq i j
      by_cases same : p=r
      · exact (one (singletonOrbit s hq cy yy hy hx (by rwa [cy x]) oddx cop.symm
          (coprimePowers hq' hr (by omega) j t))).elim
      · exact (nonone (singletonOrbit s hq cx xx hx hy hk oddy cop
          (coprimePowers hp hr same i t))).elim
  · have prime : Prime 3 := by
      refine ⟨by decide, fun d hd => ?_⟩
      have := Nat.le_of_dvd (by decide : 0 < 3) hd
      have := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 3)
      by_cases e : d=2
      · subst d; omega
      · omega
    refine ⟨3,prime,by decide,fun n h => ⟨0,?_⟩⟩
    exact Classical.byContradiction (fun ne => ex ⟨n,h,by simpa using ne⟩)

/-- Sum the cardinalities of equivalence classes in a finite union of classes. -/
private theorem dvdPartition (E : X → X → Prop) (equiv : Equivalence E)
    {d n : Nat} {A : X → Prop} (h : Card A n)
    (closed : ∀ x, A x → ∀ y, E x y → A y)
    (parts : ∀ x, A x → ∃ m, Card (E x) m ∧ d ∣ m) : d ∣ n := by
  classical
  by_cases ex : ∃ x, A x
  · obtain ⟨x,hx⟩ := ex
    obtain ⟨m, hm, dm⟩ := parts x hx
    obtain ⟨i,j,hi,hj,len⟩ := splitCard h (E x)
    have cut : (fun y => A y ∧ E x y) = E x :=
      funext fun y => propext ⟨And.right, fun e => ⟨closed x hx y e,e⟩⟩
    rw [cut] at hi
    have eq := num hi hm
    have pos := positiveCard hi (equiv.refl x)
    have smaller : j < n := by omega
    have dj := dvdPartition E equiv hj (fun y hy z e =>
      ⟨closed y hy.1 z e, fun ez => hy.2 (equiv.trans ez (equiv.symm e))⟩)
      (fun y hy => parts y hy.1)
    exact len ▸ Nat.dvd_add (eq ▸ dm) dj
  · obtain ⟨l,_,mem,rfl⟩ := h
    have empty := List.eq_nil_iff_forall_not_mem.2 (fun x h => ex ⟨x,(mem x).1 h⟩)
    simp [empty]
termination_by n

private theorem invInv (x : P) : (x⁻¹)⁻¹ = x := by
  apply cancelL x⁻¹
  simp

private theorem invProd (x y : P) : (x*y)⁻¹ = y⁻¹*x⁻¹ := by
  apply cancelL (x*y)
  simp [Group.assoc, ← Group.assoc y]

private theorem noOddOrder {k t : Nat} (hp : Card (fun _ : P => True) (2^k))
    (a : P) (h : power a (2*t+1) = 1) : a = 1 := by
  obtain ⟨d,pos,per,least⟩ := leastPeriod a (2*t+1) (by omega) h
  have rem := powerMod a d pos per (2*t+1)
  rw [h] at rem
  have divides : d ∣ 2*t+1 := Nat.dvd_iff_mod_eq_zero.mpr (by
    apply Classical.byContradiction
    intro hn
    exact least _ (by omega) (Nat.mod_lt _ pos) rem)
  let E (x y : P) := ∃ i, x*power a i=y
  have eqv : Equivalence E := by
    refine ⟨fun x => ⟨0,Group.mulOne x⟩, ?_, ?_⟩
    · rintro x _ ⟨i,rfl⟩
      let j := i%d
      have hj : j ≤ d := Nat.le_of_lt (Nat.mod_lt _ pos)
      refine ⟨d-j, ?_⟩
      rw [← powerMod a d pos per i, Group.assoc, ← powerAdd,
        show i%d + (d-j) = d from Nat.add_sub_of_le hj, per, Group.mulOne]
    · rintro x _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      exact ⟨i+j, by rw [powerAdd,Group.assoc]⟩
  -- Each coset of the cyclic subgroup has exactly d elements.
  have inj {i j : Nat} (low : i < j) (bound : j < d) (e : power a i = power a j) : False := by
    rw [show j=i+(j-i) by omega, powerAdd] at e
    exact least (j-i) (by omega) (by omega) (cancelL (power a i) _ _
      (e.symm.trans (Group.mulOne _).symm))
  have card (x : P) : Card (E x) d := by
    have hf : Card (fun _ : Fin d => True) d :=
      ⟨List.finRange d,List.nodup_finRange _,fun i => iff_true_intro (List.mem_finRange i),
        List.length_finRange⟩
    apply cardMap (fun i : Fin d => x*power a i.val) hf
    · intro i j _ _ e
      have same := cancelL x _ _ e
      apply Fin.ext
      rcases Nat.lt_trichotomy i.val j.val with h | h | h
      · exact (inj h j.isLt same).elim
      · exact h
      · exact (inj h i.isLt same.symm).elim
    · intro y
      exact ⟨fun ⟨i,e⟩ => ⟨⟨i%d,Nat.mod_lt _ pos⟩, trivial, by
                simpa only [powerMod a d pos per i] using e⟩,
             fun ⟨i,_,e⟩ => ⟨i.val,e⟩⟩
  have dvd := dvdPartition E eqv hp (fun _ _ _ _ => trivial)
    (fun x _ => ⟨d,card x,Nat.dvd_refl d⟩)
  have odd := oddDivisor (show (2*t+1)%2=1 by omega) divides
  have one := ((oddCoprime odd).pow_right k).eq_one_of_dvd dvd
  simpa only [one, power, Group.mulOne] using per

private theorem centralInv {x : P} (hx : Central x) : Central x⁻¹ := by
  intro b
  apply cancelL x
  rw [← Group.assoc, Group.mulInv, Group.oneMul, ← Group.assoc, hx b, Group.assoc]
  simp

private theorem centralInvolution {k : Nat} (hp : Card (fun _ : P => True) (2^k))
    {w : P} (hw : w ≠ 1) : ∃ x : P, x ≠ 1 ∧ Central x ∧ x*x=1 := by
  classical
  cases k with
  | zero =>
    exact (hw ((onlyIff hp (x := (1:P)) trivial).1 rfl w trivial)).elim
  | succ k =>
    obtain ⟨c,n,hc,hn,len⟩ := splitCard hp Central
    simp only [true_and] at hc hn
    let s : Acts P P := ⟨fun _ x => x, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    have even := dvdPartition Conj (ca s).eqv hn (by
      intro x hx y e cy
      exact hx (by rwa [(singletonCentral y).2 cy x (symC e)]))
      (d := 2) (by
        intro x hx
        obtain ⟨m,_,hm,_,dv,_⟩ := info s hp hp x
        obtain ⟨j,rfl⟩ := divisorTwoPower dv
        refine ⟨_,hm,?_⟩
        cases j with
        | zero => exact (hx ((singletonCentral x).1 ((onlyIff hm (cref x)).1 rfl))).elim
        | succ j => rw [Nat.pow_succ]; exact Nat.dvd_mul_left ..)
    rw [Nat.pow_succ] at len
    obtain ⟨i,j,hi,hj,ij⟩ := splitCard hc (· = 1)
    have centralOne : Central (1:P) := fun b => by simp
    have ei := (onlyIff hi (x := (1:P)) ⟨centralOne,rfl⟩).2 (fun _ h => h.2)
    apply Classical.byContradiction
    intro no
    -- Inversion pairs the nonidentity elements of the centre if none squares to one.
    let E (a b : P) := b = a ∨ b = a⁻¹
    have eqv : Equivalence E := by
      refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
      · rintro a _ (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (invInv a).symm
      · rintro a _ _ (rfl | rfl) (rfl | rfl)
        all_goals simp [E,invInv]
    have two := dvdPartition E eqv hj (by
      rintro x ⟨cx,nx⟩ _ (rfl | rfl)
      · exact ⟨cx,nx⟩
      · refine ⟨centralInv cx, fun e => nx ?_⟩
        simpa only [e,Group.mulOne] using Group.mulInv x)
      (d := 2) (by
        rintro x ⟨cx,nx⟩
        have ne : x ≠ x⁻¹ := fun e => no ⟨x,nx,cx,by simpa only [← e] using Group.mulInv x⟩
        exact ⟨2,⟨[x,x⁻¹],by simp [ne],fun y => by simp [E],rfl⟩,Nat.dvd_refl 2⟩)
    omega

/-- Two elements give the same coset modulo the largest invariant normal
subgroup contained in F when F is a subgroup. -/
private def contextRel (s : Acts Q P) (F : P → Prop) : Setoid P where
  r x y := ∀ q a b, F (a*s.act q x*b) ↔ F (a*s.act q y*b)
  iseqv := ⟨fun _ _ _ _ => Iff.rfl, fun h q a b => (h q a b).symm,
    fun h k q a b => (h q a b).trans (k q a b)⟩

private theorem relMul (s : Acts Q P) (F : P → Prop) {x x' y y' : P}
    (hx : (contextRel s F).r x x') (hy : (contextRel s F).r y y') :
    (contextRel s F).r (x*y) (x'*y') := by
  intro q a b
  simpa only [s.hom,Group.assoc] using
    (hx q a (s.act q y*b)).trans (by simpa only [Group.assoc] using hy q (a*s.act q x') b)

private theorem relInv (s : Acts Q P) (F : P → Prop) {x y : P}
    (h : (contextRel s F).r x y) : (contextRel s F).r x⁻¹ y⁻¹ := by
  have e := relMul s F (relMul s F ((contextRel s F).iseqv.refl x⁻¹) h)
    ((contextRel s F).iseqv.refl y⁻¹)
  rw [Group.invMul,Group.oneMul,Group.assoc,Group.mulInv,Group.mulOne] at e
  exact (contextRel s F).iseqv.symm e

private abbrev Factor (s : Acts Q P) (F : P → Prop) := Quotient (contextRel s F)
private abbrev proj (s : Acts Q P) (F : P → Prop) (x : P) : Factor s F :=
  Quotient.mk (contextRel s F) x

private instance (s : Acts Q P) (F : P → Prop) : Group (Factor s F) where
  mul a b := Quotient.liftOn₂ a b (fun x y => proj s F (x*y))
    (fun _ _ _ _ h k => Quotient.sound (relMul s F h k))
  one := proj s F 1
  inv a := Quotient.liftOn a (fun x => proj s F x⁻¹) (fun _ _ h => Quotient.sound (relInv s F h))
  assoc a b c := Quotient.inductionOn₃ a b c fun x y z => congrArg (proj s F) (Group.assoc x y z)
  oneMul a := Quotient.inductionOn a fun x => congrArg (proj s F) (Group.oneMul x)
  mulOne a := Quotient.inductionOn a fun x => congrArg (proj s F) (Group.mulOne x)
  invMul a := Quotient.inductionOn a fun x => congrArg (proj s F) (Group.invMul x)
  mulInv a := Quotient.inductionOn a fun x => congrArg (proj s F) (Group.mulInv x)

private theorem factorCard (s : Acts Q P) (F : P → Prop) {k}
    (hp : Card (fun _ : P => True) (2^k)) :
    ∃ b : Nat, Card (fun _ : Factor s F => True) (2^b) := by
  obtain ⟨n,hn⟩ := rangeFinite (proj s F) hp
  have dvd := obsDvd (proj s F) (fun g _ _ e => congrArg (proj s F g * ·) e) hp hn
  obtain ⟨b,rfl⟩ := divisorTwoPower dvd
  have surj : (fun y => ∃ x, proj s F x = y) = (fun _ => True) := by
    funext y
    exact propext (iff_true_intro (Quotient.exists_rep y))
  exact ⟨b,surj ▸ hn⟩

private theorem mapCentral (s : Acts Q P) (F : P → Prop) (q : Q) {x : P}
    (cx : Central (proj s F x)) : Central (proj s F (s.act q x)) := by
  intro y
  induction y using Quotient.inductionOn with
  | _ y =>
    obtain ⟨v,rfl⟩ := (ca s).onto q y
    have e : proj s F (x*v) = proj s F (v*x) := cx (proj s F v)
    have h : (contextRel s F).r (s.act q (x*v)) (s.act q (v*x)) := by
      intro r a b
      simpa only [s.comp] using (Quotient.exact e : (contextRel s F).r _ _) (r*q) a b
    change proj s F (s.act q x * s.act q v) = proj s F (s.act q v * s.act q x)
    exact Quotient.sound (by simpa only [s.hom] using h)

private theorem realDifference (x y : P) (h : x*x = y*y) : Real (x⁻¹*y) := by
  refine ⟨y,?_⟩
  calc
    (x⁻¹*y)*y = x := by rw [Group.assoc,← h,← Group.assoc]; simp
    _ = y*(x⁻¹*y)⁻¹ := by rw [invProd,invInv,← Group.assoc]; simp

/-- A fixed displacement has order dividing the odd period of the automorphism. -/
private theorem fixedStep (s : Acts Q P) {k L}
    (hp : Card (fun _ : P => True) (2^k)) (hq : Card (fun _ : Q => True) L)
    (ho : L%2=1) (q : Q) (x : P) (h : s.act q (x⁻¹*s.act q x) = x⁻¹*s.act q x) :
    s.act q x = x := by
  let d := x⁻¹*s.act q x
  have step : s.act q x=x*d := (trim x _).symm
  have powers (i : Nat) : s.act q (power d i) = power d i := by
    induction i with
    | zero => exact actOne s q
    | succ i ih => rw [power,s.hom,show s.act q d=d from h,ih]
  have advance (i : Nat) : s.act (power q i) x = x*power d i := by
    induction i with
    | zero => simp [power,s.unit]
    | succ i ih => rw [power,s.comp,ih,s.hom,powers,step,Group.assoc,power]
  obtain ⟨t,per⟩ := oddPowers hq ho q
  have e := advance (2*t+1)
  rw [per,s.unit] at e
  have hd := noOddOrder hp d (cancelL x _ 1 (e.symm.trans (Group.mulOne x).symm))
  simpa only [hd,Group.mulOne] using step

/-- The split 2-group case of the normal 2-complement criterion. -/
private theorem trivialOfStable (s : Acts Q P) {k L}
    (hp : Card (fun _ : P => True) (2^k)) (hq : Card (fun _ : Q => True) L) (ho : L%2=1)
    (stable : ∀ q x, Real x → Conj x (s.act q x)) : ∀ q x, s.act q x = x := by
  let F (x : P) := ∀ q, s.act q x=x
  let π := proj s F
  have same {x y} (h : π x=π y) : F x ↔ F y := by
    simpa only [s.unit, Group.oneMul, Group.mulOne] using
      (Quotient.exact h : (contextRel s F).r x y) 1 1 1
  have ker {x} (h : π x=1) : F x := (same (y := 1) h).2 (actOne s)
  -- A central involution in the quotient would lift to a fixed element.
  have kill (x : P) (cx : Central (π x)) (xx : π x * π x = 1) : π x=1 := by
    have fx : F x := by
      intro q
      let d := x⁻¹*s.act q x
      have cd : Central (π d) := centralProduct (centralInv cx) (mapCentral s F q cx)
      have real : Real d := realDifference _ _ (by rw [← s.hom, ker (x := x*x) xx q])
      obtain ⟨b,e⟩ := stable q d real
      have conj : Conj (π d) (π (s.act q d)) := ⟨π b,congrArg π e⟩
      -- The real displacement d has central image, so its conjugate has the same image.
      have z := (singletonCentral (π d)).2 cd _ conj
      apply fixedStep s hp hq ho q x
      apply fixedStep s hp hq ho q d
      apply ker (x := d⁻¹*s.act q d) _ q
      change (π d)⁻¹ * π (s.act q d) = 1
      rw [z,Group.invMul]
    -- Every translate of x tests membership in F just like the identity does.
    apply Quotient.sound
    intro q a b
    rw [fx q,actOne,Group.mulOne]
    have eq : π (a*x*b) = π (x*(a*b)) := by
      change (π a * π x) * π b = π x * (π a * π b)
      rw [← cx (π a),Group.assoc]
    apply (same eq).trans
    constructor
    · intro h r
      have e := h r
      rw [s.hom,fx r] at e
      exact cancelL x _ _ e
    · intro h r
      rw [s.hom,fx r,h r]
  obtain ⟨j,hj⟩ := factorCard s F hp
  intro q x
  apply ker (x := x) _ q
  apply Classical.byContradiction
  intro ne
  obtain ⟨z,nz,cz,zz⟩ := centralInvolution hj ne
  induction z using Quotient.inductionOn with
  | _ y => exact nz (kill y cz zz)

end CorollaryBProof
end RealClassProofs

open RealClassProofs.CorollaryBProof in
theorem RealClassProofs.CorollaryB : Manuscript.CorollaryB := by
  classical
  intro P Q _ _ s k L hp hq ho fixed
  have criterion := actionCriterion s hp hq ho
  constructor
  · intro pure
    obtain ⟨stable,vector⟩ := criterion.1 pure
    by_cases central : CentralReals (P := P)
    · exact Or.inr ⟨central,commonVectorPrime s hq ho vector⟩
    · obtain ⟨x,rx,nx⟩ : ∃ x : P, Real x ∧ ¬ Central x := by
        apply Classical.byContradiction
        exact fun h => central (fun y ry => Classical.byContradiction (fun n => h ⟨y,ry,n⟩))
      have nc (y : P) (ry : Real y) (ny : ¬ Central y) (q : Q) : Conj y (s.act q y) := by
        rw [← stable y ry ny q]
        exact cref _
      apply Or.inl
      apply trivialOfStable s hp hq ho
      intro q z rz
      by_cases cz : Central z
      · have zz := (squareReal cz).1 rz
        -- The two stable real classes of x and x*z force q to fix z.
        have nxz : ¬ Central (x*z) := fun h => nx (by
          simpa only [Group.assoc,zz,Group.mulOne] using centralProduct h cz)
        obtain ⟨l,nd,mem,len⟩ := hq
        have period := oddAction l nd (fun g => (mem g).2 trivial) (by omega)
          s.act s.unit s.comp q
        have eq := (stabilizerDerived (s.act q) (s.hom q) ((ca s).onto q) period
          (fixed q) x z (nc x rx nx q) cz zz).1 (nc _ (realProduct rx cz zz) nxz q)
        rw [eq]
        exact cref _
      · exact nc z rz cz q
  · rintro (direct | ⟨central,p,prime,_,lengths⟩)
    · apply criterion.2
      refine ⟨fun x _ _ q => by rw [direct q x], ?_⟩
      rintro n ⟨z,_,_,hn⟩
      have one := (onlyIff hn (x := z) ⟨1,s.unit z⟩).2 (by
        rintro _ ⟨q,rfl⟩
        exact direct q z)
      exact ⟨2,0,twoPrime,one⟩
    · apply criterion.2
      refine ⟨fun x rx h => (h (central x rx)).elim, ?_⟩
      intro n hn
      obtain ⟨a,e⟩ := lengths n hn
      exact ⟨p,a,prime,e⟩