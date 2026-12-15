import Std

/-! A verification of the combinatorial argument over an explicit block-space
interface. Geometry of FIN_k is separated from the proof. -/

namespace Gowers

universe u v

def Set (α : Type u) := α → Prop

def sums {W : Type u} (add : W → W → W) (zero : W)
    (red : W → List W) (x : Nat → W) : Nat → List W
  | 0 => [zero]
  | n+1 => (sums add zero red x n).flatMap (fun a => (red (x n)).map (add a))

/-- Operations and geometric facts for a fixed-rank block space.
The concrete realization is constructed in `Gowers.Concrete.Alphabet.model`. -/
structure Model (W : Type u) (B : Type v) where
  zero : W
  add : W → W → W
  finish : W → Nat
  start : W → Nat
  full : W → Prop
  low : B → W → Prop
  span : B → W → Prop
  le : B → B → Prop
  tail : B → Nat → B
  refl : ∀ b, le b b
  trans : ∀ {a b c}, le a b → le b c → le a c
  low_mono : ∀ {a b x}, le a b → low a x → low b x
  span_mono : ∀ {a b x}, le a b → span a x → span b x
  tail_le : ∀ b m, le (tail b m) b
  tail_late : ∀ {b m x}, span (tail b m) x → m < start x
  span_full : ∀ {b x}, span b x → full x
  nonempty : ∀ b, ∃ x, span b x
  enum : Nat → W
  enum_surj : ∀ a, ∃ n, enum n = a
  prefixes : Nat → List W
  prefixes_complete : ∀ a m, finish a ≤ m → a ∈ prefixes m
  zero_finish : finish zero = 0
  zero_add : ∀ x, add zero x = x
  assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_finish : ∀ a b, finish (add a b) ≤ max (finish a) (finish b)
  span_finish : ∀ {b x}, span b x → start x ≤ finish x
  diagonal : ∀ (q : Nat → B), (∀ n, le (q (n+1)) (q n)) →
    ∃ d, le d (q 0) ∧ ∀ e, le e d → ∀ n, ∃ m, le (tail e m) (q n)
  -- The block-geometry of pairing and the last non-reduced pair.
  pairs : ∀ (b : B) (x : Nat → W), (∀ n, span b (x n)) →
    (∀ n, finish (x n) < start (x (n+1))) →
    ∃ p, le p b ∧ ∀ y, span p y →
      ∃ n d v, span b d ∧ finish d ≤ finish (x (2*n)) ∧
        finish d < start (x (2*n+1)) ∧
        y = add (add d (x (2*n+1))) v ∧
        (v = zero ∨ (low b v ∧ finish (x (2*n+1)) < start v))
  -- Successive generators and their reductions form a block subspace.
  reductions : W → List W
  reduction_zero : ∀ x, zero ∈ reductions x
  reduction_self : ∀ x, x ∈ reductions x
  reduction_low : ∀ {b x r}, span b x → r ∈ reductions x →
    r = zero ∨ r = x ∨ low b r
  reduction_late : ∀ {x r m}, r ∈ reductions x → r ≠ zero →
    m < start x → m < start r
  build : ∀ (b : B) (x : Nat → W), (∀ n, span b (x n)) →
    (∀ n, finish (x n) < start (x (n+1))) →
    ∃ d, le d b ∧
      (∀ a, span d a ∨ low d a → ∃ n, a ∈ sums add zero reductions x n) ∧
      ∀ y, span d y →
      ∃ n a v, (a = zero ∨ span b a ∨ low b a) ∧
      finish a ≤ (if n = 0 then 0 else finish (x (n-1))) ∧
      y = add (add a (x n)) v ∧
      (a = zero ∨ finish a < start (x n)) ∧
      (v = zero ∨ (low b v ∧ finish (x n) < start v))
  add_zero : ∀ x, add x zero = x

variable {W : Type u} {B : Type v} (M : Model W B)
variable {r : Nat}

/-- A set meets the full-rank span of every block subsequence. -/
def Large (X : Set W) (b : B) : Prop :=
  ∀ e, M.le e b → ∃ x, M.span e x ∧ X x

/-- A full block realizes every prescribed colour of the finitely many prefixes. -/
def Realizes (c g : W → Fin r) (F : List W) (x : W) : Prop :=
  ∀ a ∈ F, (a = M.zero ∨ M.finish a < M.start x) ∧ c (M.add a x) = g a

/-- Every finite list of shift conditions has a large realization set. -/
def LargeShift (c g : W → Fin r) (b : B) : Prop :=
  ∀ F : List W, Large M (Realizes M c g F) b

theorem large_mono {X : Set W} {b d : B} (h : Large M X b) (hd : M.le d b) :
    Large M X d := fun e he => h e (M.trans he hd)

theorem large_up {X Y : Set W} {b : B} (h : Large M X b)
    (inc : ∀ x, X x → Y x) : Large M Y b := by
  intro e he
  obtain ⟨x, hx, hX⟩ := h e he
  exact ⟨x, hx, inc x hX⟩

theorem large_tail {X : Set W} {b : B} (h : Large M X b) (m : Nat) :
    Large M (fun x => X x ∧ m < M.start x) b := by
  intro e he
  obtain ⟨x, hx, hX⟩ := h (M.tail e m) (M.trans (M.tail_le e m) he)
  exact ⟨x, M.span_mono (M.tail_le e m) hx, hX, M.tail_late hx⟩

theorem large_partition {X Y Z : Set W} {b : B} (h : Large M X b)
    (split : ∀ x, X x → Y x ∨ Z x) :
    ∃ d, M.le d b ∧ (Large M Y d ∨ Large M Z d) := by
  classical
  by_cases hy : Large M Y b
  · exact ⟨b, M.refl b, Or.inl hy⟩
  · have bad : ∃ d, M.le d b ∧ ¬ ∃ x, M.span d x ∧ Y x := by
      apply Classical.byContradiction
      intro hnone
      apply hy
      intro d hd
      apply Classical.byContradiction
      intro hno
      exact hnone ⟨d, hd, hno⟩
    obtain ⟨d, hdb, hd⟩ := bad
    refine ⟨d, hdb, Or.inr ?_⟩
    intro e he
    obtain ⟨x, hx, hX⟩ := h e (M.trans he hdb)
    refine ⟨x, hx, ?_⟩
    rcases split x hX with hY | hZ
    · exact False.elim (hd ⟨x, M.span_mono he hx, hY⟩)
    · exact hZ

theorem shift_mono {c g : W → Fin r} {b d : B} (h : LargeShift M c g b)
    (hd : M.le d b) : LargeShift M c g d :=
  fun F => large_mono M (h F) hd

theorem choose_shift {c g : W → Fin r} {b : B} (h : LargeShift M c g b)
    (F : List W) (m : Nat) :
    ∃ x, M.span b x ∧ m < M.start x ∧ Realizes M c g F x := by
  obtain ⟨x, hx, hr⟩ := large_tail M (h F) m b (M.refl b)
  exact ⟨x, hx, hr.2, hr.1⟩

/- Lemma 7: successive decisions, followed by diagonalization. -/
structure Condition where
  b : B
  X : Set W
  large : Large M X b

def Decides (c : W → Fin r) (q : Condition M) (a : W) (i : Fin r) : Prop :=
  ∀ x, q.X x → (a = M.zero ∨ M.finish a < M.start x) ∧ c (M.add a x) = i

/-- The finite partition principle for large sets (Fact 5). -/
theorem large_partition_list {X : Set W} {b : B} (h : Large M X b)
    (col : W → Fin r) (I : List (Fin r))
    (cover : ∀ x, X x → col x ∈ I) :
    ∃ d i, M.le d b ∧ Large M (fun x => X x ∧ col x = i) d := by
  induction I generalizing X b with
  | nil =>
    obtain ⟨x, _, hx⟩ := h b (M.refl b)
    simp at cover
    exact False.elim (cover x hx)
  | cons i I ih =>
    let Y : Set W := fun x => X x ∧ col x = i
    let Z : Set W := fun x => X x ∧ col x ∈ I
    have split : ∀ x, X x → Y x ∨ Z x := by
      intro x hx
      rcases List.mem_cons.mp (cover x hx) with h | h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,h⟩
    obtain ⟨d,hd,hy | hz⟩ := large_partition M h split
    · exact ⟨d,i,hd,hy⟩
    · obtain ⟨e,j,he,hj⟩ := ih hz (fun x hx => hx.2)
      exact ⟨e,j,M.trans he hd,large_up M hj (fun x hx => ⟨hx.1.1,hx.2⟩)⟩

theorem decide_step (c : W → Fin r) (q : Condition M) (a : W) :
    ∃ (q' : Condition M) (i : Fin r), M.le q'.b q.b ∧
      (∀ x, q'.X x → q.X x) ∧ Decides M c q' a i := by
  let X : Set W := fun x => q.X x ∧ M.finish a < M.start x
  have h : Large M X q.b := large_tail M q.large (M.finish a)
  obtain ⟨d,i,hd,hi⟩ := large_partition_list M h (fun x => c (M.add a x))
    (List.finRange r) (by intro x _; simp)
  exact ⟨⟨d,_,hi⟩,i,hd,(fun x hx => hx.1.1),
    fun x hx => ⟨Or.inr hx.1.2,hx.2⟩⟩

theorem thinning (c : W → Fin r) (b : B) :
    ∃ d g, M.le d b ∧ LargeShift M c g d := by
  classical
  let init : Condition M := ⟨b, fun _ => True, fun e _ => by
    obtain ⟨x,hx⟩ := M.nonempty e
    exact ⟨x,hx,True.intro⟩⟩
  let next (n : Nat) (q : Condition M) := Classical.choose (decide_step M c q (M.enum n))
  let value (n : Nat) (q : Condition M) := Classical.choose (Classical.choose_spec (decide_step M c q (M.enum n)))
  let q : Nat → Condition M := Nat.rec init (fun n old => next n old)
  have step (n : Nat) : M.le (q (n+1)).b (q n).b ∧
      (∀ x, (q (n+1)).X x → (q n).X x) ∧
      Decides M c (q (n+1)) (M.enum n) (value n (q n)) :=
    Classical.choose_spec (Classical.choose_spec (decide_step M c (q n) (M.enum n)))
  have nested (n j : Nat) (hj : j ≤ n) : ∀ x, (q n).X x → (q j).X x := by
    induction n with
    | zero =>
      have : j = 0 := by omega
      subst j
      exact fun _ h => h
    | succ n ih =>
      by_cases h : j = n+1
      · subst j
        exact fun _ hx => hx
      · exact fun x hx => ih (by omega) x ((step n).2.1 x hx)
  obtain ⟨d, hd, diag⟩ := M.diagonal (fun n => (q n).b) (fun n => (step n).1)
  let idx (a : W) : Nat := Classical.choose (M.enum_surj a)
  have hi (a : W) : M.enum (idx a) = a := Classical.choose_spec (M.enum_surj a)
  let g (a : W) := value (idx a) (q (idx a))
  refine ⟨d,g,hd,?_⟩
  intro F e he
  have bound : ∃ n : Nat, ∀ a ∈ F, idx a < n := by
    induction F with
    | nil => exact ⟨0, by simp⟩
    | cons a l ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨max (idx a + 1) n, ?_⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · omega
      · have := hn z hz
        omega
  obtain ⟨n,hn⟩ := bound
  obtain ⟨m,hm⟩ := diag e he n
  obtain ⟨x,hx,hX⟩ := (q n).large (M.tail e m) hm
  refine ⟨x,M.span_mono (M.tail_le e m) hx,?_⟩
  intro a ha
  have hX' := nested n (idx a+1) (by have := hn a ha; omega) x hX
  have hdec := (step (idx a)).2.2 x hX'
  rwa [hi a] at hdec

def RightInsensitive (c : W → Fin r) (b : B) : Prop :=
  ∀ a x v, M.span b x → M.low b v → M.finish x < M.start v →
    (a = M.zero ∨ M.finish a < M.start x) →
    c (M.add (M.add a x) v) = c (M.add a x)

def ShiftInsensitive (g : W → Fin r) (b : B) : Prop :=
  ∀ a, ∃ m, ∀ v, M.low b v → m < M.start v → g (M.add a v) = g a

theorem right_remove {c : W → Fin r} {b : B} (h : RightInsensitive M c b)
    (a x v : W) (hx : M.span b x)
    (hv : v = M.zero ∨ (M.low b v ∧ M.finish x < M.start v))
    (ha : a = M.zero ∨ M.finish a < M.start x) :
    c (M.add (M.add a x) v) = c (M.add a x) := by
  rcases hv with rfl | ⟨hv, ho⟩
  · rw [M.add_zero]
  · exact h a x v hx hv ho ha

theorem finite_bound (f : W → Nat) (F : List W) :
    ∃ m, ∀ a ∈ F, f a ≤ m := by
  induction F with
  | nil => exact ⟨0, by simp⟩
  | cons a F ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨max (f a) m, ?_⟩
    intro z hz
    simp only [List.mem_cons] at hz
    rcases hz with rfl | hz
    · omega
    · have := hm z hz
      omega

/- Rank k-1 geometry. The homogeneous-refinement property is supplied
by the induction hypothesis and lifting, NOT by the theorem at rank k.
The padding field is exclusively a statement about block decompositions. -/
structure LowerGeometry (r : Nat) where
  top : B → W → Prop
  top_low : ∀ {b z}, top b z → M.low b z
  top_mono : ∀ {b d z}, M.le d b → top d z → top b z
  late_top : ∀ b m, ∃ z, top b z ∧ m < M.start z
  tail_top : ∀ b m, ∃ n, ∀ z, top b z → n < M.start z → top (M.tail b m) z
  low_top_add : ∀ {b v z}, M.low b v → top b z → M.finish v < M.start z →
    top b (M.add v z) ∧ M.start (M.add v z) = M.start v
  prepend : ∀ {b z x}, top b z → M.span (M.tail b (M.finish z)) x →
    M.span b (M.add z x) ∧ M.start (M.add z x) = M.start z
  homogeneous : ∀ b (f : W → Fin r), ∃ d i, M.le d b ∧ ∀ z, top d z → f z = i
  padding : ∀ b (m : W → Nat), ∃ d, M.le d b ∧
    ∀ a x v, M.span d x → M.low d v → M.finish x < M.start v →
      (a = M.zero ∨ M.finish a < M.start x) →
      ∃ p t t', M.full p ∧ top b t ∧ top b t' ∧
        m p < M.start t ∧ m p < M.start t' ∧
        M.add a x = M.add p t ∧ M.add (M.add a x) v = M.add p t'

variable (L : LowerGeometry M r)

/- Countably many lower-level colourings stabilized simultaneously. -/
theorem lower_diagonal (b : B) (f : Nat → W → Fin r) :
    ∃ d, M.le d b ∧ ∀ j, ∃ m i, ∀ z, L.top d z → m < M.start z → f j z = i := by
  classical
  let next (j : Nat) (q : B) := Classical.choose (L.homogeneous q (f j))
  let value (j : Nat) (q : B) := Classical.choose (Classical.choose_spec (L.homogeneous q (f j)))
  let q : Nat → B := Nat.rec b (fun j old => next j old)
  have step (j : Nat) : M.le (q (j+1)) (q j) ∧
      ∀ z, L.top (q (j+1)) z → f j z = value j (q j) :=
    Classical.choose_spec (Classical.choose_spec (L.homogeneous (q j) (f j)))
  obtain ⟨d,hd,hdiag⟩ := M.diagonal q (fun j => (step j).1)
  refine ⟨d,hd,?_⟩
  intro j
  obtain ⟨m,hm⟩ := hdiag d (M.refl d) (j+1)
  obtain ⟨n,hn⟩ := L.tail_top d m
  exact ⟨n,value j (q j),fun z hz ht => (step j).2 z (L.top_mono hm (hn z hz ht))⟩

/- Both colourings are stabilized in one diagonalization. -/
theorem lower_stabilize (c h : W → Fin r) (b : B) :
    ∃ (d : B) (m : W → Nat) (g gamma : W → Fin r), M.le d b ∧
      ∀ a z, L.top d z → m a < M.start z →
        h (M.add a z) = g a ∧ c (M.add a z) = gamma a := by
  classical
  let f (n : Nat) (z : W) :=
    if n % 2 = 0 then h (M.add (M.enum (n/2)) z) else c (M.add (M.enum (n/2)) z)
  obtain ⟨d,hd,hs⟩ := lower_diagonal M L b f
  let idx (a : W) : Nat := Classical.choose (M.enum_surj a)
  have hi (a : W) : M.enum (idx a) = a := Classical.choose_spec (M.enum_surj a)
  let m (n : Nat) := Classical.choose (hs n)
  let value (n : Nat) := Classical.choose (Classical.choose_spec (hs n))
  have spec (n : Nat) := Classical.choose_spec (Classical.choose_spec (hs n))
  refine ⟨d,fun a => max (m (2*idx a)) (m (2*idx a+1)),
    fun a => value (2*idx a),fun a => value (2*idx a+1),hd,?_⟩
  intro a z hz ht
  change max (m (2*idx a)) (m (2*idx a+1)) < M.start z at ht
  have h0 := spec (2*idx a) z hz (by change m (2*idx a) < M.start z; omega)
  have h1 := spec (2*idx a+1) z hz (by change m (2*idx a+1) < M.start z; omega)
  change f (2*idx a) z = value (2*idx a) at h0
  change f (2*idx a+1) z = value (2*idx a+1) at h1
  have half0 : 2*idx a/2 = idx a := by omega
  have half1 : (2*idx a+1)/2 = idx a := by omega
  have even : 2*idx a%2 = 0 := by omega
  have odd : (2*idx a+1)%2 ≠ 0 := by omega
  rw [show f (2*idx a) z = h (M.add a z) by simp [f, even, half0, hi]] at h0
  rw [show f (2*idx a+1) z = c (M.add a z) by simp [f, half1, hi]] at h1
  exact ⟨h0,h1⟩

/- Lemma 10: the new shift-colouring is large and is insensitive. -/
theorem lower_insensitivity (L : LowerGeometry M r) {c h : W → Fin r} {b : B}
    (hh : LargeShift M c h b) :
    ∃ d g, M.le d b ∧ LargeShift M c g d ∧
      RightInsensitive M c d ∧ ShiftInsensitive M g d := by
  classical
  obtain ⟨C,m,g,gamma,hC,hs⟩ := lower_stabilize M L c h b
  have hg : LargeShift M c g C := by
    intro F e he
    obtain ⟨n,hn⟩ := finite_bound (fun a => max (m a) (M.finish a)) F
    obtain ⟨z,hz,ht⟩ := L.late_top e n
    have hzC := L.top_mono he hz
    have htail : M.le (M.tail e (M.finish z)) b :=
      M.trans (M.tail_le e _) (M.trans he hC)
    obtain ⟨x,hx,hreal⟩ := hh (F.map (fun a => M.add a z)) (M.tail e (M.finish z)) htail
    obtain ⟨hspan,hstart⟩ := L.prepend hz hx
    refine ⟨M.add z x,hspan,?_⟩
    intro a ha
    have hf := hn a ha
    have hval := (hs a z hzC (by omega)).1
    have hrel := hreal (M.add a z) (List.mem_map.mpr ⟨a,ha,rfl⟩)
    exact ⟨Or.inr (by omega),by rw [← M.assoc,hrel.2,hval]⟩
  obtain ⟨d,hd,hpad⟩ := L.padding C m
  refine ⟨d,g,M.trans hd hC,shift_mono M hg hd,?_,?_⟩
  · intro a x v hx hv horder ha
    obtain ⟨p,t,t',hp,ht,ht',hm,hm',heq,heq'⟩ := hpad a x v hx hv horder ha
    rw [heq',heq,(hs p t' ht' hm').2,(hs p t ht hm).2]
  · intro a
    refine ⟨m a,?_⟩
    intro v hv ht
    obtain ⟨z,hz,hlate⟩ := L.late_top C (max (M.finish v) (m (M.add a v)))
    have hvC := M.low_mono hd hv
    obtain ⟨hvz,hstart⟩ := L.low_top_add hvC hz (by omega)
    have h1 := (hs (M.add a v) z hz (by omega)).1
    have h2 := (hs a (M.add v z) hvz (by omega)).1
    rw [← h1,M.assoc,h2]

/-- Finite witnesses for Baumgartner's pairing lemma (Lemma 11).
The list represents a finite set; its order and multiplicities are immaterial.
All elements of the list lie in the prescribed subspace. -/
theorem finite_pairing_core {c g : W → Fin r} {b p : B}
    (hp : M.le p b) (F : List W)
    (hg : Large M (Realizes M c g F) b)
    (hr : ∀ a ∈ F, ∀ d x v, M.span p d → M.span p x →
      M.finish d < M.start x →
      (v = M.zero ∨ (M.low p v ∧ M.finish x < M.start v)) →
      c (M.add (M.add (M.add a d) x) v) = c (M.add (M.add a d) x)) :
    ∃ E : List W, (∀ d ∈ E, M.span p d) ∧
      ∀ x, M.span p x → (∀ d ∈ E, M.finish d < M.start x) →
        ∃ d ∈ E, ∀ a ∈ F, c (M.add a (M.add d x)) = g a := by
  classical
  apply Classical.byContradiction
  intro hnone
  let E (m : Nat) := (M.prefixes m).filter
    (fun d => decide (M.span p d ∧ M.finish d ≤ m))
  have mem_E (m : Nat) (d : W) :
      d ∈ E m ↔ M.span p d ∧ M.finish d ≤ m := by
    simp only [E, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨M.prefixes_complete d m h.2, h⟩⟩
  have bad (m : Nat) : ∃ x, M.span p x ∧ m < M.start x ∧
      ∀ d ∈ E m, ¬ (∀ a ∈ F, c (M.add a (M.add d x)) = g a) := by
    -- Failure of the conclusion persists after adjoining a full block
    -- whose finish is at least m.
    obtain ⟨z, hz⟩ := M.nonempty (M.tail p m)
    have hzp := M.span_mono (M.tail_le p m) hz
    have hzlate := M.tail_late hz
    have hzfinish := M.span_finish hz
    let l := z :: E m
    have hl : ∀ d ∈ l, M.span p d := by
      intro d hd
      simp only [l, List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact hzp
      · exact ((mem_E m d).mp hd).1
    have hfail : ¬ (∀ x, M.span p x → (∀ d ∈ l, M.finish d < M.start x) →
        ∃ d ∈ l, ∀ a ∈ F, c (M.add a (M.add d x)) = g a) :=
      fun h => hnone ⟨l, hl, h⟩
    obtain ⟨x, hx⟩ := Classical.not_forall.mp hfail
    have hxp : M.span p x := Classical.byContradiction (fun h => hx (fun h' => False.elim (h h')))
    have hlate : ∀ d ∈ l, M.finish d < M.start x :=
      Classical.byContradiction (fun h => hx (fun _ h' => False.elim (h h')))
    have hn (d : W) (hd : d ∈ l) :
        ¬ (∀ a ∈ F, c (M.add a (M.add d x)) = g a) :=
      fun h => hx (fun _ _ => ⟨d,hd,h⟩)
    refine ⟨x, hxp, ?_, ?_⟩
    · have h := hlate z (by simp [l])
      omega
    · intro d hd
      exact hn d (by simp [l, hd])
  let pick (m : Nat) := Classical.choose (bad m)
  have pick_spec (m : Nat) := Classical.choose_spec (bad m)
  let x : Nat → W := Nat.rec (pick 0) (fun _ z => pick (M.finish z))
  have hx (n : Nat) : M.span p (x n) := by
    cases n with
    | zero => exact (pick_spec 0).1
    | succ n => exact (pick_spec (M.finish (x n))).1
  have ho (n : Nat) : M.finish (x n) < M.start (x (n+1)) :=
    (pick_spec (M.finish (x n))).2.1
  obtain ⟨q, hq, hdecomp⟩ := M.pairs p x hx ho
  obtain ⟨y, hy, hyF⟩ := hg q (M.trans hq hp)
  obtain ⟨n,d,v,hd,hdf,hdo,hyEq,hv⟩ := hdecomp y hy
  have hbad := (pick_spec (M.finish (x (2*n)))).2.2 d
    ((mem_E _ _).mpr ⟨hd,hdf⟩)
  apply hbad
  intro a ha
  calc
    c (M.add a (M.add d (x (2*n+1)))) =
        c (M.add (M.add a d) (x (2*n+1))) := by rw [M.assoc]
    _ = c (M.add (M.add (M.add a d) (x (2*n+1))) v) :=
      (hr a ha d (x (2*n+1)) v hd (hx (2*n+1)) hdo hv).symm
    _ = c (M.add a y) := by rw [hyEq, ← M.assoc, ← M.assoc]
    _ = g a := (hyF a ha).2

theorem finite_pairing {c g : W → Fin r} {b p : B}
    (hg : LargeShift M c g b) (hr : RightInsensitive M c b)
    (hp : M.le p b) (F : List W)
    (hF : ∀ a ∈ F, ∀ x, M.span p x → a = M.zero ∨ M.finish a < M.start x) :
    ∃ E : List W, (∀ d ∈ E, M.span p d) ∧
      ∀ x, M.span p x → (∀ d ∈ E, M.finish d < M.start x) →
        ∃ d ∈ E, ∀ a ∈ F, c (M.add a (M.add d x)) = g a := by
  apply finite_pairing_core M hp F (hg F)
  intro a ha d x v hd hx hdo hv
  have haord := hF a ha d hd
  have haf : M.finish a ≤ M.finish d := by
    rcases haord with h | h
    · rw [h,M.zero_finish]
      exact Nat.zero_le _
    · have := M.span_finish hd
      omega
  have hpre : M.finish (M.add a d) < M.start x := by
    have := M.add_finish a d
    omega
  have hv' : v = M.zero ∨ (M.low b v ∧ M.finish x < M.start v) := by
    rcases hv with hv | ⟨hv,ho⟩
    · exact Or.inl hv
    · exact Or.inr ⟨M.low_mono hp hv,ho⟩
  exact right_remove M hr (M.add a d) x v (M.span_mono hp hx) hv' (Or.inr hpre)

/-- Claim 1: a full block preserving every shift-colour in a finite list,
arbitrarily far out in the original sequence. -/
theorem pairing {c g : W → Fin r} {b : B} (hg : LargeShift M c g b)
    (hr : RightInsensitive M c b) (F : List W) (m : Nat) :
    ∃ d, M.span b d ∧ m < M.start d ∧
      ∀ a ∈ F, g (M.add a d) = g a := by
  classical
  obtain ⟨mF, hmF⟩ := finite_bound M.finish F
  let p := M.tail b (max m mF)
  have hp := M.tail_le b (max m mF)
  obtain ⟨E, hE, hpair⟩ := finite_pairing M hg hr hp F (by
    intro a ha x hx
    have := hmF a ha
    have := M.tail_late hx
    exact Or.inr (by omega))
  obtain ⟨mE, hmE⟩ := finite_bound M.finish E
  let A := F.flatMap (fun a => E.map (M.add a))
  obtain ⟨x,hx,hxl,hreal⟩ := choose_shift M (shift_mono M hg hp) A mE
  obtain ⟨d,hd,hfix⟩ := hpair x hx (by
    intro e he
    have := hmE e he
    omega)
  refine ⟨d, M.span_mono hp (hE d hd), ?_, ?_⟩
  · have := M.tail_late (hE d hd)
    omega
  · intro a ha
    have hmem : M.add a d ∈ A :=
      List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨d, hd, rfl⟩⟩
    calc
      g (M.add a d) = c (M.add (M.add a d) x) := (hreal _ hmem).2.symm
      _ = c (M.add a (M.add d x)) := by rw [M.assoc]
      _ = g a := hfix a ha

theorem all_reductions {c g : W → Fin r} {b : B}
    (hg : LargeShift M c g b) (hr : RightInsensitive M c b)
    (hl : ShiftInsensitive M g b) (F : List W) (m : Nat) :
    ∃ d, M.span b d ∧ m < M.start d ∧
      ∀ a ∈ F, ∀ r ∈ M.reductions d, g (M.add a r) = g a := by
  classical
  let threshold (a : W) := Classical.choose (hl a)
  have threshold_spec (a : W) := Classical.choose_spec (hl a)
  obtain ⟨mF,hmF⟩ := finite_bound threshold F
  obtain ⟨d,hd,hdt,hfix⟩ := pairing M hg hr F (max m mF)
  refine ⟨d,hd,by omega,?_⟩
  intro a ha r hred
  rcases M.reduction_low hd hred with rfl | rfl | hv
  · rw [M.add_zero]
  · exact hfix a ha
  · by_cases hz : r = M.zero
    · rw [hz,M.add_zero]
    · have hlate := M.reduction_late hred hz hdt
      have hf := hmF a ha
      apply threshold_spec a r hv
      change threshold a < M.start r
      omega

/- The first selection makes g constant on all ranks of a subspace. -/
theorem first_selection {c g : W → Fin r} {b : B}
    (hg : LargeShift M c g b) (hr : RightInsensitive M c b)
    (hl : ShiftInsensitive M g b) :
    ∃ d, M.le d b ∧ ∀ a, (a = M.zero ∨ M.span d a ∨ M.low d a) → g a = g M.zero := by
  classical
  let pick (F : List W) (m : Nat) := Classical.choose (all_reductions M hg hr hl F m)
  have ps (F : List W) (m : Nat) := Classical.choose_spec (all_reductions M hg hr hl F m)
  let next (p : W × List W) : W × List W :=
    let l := p.2.flatMap (fun a => (M.reductions p.1).map (M.add a))
    (pick l (M.finish p.1), l)
  let q : Nat → W × List W := Nat.rec (pick [M.zero] 0,[M.zero]) (fun _ p => next p)
  let x (n : Nat) := (q n).1
  have hq (n : Nat) : M.span b (x n) ∧
      ∀ a ∈ (q n).2, ∀ r ∈ M.reductions (x n), g (M.add a r) = g a := by
    cases n with
    | zero => exact ⟨(ps [M.zero] 0).1,(ps [M.zero] 0).2.2⟩
    | succ n =>
      exact ⟨(ps ((q n).2.flatMap (fun a => (M.reductions (x n)).map (M.add a))) (M.finish (x n))).1,
        (ps ((q n).2.flatMap (fun a => (M.reductions (x n)).map (M.add a))) (M.finish (x n))).2.2⟩
  have ho (n : Nat) : M.finish (x n) < M.start (x (n+1)) :=
    (ps ((q n).2.flatMap (fun a => (M.reductions (x n)).map (M.add a))) (M.finish (x n))).2.1
  have hlist (n : Nat) : (q n).2 = sums M.add M.zero M.reductions x n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (q n).2.flatMap (fun a => (M.reductions (x n)).map (M.add a)) = _
      rw [ih]
      rfl
  have hc (n : Nat) : ∀ a ∈ (q n).2, g a = g M.zero := by
    induction n with
    | zero =>
      intro a ha
      change a ∈ [M.zero] at ha
      simp at ha
      rw [ha]
    | succ n ih =>
      intro z hz
      change z ∈ (q n).2.flatMap (fun a => (M.reductions (x n)).map (M.add a)) at hz
      obtain ⟨a,ha,hz⟩ := List.mem_flatMap.mp hz
      obtain ⟨r,hr,hz⟩ := List.mem_map.mp hz
      rw [← hz,(hq n).2 a ha r hr,ih a ha]
  obtain ⟨d,hd,hdcover,_⟩ := M.build b x (fun n => (hq n).1) ho
  refine ⟨d,hd,?_⟩
  intro a ha
  rcases ha with rfl | ha
  · rfl
  · obtain ⟨n,hn⟩ := hdcover a ha
    exact hc n a (by rwa [hlist n])

/- The second selection realizes the constant shift-colour. -/
theorem second_selection {c g : W → Fin r} {b : B}
    (hg : LargeShift M c g b) (hr : RightInsensitive M c b)
    (hc : ∀ a, (a = M.zero ∨ M.span b a ∨ M.low b a) → g a = g M.zero) :
    ∃ d, M.le d b ∧ ∀ x, M.span d x → c x = g M.zero := by
  classical
  let pick (m : Nat) := Classical.choose (choose_shift M hg (M.prefixes m) m)
  have ps (m : Nat) := Classical.choose_spec (choose_shift M hg (M.prefixes m) m)
  let x : Nat → W := Nat.rec (pick 0) (fun _ z => pick (M.finish z))
  have hx (n : Nat) : M.span b (x n) := by
    cases n with
    | zero => exact (ps 0).1
    | succ n => exact (ps (M.finish (x n))).1
  have ho (n : Nat) : M.finish (x n) < M.start (x (n+1)) :=
    (ps (M.finish (x n))).2.1
  obtain ⟨d,hd,_,hdecomp⟩ := M.build b x hx ho
  refine ⟨d,hd,?_⟩
  intro y hy
  obtain ⟨n,a,v,ha,haf,hyEq,hao,hv⟩ := hdecomp y hy
  have hreal : c (M.add a (x n)) = g a := by
    cases n with
    | zero =>
      simp at haf
      exact ((ps 0).2.2 a (M.prefixes_complete _ _ (by omega))).2
    | succ n =>
      simp at haf
      exact ((ps (M.finish (x n))).2.2 a (M.prefixes_complete _ _ (by omega))).2
  rw [hyEq,right_remove M hr a (x n) v (hx n) hv hao,hreal,hc a ha]

theorem right_mono {c : W → Fin r} {b d : B} (hr : RightInsensitive M c b)
    (hd : M.le d b) : RightInsensitive M c d :=
  fun a x v hx hv h1 h2 => hr a x v (M.span_mono hd hx) (M.low_mono hd hv) h1 h2

theorem baumgartner {c g : W → Fin r} {b : B}
    (hg : LargeShift M c g b) (hr : RightInsensitive M c b)
    (hl : ShiftInsensitive M g b) :
    ∃ d, M.le d b ∧ ∀ x, M.span d x → c x = g M.zero := by
  obtain ⟨d,hd,hc⟩ := first_selection M hg hr hl
  obtain ⟨e,he,h⟩ := second_selection M (shift_mono M hg hd) (right_mono M hr hd) hc
  exact ⟨e,M.trans he hd,h⟩

/- The whole proof at one rank, modulo explicitly listed geometry and
the lower-rank induction hypothesis. -/
theorem step_theorem (L : LowerGeometry M r) (c : W → Fin r) (b : B) :
    ∃ d i, M.le d b ∧ ∀ x, M.span d x → c x = i := by
  obtain ⟨b1,h,hb,hh⟩ := thinning M c b
  obtain ⟨b2,g,hb2,hg,hr,hl⟩ := lower_insensitivity M L hh
  obtain ⟨d,hd,hc⟩ := baumgartner M hg hr hl
  exact ⟨d,g M.zero,M.trans hd (M.trans hb2 hb),hc⟩

theorem rank_one (empty_low : ∀ b x, ¬ M.low b x) (c : W → Fin r) (b : B) :
    ∃ d i, M.le d b ∧ ∀ x, M.span d x → c x = i := by
  obtain ⟨b1,g,hb,hg⟩ := thinning M c b
  have hr : RightInsensitive M c b1 := by
    intro a x v hx hv
    exact False.elim (empty_low b1 v hv)
  have hl : ShiftInsensitive M g b1 := by
    intro a
    exact ⟨0,fun v hv _ => False.elim (empty_low b1 v hv)⟩
  obtain ⟨d,hd,hh⟩ := baumgartner M hg hr hl
  exact ⟨d,g M.zero,M.trans hd hb,hh⟩

def Pigeonhole (M : Model W B) (r : Nat) : Prop :=
  ∀ (c : W → Fin r) (b : B), ∃ d i, M.le d b ∧ ∀ x, M.span d x → c x = i

theorem induction_on_rank (models : Nat → Model W B)
    (base : ∀ b x, ¬ (models 0).low b x)
    (lower : ∀ n, Pigeonhole (models n) r → LowerGeometry (models (n+1)) r) :
    ∀ n, Pigeonhole (models n) r := by
  intro n
  induction n with
  | zero => exact rank_one (models 0) base
  | succ n ih => exact step_theorem (models (n+1)) (lower n ih)


end Gowers
