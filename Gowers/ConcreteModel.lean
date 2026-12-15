import Gowers.Decomposition

/-! Realization of the combinatorial block-space interface by bounded finite-support words. -/

namespace Gowers.Concrete
open BlockSeq

/-- All words over the fixed alphabet, including the zero word. -/
abbrev Alphabet (k : Nat) := {a : Word // Bounded k a}

namespace Alphabet
variable {k : Nat}

def zeroWord : Alphabet k := ⟨zero,fun _ => Nat.zero_le _⟩

def cap (k : Nat) (x : Word) : Word :=
  ⟨fun i => min k (x.val i),by
    obtain ⟨n,hn⟩ := x.finite
    exact ⟨n,fun i hi => by rw [hn i hi]; simp⟩⟩

/-- Total capped addition, agreeing with pointwise addition on ordered supports. -/
def plus (a b : Alphabet k) : Alphabet k :=
  ⟨cap k (add a.val b.val),fun i => by change min k (a.val.val i+b.val.val i)≤k; omega⟩

theorem plus_val {a b : Alphabet k} (h : Before a.val b.val) :
    (plus a b).val = add a.val b.val := by
  apply Word.ext
  intro i
  change min k (a.val.val i+b.val.val i)=a.val.val i+b.val.val i
  have h1 := a.property i
  have h2 := b.property i
  rcases before_disjoint h i with hh | hh <;> omega

theorem plus_assoc (a b c : Alphabet k) : plus (plus a b) c = plus a (plus b c) := by
  apply Subtype.ext
  apply Word.ext
  intro i
  change min k (min k (a.val.val i+b.val.val i)+c.val.val i) =
    min k (a.val.val i+min k (b.val.val i+c.val.val i))
  omega

theorem plus_zero (a : Alphabet k) : plus a zeroWord=a := by
  apply Subtype.ext
  apply Word.ext
  intro i
  change min k (a.val.val i+0)=a.val.val i
  have := a.property i
  omega

theorem zero_plus (a : Alphabet k) : plus zeroWord a=a := by
  apply Subtype.ext
  apply Word.ext
  intro i
  change min k (0+a.val.val i)=a.val.val i
  have := a.property i
  omega

theorem plus_finish (a b : Alphabet k) :
    finish (plus a b).val ≤ max (finish a.val) (finish b.val) := by
  apply finish_le
  intro i hi
  change min k (a.val.val i + b.val.val i) ≠ 0 at hi
  by_cases h : a.val.val i=0
  · have h2 : b.val.val i≠0 := by omega
    have := finish_spec _ i h2
    omega
  · have := finish_spec _ i h
    omega

def red (r : Nat) (a : Alphabet k) : Alphabet k :=
  ⟨reduce r a.val,fun i => by change a.val.val i-r≤k; have := a.property i; omega⟩

def reductionList (a : Alphabet k) : List (Alphabet k) :=
  (List.range (k+1)).map (fun r => red r a)

theorem reductionList_zero (a : Alphabet k) : zeroWord ∈ reductionList a := by
  apply List.mem_map.mpr
  refine ⟨k,List.mem_range.mpr (by omega),?_⟩
  apply Subtype.ext
  apply Word.ext
  intro i
  change a.val.val i-k=0
  have := a.property i
  omega

theorem reductionList_self (a : Alphabet k) : a ∈ reductionList a := by
  apply List.mem_map.mpr
  exact ⟨0,List.mem_range.mpr (by omega),by apply Subtype.ext; rfl⟩

noncomputable def enum (k : Nat) (n : Nat) : Alphabet k :=
  ⟨enumWord k n,enum_bounded k n⟩

theorem enum_surjective (a : Alphabet k) : ∃ n, enum k n=a := by
  obtain ⟨n,hn⟩ := enum_surj a.val a.property
  exact ⟨n,Subtype.ext hn⟩

def prefixes (k m : Nat) : List (Alphabet k) :=
  (prefixWords k (m+1)).attach.map (fun a => ⟨a.val,(prefixWords_bound a.property).1⟩)

theorem prefixes_complete (a : Alphabet k) (m : Nat) (h : finish a.val≤m) :
    a ∈ prefixes k m := by
  apply List.mem_map.mpr
  let b : {z // z ∈ prefixWords k (m+1)} := ⟨a.val,prefixWords_complete a.val a.property m h⟩
  exact ⟨b,by simp,Subtype.ext rfl⟩

def fullSpan (B : BlockSeq k) (a : Alphabet k) : Prop := B.Span k a.val
def lowSpan (B : BlockSeq k) (a : Alphabet k) : Prop :=
  ∃ r, 0<r ∧ r<k ∧ B.Span r a.val

theorem reduction_low {B : BlockSeq k} {a v : Alphabet k}
    (ha : fullSpan B a) (hv : v ∈ reductionList a) :
    v=zeroWord ∨ v=a ∨ lowSpan B v := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
  by_cases hz : r=0
  · subst r
    exact Or.inr (Or.inl (Subtype.ext rfl))
  · by_cases hk : r<k
    · exact Or.inr (Or.inr ⟨k-r,by omega,by omega,B.span_reduce ha r⟩)
    · apply Or.inl
      apply Subtype.ext
      apply Word.ext
      intro i
      change a.val.val i-r=0
      have := a.property i
      omega

theorem red_late {a v : Alphabet k} {m : Nat} (hv : v ∈ reductionList a)
    (hn : v≠zeroWord) (h : m<start a.val) : m<start v.val := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
  exact reduce_late r m h (fun hz => hn (Subtype.ext hz))

def ofSpan {B : BlockSeq k} {r : Nat} {x : Word} (h : B.Span r x) : Alphabet k :=
  ⟨x,fun i => Nat.le_trans ((B.span_rank h).1 i) (by obtain ⟨a,ha,hr,he⟩ := h; exact hr)⟩

def ofClass {B : BlockSeq k} {x : Word}
    (h : x=zero ∨ ∃ r, 0<r ∧ r≤k ∧ B.Span r x) : Alphabet k := by
  refine ⟨x,?_⟩
  rcases h with rfl | ⟨r,hr,hrk,hs⟩
  · exact fun _ => Nat.zero_le _
  · exact fun i => Nat.le_trans ((B.span_rank hs).1 i) hrk

theorem val_class {B : BlockSeq k} {a : Alphabet k}
    (h : a.val=zero ∨ ∃ r, 0<r ∧ r≤k ∧ B.Span r a.val) :
    a=zeroWord ∨ fullSpan B a ∨ lowSpan B a := by
  rcases h with h | ⟨r,hr,hrk,hs⟩
  · exact Or.inl (Subtype.ext h)
  · by_cases he : r=k
    · subst r
      exact Or.inr (Or.inl hs)
    · exact Or.inr (Or.inr ⟨r,hr,by omega,hs⟩)

theorem val_order {a b : Alphabet k} (ha : Before a.val b.val)
    (hb : b.val≠zero) : a=zeroWord ∨ finish a.val<start b.val := by
  by_cases he : a.val=zero
  · exact Or.inl (Subtype.ext he)
  · exact Or.inr ((end_order he hb).1 ha)

theorem sum_decomp {a b v y : Alphabet k} (hab : Before a.val b.val)
    (hbv : Before b.val v.val) (ha : Before a.val v.val)
    (hy : y.val=add (add a.val b.val) v.val) :
    y=plus (plus a b) v := by
  apply Subtype.ext
  have hh : Before (plus a b).val v.val := by rw [plus_val hab]; exact before_add_left ha hbv
  rw [plus_val hh,plus_val hab]
  exact hy

theorem before_trans_nonzero {a b c : Word} (hb : b≠zero)
    (h1 : Before a b) (h2 : Before b c) : Before a c := by
  intro i j hi hj
  obtain ⟨l,hl⟩ := nonzero_support b hb
  have hh1 := h1 i l hi hl
  have hh2 := h2 l j hl hj
  omega

def seqOf (B : BlockSeq k) (x : Nat → Alphabet k)
    (hx : ∀ n, fullSpan B (x n))
    (ho : ∀ n, finish (x n).val < start (x (n+1)).val) : BlockSeq k :=
  ⟨fun n => (x n).val,B.positive,fun n => B.span_rank (hx n),
    adjacent_ordered B.positive (fun n => (x n).val) (fun n => B.span_rank (hx n))
      (fun n => (end_order (rank_ne_zero B.positive (B.span_rank (hx n)))
        (rank_ne_zero B.positive (B.span_rank (hx (n+1))))).2 (ho n))⟩

theorem sum_mem {B : BlockSeq k} (coeff : Word) (hc : Bounded k coeff)
    (x : Nat → Alphabet k) (hb : ∀ n, B.word n=(x n).val) (n : Nat) :
    (⟨B.eval (truncate coeff n),B.eval_bounded _ (truncate_bounded hc n)⟩ : Alphabet k)
      ∈ Gowers.sums plus zeroWord reductionList x n := by
  induction n with
  | zero =>
    have hz : truncate coeff 0=zero := by
      apply Word.ext
      intro i
      change (if i<0 then coeff.val i else 0)=0
      simp
    have he : (⟨B.eval (truncate coeff 0),B.eval_bounded _ (truncate_bounded hc 0)⟩ : Alphabet k)=zeroWord :=
      Subtype.ext (by change B.eval (truncate coeff 0)=zero; rw [hz,B.eval_zero])
    simp [Gowers.sums,he]
  | succ n ih =>
    let a : Alphabet k := ⟨B.eval (truncate coeff n),B.eval_bounded _ (truncate_bounded hc n)⟩
    let r := red (k-coeff.val n) (x n)
    have hr : r ∈ reductionList (x n) := List.mem_map.mpr ⟨k-coeff.val n,List.mem_range.mpr (by omega),rfl⟩
    have he : plus a r = (⟨B.eval (truncate coeff (n+1)),B.eval_bounded _ (truncate_bounded hc (n+1))⟩ : Alphabet k) := by
      apply Subtype.ext
      have hbef : Before a.val r.val := by
        change Before (B.eval (truncate coeff n)) (reduce (k-coeff.val n) (x n).val)
        rw [← hb n,← B.eval_singleton_reduce _ _ (hc n)]
        exact B.eval_before (truncate_before_singleton coeff n (coeff.val n))
      rw [plus_val hbef]
      change add (B.eval (truncate coeff n)) (reduce (k-coeff.val n) (x n).val) = B.eval (truncate coeff (n+1))
      rw [← hb n,truncate_succ,B.eval_add (truncate_bounded hc n)
        (fun i => Nat.le_trans ((singleton_rank _ _).1 i) (hc n))
        (before_disjoint (truncate_before_singleton coeff n (coeff.val n))),
        B.eval_singleton_reduce _ _ (hc n)]
    exact List.mem_flatMap.mpr ⟨a,ih,List.mem_map.mpr ⟨r,hr,he⟩⟩

theorem span_sums {B : BlockSeq k} (x : Nat → Alphabet k)
    (hb : ∀ n, B.word n=(x n).val) {a : Alphabet k} {r : Nat}
    (ha : B.Span r a.val) : ∃ n, a ∈ Gowers.sums plus zeroWord reductionList x n := by
  obtain ⟨u,hu,hr,he⟩ := ha
  obtain ⟨n,hn⟩ := u.finite
  have h : truncate u n=u := by
    apply Word.ext
    intro i
    change (if i<n then u.val i else 0)=u.val i
    split
    · rfl
    · rename_i hi
      exact (hn i (by omega)).symm
  have hm := sum_mem u (fun i => Nat.le_trans (hu.1 i) hr) x hb n
  have heq : (⟨B.eval (truncate u n),B.eval_bounded _ (truncate_bounded (fun i => Nat.le_trans (hu.1 i) hr) n)⟩ : Alphabet k)=a :=
    Subtype.ext (by change B.eval (truncate u n)=a.val; rw [h,he])
  rw [heq] at hm
  exact ⟨n,hm⟩

theorem make_pairs (B : BlockSeq k) (x : Nat → Alphabet k)
    (hx : ∀ n, fullSpan B (x n))
    (ho : ∀ n, finish (x n).val < start (x (n+1)).val) :
    ∃ P : BlockSeq k, B.Subseq P ∧ ∀ y : Alphabet k, fullSpan P y →
      ∃ (n : Nat) (d v : Alphabet k), fullSpan B d ∧ finish d.val ≤ finish (x (2*n)).val ∧
        finish d.val < start (x (2*n+1)).val ∧
        y=plus (plus d (x (2*n+1))) v ∧
        (v=zeroWord ∨ (lowSpan B v ∧ finish (x (2*n+1)).val<start v.val)) := by
  let X := seqOf B x hx ho
  have hX : B.Subseq X := hx
  refine ⟨X.paired,B.subseq_trans hX X.paired_subseq,?_⟩
  intro y hy
  obtain ⟨n,d,v,hd,hdf,hdo,he,hv⟩ := X.paired_decomp hy
  let dd := ofSpan (B.span_mono hX hd)
  have hvc : v=zero ∨ ∃ r, 0<r ∧ r≤k ∧ B.Span r v := by
    rcases hv with hz | ⟨⟨r,hr,hrk,hs⟩,_⟩
    · exact Or.inl hz
    · exact Or.inr ⟨r,hr,by omega,B.span_mono hX hs⟩
  let vv := ofClass hvc
  have ho1 : Before dd.val (x (2*n+1)).val := by
    intro i j hi hj
    have h1 := finish_spec _ i hi
    change i ≤ finish d at h1
    have h2 := start_spec _ j hj
    change finish d < start (x (2*n+1)).val at hdo
    omega
  have ho2 : Before (x (2*n+1)).val vv.val := by
    rcases hv with hz | ⟨_,hord⟩
    · intro i j hi hj
      change v.val j≠0 at hj
      rw [hz] at hj
      exact False.elim (hj rfl)
    · intro i j hi hj
      change finish (x (2*n+1)).val < start v at hord
      have h1 := finish_spec _ i hi
      have h2 := start_spec _ j hj
      change start v ≤ j at h2
      omega
  refine ⟨n,dd,vv,B.span_mono hX hd,hdf,hdo,
    sum_decomp ho1 ho2 (before_trans_nonzero (rank_ne_zero B.positive (B.span_rank (hx _))) ho1 ho2) he,?_⟩
  rcases hv with hz | ⟨⟨r,hr,hrk,hs⟩,hord⟩
  · exact Or.inl (Subtype.ext hz)
  · exact Or.inr ⟨⟨r,hr,hrk,B.span_mono hX hs⟩,hord⟩

theorem make_build (B : BlockSeq k) (x : Nat → Alphabet k)
    (hx : ∀ n, fullSpan B (x n))
    (ho : ∀ n, finish (x n).val < start (x (n+1)).val) :
    ∃ D : BlockSeq k, B.Subseq D ∧
      (∀ a, fullSpan D a ∨ lowSpan D a → ∃ n, a ∈ Gowers.sums plus zeroWord reductionList x n) ∧
      ∀ y : Alphabet k, fullSpan D y →
      ∃ (n : Nat) (a v : Alphabet k), (a=zeroWord ∨ fullSpan B a ∨ lowSpan B a) ∧
      finish a.val ≤ (if n=0 then 0 else finish (x (n-1)).val) ∧
      y=plus (plus a (x n)) v ∧
      (a=zeroWord ∨ finish a.val<start (x n).val) ∧
      (v=zeroWord ∨ (lowSpan B v ∧ finish (x n).val<start v.val)) := by
  let D := seqOf B x hx ho
  have hD : B.Subseq D := hx
  refine ⟨D,hD,?_,?_⟩
  · intro a ha
    rcases ha with ha | ⟨r,_,_,ha⟩
    · exact span_sums x (fun _ => rfl) ha
    · exact span_sums x (fun _ => rfl) ha
  · intro y hy
    obtain ⟨n,a,v,ha,haf,he,hao,hv⟩ := D.last_full_decomp hy
    have hac : a=zero ∨ ∃ r, 0<r ∧ r≤k ∧ B.Span r a := by
      rcases ha with hz | ⟨r,hr,hrk,hs⟩
      · exact Or.inl hz
      · exact Or.inr ⟨r,hr,hrk,B.span_mono hD hs⟩
    have hvc : v=zero ∨ ∃ r, 0<r ∧ r≤k ∧ B.Span r v := by
      rcases hv with hz | ⟨⟨r,hr,hrk,hs⟩,_⟩
      · exact Or.inl hz
      · exact Or.inr ⟨r,hr,by omega,B.span_mono hD hs⟩
    let aa := ofClass hac
    let vv := ofClass hvc
    have hxne := rank_ne_zero B.positive (B.span_rank (hx n))
    have ho2 : Before (x n).val vv.val := by
      rcases hv with hz | ⟨_,hord⟩
      · intro i j hi hj
        change v.val j≠0 at hj
        rw [hz] at hj
        exact False.elim (hj rfl)
      · exact hord
    refine ⟨n,aa,vv,val_class hac,haf,
      sum_decomp hao ho2 (before_trans_nonzero hxne hao ho2) he,val_order hao hxne,?_⟩
    rcases hv with hz | ⟨⟨r,hr,hrk,hs⟩,hord⟩
    · exact Or.inl (Subtype.ext hz)
    · exact Or.inr ⟨⟨r,hr,hrk,B.span_mono hD hs⟩,
        (end_order hxne (rank_ne_zero hr (D.span_rank hs))).1 hord⟩

/-- The actual FIN_k model, with all geometry fields proved. -/
noncomputable def model (k : Nat) : Gowers.Model (Alphabet k) (BlockSeq k) where
  zero := zeroWord
  add := plus
  finish := fun a => finish a.val
  start := fun a => start a.val
  full := fun a => Rank k a.val
  low := lowSpan
  span := fullSpan
  le := fun C B => B.Subseq C
  tail := fun B m => B.tailFrom (m+1)
  refl := BlockSeq.subseq_refl
  trans := fun h1 h2 => BlockSeq.subseq_trans _ h2 h1
  low_mono := by
    intro a b x h hx
    obtain ⟨r,hr,hrk,hs⟩ := hx
    exact ⟨r,hr,hrk,b.span_mono h hs⟩
  span_mono := fun h hx => BlockSeq.span_mono _ h hx
  tail_le := fun b m => b.tail_subseq (m+1)
  tail_late := by
    intro b m x hx
    exact start_gt (rank_ne_zero b.positive ((b.tailFrom (m+1)).span_rank hx))
      (fun i hi => by have := b.tail_span_late (m+1) hx i hi; omega)
  span_full := fun h => BlockSeq.span_rank _ h
  nonempty := fun b => ⟨⟨b.word 0,(b.rank 0).1⟩,b.subseq_refl 0⟩
  enum := enum k
  enum_surj := enum_surjective
  prefixes := prefixes k
  prefixes_complete := prefixes_complete
  zero_finish := finish_zero
  zero_add := zero_plus
  assoc := plus_assoc
  add_finish := plus_finish
  span_finish := by
    intro b x h
    have hx := rank_ne_zero b.positive (b.span_rank h)
    exact start_spec _ _ (finish_attained _ hx)
  diagonal := by
    intro q hq
    obtain ⟨d,hd,h⟩ := BlockSeq.diagonal q hq
    refine ⟨d,hd,?_⟩
    intro e he n
    obtain ⟨m,hm⟩ := h e he n
    refine ⟨m,?_⟩
    intro j
    have hsub := (e.tailFrom m).subseq_refl (1+j)
    exact (q n).span_mono hm (by simpa [tailFrom,Nat.add_assoc] using hsub)
  pairs := make_pairs
  reductions := reductionList
  reduction_zero := reductionList_zero
  reduction_self := reductionList_self
  reduction_low := reduction_low
  reduction_late := red_late
  build := make_build
  add_zero := plus_zero


end Alphabet
end Gowers.Concrete
