import Gowers.BlockGeometry
import Gowers.Combinatorial

/-! Decompositions at the last full block and the last unreduced pair. Finite-sum interpretation of spans. -/

namespace Gowers.Concrete
open BlockSeq

theorem bounded_rank_or_zero {a : Word} {k : Nat} (h : Bounded k a) :
    a=zero ∨ ∃ r, 0<r ∧ r≤k ∧ Rank r a := by
  classical
  induction k with
  | zero =>
    left
    apply Word.ext
    intro i
    have := h i
    change a.val i=0
    omega
  | succ k ih =>
    by_cases he : ∃ i, a.val i=k+1
    · exact Or.inr ⟨k+1,by omega,by omega,h,he⟩
    · have h' : Bounded k a := by
        intro i
        have h1 := h i
        by_cases hi : a.val i=k+1
        · exact False.elim (he ⟨i,hi⟩)
        · omega
      rcases ih h' with hz | ⟨r,hr,hrk,hrank⟩
      · exact Or.inl hz
      · exact Or.inr ⟨r,hr,by omega,hrank⟩

def after (a : Word) (n : Nat) : Word :=
  ⟨fun i => if n<i then a.val i else 0,by
    obtain ⟨m,hm⟩ := a.finite
    exact ⟨m,fun i hi => by rw [hm i hi]; split <;> rfl⟩⟩

theorem truncate_bounded {a : Word} {k : Nat} (h : Bounded k a) (n : Nat) :
    Bounded k (truncate a n) := by
  intro i
  change (if i<n then a.val i else 0) ≤ k
  split
  · exact h i
  · omega

theorem after_bounded {a : Word} {k : Nat} (h : Bounded k a) (n : Nat) :
    Bounded k (after a n) := by
  intro i
  change (if n<i then a.val i else 0) ≤ k
  split
  · exact h i
  · omega

theorem truncate_before_singleton (a : Word) (n v : Nat) :
    Before (truncate a n) (singleton v n) := by
  intro i j hi hj
  change (if i<n then a.val i else 0) ≠ 0 at hi
  change (if j=n then v else 0) ≠ 0 at hj
  by_cases h : i<n
  · by_cases he : j=n
    · omega
    · simp [he] at hj
  · simp [h] at hi

theorem singleton_before_after (a : Word) (n v : Nat) :
    Before (singleton v n) (after a n) := by
  intro i j hi hj
  change (if i=n then v else 0) ≠ 0 at hi
  change (if n<j then a.val j else 0) ≠ 0 at hj
  by_cases h : n<j
  · by_cases he : i=n
    · omega
    · simp [he] at hi
  · simp [h] at hj

theorem truncate_split (a : Word) (n : Nat) :
    a=add (add (truncate a n) (singleton (a.val n) n)) (after a n) := by
  apply Word.ext
  intro i
  change a.val i=(if i<n then a.val i else 0)+(if i=n then a.val n else 0)+(if n<i then a.val i else 0)
  by_cases h : i<n
  · simp [h,show i≠n by omega,show ¬n<i by omega]
  · by_cases he : i=n
    · subst i
      simp
    · have h' : n<i := by omega
      simp [h,he,h']

theorem truncate_add_before_after (a : Word) (n : Nat) :
    Before (add (truncate a n) (singleton (a.val n) n)) (after a n) := by
  intro i j hi hj
  change (if i<n then a.val i else 0)+(if i=n then a.val n else 0) ≠ 0 at hi
  change (if n<j then a.val j else 0) ≠ 0 at hj
  by_cases h : n<j
  · by_cases h1 : i<n
    · omega
    · by_cases he : i=n
      · omega
      · simp [h1,he] at hi
  · simp [h] at hj

theorem last_max {a : Word} {k : Nat} (hk : 0<k) (ha : Rank k a) :
    ∃ n, a.val n=k ∧ ∀ j, n<j → a.val j<k := by
  let l := (support a).filter (fun i => a.val i == k)
  obtain ⟨i,hi⟩ := ha.2
  have hm : i∈l := by
    apply List.mem_filter.mpr
    exact ⟨(mem_support a i).2 (by omega),by simp [hi]⟩
  cases h : l.max? with
  | none => rw [List.max?_eq_none_iff.mp h] at hm; simp at hm
  | some n =>
    have hn := (List.max?_eq_some_iff.mp h)
    have hnval : a.val n=k := by
      have := (List.mem_filter.mp hn.1).2
      simpa using this
    refine ⟨n,hnval,?_⟩
    intro j hj
    have hjb := ha.1 j
    by_cases he : a.val j=k
    · have hjm : j∈l := List.mem_filter.mpr ⟨(mem_support a j).2 (by omega),by simp [he]⟩
      have := hn.2 j hjm
      omega
    · omega

namespace BlockSeq

theorem eval_singleton_reduce {k : Nat} (B : BlockSeq k) (v n : Nat) (hv : v≤k) :
    B.eval (singleton v n) = reduce (k-v) (B.word n) := by
  have h : singleton v n=reduce (k-v) (singleton k n) := by
    apply Word.ext
    intro i
    change (if i=n then v else 0)=(if i=n then k else 0)-(k-v)
    by_cases he : i=n
    · simp [he]; omega
    · simp [he]
  rw [h,B.eval_reduce _ (singleton_rank k n).1,B.eval_singleton]

theorem eval_split {k : Nat} (B : BlockSeq k) (a : Word) (ha : Bounded k a)
    (n : Nat) :
    B.eval a=add (add (B.eval (truncate a n)) (reduce (k-a.val n) (B.word n)))
      (B.eval (after a n)) := by
  have h1 := truncate_before_singleton a n (a.val n)
  have h2 := truncate_add_before_after a n
  have h3 : Bounded k (add (truncate a n) (singleton (a.val n) n)) := by
    intro i
    have h := before_disjoint h1 i
    have hu := truncate_bounded ha n i
    have hv := (singleton_rank (a.val n) n).1 i
    have hna := ha n
    change (truncate a n).val i+(singleton (a.val n) n).val i≤k
    rcases h with h | h <;> omega
  calc
    B.eval a = B.eval (add (add (truncate a n) (singleton (a.val n) n)) (after a n)) :=
      congrArg B.eval (truncate_split a n)
    _ = add (B.eval (add (truncate a n) (singleton (a.val n) n))) (B.eval (after a n)) :=
      B.eval_add h3 (after_bounded ha n) (before_disjoint h2)
    _ = _ := by
      rw [B.eval_add (truncate_bounded ha n) (fun i => Nat.le_trans ((singleton_rank _ _).1 i) (ha n)) (before_disjoint h1),
        B.eval_singleton_reduce _ _ (ha n)]

theorem eval_prefix_before {k : Nat} (B : BlockSeq k) (a : Word) (n : Nat) :
    Before (B.eval (truncate a n)) (B.word n) := by
  rw [← B.eval_singleton n]
  exact B.eval_before (truncate_before_singleton a n k)

theorem eval_suffix_after {k : Nat} (B : BlockSeq k) (a : Word) (n : Nat) :
    Before (B.word n) (B.eval (after a n)) := by
  rw [← B.eval_singleton n]
  exact B.eval_before (singleton_before_after a n k)

theorem eval_zero_or_span {k : Nat} (B : BlockSeq k) (a : Word) (ha : Bounded k a) :
    B.eval a=zero ∨ ∃ r, 0<r ∧ r≤k ∧ B.Span r (B.eval a) := by
  rcases bounded_rank_or_zero ha with hz | ⟨r,hr,hrk,hR⟩
  · rw [hz,B.eval_zero]; exact Or.inl rfl
  · exact Or.inr ⟨r,hr,hrk,a,hR,hrk,rfl⟩

theorem eval_prefix_bound {k : Nat} (B : BlockSeq k) (a : Word) (n : Nat) :
    finish (B.eval (truncate a n)) ≤ (if n=0 then 0 else finish (B.word (n-1))) := by
  apply finish_le
  intro i hi
  obtain ⟨j,hj,htr⟩ := B.eval_nonzero_source hi
  change (if j<n then a.val j else 0)≠0 at htr
  have hjn : j<n := by
    by_cases h : j<n
    · exact h
    · simp [h] at htr
  have hn : n≠0 := by omega
  simp [hn]
  by_cases he : j=n-1
  · rw [← he]; exact finish_spec _ i hj
  · have hlt : j<n-1 := by omega
    have h1 := B.ordered j (n-1) hlt i (finish (B.word (n-1))) hj
      (finish_attained _ (rank_ne_zero B.positive (B.rank _)))
    omega

/-- Last unreduced generator, including its ordered lower-rank suffix. -/
theorem last_full_decomp {k : Nat} (B : BlockSeq k) {y : Word}
    (hy : B.Span k y) :
    ∃ n a v, (a=zero ∨ ∃ r, 0<r ∧ r≤k ∧ B.Span r a) ∧
      finish a ≤ (if n=0 then 0 else finish (B.word (n-1))) ∧
      y=add (add a (B.word n)) v ∧ Before a (B.word n) ∧
      (v=zero ∨ (∃ r, 0<r ∧ r<k ∧ B.Span r v) ∧ Before (B.word n) v) := by
  obtain ⟨coeff,hcoeff,_,rfl⟩ := hy
  obtain ⟨n,hn,hlast⟩ := last_max B.positive hcoeff
  refine ⟨n,B.eval (truncate coeff n),B.eval (after coeff n),
    B.eval_zero_or_span _ (truncate_bounded hcoeff.1 n),B.eval_prefix_bound _ n,?_,
    B.eval_prefix_before _ n,?_⟩
  · rw [B.eval_split coeff hcoeff.1 n,hn,Nat.sub_self]
    rfl
  · have hb : Bounded (k-1) (after coeff n) := by
      intro i
      change (if n<i then coeff.val i else 0) ≤ k-1
      by_cases h : n<i
      · have := hlast i h
        simp [h]; omega
      · simp [h]
    rcases bounded_rank_or_zero hb with hz | ⟨r,hr,hrk,hR⟩
    · exact Or.inl (by rw [hz,B.eval_zero])
    · exact Or.inr ⟨⟨r,hr,by omega,after coeff n,hR,by omega,rfl⟩,B.eval_suffix_after _ n⟩


theorem span_add {k : Nat} (B : BlockSeq k) {a b : Word} {r s : Nat}
    (ha : B.Span r a) (hb : B.Span s b) (ho : Before a b) :
    B.Span (max r s) (add a b) := by
  obtain ⟨u,hu,hru,rfl⟩ := ha
  obtain ⟨v,hv,hsv,rfl⟩ := hb
  have hbu : Bounded k u := fun i => Nat.le_trans (hu.1 i) hru
  have hbv : Bounded k v := fun i => Nat.le_trans (hv.1 i) hsv
  have hd := before_disjoint (B.eval_before_reflect hbu hbv ho)
  exact ⟨add u v,rank_add hu hv hd,by omega,B.eval_add hbu hbv hd⟩

theorem span_reduce {k : Nat} (B : BlockSeq k) {r : Nat} {a : Word}
    (ha : B.Span r a) (i : Nat) : B.Span (r-i) (reduce i a) := by
  obtain ⟨u,hu,hr,rfl⟩ := ha
  exact ⟨reduce i u,rank_reduce hu i,by omega,B.eval_reduce u (fun j => Nat.le_trans (hu.1 j) hr) i⟩

theorem span_zero {k : Nat} (B : BlockSeq k) : B.Span 0 zero :=
  ⟨zero,⟨fun _ => Nat.le_refl _,⟨0,rfl⟩⟩,Nat.zero_le _,B.eval_zero⟩

def reductions (k : Nat) (a : Word) : List Word :=
  (List.range (k+1)).map (fun i => reduce i a)

theorem eval_truncate_mem {k : Nat} (B : BlockSeq k) (a : Word) (ha : Bounded k a)
    (n : Nat) : B.eval (truncate a n) ∈
      Gowers.sums add zero (reductions k) B.word n := by
  induction n with
  | zero =>
    have hz : truncate a 0=zero := by
      apply Word.ext
      intro i
      change (if i<0 then a.val i else 0)=0
      simp
    simp [Gowers.sums,hz,B.eval_zero]
  | succ n ih =>
    rw [truncate_succ,B.eval_add (truncate_bounded ha n)
      (fun i => Nat.le_trans ((singleton_rank (a.val n) n).1 i) (ha n))
      (before_disjoint (truncate_before_singleton a n (a.val n))),
      B.eval_singleton_reduce _ _ (ha n)]
    apply List.mem_flatMap.mpr
    refine ⟨B.eval (truncate a n),ih,List.mem_map.mpr ?_⟩
    refine ⟨reduce (k-a.val n) (B.word n),?_,rfl⟩
    exact List.mem_map.mpr ⟨k-a.val n,List.mem_range.mpr (by omega),rfl⟩

theorem span_finite_sums {k : Nat} (B : BlockSeq k) {r : Nat} {a : Word}
    (ha : B.Span r a) : ∃ n, a ∈ Gowers.sums add zero (reductions k) B.word n := by
  obtain ⟨u,hu,hr,rfl⟩ := ha
  obtain ⟨n,hn⟩ := u.finite
  have h : truncate u n=u := by
    apply Word.ext
    intro i
    change (if i<n then u.val i else 0)=u.val i
    split
    · rfl
    · rename_i hi
      exact (hn i (by omega)).symm
  refine ⟨n,?_⟩
  rw [← h]
  exact B.eval_truncate_mem u (fun i => Nat.le_trans (hu.1 i) hr) n

theorem before_add_left {a b c : Word} (ha : Before a c) (hb : Before b c) :
    Before (add a b) c := by
  intro i j hi hj
  change a.val i+b.val i≠0 at hi
  by_cases h : a.val i=0
  · exact hb i j (by omega) hj
  · exact ha i j h hj

theorem before_add_right {a b c : Word} (ha : Before a b) (hb : Before a c) :
    Before a (add b c) := by
  intro i j hi hj
  change b.val j+c.val j≠0 at hj
  by_cases h : b.val j=0
  · exact hb i j hi (by omega)
  · exact ha i j hi h

def paired {k : Nat} (B : BlockSeq k) : BlockSeq k :=
  ⟨fun n => add (B.word (2*n)) (B.word (2*n+1)), B.positive,
    (fun n => by
      have h := rank_add (B.rank (2*n)) (B.rank (2*n+1))
        (before_disjoint (B.ordered (2*n) (2*n+1) (by omega)))
      simpa using h),
    fun n m h => before_add_left
      (before_add_right (B.ordered (2*n) (2*m) (by omega)) (B.ordered (2*n) (2*m+1) (by omega)))
      (before_add_right (B.ordered (2*n+1) (2*m) (by omega)) (B.ordered (2*n+1) (2*m+1) (by omega)))⟩

theorem paired_subseq {k : Nat} (B : BlockSeq k) : B.Subseq B.paired := by
  intro n
  have h := B.span_add (B.subseq_refl (2*n)) (B.subseq_refl (2*n+1))
    (B.ordered _ _ (by omega))
  simpa [paired] using h

theorem finish_before_pair {k : Nat} (B : BlockSeq k) (n : Nat) {a : Word}
    (ha : Before a (B.paired.word n)) :
    finish (add a (B.word (2*n))) ≤ finish (B.word (2*n)) := by
  have he : Before a (B.word (2*n)) := by
    intro i j hi hj
    exact ha i j hi (by change (B.word (2*n)).val j+(B.word (2*n+1)).val j≠0; omega)
  apply finish_le
  intro i hi
  change a.val i+(B.word (2*n)).val i≠0 at hi
  by_cases hb : (B.word (2*n)).val i≠0
  · exact finish_spec _ i hb
  · have h1 := he i (finish (B.word (2*n))) (by omega)
      (finish_attained _ (rank_ne_zero B.positive (B.rank _)))
    omega

/-- The decomposition used in Lemma 10 for paired generators. -/
theorem paired_decomp {k : Nat} (B : BlockSeq k) {y : Word} (hy : B.paired.Span k y) :
    ∃ n d v, B.Span k d ∧ finish d ≤ finish (B.word (2*n)) ∧
      finish d < start (B.word (2*n+1)) ∧
      y=add (add d (B.word (2*n+1))) v ∧
      (v=zero ∨ (∃ r, 0<r ∧ r<k ∧ B.Span r v) ∧ finish (B.word (2*n+1))<start v) := by
  obtain ⟨n,a,v,ha,_,he,hao,hv⟩ := B.paired.last_full_decomp hy
  let d := add a (B.word (2*n))
  have hbef : Before a (B.word (2*n)) := by
    intro i j hi hj
    exact hao i j hi (by change (B.word (2*n)).val j+(B.word (2*n+1)).val j≠0; omega)
  have hd : B.Span k d := by
    rcases ha with hz | ⟨r,hr,hrk,hspan⟩
    · change B.Span k (add a (B.word (2*n)))
      rw [hz,zero_add]
      exact B.subseq_refl _
    · have hh := B.span_add (B.span_mono B.paired_subseq hspan) (B.subseq_refl (2*n)) hbef
      rwa [Nat.max_eq_right hrk] at hh
  have hfin := B.finish_before_pair n hao
  have hord := (end_order (rank_ne_zero B.positive (B.rank (2*n)))
      (rank_ne_zero B.positive (B.rank (2*n+1)))).1 (B.ordered _ _ (by omega))
  refine ⟨n,d,v,hd,hfin,Nat.lt_of_le_of_lt hfin hord,?_,?_⟩
  · rw [he]
    change add (add a (add (B.word (2*n)) (B.word (2*n+1)))) v =
      add (add (add a (B.word (2*n))) (B.word (2*n+1))) v
    rw [← add_assoc a (B.word (2*n)) (B.word (2*n+1))]
  · rcases hv with hz | ⟨⟨r,hr,hrk,hs⟩,hb⟩
    · exact Or.inl hz
    · have hbefore : Before (B.word (2*n+1)) v := by
        intro i j hi hj
        exact hb i j (by change (B.word (2*n)).val i+(B.word (2*n+1)).val i≠0; omega) hj
      exact Or.inr ⟨⟨r,hr,hrk,B.span_mono B.paired_subseq hs⟩,
        (end_order (rank_ne_zero B.positive (B.rank _)) (rank_ne_zero hr (B.paired.span_rank hs))).1 hbefore⟩


/-- Conversely, every finite sum of reductions is an evaluation of
a bounded coefficient word. This identifies the concrete span
definition with the ordinary finite-tetris-sum definition. -/
theorem finite_sums_eval {k : Nat} (B : BlockSeq k) (n : Nat) (x : Word)
    (hx : x ∈ Gowers.sums add zero (reductions k) B.word n) :
    ∃ a, Bounded k a ∧ (∀ i, n≤i → a.val i=0) ∧ B.eval a=x := by
  induction n generalizing x with
  | zero =>
    simp [Gowers.sums] at hx
    subst x
    exact ⟨zero,fun _ => Nat.zero_le _,fun _ _ => rfl,B.eval_zero⟩
  | succ n ih =>
    obtain ⟨y,hy,hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,ha,haz,he⟩ := ih y hy
    have hbef : Before a (singleton (k-r) n) := by
      intro i j hi hj
      change (if j=n then k-r else 0)≠0 at hj
      have heq : j=n := by
        by_cases hn : j=n
        · exact hn
        · simp [hn] at hj
      by_cases hn : i<n
      · omega
      · exact False.elim (hi (haz i (by omega)))
    have hsing : Bounded k (singleton (k-r) n) :=
      fun i => Nat.le_trans ((singleton_rank _ _).1 i) (by omega)
    let p := add a (singleton (k-r) n)
    refine ⟨p,?_,?_,?_⟩
    · intro i
      change a.val i+(singleton (k-r) n).val i≤k
      have h1 := ha i
      have h2 := hsing i
      rcases before_disjoint hbef i with h | h <;> omega
    · intro i hi
      change a.val i+(if i=n then k-r else 0)=0
      rw [haz i (by omega)]
      simp [show i≠n by omega]
    · have hrk := List.mem_range.mp hr
      have heq : k-(k-r)=r := by omega
      change B.eval (add a (singleton (k-r) n))=add y (reduce r (B.word n))
      rw [B.eval_add ha hsing (before_disjoint hbef),he,B.eval_singleton_reduce _ _ (by omega),heq]

theorem span_iff_finite_sums {k : Nat} (B : BlockSeq k) {x : Word} :
    B.Span k x ↔ Rank k x ∧ ∃ n, x ∈ Gowers.sums add zero (reductions k) B.word n := by
  constructor
  · intro h
    exact ⟨B.span_rank h,B.span_finite_sums h⟩
  · rintro ⟨hx,n,hn⟩
    obtain ⟨a,ha,_,he⟩ := B.finite_sums_eval n x hn
    rcases bounded_rank_or_zero ha with hz | ⟨r,hr,hrk,hR⟩
    · rw [hz,B.eval_zero] at he
      exact False.elim (rank_ne_zero B.positive hx he.symm)
    · have h := B.eval_rank hR hrk
      rw [he] at h
      obtain ⟨i,hi⟩ := hx.2
      have hle := h.1 i
      have heq : r=k := by omega
      subst r
      exact ⟨a,hR,Nat.le_refl _,he⟩


end BlockSeq
end Gowers.Concrete
