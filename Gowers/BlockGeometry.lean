import Gowers.FinWords

/-! Block sequences, evaluation of coefficient words, block substitutions and tails. -/

namespace Gowers.Concrete

/-- Infinite block sequences at a fixed positive rank. -/
structure BlockSeq (k : Nat) where
  word : Nat → Word
  positive : 0 < k
  rank : ∀ n, Rank k (word n)
  ordered : ∀ n m, n < m → Before (word n) (word m)

namespace BlockSeq
variable {k : Nat} (B : BlockSeq k)

theorem unique_support {i n m : Nat} (hn : (B.word n).val i ≠ 0)
    (hm : (B.word m).val i ≠ 0) : n = m := by
  by_cases h : n < m
  · have := B.ordered n m h i i hn hm
    omega
  · by_cases h' : m < n
    · have := B.ordered m n h' i i hm hn
      omega
    · omega

/-- Pointwise evaluation of coefficients. The support of a coordinate
belongs to at most one generator. The coefficient zero omits it. -/
noncomputable def evaluateAt (a : Word) (i : Nat) : Nat := by
  classical
  exact if h : ∃ n, (B.word n).val i ≠ 0 then
    (B.word (Classical.choose h)).val i - (k - a.val (Classical.choose h))
  else 0

theorem evalAt_of_support (a : Word) {n i : Nat} (hn : (B.word n).val i ≠ 0) :
    B.evaluateAt a i = (B.word n).val i - (k - a.val n) := by
  classical
  unfold evaluateAt
  split
  · rename_i h
    rw [B.unique_support (Classical.choose_spec h) hn]
  · rename_i h
    exact False.elim (h ⟨n,hn⟩)

theorem evalAt_of_no_support (a : Word) {i : Nat} (hn : ∀ n, (B.word n).val i = 0) :
    B.evaluateAt a i = 0 := by
  classical
  unfold evaluateAt
  split
  · rename_i h
    exact False.elim (Classical.choose_spec h (hn (Classical.choose h)))
  · rfl

theorem finite_cutoff (n : Nat) :
    ∃ m, ∀ j < n, ∀ i, m ≤ i → (B.word j).val i = 0 := by
  induction n with
  | zero => exact ⟨0,by intro j hj; omega⟩
  | succ n ih =>
    obtain ⟨m,hm⟩ := ih
    obtain ⟨p,hp⟩ := (B.word n).finite
    refine ⟨max m p,?_⟩
    intro j hj i hi
    by_cases he : j=n
    · subst j
      exact hp i (by omega)
    · exact hm j (by omega) i (by omega)

theorem evaluateAt_finite (a : Word) : ∃ m, ∀ i, m ≤ i → B.evaluateAt a i = 0 := by
  classical
  obtain ⟨n,hn⟩ := a.finite
  obtain ⟨m,hm⟩ := B.finite_cutoff n
  refine ⟨m,?_⟩
  intro i hi
  unfold evaluateAt
  split
  · rename_i h
    let j := Classical.choose h
    have hj := Classical.choose_spec h
    by_cases hjn : j<n
    · exact False.elim (hj (hm j hjn i hi))
    · have hzero := hn j (by omega)
      have hbound := (B.rank j).1 i
      change (B.word j).val i - (k-a.val j) = 0
      rw [hzero]
      omega
  · rfl

/-- Evaluate a coefficient word in the block sequence. -/
noncomputable def eval (a : Word) : Word :=
  ⟨B.evaluateAt a,B.evaluateAt_finite a⟩

theorem eval_val_support (a : Word) {n i : Nat} (hn : (B.word n).val i ≠ 0) :
    (B.eval a).val i = (B.word n).val i - (k - a.val n) :=
  B.evalAt_of_support a hn

theorem eval_val_no_support (a : Word) {i : Nat} (hn : ∀ n, (B.word n).val i = 0) :
    (B.eval a).val i = 0 := B.evalAt_of_no_support a hn

theorem eval_bounded (a : Word) (_ha : Bounded k a) : Bounded k (B.eval a) := by
  classical
  intro i
  by_cases h : ∃ n, (B.word n).val i ≠ 0
  · obtain ⟨n,hn⟩ := h
    rw [B.eval_val_support a hn]
    have := (B.rank n).1 i
    omega
  · rw [B.eval_val_no_support a (by intro n; by_cases hn : (B.word n).val i = 0; exact hn; exact False.elim (h ⟨n,hn⟩))]
    omega

/-- The generator's maximal coordinates record the coefficient exactly. -/
theorem eval_at_max (a : Word) (ha : Bounded k a) {n i : Nat}
    (hn : (B.word n).val i = k) : (B.eval a).val i = a.val n := by
  have hk := B.positive
  rw [B.eval_val_support a (n := n) (i := i) (by omega),hn]
  have := ha n
  omega

theorem eval_rank {a : Word} {r : Nat} (ha : Rank r a) (hr : r ≤ k) :
    Rank r (B.eval a) := by
  classical
  have hab : Bounded k a := fun i => Nat.le_trans (ha.1 i) hr
  refine ⟨?_,?_⟩
  · intro i
    by_cases h : ∃ n, (B.word n).val i ≠ 0
    · obtain ⟨n,hn⟩ := h
      rw [B.eval_val_support a hn]
      have := (B.rank n).1 i
      have := ha.1 n
      omega
    · rw [B.eval_val_no_support a (by intro n; by_cases hn : (B.word n).val i = 0; exact hn; exact False.elim (h ⟨n,hn⟩))]
      omega
  · obtain ⟨n,hn⟩ := ha.2
    obtain ⟨i,hi⟩ := (B.rank n).2
    exact ⟨i,by rw [B.eval_at_max a hab hi,hn]⟩

theorem eval_injective {a b : Word} (ha : Bounded k a) (hb : Bounded k b)
    (h : B.eval a = B.eval b) : a = b := by
  apply Word.ext
  intro n
  obtain ⟨i,hi⟩ := (B.rank n).2
  calc
    a.val n = (B.eval a).val i := (B.eval_at_max a ha hi).symm
    _ = (B.eval b).val i := by rw [h]
    _ = b.val n := B.eval_at_max b hb hi

theorem eval_zero : B.eval zero = zero := by
  apply Word.ext
  intro i
  classical
  by_cases h : ∃ n, (B.word n).val i ≠ 0
  · obtain ⟨n,hn⟩ := h
    rw [B.eval_val_support zero hn]
    have := (B.rank n).1 i
    change (B.word n).val i - (k-0) = 0
    omega
  · exact B.eval_val_no_support zero (by intro n; by_cases hn : (B.word n).val i = 0; exact hn; exact False.elim (h ⟨n,hn⟩))

theorem eval_singleton (n : Nat) : B.eval (singleton k n) = B.word n := by
  classical
  apply Word.ext
  intro i
  by_cases h : (B.word n).val i ≠ 0
  · rw [B.eval_val_support _ h]
    simp [singleton]
  · have hz : (B.word n).val i = 0 := Classical.byContradiction h
    rw [hz]
    by_cases hs : ∃ m, (B.word m).val i ≠ 0
    · obtain ⟨m,hm⟩ := hs
      have hmn : m ≠ n := by intro e; subst m; exact hm hz
      rw [B.eval_val_support _ hm]
      have hb := (B.rank m).1 i
      change (B.word m).val i - (k-(if m=n then k else 0)) = 0
      simp [hmn]
      omega
    · exact B.eval_val_no_support _ (by intro m; by_cases hm : (B.word m).val i = 0; exact hm; exact False.elim (hs ⟨m,hm⟩))

theorem eval_reduce (a : Word) (ha : Bounded k a) (r : Nat) :
    B.eval (reduce r a) = reduce r (B.eval a) := by
  classical
  apply Word.ext
  intro i
  by_cases hs : ∃ n, (B.word n).val i ≠ 0
  · obtain ⟨n,hn⟩ := hs
    change (B.eval (reduce r a)).val i = (B.eval a).val i-r
    rw [B.eval_val_support _ hn,B.eval_val_support _ hn]
    change (B.word n).val i-(k-(a.val n-r)) = (B.word n).val i-(k-a.val n)-r
    have hb := (B.rank n).1 i
    have hac := ha n
    omega
  · have hs' : ∀ n, (B.word n).val i = 0 := by intro n; by_cases hn : (B.word n).val i = 0; exact hn; exact False.elim (hs ⟨n,hn⟩)
    change (B.eval (reduce r a)).val i = (B.eval a).val i-r
    rw [B.eval_val_no_support _ hs',B.eval_val_no_support _ hs']
    omega

theorem eval_add {a b : Word} (_ha : Bounded k a) (_hb : Bounded k b) (h : Disjoint a b) :
    B.eval (add a b) = add (B.eval a) (B.eval b) := by
  classical
  apply Word.ext
  intro i
  change (B.eval (add a b)).val i = (B.eval a).val i + (B.eval b).val i
  by_cases hs : ∃ n, (B.word n).val i ≠ 0
  · obtain ⟨n,hn⟩ := hs
    rw [B.eval_val_support _ hn,B.eval_val_support _ hn,B.eval_val_support _ hn]
    change (B.word n).val i-(k-(a.val n+b.val n)) =
      (B.word n).val i-(k-a.val n)+((B.word n).val i-(k-b.val n))
    have hbn := (B.rank n).1 i
    rcases h n with h0 | h0 <;> omega
  · have hs' : ∀ n, (B.word n).val i = 0 := by intro n; by_cases hn : (B.word n).val i = 0; exact hn; exact False.elim (hs ⟨n,hn⟩)
    rw [B.eval_val_no_support _ hs',B.eval_val_no_support _ hs',B.eval_val_no_support _ hs']

theorem eval_nonzero_source {a : Word} {i : Nat} (hi : (B.eval a).val i ≠ 0) :
    ∃ n, (B.word n).val i ≠ 0 ∧ a.val n ≠ 0 := by
  classical
  by_cases h : ∃ n, (B.word n).val i ≠ 0
  · obtain ⟨n,hn⟩ := h
    refine ⟨n,hn,?_⟩
    rw [B.eval_val_support a hn] at hi
    have hb := (B.rank n).1 i
    omega
  · exact False.elim (hi (B.eval_val_no_support a (by intro n; by_cases hn : (B.word n).val i=0; exact hn; exact False.elim (h ⟨n,hn⟩))))

theorem eval_before {a b : Word} (h : Before a b) :
    Before (B.eval a) (B.eval b) := by
  intro i j hi hj
  obtain ⟨n,hn,ha⟩ := B.eval_nonzero_source hi
  obtain ⟨m,hm,hb⟩ := B.eval_nonzero_source hj
  exact B.ordered n m (h n m ha hb) i j hn hm

theorem eval_before_reflect {a b : Word} (ha : Bounded k a) (hb : Bounded k b)
    (h : Before (B.eval a) (B.eval b)) : Before a b := by
  intro n m hn hm
  obtain ⟨i,hi⟩ := (B.rank n).2
  obtain ⟨j,hj⟩ := (B.rank m).2
  have h1 : (B.eval a).val i ≠ 0 := by rw [B.eval_at_max a ha hi]; exact hn
  have h2 : (B.eval b).val j ≠ 0 := by rw [B.eval_at_max b hb hj]; exact hm
  have hij := h i j h1 h2
  by_cases hnm : n < m
  · exact hnm
  · by_cases he : n=m
    · subst m
      have h3 : (B.eval b).val i ≠ 0 := by rw [B.eval_at_max b hb hi]; exact hm
      have := h i i h1 h3
      omega
    · have hji := B.ordered m n (by omega) j i (by have := B.positive; omega) (by have := B.positive; omega)
      omega

/-- Substitution composes. This is the algebraic core of subspace transitivity. -/
theorem eval_comp (A C : BlockSeq k)
    (hC : ∀ n, C.word n = B.eval (A.word n)) (a : Word) (ha : Bounded k a) :
    B.eval (A.eval a) = C.eval a := by
  classical
  apply Word.ext
  intro i
  by_cases hs : ∃ m, (B.word m).val i ≠ 0
  · obtain ⟨m,hm⟩ := hs
    rw [B.eval_val_support _ hm]
    by_cases hsA : ∃ n, (A.word n).val m ≠ 0
    · obtain ⟨n,hn⟩ := hsA
      rw [A.eval_val_support _ hn]
      have hv : (C.word n).val i = (B.word m).val i - (k-(A.word n).val m) := by
        rw [hC,B.eval_val_support _ hm]
      have hb := (B.rank m).1 i
      have hA := (A.rank n).1 m
      have hbound := ha n
      by_cases hc : (C.word n).val i ≠ 0
      · rw [C.eval_val_support _ hc,hv]
        omega
      · have hz : ∀ l, (C.word l).val i=0 := by
          intro l
          by_cases he : l=n
          · subst l
            exact Classical.byContradiction hc
          · rw [hC,B.eval_val_support _ hm]
            have hzero : (A.word l).val m=0 := by
              by_cases hnon : (A.word l).val m=0
              · exact hnon
              · exact False.elim (he (A.unique_support hnon hn))
            rw [hzero]
            omega
        rw [C.eval_val_no_support _ hz]
        have hvz : (C.word n).val i=0 := hz n
        omega
    · have hA : ∀ n, (A.word n).val m=0 := by
        intro n
        by_cases h : (A.word n).val m=0
        · exact h
        · exact False.elim (hsA ⟨n,h⟩)
      rw [A.eval_val_no_support _ hA]
      have hb := (B.rank m).1 i
      have hz : ∀ n, (C.word n).val i=0 := by
        intro n
        rw [hC,B.eval_val_support _ hm,hA]
        omega
      rw [C.eval_val_no_support _ hz]
      omega
  · have hB : ∀ n, (B.word n).val i=0 := by
      intro n
      by_cases h : (B.word n).val i=0
      · exact h
      · exact False.elim (hs ⟨n,h⟩)
    have hCzero : ∀ n, (C.word n).val i=0 := by
      intro n
      rw [hC,B.eval_val_no_support _ hB]
    rw [B.eval_val_no_support _ hB,C.eval_val_no_support _ hCzero]

/-- Rank-`r` elements of the span, represented by coefficient words. -/
def Span (r : Nat) (x : Word) : Prop :=
  ∃ a, Rank r a ∧ r ≤ k ∧ B.eval a = x

/-- Every generator of `C` lies in the full-rank span of `B`. -/
def Subseq (C : BlockSeq k) : Prop := ∀ n, B.Span k (C.word n)

theorem span_rank {r : Nat} {x : Word} (h : B.Span r x) : Rank r x := by
  obtain ⟨a,ha,hr,rfl⟩ := h
  exact B.eval_rank ha hr

theorem subseq_refl : B.Subseq B := by
  intro n
  exact ⟨singleton k n,singleton_rank _ _,Nat.le_refl _,B.eval_singleton n⟩

noncomputable def coefficients (C : BlockSeq k) (h : B.Subseq C) : BlockSeq k := by
  classical
  let a (n : Nat) := Classical.choose (h n)
  have ha (n : Nat) := Classical.choose_spec (h n)
  exact ⟨a,B.positive,fun n => (ha n).1,fun n m hnm =>
    B.eval_before_reflect (ha n).1.1 (ha m).1.1 (by rw [(ha n).2.2,(ha m).2.2]; exact C.ordered n m hnm)⟩

theorem coefficients_eval (C : BlockSeq k) (h : B.Subseq C) (n : Nat) :
    B.eval ((B.coefficients C h).word n) = C.word n :=
  (Classical.choose_spec (h n)).2.2

theorem span_mono {C : BlockSeq k} (h : B.Subseq C) {r : Nat} {x : Word}
    (hx : C.Span r x) : B.Span r x := by
  obtain ⟨a,ha,hr,rfl⟩ := hx
  let A := B.coefficients C h
  refine ⟨A.eval a,A.eval_rank ha hr,hr,?_⟩
  exact B.eval_comp A C (fun n => (B.coefficients_eval C h n).symm) a
    (fun n => Nat.le_trans (ha.1 n) hr)

theorem subseq_trans {C D : BlockSeq k} (hc : B.Subseq C) (hd : C.Subseq D) :
    B.Subseq D := fun n => B.span_mono hc (hd n)


end BlockSeq

/-- Increase every nonzero coefficient by one, keeping omissions zero. -/
def raiseCoeff (a : Word) : Word :=
  ⟨fun i => if a.val i = 0 then 0 else a.val i+1, by
    obtain ⟨n,hn⟩ := a.finite
    exact ⟨n,fun i hi => by rw [hn i hi]; simp⟩⟩

theorem raise_rank {a : Word} {k : Nat} (hk : 0 < k) (ha : Rank k a) :
    Rank (k+1) (raiseCoeff a) := by
  constructor
  · intro i
    change (if a.val i=0 then 0 else a.val i+1) ≤ k+1
    have := ha.1 i
    split <;> omega
  · obtain ⟨i,hi⟩ := ha.2
    exact ⟨i,by change (if a.val i=0 then 0 else a.val i+1)=k+1; rw [hi]; simp [Nat.ne_of_gt hk]⟩

theorem reduce_raise (a : Word) : reduce 1 (raiseCoeff a) = a := by
  apply Word.ext
  intro i
  change (if a.val i=0 then 0 else a.val i+1)-1=a.val i
  split <;> omega

theorem raise_before {a b : Word} (h : Before a b) :
    Before (raiseCoeff a) (raiseCoeff b) := by
  intro i j hi hj
  apply h i j
  · intro hz
    exact hi (by simp [raiseCoeff,hz])
  · intro hz
    exact hj (by simp [raiseCoeff,hz])

namespace BlockSeq

def down {k : Nat} (B : BlockSeq (k+1)) (hk : 0 < k) : BlockSeq k :=
  ⟨fun n => reduce 1 (B.word n),hk,
    fun n => by simpa using rank_reduce (B.rank n) 1,
    fun n m h => reduce_before (B.ordered n m h) 1 1⟩

theorem down_eval {k : Nat} (B : BlockSeq (k+1)) (hk : 0 < k) (a : Word)
    (ha : Bounded k a) : (B.down hk).eval a = B.eval a := by
  classical
  apply Word.ext
  intro i
  by_cases hs : ∃ n, (B.word n).val i ≠ 0
  · obtain ⟨n,hn⟩ := hs
    rw [B.eval_val_support _ hn]
    have hval : ((B.down hk).word n).val i = (B.word n).val i-1 := rfl
    have hb := (B.rank n).1 i
    have hba := ha n
    by_cases hdown : ((B.down hk).word n).val i ≠ 0
    · rw [(B.down hk).eval_val_support _ hdown,hval]
      omega
    · have hz : ∀ m, ((B.down hk).word m).val i=0 := by
        intro m
        by_cases he : m=n
        · subst m
          exact Classical.byContradiction hdown
        · change (B.word m).val i-1=0
          by_cases hv : (B.word m).val i=0
          · omega
          · exact False.elim (he (B.unique_support hv hn))
      rw [(B.down hk).eval_val_no_support _ hz]
      have hzi := hz n
      omega
  · have hB : ∀ n, (B.word n).val i=0 := by
      intro n
      by_cases h : (B.word n).val i=0
      · exact h
      · exact False.elim (hs ⟨n,h⟩)
    have hD : ∀ n, ((B.down hk).word n).val i=0 := by
      intro n
      change (B.word n).val i-1=0
      rw [hB]
    rw [(B.down hk).eval_val_no_support _ hD,B.eval_val_no_support _ hB]

theorem down_span {k : Nat} (B : BlockSeq (k+1)) (hk : 0 < k) (r : Nat)
    (hr : r ≤ k) (x : Word) : (B.down hk).Span r x ↔ B.Span r x := by
  constructor
  · rintro ⟨a,ha,_,he⟩
    exact ⟨a,ha,by omega,(B.down_eval hk a (fun i => Nat.le_trans (ha.1 i) hr)).symm.trans he⟩
  · rintro ⟨a,ha,_,he⟩
    exact ⟨a,ha,hr,(B.down_eval hk a (fun i => Nat.le_trans (ha.1 i) hr)).trans he⟩

/-- Observation 3 of the manuscript: a lower-alphabet substitution lifts. -/
theorem lift {k : Nat} (B : BlockSeq (k+1)) (hk : 0 < k)
    (L : BlockSeq k) (h : (B.down hk).Subseq L) :
    ∃ C : BlockSeq (k+1), B.Subseq C ∧ C.down hk = L := by
  let A := (B.down hk).coefficients L h
  let c (n : Nat) := B.eval (raiseCoeff (A.word n))
  have hr (n : Nat) : Rank (k+1) (raiseCoeff (A.word n)) := raise_rank hk (A.rank n)
  let C : BlockSeq (k+1) := ⟨c,by omega,
    fun n => B.eval_rank (hr n) (Nat.le_refl _),
    fun n m hnm => B.eval_before (raise_before (A.ordered n m hnm))⟩
  refine ⟨C,fun n => ⟨raiseCoeff (A.word n),hr n,Nat.le_refl _,rfl⟩,?_⟩
  have hw : (C.down hk).word = L.word := by
    funext n
    change reduce 1 (B.eval (raiseCoeff (A.word n))) = L.word n
    rw [← B.eval_reduce _ (hr n).1 1,reduce_raise,← B.down_eval hk _ (A.rank n).1]
    exact (B.down hk).coefficients_eval L h n
  have extEq : ∀ U V : BlockSeq k, U.word = V.word → U = V := by
    intro U V hh
    cases U
    cases V
    cases hh
    rfl
  exact extEq _ _ hw


/-- A tail in generator-index notation. -/
def tailFrom {k : Nat} (B : BlockSeq k) (n : Nat) : BlockSeq k :=
  ⟨fun j => B.word (n+j),B.positive,fun j => B.rank (n+j),
    fun i j h => B.ordered (n+i) (n+j) (by omega)⟩

/-- Every nonzero coordinate of the nth generator is at least n. -/
theorem index_le_coordinate {k : Nat} (B : BlockSeq k) (n i : Nat)
    (hi : (B.word n).val i ≠ 0) : n ≤ i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    obtain ⟨j,hj⟩ := (B.rank n).2
    have hn : (B.word n).val j ≠ 0 := by have := B.positive; omega
    have h1 := ih j hn
    have h2 := B.ordered n (n+1) (by omega) j i hn hi
    omega

theorem tail_subseq {k : Nat} (B : BlockSeq k) (n : Nat) :
    B.Subseq (B.tailFrom n) := fun j => ⟨singleton k (n+j),singleton_rank _ _,Nat.le_refl _,B.eval_singleton _⟩

def shiftCoeff (a : Word) (n : Nat) : Word :=
  ⟨fun j => if n ≤ j then a.val (j-n) else 0,
    by obtain ⟨m,hm⟩ := a.finite
       refine ⟨m+n,?_⟩
       intro i hi
       have h : n ≤ i := by omega
       simp [h,hm (i-n) (by omega)]⟩

def dropCoeff (a : Word) (n : Nat) : Word :=
  ⟨fun j => a.val (n+j), by
    obtain ⟨m,hm⟩ := a.finite
    exact ⟨m,fun j hj => hm (n+j) (by omega)⟩⟩

theorem shift_rank {a : Word} {r : Nat} (ha : Rank r a) (n : Nat) :
    Rank r (shiftCoeff a n) := by
  constructor
  · intro j
    change (if n ≤ j then a.val (j-n) else 0) ≤ r
    split
    · exact ha.1 _
    · omega
  · obtain ⟨j,hj⟩ := ha.2
    refine ⟨n+j,?_⟩
    change (if n ≤ n+j then a.val (n+j-n) else 0)=r
    have h : n ≤ n+j := by omega
    have he : n+j-n=j := by omega
    simp [h,he,hj]

theorem drop_rank {a : Word} {r : Nat} (hr : 0 < r) (ha : Rank r a) {n : Nat}
    (hzero : ∀ j<n, a.val j=0) : Rank r (dropCoeff a n) := by
  constructor
  · intro j
    exact ha.1 _
  · obtain ⟨j,hj⟩ := ha.2
    have h : n ≤ j := by
      by_cases h' : j<n
      · have := hzero j h'
        omega
      · omega
    refine ⟨j-n,?_⟩
    change a.val (n+(j-n))=r
    rwa [show n+(j-n)=j by omega]

theorem shift_drop {a : Word} {n : Nat} (hzero : ∀ j<n, a.val j=0) :
    shiftCoeff (dropCoeff a n) n = a := by
  apply Word.ext
  intro j
  change (if n ≤ j then a.val (n+(j-n)) else 0)=a.val j
  split
  · rename_i h
    rw [show n+(j-n)=j by omega]
  · rename_i h
    exact (hzero j (by omega)).symm

theorem tail_eval {k : Nat} (B : BlockSeq k) (n : Nat) (a : Word) :
    (B.tailFrom n).eval a = B.eval (shiftCoeff a n) := by
  classical
  apply Word.ext
  intro i
  by_cases h : ∃ j, (B.word j).val i ≠ 0
  · obtain ⟨j,hj⟩ := h
    rw [B.eval_val_support _ hj]
    by_cases hn : n ≤ j
    · have hs : ((B.tailFrom n).word (j-n)).val i ≠ 0 := by
        change (B.word (n+(j-n))).val i ≠ 0
        rwa [show n+(j-n)=j by omega]
      rw [(B.tailFrom n).eval_val_support _ hs]
      change (B.word (n+(j-n))).val i-(k-a.val (j-n)) =
        (B.word j).val i-(k-(if n ≤ j then a.val (j-n) else 0))
      simp [hn,show n+(j-n)=j by omega]
    · have hz : ∀ m, ((B.tailFrom n).word m).val i=0 := by
        intro m
        change (B.word (n+m)).val i=0
        by_cases hh : (B.word (n+m)).val i=0
        · exact hh
        · have := B.unique_support hh hj
          omega
      rw [(B.tailFrom n).eval_val_no_support _ hz]
      change 0=(B.word j).val i-(k-(if n ≤ j then a.val (j-n) else 0))
      have hb := (B.rank j).1 i
      simp [hn]
      omega
  · have hz : ∀ j, (B.word j).val i=0 := by
      intro j
      by_cases hj : (B.word j).val i=0
      · exact hj
      · exact False.elim (h ⟨j,hj⟩)
    rw [B.eval_val_no_support _ hz,(B.tailFrom n).eval_val_no_support _ (fun j => hz (n+j))]

theorem tail_span_late {k : Nat} (B : BlockSeq k) (n : Nat) {r : Nat} {x : Word}
    (h : (B.tailFrom n).Span r x) : ∀ i, x.val i≠0 → n ≤ i := by
  obtain ⟨a,ha,hr,rfl⟩ := h
  intro i hi
  obtain ⟨j,hj,_⟩ := (B.tailFrom n).eval_nonzero_source hi
  have h1 := B.index_le_coordinate (n+j) i hj
  omega

/-- Late elements of a span use no generator from a fixed finite prefix. -/
theorem span_eventually_tail {k : Nat} (B : BlockSeq k) (n : Nat) :
    ∃ m, ∀ r x, 0 < r → B.Span r x →
      (∀ i, x.val i≠0 → m ≤ i) → (B.tailFrom n).Span r x := by
  obtain ⟨m,hm⟩ := B.finite_cutoff n
  refine ⟨m,?_⟩
  intro r x hr hx hlate
  obtain ⟨a,ha,hrk,rfl⟩ := hx
  have hzero : ∀ j<n, a.val j=0 := by
    intro j hj
    obtain ⟨i,hi⟩ := (B.rank j).2
    have hb := B.positive
    have hv := B.eval_at_max a (fun l => Nat.le_trans (ha.1 l) hrk) hi
    by_cases h : a.val j=0
    · exact h
    · have h1 := hlate i (by rw [hv]; exact h)
      have h2 := hm j hj i h1
      omega
  refine ⟨dropCoeff a n,drop_rank hr ha hzero,hrk,?_⟩
  rw [B.tail_eval,shift_drop hzero]


noncomputable def cutoff (x : Word) : Nat := Classical.choose x.finite

theorem cutoff_spec (x : Word) (i : Nat) (h : cutoff x ≤ i) : x.val i=0 :=
  Classical.choose_spec x.finite i h

theorem before_of_cutoff (x y : Word) (hy : ∀ i, y.val i≠0 → cutoff x ≤ i) :
    Before x y := by
  intro i j hi hj
  have hj' := hy j hj
  by_cases h : i < j
  · exact h
  · exact False.elim (hi (cutoff_spec x i (by omega)))

theorem adjacent_ordered {k : Nat} (hk : 0<k) (x : Nat → Word)
    (hr : ∀ n, Rank k (x n)) (ho : ∀ n, Before (x n) (x (n+1))) :
    ∀ n m, n<m → Before (x n) (x m) := by
  intro n m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro hnm
    by_cases he : n=m
    · subst n
      exact ho m
    · intro i j hi hj
      obtain ⟨l,hl⟩ := (hr m).2
      have hn : (x m).val l≠0 := by omega
      have h1 := ih (by omega) i l hi hn
      have h2 := ho m l j hn hj
      omega

/-- Observation 4, with the stronger property that every refinement has
a tail in every member of the original descending sequence. -/
theorem diagonal {k : Nat} (q : Nat → BlockSeq k)
    (hq : ∀ n, (q n).Subseq (q (n+1))) :
    ∃ d : BlockSeq k, (q 0).Subseq d ∧
      ∀ e, d.Subseq e → ∀ n, ∃ m, (q n).Subseq (e.tailFrom m) := by
  classical
  let x : Nat → Word := Nat.rec ((q 0).word 0) (fun n old => (q (n+1)).word (cutoff old))
  have hx (n : Nat) : (q n).Span k (x n) := by
    cases n with
    | zero => exact (q 0).subseq_refl 0
    | succ n => exact (q (n+1)).subseq_refl (cutoff (x n))
  have hr (n : Nat) := (q n).span_rank (hx n)
  have ho (n : Nat) : Before (x n) (x (n+1)) :=
    before_of_cutoff _ _ (fun i hi => (q (n+1)).index_le_coordinate (cutoff (x n)) i hi)
  let d : BlockSeq k := ⟨x,(q 0).positive,hr,adjacent_ordered (q 0).positive x hr ho⟩
  have hmono (n j : Nat) (hnj : n ≤ j) : (q n).Subseq (q j) := by
    induction j with
    | zero =>
      have : n=0 := by omega
      subst n
      exact (q 0).subseq_refl
    | succ j ih =>
      by_cases he : n=j+1
      · subst n
        exact (q (j+1)).subseq_refl
      · exact (q n).subseq_trans (ih (by omega)) (hq j)
  have ht (n : Nat) : (q n).Subseq (d.tailFrom n) := by
    intro j
    exact (q n).span_mono (hmono n (n+j) (by omega)) (hx (n+j))
  refine ⟨d,fun j => (q 0).span_mono (hmono 0 j (by omega)) (hx j),?_⟩
  intro e he n
  obtain ⟨m,hm⟩ := d.span_eventually_tail n
  refine ⟨m,?_⟩
  intro j
  have hs : d.Span k ((e.tailFrom m).word j) := he (m+j)
  have hl : ∀ i, ((e.tailFrom m).word j).val i≠0 → m ≤ i :=
    fun i hi => by have := e.index_le_coordinate (m+j) i hi; omega
  exact (q n).span_mono (ht n) (hm k _ d.positive hs hl)


noncomputable def support (a : Word) : List Nat :=
  (List.range (cutoff a)).filter (fun i => a.val i != 0)

theorem mem_support (a : Word) (i : Nat) : i ∈ support a ↔ a.val i ≠ 0 := by
  simp [support]
  intro h
  by_cases hi : i<cutoff a
  · exact hi
  · exact False.elim (h (cutoff_spec a i (by omega)))

noncomputable def finish (a : Word) : Nat := (support a).max?.getD 0
noncomputable def start (a : Word) : Nat := (support a).min?.getD 0

theorem finish_spec (a : Word) (i : Nat) (hi : a.val i≠0) : i ≤ finish a := by
  have hm := (mem_support a i).2 hi
  unfold finish
  cases h : (support a).max? with
  | none => rw [List.max?_eq_none_iff.mp h] at hm; simp at hm
  | some m => exact (List.max?_eq_some_iff.mp h).2 i hm

theorem start_spec (a : Word) (i : Nat) (hi : a.val i≠0) : start a ≤ i := by
  have hm := (mem_support a i).2 hi
  unfold start
  cases h : (support a).min? with
  | none => rw [List.min?_eq_none_iff.mp h] at hm; simp at hm
  | some m => exact (List.min?_eq_some_iff.mp h).2 i hm

theorem nonzero_support (a : Word) (h : a ≠ zero) : ∃ i, a.val i≠0 := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  apply Word.ext
  intro i
  by_cases hz : a.val i=0
  · exact hz
  · exact False.elim (hn ⟨i,hz⟩)

theorem finish_attained (a : Word) (h : a ≠ zero) : a.val (finish a)≠0 := by
  obtain ⟨i,hi⟩ := nonzero_support a h
  have hm := (mem_support a i).2 hi
  unfold finish
  cases hmax : (support a).max? with
  | none => rw [List.max?_eq_none_iff.mp hmax] at hm; simp at hm
  | some m => exact (mem_support a m).1 (List.max?_eq_some_iff.mp hmax).1

theorem start_attained (a : Word) (h : a ≠ zero) : a.val (start a)≠0 := by
  obtain ⟨i,hi⟩ := nonzero_support a h
  have hm := (mem_support a i).2 hi
  unfold start
  cases hmin : (support a).min? with
  | none => rw [List.min?_eq_none_iff.mp hmin] at hm; simp at hm
  | some m => exact (mem_support a m).1 (List.min?_eq_some_iff.mp hmin).1

theorem rank_ne_zero {k : Nat} {a : Word} (hk : 0<k) (h : Rank k a) : a ≠ zero := by
  intro he
  obtain ⟨i,hi⟩ := h.2
  rw [he] at hi
  change 0=k at hi
  omega

theorem finish_zero : finish zero = 0 := by
  have he : support zero = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    exact (mem_support zero i).1 hi rfl
  simp [finish,he]

theorem finish_le {a : Word} {m : Nat} (h : ∀ i, a.val i≠0 → i ≤ m) :
    finish a ≤ m := by
  by_cases hz : a=zero
  · rw [hz,finish_zero]; omega
  · exact h _ (finish_attained a hz)

theorem start_gt {a : Word} {m : Nat} (h : a≠zero)
    (hh : ∀ i, a.val i≠0 → m<i) : m<start a :=
  hh _ (start_attained a h)

theorem end_order {a b : Word} (ha : a≠zero) (hb : b≠zero) :
    Before a b ↔ finish a < start b := by
  constructor
  · intro h
    exact h _ _ (finish_attained a ha) (start_attained b hb)
  · intro h i j hi hj
    have h1 := finish_spec a i hi
    have h2 := start_spec b j hj
    omega

theorem finish_add (a b : Word) : finish (add a b) ≤ max (finish a) (finish b) := by
  apply finish_le
  intro i hi
  change a.val i+b.val i≠0 at hi
  by_cases h : a.val i=0
  · have hb : b.val i≠0 := by omega
    have := finish_spec b i hb
    omega
  · have := finish_spec a i h
    omega

theorem reduce_late {a : Word} (r m : Nat) (h : m < start a)
    (hn : reduce r a ≠ zero) : m < start (reduce r a) := by
  apply start_gt hn
  intro i hi
  change a.val i-r≠0 at hi
  have := start_spec a i (by omega)
  omega

/-- Finite prefixes, as actual finitely supported words with bounded digits. -/
def truncate (a : Word) (n : Nat) : Word :=
  ⟨fun i => if i<n then a.val i else 0,⟨n,fun i hi => by simp [show ¬i<n by omega]⟩⟩

theorem truncate_succ (a : Word) (n : Nat) :
    truncate a (n+1) = add (truncate a n) (singleton (a.val n) n) := by
  apply Word.ext
  intro i
  change (if i<n+1 then a.val i else 0) = (if i<n then a.val i else 0)+(if i=n then a.val n else 0)
  by_cases he : i=n
  · subst i
    simp
  · by_cases h : i<n
    · simp [h,he,show i<n+1 by omega]
    · simp [h,he,show ¬i<n+1 by omega]

def prefixWords (k : Nat) : Nat → List Word
  | 0 => [zero]
  | n+1 => (prefixWords k n).flatMap
      (fun a => (List.range (k+1)).map (fun j => add a (singleton j n)))

theorem truncate_mem {k : Nat} (a : Word) (ha : Bounded k a) (n : Nat) :
    truncate a n ∈ prefixWords k n := by
  induction n with
  | zero =>
    have h : truncate a 0=zero := by
      apply Word.ext
      intro i
      change (if i<0 then a.val i else 0)=0
      simp
    simp [prefixWords,h]
  | succ n ih =>
    rw [truncate_succ]
    exact List.mem_flatMap.mpr ⟨truncate a n,ih,List.mem_map.mpr
      ⟨a.val n,List.mem_range.mpr (by have := ha n; omega),rfl⟩⟩

theorem prefixWords_bound {k n : Nat} {a : Word} (ha : a ∈ prefixWords k n) :
    Bounded k a ∧ ∀ i, n ≤ i → a.val i=0 := by
  induction n generalizing a with
  | zero =>
    simp [prefixWords] at ha
    subst a
    exact ⟨fun _ => Nat.zero_le _,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨u,hu,hmap⟩ := List.mem_flatMap.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hmap
    have hjk := List.mem_range.mp hj
    obtain ⟨hub,huz⟩ := ih hu
    constructor
    · intro i
      change u.val i+(if i=n then j else 0) ≤ k
      by_cases he : i=n
      · subst i
        rw [huz n (Nat.le_refl _)]
        simp
        omega
      · simp [he,hub i]
    · intro i hi
      change u.val i+(if i=n then j else 0)=0
      rw [huz i (by omega)]
      simp [show i≠n by omega]

theorem prefixWords_complete {k : Nat} (a : Word) (ha : Bounded k a)
    (m : Nat) (hm : finish a ≤ m) : a ∈ prefixWords k (m+1) := by
  have h : truncate a (m+1)=a := by
    apply Word.ext
    intro i
    change (if i<m+1 then a.val i else 0)=a.val i
    split
    · rfl
    · rename_i h
      by_cases hz : a.val i=0
      · exact hz.symm
      · have := finish_spec a i hz
        omega
  rw [← h]
  exact truncate_mem a ha _

/-- A simple pairing code, avoiding any external countability library. -/
def triangle : Nat → Nat
  | 0 => 0
  | n+1 => triangle n + n + 1

theorem triangle_mono {a b : Nat} (h : a≤b) : triangle a≤triangle b := by
  induction b with
  | zero =>
    have : a=0 := by omega
    subst a
    exact Nat.le_refl _
  | succ b ih =>
    by_cases he : a=b+1
    · exact Nat.le_of_eq (congrArg triangle he)
    · have h1 := ih (by omega)
      change triangle a≤triangle b+b+1
      omega

def pairCode (a b : Nat) := triangle (a+b)+a

theorem pairCode_injective {a b c d : Nat} (h : pairCode a b=pairCode c d) :
    a=c ∧ b=d := by
  unfold pairCode at h
  have he : a+b=c+d := by
    by_cases h1 : a+b<c+d
    · have h2 := triangle_mono (a := a+b+1) (b := c+d) (by omega)
      change triangle (a+b)+(a+b)+1 ≤ triangle (c+d) at h2
      omega
    · by_cases h2 : c+d<a+b
      · have h3 := triangle_mono (a := c+d+1) (b := a+b) (by omega)
        change triangle (c+d)+(c+d)+1 ≤ triangle (a+b) at h3
        omega
      · omega
  rw [he] at h
  omega

noncomputable def decodePair (n : Nat) : Nat × Nat := by
  classical
  exact if h : ∃ p : Nat × Nat, pairCode p.1 p.2=n then Classical.choose h else (0,0)

theorem decode_pair (a b : Nat) : decodePair (pairCode a b) = (a,b) := by
  classical
  unfold decodePair
  split
  · rename_i h
    have hh := Classical.choose_spec h
    obtain ⟨h1,h2⟩ := pairCode_injective hh
    exact Prod.ext h1 h2
  · rename_i h
    exact False.elim (h ⟨(a,b),rfl⟩)

noncomputable def enumWord (k n : Nat) : Word :=
  let p := decodePair n
  (prefixWords k p.1)[p.2]?.getD zero

theorem enum_bounded (k n : Nat) : Bounded k (enumWord k n) := by
  change Bounded k ((prefixWords k (decodePair n).1)[(decodePair n).2]?.getD zero)
  cases h : (prefixWords k (decodePair n).1)[(decodePair n).2]? with
  | none => exact fun _ => Nat.zero_le _
  | some a =>
    obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp h
    have hm : a ∈ prefixWords k (decodePair n).1 := by rw [← he]; exact List.getElem_mem hi
    exact (prefixWords_bound hm).1

theorem enum_surj {k : Nat} (a : Word) (ha : Bounded k a) :
    ∃ n, enumWord k n=a := by
  have hm := prefixWords_complete a ha (finish a) (Nat.le_refl _)
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
  refine ⟨pairCode (finish a+1) i,?_⟩
  unfold enumWord
  rw [decode_pair]
  change (prefixWords k (finish a+1))[i]?.getD zero=a
  rw [List.getElem?_eq_getElem hi,he]
  rfl

end BlockSeq
end Gowers.Concrete
