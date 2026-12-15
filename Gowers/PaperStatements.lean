import Gowers.LowerGeometry

/-! Concrete statement wrappers for the paper's largeness facts and
large shift-colouring lemma. These use the printed ordering of supports,
ordinary pointwise addition and colourings defined on FINₖ itself. -/

namespace Gowers.Concrete.Paper
open BlockSeq Alphabet

variable {k r : Nat}

/-- A subset of the full-rank words is large if it meets every refinement.
Values of the predicate outside rank k are irrelevant. -/
abbrev Large (X : Alphabet k → Prop) (B : BlockSeq k) :=
  Gowers.Large (model k) X B

/-- Fact 3: largeness is preserved by eventual block subsequences. -/
theorem large_eventual {X : Alphabet k → Prop} {B C : BlockSeq k}
    (hX : Large X B) (hC : ∃ n, B.Subseq (C.tailFrom n)) : Large X C := by
  obtain ⟨n, hn⟩ := hC
  intro D hD
  obtain ⟨m, hm⟩ := C.span_eventually_tail n
  have htail : B.Subseq (D.tailFrom m) := by
    intro j
    apply B.span_mono hn
    apply hm k _ C.positive (hD (m+j))
    intro i hi
    have := D.index_le_coordinate (m+j) i hi
    omega
  obtain ⟨x, hx, h⟩ := hX (D.tailFrom m) htail
  exact ⟨x, D.span_mono (D.tail_subseq m) hx, h⟩

/-- Fact 4: removing words not above a prescribed bounded word preserves largeness. -/
theorem large_above {X : Alphabet k → Prop} {B : BlockSeq k}
    (hX : Large X B) (a : Alphabet k) :
    Large (fun x => X x ∧ Before a.val x.val) B := by
  apply Gowers.large_up (model k) (Gowers.large_tail (model k) hX (finish a.val))
  intro x hx
  exact ⟨hx.1, before_of_finish hx.2⟩

/-- Fact 5: a finite cover of a large set contains a large part on a refinement. -/
theorem large_finite_cover {X : Alphabet k → Prop} {B : BlockSeq k}
    (hX : Large X B) (parts : Fin r → Alphabet k → Prop)
    (cover : ∀ x, X x → ∃ i, parts i x) :
    ∃ C : BlockSeq k, ∃ i : Fin r, B.Subseq C ∧ Large (parts i) C := by
  classical
  obtain ⟨x, _, hx⟩ := hX B B.subseq_refl
  obtain ⟨i, _⟩ := cover x hx
  let col (a : Alphabet k) : Fin r :=
    if h : X a then Classical.choose (cover a h) else i
  obtain ⟨C,j,hC,hj⟩ := Gowers.large_partition_list (model k) hX col
    (List.finRange r) (by intro a _; simp)
  refine ⟨C,j,hC,Gowers.large_up (model k) hj ?_⟩
  intro a ha
  have hc : col a = Classical.choose (cover a ha.1) := by
    simp [col,ha.1]
  rw [← ha.2, hc]
  exact Classical.choose_spec (cover a ha.1)

/-- The printed FINₖ colour domain. -/
abbrev FinWord (k : Nat) := {a : Word // Rank k a}

/-- A list of conditions for the paper's shift-colouring.
Repeated list elements are immaterial. The sum is ordinary pointwise addition. -/
def Realizes (χ : FinWord k → Fin r) (f : Alphabet k → Fin r)
    (F : List (Alphabet k)) (x : Alphabet k) : Prop :=
  ∀ a ∈ F, Before a.val x.val ∧ ∃ h : Rank k (add a.val x.val),
    χ ⟨add a.val x.val,h⟩ = f a

/-- Lemma 7, with the original colour domain FINₖ and the shift domain Sₖ. -/
theorem large_shift_exists (hr : 0 < r) (χ : FinWord k → Fin r)
    (B : BlockSeq k) :
    ∃ C : BlockSeq k, ∃ f : Alphabet k → Fin r, B.Subseq C ∧
      ∀ F : List (Alphabet k), Large (Realizes χ f F) C := by
  classical
  let c (a : Alphabet k) : Fin r :=
    if h : Rank k a.val then χ ⟨a.val,h⟩ else ⟨0, hr⟩
  obtain ⟨C,f,hC,hf⟩ := Gowers.thinning (model k) c B
  refine ⟨C,f,hC,?_⟩
  intro F D hD
  obtain ⟨x,hx,hreal⟩ := hf F D hD
  refine ⟨x,hx,?_⟩
  intro a ha
  obtain ⟨horder,hcol⟩ := hreal a ha
  have hbefore : Before a.val x.val := by
    rcases horder with h | h
    · have hzero : a.val = zero := congrArg Subtype.val h
      rw [hzero]
      intro i j hi _
      exact False.elim (hi rfl)
    · exact before_of_finish h
  have hrank := rank_add_right a.property (D.span_rank hx) hbefore
  refine ⟨hbefore,hrank,?_⟩
  have heq : (plus a x).val = add a.val x.val := plus_val hbefore
  have hplus : Rank k (plus a x).val := heq ▸ hrank
  change c (plus a x) = f a at hcol
  simpa [c,hplus,heq,hrank] using hcol

end Gowers.Concrete.Paper
