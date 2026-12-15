import Gowers.PaperStatements

/-! The concrete proof following the manuscript: local insensitivity, finite
witnesses, the two selections, and induction on rank. Finite lists represent
finite sets of conditions; capped addition agrees with ordinary addition on
ordered supports. Shift functions are represented by total functions whose
values outside the indicated span are immaterial. -/

namespace Gowers.Concrete.Paper
open BlockSeq Alphabet

variable {k r : Nat}

/-- The words in the span, including the zero word. -/
def AllSpan (B : BlockSeq k) (a : Alphabet k) : Prop :=
  a = zeroWord ∨ fullSpan B a ∨ lowSpan B a

theorem allSpan_mono {B C : BlockSeq k} (h : B.Subseq C) {a : Alphabet k}
    (ha : AllSpan C a) : AllSpan B a := by
  rcases ha with h0 | hf | ⟨j,hj,hjk,hs⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl (B.span_mono h hf))
  · exact Or.inr (Or.inr ⟨j,hj,hjk,B.span_mono h hs⟩)

theorem allSpan_coeff {B : BlockSeq k} {a : Alphabet k} (h : AllSpan B a) :
    ∃ c : Word, Bounded k c ∧ B.eval c = a.val := by
  rcases h with rfl | ⟨c,hc,_,he⟩ | ⟨j,_,hj,c,hc,_,he⟩
  · exact ⟨zero,fun _ => Nat.zero_le _,B.eval_zero⟩
  · exact ⟨c,hc.1,he⟩
  · exact ⟨c,fun i => Nat.le_trans (hc.1 i) (by omega),he⟩

/-- Thin a sequence so prescribed thresholds are passed whenever two
span words are ordered. -/
theorem threshold_thinning (B : BlockSeq k) (m : Alphabet k → Nat) :
    ∃ C : BlockSeq k, B.Subseq C ∧
      ∀ a z, AllSpan C a → AllSpan C z → z ≠ zeroWord →
        Before a.val z.val → m a < start z.val := by
  classical
  let bound (n : Nat) := Classical.choose (Gowers.finite_bound m (prefixes k n))
  have hb (n : Nat) := Classical.choose_spec (Gowers.finite_bound m (prefixes k n))
  let pick (n : Nat) := Classical.choose (late_full_word B (max n (bound n)))
  have hp (n : Nat) := Classical.choose_spec (late_full_word B (max n (bound n)))
  let x : Nat → Alphabet k := Nat.rec (pick 0) (fun _ a => pick (finish a.val))
  have hx (n : Nat) : fullSpan B (x n) := by
    cases n with
    | zero => exact (hp 0).1
    | succ n => exact (hp (finish (x n).val)).1
  have ho (n : Nat) : finish (x n).val < start (x (n+1)).val := by
    have h := (hp (finish (x n).val)).2
    change max _ _ < start (x (n+1)).val at h
    omega
  let C := seqOf B x hx ho
  refine ⟨C,fun n => hx n,?_⟩
  intro a z ha hz hne hord
  obtain ⟨c,hc,he⟩ := allSpan_coeff ha
  obtain ⟨d,hd,hde⟩ := allSpan_coeff hz
  have hzn : z.val ≠ zero := fun h => hne (Subtype.ext h)
  obtain ⟨j,hj,hjd⟩ := C.eval_nonzero_source (a := d) (i := start z.val)
    (by rw [hde]; exact start_attained _ hzn)
  have hcd : Before c d := C.eval_before_reflect hc hd (by rw [he,hde]; exact hord)
  have htr : truncate c j = c := by
    apply Word.ext
    intro i
    change (if i<j then c.val i else 0) = c.val i
    by_cases hi : i<j
    · simp [hi]
    · have hzero : c.val i = 0 := by
        apply Classical.byContradiction
        intro hn
        exact hi (hcd i j hn hjd)
      simp [hi,hzero]
  have hfin := C.eval_prefix_bound c j
  rw [htr,he] at hfin
  have hstart := start_spec _ _ hj
  change start (x j).val ≤ start z.val at hstart
  cases j with
  | zero =>
    simp at hfin
    have hm := hb 0 a (prefixes_complete a 0 (by omega))
    change m a ≤ bound 0 at hm
    have hlate := (hp 0).2
    change max 0 (bound 0) < start (x 0).val at hlate
    omega
  | succ j =>
    simp at hfin
    change finish a.val ≤ finish (x j).val at hfin
    have hm := hb (finish (x j).val) a (prefixes_complete _ _ hfin)
    change m a ≤ bound (finish (x j).val) at hm
    have hlate := (hp (finish (x j).val)).2
    change max _ (bound (finish (x j).val)) < start (x (j+1)).val at hlate
    omega

theorem top_allSpan {B : BlockSeq (k+1)} (hk : 0 < k) {z : Alphabet (k+1)}
    (hz : topSpan B z) : AllSpan B z :=
  Or.inr (Or.inr ⟨k,hk,by omega,hz⟩)

theorem low_ne_zero {B : BlockSeq k} {v : Alphabet k} (hv : lowSpan B v) :
    v ≠ zeroWord := by
  obtain ⟨j,hj,_,hs⟩ := hv
  intro he
  exact rank_ne_zero hj (B.span_rank hs) (congrArg Subtype.val he)

/-- Lemma 9: constancy of the colouring on ordered lower-rank tails. -/
theorem tails_constant (hk : 0 < k) (ih : Gowers.Pigeonhole (model k) r)
    (χ : Alphabet (k+1) → Fin r) (B : BlockSeq (k+1)) :
    ∃ C : BlockSeq (k+1), B.Subseq C ∧
      ∀ a, AllSpan C a → ∀ z z', topSpan C z → topSpan C z' →
        Before a.val z.val → Before a.val z'.val →
        χ (plus a z) = χ (plus a z') := by
  classical
  let L := lowerGeometry hk ih
  obtain ⟨D,m,g,_,hD,hs⟩ := Gowers.lower_stabilize (model (k+1)) L χ χ B
  obtain ⟨C,hC,ht⟩ := threshold_thinning D m
  refine ⟨C,B.subseq_trans hD hC,?_⟩
  intro a ha z z' hz hz' ho ho'
  have hz0 := top_allSpan hk hz
  have hz1 := top_allSpan hk hz'
  have hne := low_ne_zero (B := C) (show lowSpan C z from ⟨k,hk,by omega,hz⟩)
  have hne' := low_ne_zero (B := C) (show lowSpan C z' from ⟨k,hk,by omega,hz'⟩)
  have h1 := (hs a z (D.span_mono hC hz) (ht a z ha hz0 hne ho)).1
  have h2 := (hs a z' (D.span_mono hC hz') (ht a z' ha hz1 hne' ho')).1
  exact h1.trans h2.symm

/-- Largeness with the shift function restricted to the indicated span.
A total representative is used; its values outside the span are immaterial. -/
def LargeOn (c h : Alphabet k → Fin r) (B : BlockSeq k) : Prop :=
  ∀ F : List (Alphabet k), (∀ a ∈ F, AllSpan B a) →
    Large (Gowers.Realizes (model k) c h F) B

def Insensitive (c : Alphabet k → Fin r) (B : BlockSeq k) : Prop :=
  ∀ a v, fullSpan B a → lowSpan B v → Before a.val v.val →
    c (plus a v) = c a

def ShiftInsensitiveOn (h : Alphabet k → Fin r) (B : BlockSeq k) : Prop :=
  ∀ a v, AllSpan B a → lowSpan B v → Before a.val v.val →
    h (plus a v) = h a

theorem allSpan_add_full {B : BlockSeq k} {a d : Alphabet k}
    (ha : AllSpan B a) (hd : fullSpan B d) (ho : Before a.val d.val) :
    fullSpan B (plus a d) := by
  rcases ha with rfl | ha | ⟨j,hj,hjk,ha⟩
  · simpa [zero_plus] using hd
  · unfold fullSpan
    rw [plus_val ho]
    simpa using B.span_add ha hd ho
  · unfold fullSpan
    rw [plus_val ho]
    simpa [Nat.max_eq_right (Nat.le_of_lt hjk)] using B.span_add ha hd ho

theorem order_from_finish {a d : Alphabet k} (h : a = zeroWord ∨ finish a.val < start d.val) :
    Before a.val d.val := by
  rcases h with rfl | h
  · exact before_zero_left _
  · exact before_of_finish h

theorem full_ne_zero {B : BlockSeq k} {a : Alphabet k} (ha : fullSpan B a) :
    a.val ≠ zero := rank_ne_zero B.positive (B.span_rank ha)

theorem before_full_finish {B : BlockSeq k} {a d : Alphabet k}
    (ha : fullSpan B a) (hd : fullSpan B d) (ho : Before a.val d.val) :
    finish a.val < start d.val :=
  (end_order (full_ne_zero ha) (full_ne_zero hd)).1 ho

theorem allSpan_add {B : BlockSeq k} {a b : Alphabet k}
    (ha : AllSpan B a) (hb : AllSpan B b) (ho : Before a.val b.val) :
    AllSpan B (plus a b) := by
  obtain ⟨u,hu,heu⟩ := allSpan_coeff ha
  obtain ⟨v,hv,hev⟩ := allSpan_coeff hb
  have huv := B.eval_before_reflect hu hv (by rw [heu,hev]; exact ho)
  have hbound := bounded_add_ordered hu hv huv
  have he := B.eval_add hu hv (before_disjoint huv)
  rw [heu,hev,← plus_val ho] at he
  exact val_class (he ▸ B.eval_zero_or_span (add u v) hbound)

/-- Lemma 10, by the two applications of the tail-constancy lemma,
padding, and the large shift-colour construction in the paper. -/
theorem insensitivities (hk : 0 < k) (ih : Gowers.Pigeonhole (model k) r)
    {c f : Alphabet (k+1) → Fin r} {B : BlockSeq (k+1)}
    (hf : Gowers.LargeShift (model (k+1)) c f B) :
    ∃ D : BlockSeq (k+1), ∃ h : Alphabet (k+1) → Fin r,
      B.Subseq D ∧ LargeOn c h D ∧ Insensitive c D ∧ ShiftInsensitiveOn h D := by
  classical
  let M := model (k+1)
  let L := lowerGeometry hk ih
  obtain ⟨C1,hC1,hfconst⟩ := tails_constant hk ih f B
  obtain ⟨C,hC,hcconst⟩ := tails_constant hk ih c C1
  obtain ⟨D,hD,hpad⟩ := padding_decomp_with_span C hk (fun a => finish a.val)
  have hDB := B.subseq_trans hC1 (C1.subseq_trans hC hD)
  let z (a : Alphabet (k+1)) := Classical.choose (late_top_word C hk (finish a.val))
  have hz (a : Alphabet (k+1)) := Classical.choose_spec (late_top_word C hk (finish a.val))
  let h (a : Alphabet (k+1)) := f (plus a (z a))
  have hval (a t : Alphabet (k+1)) (ha : AllSpan C a) (ht : topSpan C t)
      (ho : Before a.val t.val) : f (plus a t) = h a :=
    hfconst a (allSpan_mono hC ha) t (z a) (C1.span_mono hC ht)
      (C1.span_mono hC (hz a).1) ho (before_of_finish (hz a).2)
  refine ⟨D,h,hDB,?_,?_,?_⟩
  · intro F hF E hE
    obtain ⟨m,hm⟩ := Gowers.finite_bound (fun a : Alphabet (k+1) => finish a.val) F
    obtain ⟨t,ht,htlate⟩ := late_top_word E hk m
    have htC := C.span_mono (C.subseq_trans hD hE) ht
    have htail := B.subseq_trans hDB (D.subseq_trans hE (M.tail_le E (finish t.val)))
    obtain ⟨x,hx,hreal⟩ := hf (F.map (fun a => plus a t)) (M.tail E (finish t.val)) htail
    obtain ⟨hspan,hstart⟩ := L.prepend ht hx
    refine ⟨plus t x,hspan,?_⟩
    intro a ha
    have h1 := hm a ha
    have h2 := hval a t (allSpan_mono hD (hF a ha)) htC (before_of_finish (by omega))
    have h3 := (hreal (plus a t) (List.mem_map.mpr ⟨a,ha,rfl⟩)).2
    change c (plus (plus a t) x) = f (plus a t) at h3
    change start (plus t x).val = start t.val at hstart
    refine ⟨Or.inr (by change finish a.val < start (plus t x).val; omega),?_⟩
    change c (plus a (plus t x)) = h a
    rw [← plus_assoc,h3,h2]
  · intro a v ha hv ho
    have hov := (end_order (full_ne_zero ha) (fun he => low_ne_zero hv (Subtype.ext he))).1 ho
    obtain ⟨p,t,t',_,ht,ht',hpt,hpt',he,he',hp⟩ := hpad zeroWord a v ha hv hov (Or.inl rfl)
    rw [zero_plus] at he he'
    rw [he',he]
    exact (hcconst p (Or.inr (Or.inl (hp rfl))) t t' ht ht'
      (before_of_finish hpt) (before_of_finish hpt')).symm
  · intro a v ha hv ho
    have haC := allSpan_mono hD ha
    have hvC := M.low_mono hD hv
    have havC := allSpan_add haC (Or.inr (Or.inr hvC)) ho
    obtain ⟨t,ht,htlate⟩ := late_top_word C hk (max (finish v.val) (finish (plus a v).val))
    obtain ⟨hvt,_⟩ := L.low_top_add hvC ht (by change finish v.val < start t.val; omega)
    have hvtord : Before v.val t.val := before_of_finish (by omega)
    have hat := before_trans_nonzero (fun he => low_ne_zero hv (Subtype.ext he)) ho hvtord
    have havt : Before a.val (plus v t).val := by
      rw [plus_val hvtord]
      exact before_add_right ho hat
    have h1 := hval (plus a v) t havC ht (before_of_finish (by omega))
    have h2 := hval a (plus v t) haC hvt havt
    rw [← h1,plus_assoc,h2]

/-- Lemma 11. Only the printed, local insensitivity assumption is needed. -/
theorem finite_witnesses {B P : BlockSeq k} {c h : Alphabet k → Fin r}
    (hh : LargeOn c h B) (hi : Insensitive c B)
    (hp : B.Subseq P) (F : List (Alphabet k)) (hF : ∀ a ∈ F, AllSpan B a)
    (hAbove : ∀ a ∈ F, ∀ x, fullSpan P x → Before a.val x.val) :
    ∃ E : List (Alphabet k), (∀ e ∈ E, fullSpan P e) ∧
      ∀ x, fullSpan P x → (∀ e ∈ E, Before e.val x.val) →
        ∃ d ∈ E, Gowers.Realizes (model k) c h F (plus d x) := by
  obtain ⟨E,hE,hpair⟩ := Gowers.finite_pairing_core (model k) hp F (hh F hF) (by
    intro a ha d x v hd hx hdx hv
    change c (plus (plus (plus a d) x) v) = c (plus (plus a d) x)
    rcases hv with rfl | ⟨hv,hvx⟩
    · change c (plus (plus (plus a d) x) zeroWord) = _
      rw [plus_zero]
    · have h1 := allSpan_add_full (hF a ha) (B.span_mono hp hd) (hAbove a ha d hd)
      have hdord : Before a.val d.val := hAbove a ha d hd
      have hxord : Before d.val x.val := before_of_finish hdx
      have hax : Before a.val x.val := hAbove a ha x hx
      have h2ord : Before (plus a d).val x.val := by
        rw [plus_val hdord]
        exact before_add_left hax hxord
      have h2 := allSpan_add_full (Or.inr (Or.inl h1)) (B.span_mono hp hx) h2ord
      have hxv : Before x.val v.val := before_of_finish hvx
      have hadv : Before (plus a d).val v.val :=
        before_trans_nonzero (full_ne_zero hx) h2ord hxv
      apply hi _ _ h2 ((model k).low_mono hp hv)
      rw [plus_val h2ord]
      exact before_add_left hadv hxv)
  refine ⟨E,hE,?_⟩
  intro x hx hxe
  obtain ⟨d,hd,hfix⟩ := hpair x hx (fun e he => before_full_finish (hE e he) hx (hxe e he))
  refine ⟨d,hd,?_⟩
  intro a ha
  have hdo : Before d.val x.val := hxe d hd
  have horder : Before a.val (plus d x).val := by
    rw [plus_val hdo]
    exact before_add_right (hAbove a ha d (hE d hd)) (hAbove a ha x hx)
  have hsum := allSpan_add_full (Or.inr (Or.inl (hE d hd))) hx hdo
  exact ⟨val_order horder (full_ne_zero hsum),hfix a ha⟩

/-- Claim 1: a full-rank block fixing a finite set of shift colours. -/
theorem return_block {B : BlockSeq k} {c h : Alphabet k → Fin r}
    (hh : LargeOn c h B) (hi : Insensitive c B)
    (F : List (Alphabet k)) (hF : ∀ a ∈ F, AllSpan B a) (m : Nat) :
    ∃ d, fullSpan B d ∧ m < start d.val ∧ ∀ a ∈ F, h (plus a d) = h a := by
  obtain ⟨mF,hmF⟩ := Gowers.finite_bound (fun a : Alphabet k => finish a.val) F
  let M := model k
  let P := M.tail B (max m mF)
  have hp := M.tail_le B (max m mF)
  have hAbove (a : Alphabet k) (ha : a ∈ F) (x : Alphabet k) (hx : fullSpan P x) :
      Before a.val x.val := by
    have h1 := hmF a ha
    have h2 := M.tail_late hx
    apply before_of_finish
    change max m mF < start x.val at h2
    omega
  obtain ⟨E,hE,hpair⟩ := finite_witnesses hh hi hp F hF hAbove
  obtain ⟨mE,hmE⟩ := Gowers.finite_bound (fun a : Alphabet k => finish a.val) E
  let A := F.flatMap (fun a => E.map (plus a))
  have hA : ∀ a ∈ A, AllSpan B a := by
    intro a ha
    obtain ⟨b,hb,hbmem⟩ := List.mem_flatMap.mp ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hbmem
    exact Or.inr (Or.inl (allSpan_add_full (hF b hb) (B.span_mono hp (hE e he)) (hAbove b hb e (hE e he))))
  obtain ⟨x,hx,hreal⟩ := hh A hA (M.tail P mE) (M.trans (M.tail_le P mE) hp)
  have hxp := M.span_mono (M.tail_le P mE) hx
  obtain ⟨d,hd,hfix⟩ := hpair x hxp (by
    intro e he
    have h1 := hmE e he
    have h2 := M.tail_late hx
    change mE < start x.val at h2
    exact before_of_finish (by omega))
  refine ⟨d,B.span_mono hp (hE d hd),?_,?_⟩
  · have h2 := M.tail_late (hE d hd)
    change max m mF < start d.val at h2
    omega
  · intro a ha
    have hmem : plus a d ∈ A :=
      List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨d,hd,rfl⟩⟩
    have h1 := (hreal _ hmem).2
    change c (plus (plus a d) x) = h (plus a d) at h1
    rw [plus_assoc] at h1
    exact h1.symm.trans (hfix a ha).2

theorem allSpan_reductions {B : BlockSeq k} {c h : Alphabet k → Fin r}
    (hh : LargeOn c h B) (hi : Insensitive c B) (hs : ShiftInsensitiveOn h B) (m : Nat) :
    ∃ d, fullSpan B d ∧ m < start d.val ∧
      ∀ a, AllSpan B a → finish a.val ≤ m → ∀ v ∈ reductionList d, h (plus a v) = h a := by
  classical
  let F := (prefixes k m).filter (fun a => decide (AllSpan B a))
  have hF (a : Alphabet k) (ha : a ∈ F) : AllSpan B a := by
    simpa [F] using (List.mem_filter.mp ha).2
  obtain ⟨d,hd,hl,hfix⟩ := return_block hh hi F hF m
  refine ⟨d,hd,hl,?_⟩
  intro a ha haf v hv
  rcases reduction_low hd hv with rfl | rfl | hv'
  · rw [plus_zero]
  · apply hfix
    exact List.mem_filter.mpr ⟨prefixes_complete a m haf,by simp [ha]⟩
  · have hlate := red_late hv (low_ne_zero hv') hl
    exact hs a v ha hv' (before_of_finish (by omega))

/-- The first selection in Baumgartner's argument. -/
theorem first_selection_exact {B : BlockSeq k} {c h : Alphabet k → Fin r}
    (hh : LargeOn c h B) (hi : Insensitive c B) (hs : ShiftInsensitiveOn h B) :
    ∃ D : BlockSeq k, B.Subseq D ∧ ∀ a, AllSpan D a → h a = h zeroWord := by
  classical
  let pick (m : Nat) := Classical.choose (allSpan_reductions hh hi hs m)
  have ps (m : Nat) := Classical.choose_spec (allSpan_reductions hh hi hs m)
  let x : Nat → Alphabet k := Nat.rec (pick 0) (fun _ z => pick (finish z.val))
  have hx (n : Nat) : fullSpan B (x n) := by
    cases n with
    | zero => exact (ps 0).1
    | succ n => exact (ps (finish (x n).val)).1
  have ho (n : Nat) : finish (x n).val < start (x (n+1)).val :=
    (ps (finish (x n).val)).2.1
  let D := seqOf B x hx ho
  have hD : B.Subseq D := hx
  refine ⟨D,hD,?_⟩
  intro a ha
  obtain ⟨u,hu,he⟩ := allSpan_coeff ha
  let t (n : Nat) : Alphabet k := ⟨D.eval (truncate u n),D.eval_bounded _ (truncate_bounded hu n)⟩
  have ht (n : Nat) : h (t n) = h zeroWord := by
    induction n with
    | zero =>
      have hz : truncate u 0 = zero := by
        apply Word.ext
        intro i
        simp [truncate,zero]
      have htz : t 0 = zeroWord := Subtype.ext (by change D.eval (truncate u 0) = zero; rw [hz,D.eval_zero])
      rw [htz]
    | succ n ih =>
      have hspan : AllSpan B (t n) :=
        allSpan_mono hD (val_class (D.eval_zero_or_span (truncate u n) (truncate_bounded hu n)))
      have hb := D.eval_prefix_bound u n
      let v := red (k-u.val n) (x n)
      have hv : v ∈ reductionList (x n) :=
        List.mem_map.mpr ⟨k-u.val n,List.mem_range.mpr (by omega),rfl⟩
      have heq : plus (t n) v = t (n+1) := by
        apply Subtype.ext
        have hbef : Before (t n).val v.val := by
          change Before (D.eval (truncate u n)) (reduce (k-u.val n) (D.word n))
          rw [← D.eval_singleton_reduce _ _ (hu n)]
          exact D.eval_before (truncate_before_singleton u n (u.val n))
        rw [plus_val hbef]
        change add (D.eval (truncate u n)) (reduce (k-u.val n) (D.word n)) = D.eval (truncate u (n+1))
        rw [truncate_succ,D.eval_add (truncate_bounded hu n)
          (fun i => Nat.le_trans ((singleton_rank _ _).1 i) (hu n))
          (before_disjoint (truncate_before_singleton u n (u.val n))),
          D.eval_singleton_reduce _ _ (hu n)]
      rw [← heq,← ih]
      cases n with
      | zero => exact (ps 0).2.2 _ hspan (by simpa [t,D,seqOf] using hb) v hv
      | succ n => exact (ps (finish (x n).val)).2.2 _ hspan (by simpa [t,D,seqOf] using hb) v hv
  obtain ⟨n,hn⟩ := u.finite
  have htr : truncate u n = u := by
    apply Word.ext
    intro i
    change (if i<n then u.val i else 0)=u.val i
    split
    · rfl
    · rename_i hi
      exact (hn i (by omega)).symm
  have hta : t n = a := Subtype.ext (by change D.eval (truncate u n) = a.val; rw [htr,he])
  rw [← hta]
  exact ht n

theorem largeOn_mono {B D : BlockSeq k} {c h : Alphabet k → Fin r}
    (hh : LargeOn c h B) (hd : B.Subseq D) : LargeOn c h D :=
  fun F hF => Gowers.large_mono (model k) (hh F (fun a ha => allSpan_mono hd (hF a ha))) hd

theorem insensitive_mono {B D : BlockSeq k} {c : Alphabet k → Fin r}
    (hi : Insensitive c B) (hd : B.Subseq D) : Insensitive c D :=
  fun a v ha hv ho => hi a v (B.span_mono hd ha) ((model k).low_mono hd hv) ho

/-- The second selection in Baumgartner's argument. -/
theorem second_selection_exact {D : BlockSeq k} {c h : Alphabet k → Fin r}
    (hh : LargeOn c h D) (hi : Insensitive c D)
    (hc : ∀ a, AllSpan D a → h a = h zeroWord) :
    ∃ Y : BlockSeq k, D.Subseq Y ∧ ∀ y, fullSpan Y y → c y = h zeroWord := by
  classical
  let M := model k
  have choose (m : Nat) : ∃ x, fullSpan D x ∧ m < start x.val ∧
      ∀ a, AllSpan D a → finish a.val ≤ m → c (plus a x) = h a := by
    let F := (prefixes k m).filter (fun a => decide (AllSpan D a))
    have hF (a : Alphabet k) (ha : a ∈ F) : AllSpan D a := by
      simpa [F] using (List.mem_filter.mp ha).2
    obtain ⟨x,hx,hr⟩ := hh F hF (M.tail D m) (M.tail_le D m)
    refine ⟨x,M.span_mono (M.tail_le D m) hx,M.tail_late hx,?_⟩
    intro a ha haf
    exact (hr a (List.mem_filter.mpr ⟨prefixes_complete a m haf,by simp [ha]⟩)).2
  let pick (m : Nat) := Classical.choose (choose m)
  have ps (m : Nat) := Classical.choose_spec (choose m)
  let x : Nat → Alphabet k := Nat.rec (pick 0) (fun _ z => pick (finish z.val))
  have hx (n : Nat) : fullSpan D (x n) := by
    cases n with
    | zero => exact (ps 0).1
    | succ n => exact (ps (finish (x n).val)).1
  have ho (n : Nat) : finish (x n).val < start (x (n+1)).val :=
    (ps (finish (x n).val)).2.1
  obtain ⟨Y,hY,_,hdecomp⟩ := M.build D x hx ho
  refine ⟨Y,hY,?_⟩
  intro y hy
  obtain ⟨n,a,v,ha,haf,hyEq,hao,hv⟩ := hdecomp y hy
  change AllSpan D a at ha
  change finish a.val ≤ (if n = 0 then 0 else finish (x (n-1)).val) at haf
  have hreal : c (plus a (x n)) = h a := by
    cases n with
    | zero => exact (ps 0).2.2 a ha (by simpa using haf)
    | succ n => exact (ps (finish (x n).val)).2.2 a ha (by simpa using haf)
  have hax : Before a.val (x n).val := order_from_finish hao
  have hfull := allSpan_add_full ha (hx n) hax
  have hremove : c (plus (plus a (x n)) v) = c (plus a (x n)) := by
    rcases hv with rfl | ⟨hv,hov⟩
    · change c (plus (plus a (x n)) zeroWord) = _
      rw [plus_zero]
    · have hxo : Before (x n).val v.val := before_of_finish hov
      have hav := before_trans_nonzero (full_ne_zero (hx n)) hax hxo
      apply hi _ _ hfull hv
      rw [plus_val hax]
      exact before_add_left hav hxo
  change y = plus (plus a (x n)) v at hyEq
  rw [hyEq,hremove,hreal,hc a ha]

/-- The main proof, using the local hypotheses of the printed lemmas. -/
theorem baumgartner_exact {B : BlockSeq k} {c h : Alphabet k → Fin r}
    (hh : LargeOn c h B) (hi : Insensitive c B) (hs : ShiftInsensitiveOn h B) :
    ∃ Y : BlockSeq k, B.Subseq Y ∧ ∀ y, fullSpan Y y → c y = h zeroWord := by
  obtain ⟨D,hD,hc⟩ := first_selection_exact hh hi hs
  obtain ⟨Y,hY,hy⟩ := second_selection_exact (largeOn_mono hh hD) (insensitive_mono hi hD) hc
  exact ⟨Y,B.subseq_trans hD hY,hy⟩

theorem induction_exact (n r : Nat) : Gowers.Pigeonhole (model (n+1)) r := by
  induction n with
  | zero =>
    intro c B
    obtain ⟨C,h,hC,hh⟩ := Gowers.thinning (model 1) c B
    have empty (v : Alphabet 1) : ¬ lowSpan C v := by
      intro ⟨j,hj,hj1,_⟩
      omega
    obtain ⟨Y,hY,hy⟩ := baumgartner_exact (fun F _ => hh F)
      (fun a v _ hv _ => False.elim (empty v hv))
      (fun a v _ hv _ => False.elim (empty v hv))
    exact ⟨Y,h zeroWord,B.subseq_trans hC hY,hy⟩
  | succ n ih =>
    intro c B
    obtain ⟨C,f,hC,hf⟩ := Gowers.thinning (model (n+2)) c B
    obtain ⟨D,h,hD,hh,hi,hs⟩ := insensitivities (k := n+1) (by omega) ih hf
    obtain ⟨Y,hY,hy⟩ := baumgartner_exact hh hi hs
    exact ⟨Y,h zeroWord,B.subseq_trans hC (C.subseq_trans hD hY),hy⟩



/-- Extend a colouring of FINₖ to the bounded words. Only full-rank
arguments are used in statements involving the original colouring. -/
noncomputable def extendColor (hr : 0 < r) (χ : FinWord k → Fin r) (a : Alphabet k) : Fin r := by
  classical
  exact dite (Rank k a.val) (fun h => χ ⟨a.val,h⟩) (fun _ => ⟨0,hr⟩)

theorem extendColor_full (hr : 0 < r) (χ : FinWord k → Fin r) {a : Alphabet k}
    (ha : Rank k a.val) : extendColor hr χ a = χ ⟨a.val,ha⟩ := by
  simp [extendColor,ha]

theorem realizes_iff (hr : 0 < r) (χ : FinWord k → Fin r) (h : Alphabet k → Fin r)
    (F : List (Alphabet k)) {B : BlockSeq k} {x : Alphabet k} (hx : fullSpan B x) :
    Realizes χ h F x ↔ Gowers.Realizes (model k) (extendColor hr χ) h F x := by
  constructor
  · intro hreal a ha
    obtain ⟨ho,hrank,hcol⟩ := hreal a ha
    have he := plus_val ho
    have hp : Rank k (plus a x).val := he ▸ hrank
    refine ⟨val_order ho (full_ne_zero hx),?_⟩
    change extendColor hr χ (plus a x) = h a
    rw [extendColor_full hr χ hp]
    simpa [he] using hcol
  · intro hreal a ha
    obtain ⟨ho,hcol⟩ := hreal a ha
    have hb := order_from_finish ho
    have hrank := rank_add_right a.property (B.span_rank hx) hb
    have he := plus_val hb
    have hp : Rank k (plus a x).val := he ▸ hrank
    refine ⟨hb,hrank,?_⟩
    change extendColor hr χ (plus a x) = h a at hcol
    rw [extendColor_full hr χ hp] at hcol
    simpa [he] using hcol

/-- Largeness of a shift-colouring on S(B), using the original FINₖ colour domain. -/
def LargeShiftOn (χ : FinWord k → Fin r) (h : Alphabet k → Fin r) (B : BlockSeq k) : Prop :=
  ∀ F : List (Alphabet k), (∀ a ∈ F, AllSpan B a) → Large (Realizes χ h F) B

/-- Insensitivity of the original FINₖ colouring, in ordinary addition. -/
def ColorInsensitive (χ : FinWord k → Fin r) (B : BlockSeq k) : Prop :=
  ∀ (a : FinWord k) (v : Alphabet k), B.Span k a.val → lowSpan B v →
    Before a.val v.val → ∀ h : Rank k (add a.val v.val), χ ⟨add a.val v.val,h⟩ = χ a

theorem largeShiftOn_iff (hr : 0 < r) (χ : FinWord k → Fin r) (h : Alphabet k → Fin r)
    (B : BlockSeq k) : LargeShiftOn χ h B ↔ LargeOn (extendColor hr χ) h B := by
  constructor <;> intro H F HF D hD
  · obtain ⟨x,hx,hreal⟩ := H F HF D hD
    exact ⟨x,hx,(realizes_iff hr χ h F hx).1 hreal⟩
  · obtain ⟨x,hx,hreal⟩ := H F HF D hD
    exact ⟨x,hx,(realizes_iff hr χ h F hx).2 hreal⟩

theorem colorInsensitive_iff (hr : 0 < r) (χ : FinWord k → Fin r) (B : BlockSeq k) :
    ColorInsensitive χ B ↔ Insensitive (extendColor hr χ) B := by
  constructor
  · intro H a v ha hv ho
    have hrank := B.span_rank ha
    have hp : Rank k (plus a v).val := by
      have h := B.span_rank ha
      rw [plus_val ho]
      obtain ⟨j,hj,hjk,hv⟩ := hv
      have hs := B.span_rank (B.span_add ha hv ho)
      simpa [Nat.max_eq_left (Nat.le_of_lt hjk)] using hs
    rw [extendColor_full hr χ hp, extendColor_full hr χ hrank]
    have he := plus_val ho
    exact (by simpa [he] using H ⟨a.val,hrank⟩ v ha hv ho (he ▸ hp))
  · intro H a v ha hv ho hsum
    let a' : Alphabet k := ⟨a.val,a.property.1⟩
    have he : (plus a' v).val = add a.val v.val := plus_val ho
    have hp : Rank k (plus a' v).val := he ▸ hsum
    have H' := H a' v ha hv ho
    rw [extendColor_full hr χ hp, extendColor_full hr χ a.property] at H'
    simpa [he,a'] using H'

/-- The extension of a restricted shift function has no effect on its largeness. -/
theorem largeShiftOn_congr {χ : FinWord k → Fin r} {h h' : Alphabet k → Fin r} {B : BlockSeq k}
    (he : ∀ a, AllSpan B a → h a = h' a) :
    LargeShiftOn χ h B ↔ LargeShiftOn χ h' B := by
  constructor <;> intro H F hF D hD
  · obtain ⟨x,hx,hreal⟩ := H F hF D hD
    refine ⟨x,hx,?_⟩
    intro a ha
    obtain ⟨ho,hp,hc⟩ := hreal a ha
    exact ⟨ho,hp,hc.trans (he a (hF a ha))⟩
  · obtain ⟨x,hx,hreal⟩ := H F hF D hD
    refine ⟨x,hx,?_⟩
    intro a ha
    obtain ⟨ho,hp,hc⟩ := hreal a ha
    exact ⟨ho,hp,hc.trans (he a (hF a ha)).symm⟩

/-- Main theorem in the manuscript, via the exact local lemmas. -/
theorem gowers_fin_exact (k r : Nat) (hk : 0<k) (hr : 0<r)
    (χ : FinWord k → Fin r) (B : BlockSeq k) :
    ∃ D : BlockSeq k, B.Subseq D ∧ ∃ j : Fin r,
      ∀ x : FinWord k, D.Span k x.val → χ x = j := by
  obtain ⟨n,rfl⟩ : ∃ n, k=n+1 := ⟨k-1,by omega⟩
  obtain ⟨D,j,hD,hcol⟩ := induction_exact n r (extendColor hr χ) B
  refine ⟨D,hD,j,?_⟩
  intro x hx
  let a : Alphabet (n+1) := ⟨x.val,x.property.1⟩
  have ha := hcol a hx
  change extendColor hr χ a = j at ha
  rw [extendColor_full hr χ x.property] at ha
  exact ha


/-- The non-relative theorem, derived from the exact relative proof. -/
theorem gowers_fin_absolute_exact (k r : Nat) (hk : 0<k) (hr : 0<r)
    (χ : FinWord k → Fin r) :
    ∃ D : BlockSeq k, ∃ j : Fin r, ∀ x : FinWord k, D.Span k x.val → χ x = j := by
  obtain ⟨D,_,j,h⟩ := gowers_fin_exact k r hk hr χ (unitBasis k hk)
  exact ⟨D,j,h⟩

/-- Lemma 10 with FINₖ colour domain and the exact local conclusions. -/
theorem lemma10 (hk : 0 < k) (hr : 0 < r) (ih : Gowers.Pigeonhole (model k) r)
    (χ : FinWord (k+1) → Fin r) (f : Alphabet (k+1) → Fin r) (B : BlockSeq (k+1))
    (hf : ∀ F, Large (Realizes χ f F) B) :
    ∃ C : BlockSeq (k+1), ∃ h : Alphabet (k+1) → Fin r,
      B.Subseq C ∧ LargeShiftOn χ h C ∧ ColorInsensitive χ C ∧ ShiftInsensitiveOn h C := by
  have hf' : Gowers.LargeShift (model (k+1)) (extendColor hr χ) f B := by
    intro F D hD
    obtain ⟨x,hx,hreal⟩ := hf F D hD
    exact ⟨x,hx,(realizes_iff hr χ f F hx).1 hreal⟩
  obtain ⟨C,h,hC,hh,hi,hs⟩ := insensitivities hk ih hf'
  exact ⟨C,h,hC,(largeShiftOn_iff hr χ h C).2 hh,(colorInsensitive_iff hr χ C).2 hi,hs⟩

/-- Lemma 11, with the original colour domain and ordinary ordered sums. -/
theorem lemma11 (hr : 0 < r) {B P : BlockSeq k} {χ : FinWord k → Fin r}
    {h : Alphabet k → Fin r} (hh : LargeShiftOn χ h B) (hi : ColorInsensitive χ B)
    (hp : B.Subseq P) (F : List (Alphabet k)) (hF : ∀ a ∈ F, AllSpan B a)
    (hAbove : ∀ a ∈ F, ∀ x, fullSpan P x → Before a.val x.val) :
    ∃ E : List (Alphabet k), (∀ e ∈ E, fullSpan P e) ∧
      ∀ x, fullSpan P x → (∀ e ∈ E, Before e.val x.val) →
        ∃ d ∈ E, Realizes χ h F (plus d x) := by
  obtain ⟨E,hE,hpair⟩ := finite_witnesses ((largeShiftOn_iff hr χ h B).1 hh)
    ((colorInsensitive_iff hr χ B).1 hi) hp F hF hAbove
  refine ⟨E,hE,?_⟩
  intro x hx hxe
  obtain ⟨d,hd,hreal⟩ := hpair x hx hxe
  have hsum := allSpan_add_full (Or.inr (Or.inl (hE d hd))) hx (hxe d hd)
  exact ⟨d,hd,(realizes_iff hr χ h F hsum).2 hreal⟩

/-- Claim 1 with the original colour domain. -/
theorem claim1 (hr : 0 < r) {B : BlockSeq k} {χ : FinWord k → Fin r}
    {h : Alphabet k → Fin r} (hh : LargeShiftOn χ h B) (hi : ColorInsensitive χ B)
    (F : List (Alphabet k)) (hF : ∀ a ∈ F, AllSpan B a) (m : Nat) :
    ∃ d, fullSpan B d ∧ m < start d.val ∧ ∀ a ∈ F, h (plus a d) = h a :=
  return_block ((largeShiftOn_iff hr χ h B).1 hh) ((colorInsensitive_iff hr χ B).1 hi) F hF m

end Gowers.Concrete.Paper
