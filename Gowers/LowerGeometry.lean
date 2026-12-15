import Gowers.ConcreteModel

/-! Lower-rank transport and padding; the concrete rank induction and main theorem. -/

namespace Gowers.Concrete
open BlockSeq
open Alphabet

variable {k r : Nat}

def topSpan (B : BlockSeq (k+1)) (a : Alphabet (k+1)) : Prop := B.Span k a.val

theorem start_add_left {a b : Word} (ha : a≠zero) (ho : Before a b) :
    start (add a b)=start a := by
  have hsa := start_attained a ha
  have hn : add a b≠zero := by
    intro h
    have he := congrArg (fun x : Word => x.val (start a)) h
    change a.val (start a)+b.val (start a)=0 at he
    omega
  have h1 := start_spec (add a b) (start a) (by change a.val (start a)+b.val (start a)≠0; omega)
  have h2 : start a≤start (add a b) := by
    have h := start_attained _ hn
    change a.val (start (add a b))+b.val (start (add a b))≠0 at h
    by_cases h' : a.val (start (add a b))≠0
    · exact start_spec a _ h'
    · have hh := ho (start a) (start (add a b)) hsa (by omega)
      omega
  omega

theorem span_add_ordered {B : BlockSeq (k+1)} {a b : Alphabet (k+1)} {r s : Nat}
    (ha : B.Span r a.val) (hb : B.Span s b.val) (ho : Before a.val b.val) :
    B.Span (max r s) (plus a b).val := by
  rw [plus_val ho]
  exact B.span_add ha hb ho

theorem late_top_word (B : BlockSeq (k+1)) (hk : 0<k) (m : Nat) :
    ∃ z : Alphabet (k+1), topSpan B z ∧ m<start z.val := by
  let u : Alphabet (k+1) := ⟨B.word (m+1),(B.rank _).1⟩
  let z := red 1 u
  have hs : B.Span k z.val := by
    have h := B.span_reduce (B.subseq_refl (m+1)) 1
    change B.Span k (reduce 1 (B.word (m+1)))
    simpa using h
  refine ⟨z,hs,start_gt (rank_ne_zero hk (B.span_rank hs)) ?_⟩
  intro i hi
  change (B.word (m+1)).val i-1≠0 at hi
  have h := B.index_le_coordinate (m+1) i (by omega)
  omega

theorem late_full_word (B : BlockSeq k) (m : Nat) :
    ∃ u : Alphabet k, fullSpan B u ∧ m<start u.val := by
  let u : Alphabet k := ⟨B.word (m+1),(B.rank _).1⟩
  exact ⟨u,B.subseq_refl _,start_gt (rank_ne_zero B.positive (B.rank _))
    (fun i hi => by have := B.index_le_coordinate (m+1) i hi; omega)⟩

theorem before_of_finish {a b : Word} (h : finish a<start b) : Before a b := by
  intro i j hi hj
  have h1 := finish_spec a i hi
  have h2 := start_spec b j hj
  omega

theorem before_zero_left (a : Word) : Before zero a := fun _ _ hi _ => False.elim (hi rfl)
theorem before_zero_right (a : Word) : Before a zero := fun _ _ _ hj => False.elim (hj rfl)

/-- Each padded generator has a full-rank part and a late rank-k part.
The finite set of thresholds is taken over all words ending by the
end of the full-rank part. -/
theorem padded_sequence (B : BlockSeq (k+1)) (hk : 0<k)
    (m : Alphabet (k+1) → Nat) :
    ∃ (D : BlockSeq (k+1)) (u z : Nat → Alphabet (k+1)), B.Subseq D ∧
      (∀ n, fullSpan B (u n) ∧ topSpan B (z n) ∧
       Before (u n).val (z n).val ∧ D.word n=add (u n).val (z n).val ∧
       ∀ p : Alphabet (k+1), finish p.val≤finish (u n).val → m p<start (z n).val) := by
  classical
  let pickU (t : Nat) := Classical.choose (late_full_word B t)
  have hu (t : Nat) := Classical.choose_spec (late_full_word B t)
  let bound (a : Alphabet (k+1)) := Classical.choose (Gowers.finite_bound m (prefixes (k+1) (finish a.val)))
  have hbound (a : Alphabet (k+1)) := Classical.choose_spec (Gowers.finite_bound m (prefixes (k+1) (finish a.val)))
  let pickZ (a : Alphabet (k+1)) := Classical.choose (late_top_word B hk (max (finish a.val) (bound a)))
  have hz (a : Alphabet (k+1)) := Classical.choose_spec (late_top_word B hk (max (finish a.val) (bound a)))
  let pick (t : Nat) := (pickU t,pickZ (pickU t))
  let q : Nat → Alphabet (k+1) × Alphabet (k+1) :=
    Nat.rec (pick 0) (fun _ p => pick (finish (plus p.1 p.2).val))
  let u (n : Nat) := (q n).1
  let z (n : Nat) := (q n).2
  let w (n : Nat) := plus (u n) (z n)
  have hq (n : Nat) : fullSpan B (u n) ∧ topSpan B (z n) ∧
      max (finish (u n).val) (bound (u n)) < start (z n).val := by
    cases n with
    | zero => exact ⟨(hu 0).1,(hz (pickU 0)).1,(hz (pickU 0)).2⟩
    | succ n => exact ⟨(hu (finish (w n).val)).1,(hz (u (n+1))).1,(hz (u (n+1))).2⟩
  have huz (n : Nat) : Before (u n).val (z n).val := by
    apply before_of_finish
    have := (hq n).2.2
    omega
  have hw (n : Nat) : fullSpan B (w n) := by
    have hh := span_add_ordered (hq n).1 (hq n).2.1 (huz n)
    change B.Span (max (k+1) k) (w n).val at hh
    rwa [Nat.max_eq_left (by omega)] at hh
  have ho (n : Nat) : finish (w n).val<start (w (n+1)).val := by
    have ht : finish (w n).val<start (u (n+1)).val := (hu (finish (w n).val)).2
    change finish (w n).val<start (plus (u (n+1)) (z (n+1))).val
    rw [plus_val (huz (n+1)),start_add_left (rank_ne_zero B.positive (B.span_rank (hq (n+1)).1)) (huz (n+1))]
    exact ht
  let D := seqOf B w hw ho
  refine ⟨D,u,z,hw,?_⟩
  intro n
  refine ⟨(hq n).1,(hq n).2.1,huz n,plus_val (huz n),?_⟩
  intro p hp
  have h := hbound (u n) p (prefixes_complete p _ hp)
  have hh := (hq n).2.2
  change m p≤bound (u n) at h
  omega

theorem bounded_add_ordered {a b : Word} {r : Nat}
    (ha : Bounded r a) (hb : Bounded r b) (ho : Before a b) :
    Bounded r (add a b) := by
  intro i
  change a.val i+b.val i≤r
  have h1 := ha i
  have h2 := hb i
  rcases before_disjoint ho i with h | h <;> omega

theorem rank_add_right {a b : Word} {r : Nat} (ha : Bounded r a)
    (hb : Rank r b) (ho : Before a b) : Rank r (add a b) := by
  refine ⟨bounded_add_ordered ha hb.1 ho,?_⟩
  obtain ⟨i,hi⟩ := hb.2
  refine ⟨i,?_⟩
  change a.val i+b.val i=r
  have h1 := ha i
  rcases before_disjoint ho i with h | h <;> omega

theorem top_append {B : BlockSeq (k+1)} {z v : Word}
    (hz : B.Span k z) (hv : v=zero ∨ ∃ r, 0<r ∧ r<k+1 ∧ B.Span r v)
    (ho : Before z v) : B.Span k (add z v) := by
  rcases hv with rfl | ⟨r,hr,hrk,hs⟩
  · rwa [add_zero]
  · have hh := B.span_add hz hs ho
    rwa [Nat.max_eq_left (by omega)] at hh

/-- Concrete decomposition of a padded generator and its lower-rank suffixes. -/
theorem padding_decomp_with_span (B : BlockSeq (k+1)) (hk : 0<k)
    (m : Alphabet (k+1) → Nat) :
    ∃ D : BlockSeq (k+1), B.Subseq D ∧
    ∀ a x v : Alphabet (k+1), fullSpan D x → lowSpan D v →
      finish x.val<start v.val → (a=zeroWord ∨ finish a.val<start x.val) →
      ∃ p t t' : Alphabet (k+1), Rank (k+1) p.val ∧ topSpan B t ∧ topSpan B t' ∧
        m p<start t.val ∧ m p<start t'.val ∧
        plus a x=plus p t ∧ plus (plus a x) v=plus p t' ∧
        (a = zeroWord → fullSpan B p) := by
  obtain ⟨D,u,z,hD,hpad⟩ := padded_sequence B hk m
  refine ⟨D,hD,?_⟩
  intro a x v hx hv hxo ha
  obtain ⟨n,s,w,hs,hsf,he,hso,hw⟩ := D.last_full_decomp hx
  obtain ⟨hu,hz,huz,hdn,hth⟩ := hpad n
  have hxEq : x.val=add (add s (add (u n).val (z n).val)) w := by rwa [hdn] at he
  have hvB : ∃ r, 0<r ∧ r<k+1 ∧ B.Span r v.val := by
    obtain ⟨r,hr,hrk,hs⟩ := hv
    exact ⟨r,hr,hrk,B.span_mono hD hs⟩
  have hwB : w=zero ∨ ∃ r, 0<r ∧ r<k+1 ∧ B.Span r w := by
    rcases hw with h | ⟨⟨r,hr,hrk,hs⟩,_⟩
    · exact Or.inl h
    · exact Or.inr ⟨r,hr,hrk,B.span_mono hD hs⟩
  have hsw : Before (D.word n) w := by
    rcases hw with h | ⟨_,h⟩
    · rw [h]; exact before_zero_right _
    · exact h
  rw [hdn] at hso hsw
  have hsu : Before s (u n).val := by
    intro i j hi hj
    exact hso i j hi (by change (u n).val.val j+(z n).val.val j≠0; omega)
  have hsz : Before s (z n).val := by
    intro i j hi hj
    exact hso i j hi (by change (u n).val.val j+(z n).val.val j≠0; omega)
  have huw : Before (u n).val w := by
    intro i j hi hj
    exact hsw i j (by change (u n).val.val i+(z n).val.val i≠0; omega) hj
  have hzw : Before (z n).val w := by
    intro i j hi hj
    exact hsw i j (by change (u n).val.val i+(z n).val.val i≠0; omega) hj
  have hsb : Bounded (k+1) s := (ofClass (B := D) hs).property
  have hxne := rank_ne_zero B.positive (D.span_rank hx)
  have hax : Before a.val x.val := by
    rcases ha with he | ho
    · rw [he]; exact before_zero_left _
    · exact before_of_finish ho
  have hxv := before_of_finish hxo
  have hparts (i : Nat) : x.val.val i = s.val i + ((u n).val.val i+(z n).val.val i) + w.val i := by
    rw [hxEq]; rfl
  have has : Before a.val s := by
    intro i j hi hj
    exact hax i j hi (by rw [hparts]; omega)
  have hau : Before a.val (u n).val := by
    intro i j hi hj
    exact hax i j hi (by rw [hparts]; omega)
  have haz : Before a.val (z n).val := by
    intro i j hi hj
    exact hax i j hi (by rw [hparts]; omega)
  have haw : Before a.val w := by
    intro i j hi hj
    exact hax i j hi (by rw [hparts]; omega)
  have hsv : Before s v.val := by
    intro i j hi hj
    exact hxv i j (by rw [hparts]; omega) hj
  have huv : Before (u n).val v.val := by
    intro i j hi hj
    exact hxv i j (by rw [hparts]; omega) hj
  have hzv : Before (z n).val v.val := by
    intro i j hi hj
    exact hxv i j (by rw [hparts]; omega) hj
  have hwv : Before w v.val := by
    intro i j hi hj
    exact hxv i j (by rw [hparts]; omega) hj
  have hav : Before a.val v.val := before_trans_nonzero hxne hax hxv
  have hsw' : Before s w := before_trans_nonzero (rank_ne_zero B.positive (B.span_rank hu)) hsu huw
  let pword := add (add a.val s) (u n).val
  have hpord := before_add_left hau hsu
  have hpR : Rank (k+1) pword := rank_add_right (bounded_add_ordered a.property hsb has) (B.span_rank hu) hpord
  let p : Alphabet (k+1) := ⟨pword,hpR.1⟩
  have hfin : finish p.val≤finish (u n).val := by
    apply finish_le
    intro i hi
    change (a.val.val i+s.val i)+(u n).val.val i≠0 at hi
    by_cases hh : (u n).val.val i≠0
    · exact finish_spec _ i hh
    · have h1 := hpord i (finish (u n).val) (by change a.val.val i+s.val i≠0; omega)
        (finish_attained _ (rank_ne_zero B.positive (B.span_rank hu)))
      omega
  have hmp := hth p hfin
  let tword := add (z n).val w
  have htR : B.Span k tword := top_append hz hwB hzw
  let t := ofSpan htR
  have htv : Before tword v.val := before_add_left hzv hwv
  have ht'R : B.Span k (add tword v.val) := top_append htR (Or.inr hvB) htv
  let t' := ofSpan ht'R
  have hstart : start t.val=start (z n).val := start_add_left (rank_ne_zero hk (B.span_rank hz)) hzw
  have hstart' : start t'.val=start t.val := start_add_left (rank_ne_zero hk (B.span_rank htR)) htv
  have hpz : Before p.val (z n).val := before_add_left (before_add_left haz hsz) huz
  have hpw : Before p.val w := before_add_left (before_add_left haw hsw') huw
  have hpv : Before p.val v.val := before_add_left (before_add_left hav hsv) huv
  have hpt : Before p.val t.val := before_add_right hpz hpw
  have hpt' : Before p.val t'.val := before_add_right hpt hpv
  refine ⟨p,t,t',hpR,htR,ht'R,by rw [hstart]; exact hmp,by rw [hstart',hstart]; exact hmp,?_,?_,?_⟩
  · apply Subtype.ext
    rw [plus_val hax,plus_val hpt]
    change add a.val x.val=add pword tword
    rw [hxEq]
    unfold pword tword
    simp only [add_assoc]
  · apply Subtype.ext
    have h1 : Before (plus a x).val v.val := by rw [plus_val hax]; exact before_add_left hav hxv
    rw [plus_val h1,plus_val hax,plus_val hpt']
    change add (add a.val x.val) v.val=add pword (add tword v.val)
    rw [hxEq]
    unfold pword tword
    simp only [add_assoc]

  · intro ha0
    have hazero : a.val = zero := congrArg Subtype.val ha0
    have hpword : p.val = add s (u n).val := by
      change add (add a.val s) (u n).val = _
      rw [hazero]
      apply Word.ext
      intro i
      change (0 + s.val i) + (u n).val.val i = s.val i + (u n).val.val i; omega
    change B.Span (k+1) p.val
    rw [hpword]
    rcases hs with hs0 | ⟨j,hj,hjk,hsj⟩
    · rw [hs0]
      have he : add zero (u n).val = (u n).val := by
        apply Word.ext
        intro i
        change 0 + (u n).val.val i = (u n).val.val i; omega
      rwa [he]
    · have hsum := B.span_add (B.span_mono hD hsj) hu hsu
      rwa [Nat.max_eq_right hjk] at hsum

theorem padding_decomp (B : BlockSeq (k+1)) (hk : 0<k)
    (m : Alphabet (k+1) → Nat) :
    ∃ D : BlockSeq (k+1), B.Subseq D ∧
    ∀ a x v : Alphabet (k+1), fullSpan D x → lowSpan D v →
      finish x.val<start v.val → (a=zeroWord ∨ finish a.val<start x.val) →
      ∃ p t t' : Alphabet (k+1), Rank (k+1) p.val ∧ topSpan B t ∧ topSpan B t' ∧
        m p<start t.val ∧ m p<start t'.val ∧
        plus a x=plus p t ∧ plus (plus a x) v=plus p t' := by
  obtain ⟨D,hD,hpad⟩ := padding_decomp_with_span B hk m
  refine ⟨D,hD,?_⟩
  intro a x v hx hv hxo ha
  obtain ⟨p,t,t',hp,ht,ht',hm,hm',he,he',_⟩ := hpad a x v hx hv hxo ha
  exact ⟨p,t,t',hp,ht,ht',hm,hm',he,he'⟩

theorem homogeneous_transport (hk : 0<k) (ih : Gowers.Pigeonhole (model k) r)
    (B : BlockSeq (k+1)) (f : Alphabet (k+1) → Fin r) :
    ∃ D i, B.Subseq D ∧ ∀ z, topSpan D z → f z=i := by
  let up (a : Alphabet k) : Alphabet (k+1) :=
    ⟨a.val,fun i => Nat.le_trans (a.property i) (by omega)⟩
  obtain ⟨L,i,hL,hcol⟩ := ih (fun a => f (up a)) (B.down hk)
  change (B.down hk).Subseq L at hL
  obtain ⟨D,hD,he⟩ := B.lift hk L hL
  refine ⟨D,i,hD,?_⟩
  intro z hz
  have hb := (D.span_rank hz).1
  let a : Alphabet k := ⟨z.val,hb⟩
  have hs : L.Span k a.val := by
    rw [← he]
    exact (D.down_span hk k (Nat.le_refl _) _).2 hz
  have hc := hcol a hs
  change f (up a)=i at hc
  have hEq : up a=z := Subtype.ext rfl
  rwa [hEq] at hc

/-- Everything required by Lemmas 9 and 10 is proved from concrete geometry and
the preceding rank's theorem. -/
noncomputable def lowerGeometry (hk : 0<k) (ih : Gowers.Pigeonhole (model k) r) :
    Gowers.LowerGeometry (model (k+1)) r where
  top := topSpan
  top_low := by
    intro b z hz
    exact ⟨k,hk,by omega,hz⟩
  top_mono := fun h hz => BlockSeq.span_mono _ h hz
  late_top := fun b m => late_top_word b hk m
  tail_top := by
    intro b m
    obtain ⟨n,hn⟩ := b.span_eventually_tail (m+1)
    refine ⟨n,?_⟩
    intro z hz ht
    exact hn k z.val hk hz (fun i hi => by
      have h1 := start_spec z.val i hi
      change n<start z.val at ht
      omega)
  low_top_add := by
    intro b v z hv hz h
    obtain ⟨r,hr,hrk,hs⟩ := hv
    have ho : Before v.val z.val := before_of_finish h
    have hsum := span_add_ordered hs hz ho
    change b.Span (max r k) (plus v z).val at hsum
    rw [Nat.max_eq_right (by omega)] at hsum
    refine ⟨hsum,?_⟩
    change start (plus v z).val=start v.val
    rw [plus_val ho,start_add_left (rank_ne_zero hr (b.span_rank hs)) ho]
  prepend := by
    intro b z x hz hx
    have hlate := (model (k+1)).tail_late hx
    have ho : Before z.val x.val := before_of_finish hlate
    have hx' := (model (k+1)).span_mono ((model (k+1)).tail_le b (finish z.val)) hx
    have hsum := span_add_ordered hz hx' ho
    change b.Span (max k (k+1)) (plus z x).val at hsum
    rw [Nat.max_eq_right (by omega)] at hsum
    refine ⟨hsum,?_⟩
    change start (plus z x).val=start z.val
    rw [plus_val ho,start_add_left (rank_ne_zero hk (b.span_rank hz)) ho]
  homogeneous := homogeneous_transport hk ih
  padding := fun b m => padding_decomp b hk m

theorem gowers_induction (n r : Nat) : Gowers.Pigeonhole (model (n+1)) r := by
  induction n with
  | zero =>
    apply Gowers.rank_one
    intro b x hx
    obtain ⟨r,hr,hrk,_⟩ := hx
    omega
  | succ n ih =>
    exact Gowers.step_theorem (model (n+1+1)) (lowerGeometry (by omega) ih)

theorem pigeonhole_positive (k r : Nat) (hk : 0<k) : Gowers.Pigeonhole (model k) r := by
  cases k with
  | zero => omega
  | succ k => exact gowers_induction k r

/-- The actual finite-colour Gowers FIN_k theorem, relative to every
infinite block sequence. No model hypotheses remain. -/
theorem gowers_fin (k r : Nat) (hk : 0<k) (hr : 0<r)
    (c : {x : Word // Rank k x} → Fin r) (B : BlockSeq k) :
    ∃ D : BlockSeq k, B.Subseq D ∧ ∃ j : Fin r,
      ∀ x : {x : Word // Rank k x}, D.Span k x.val → c x=j := by
  classical
  let col (a : Alphabet k) : Fin r :=
    if h : Rank k a.val then c ⟨a.val,h⟩ else ⟨0,hr⟩
  obtain ⟨D,j,hD,hcol⟩ := pigeonhole_positive k r hk col B
  refine ⟨D,hD,j,?_⟩
  intro x hx
  let a : Alphabet k := ⟨x.val,x.property.1⟩
  have ha := hcol a hx
  change col a = j at ha
  simpa [col,a,x.property] using ha

/-- Canonical unit basis; the relative theorem is non-vacuous at every rank. -/
def unitBasis (k : Nat) (hk : 0<k) : BlockSeq k :=
  ⟨singleton k,hk,fun n => singleton_rank k n,
    fun n m h => by
      intro i j hi hj
      change (if i=n then k else 0)≠0 at hi
      change (if j=m then k else 0)≠0 at hj
      have hi' : i=n := by
        by_cases hh : i=n
        · exact hh
        · simp [hh] at hi
      have hj' : j=m := by
        by_cases hh : j=m
        · exact hh
        · simp [hh] at hj
      omega⟩

theorem unit_eval (k : Nat) (hk : 0<k) (a : Word) (ha : Bounded k a) :
    (unitBasis k hk).eval a=a := by
  apply Word.ext
  intro i
  apply (unitBasis k hk).eval_at_max a ha (n := i)
  change (if i=i then k else 0)=k
  simp

theorem unit_span (k : Nat) (hk : 0<k) (a : Word) (ha : Rank k a) :
    (unitBasis k hk).Span k a :=
  ⟨a,ha,Nat.le_refl _,unit_eval k hk a ha.1⟩

/-- Gowers's FIN_k theorem in its ordinary (non-relative) statement. -/
theorem gowers_fin_absolute (k r : Nat) (hk : 0<k) (hr : 0<r)
    (c : {x : Word // Rank k x} → Fin r) :
    ∃ D : BlockSeq k, ∃ j : Fin r,
      ∀ x : {x : Word // Rank k x}, D.Span k x.val → c x=j := by
  obtain ⟨D,_,j,h⟩ := gowers_fin k r hk hr c (unitBasis k hk)
  exact ⟨D,j,h⟩


end Gowers.Concrete
