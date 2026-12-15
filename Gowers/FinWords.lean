import Std

/-! Concrete finite-support words. These lemmas check the local algebra
behind the FIN_k geometry, independently of the abstract proof. -/

namespace Gowers.Concrete

/-- A natural-valued function on the naturals with finite support. -/
structure Word where
  val : Nat → Nat
  finite : ∃ n, ∀ i, n ≤ i → val i = 0

@[ext] theorem Word.ext {a b : Word} (h : ∀ i, a.val i = b.val i) : a = b := by
  cases a with
  | mk av af =>
    cases b with
    | mk bv bf =>
      have : av = bv := funext h
      cases this
      rfl

def zero : Word := ⟨fun _ => 0, ⟨0, fun _ _ => rfl⟩⟩

def add (a b : Word) : Word :=
  ⟨fun i => a.val i + b.val i, by
    obtain ⟨m,hm⟩ := a.finite
    obtain ⟨n,hn⟩ := b.finite
    exact ⟨max m n, fun i hi => by rw [hm i (by omega),hn i (by omega)]⟩⟩

def reduce (r : Nat) (a : Word) : Word :=
  ⟨fun i => a.val i - r, by
    obtain ⟨n,hn⟩ := a.finite
    exact ⟨n,fun i hi => by rw [hn i hi]; simp⟩⟩

def Bounded (k : Nat) (a : Word) : Prop := ∀ i, a.val i ≤ k
/-- The maximum coordinate is exactly `k`. -/
def Rank (k : Nat) (a : Word) : Prop := Bounded k a ∧ ∃ i, a.val i = k
def Disjoint (a b : Word) : Prop := ∀ i, a.val i = 0 ∨ b.val i = 0
/-- Every nonzero coordinate of the first word precedes every nonzero coordinate of the second. -/
def Before (a b : Word) : Prop := ∀ i j, a.val i ≠ 0 → b.val j ≠ 0 → i < j

@[simp] theorem zero_add (a : Word) : add zero a = a := by
  apply Word.ext
  intro i
  change 0 + a.val i = a.val i
  omega

@[simp] theorem add_zero (a : Word) : add a zero = a := by
  apply Word.ext
  intro i
  change a.val i + 0 = a.val i
  omega

theorem add_assoc (a b c : Word) : add (add a b) c = add a (add b c) := by
  apply Word.ext
  intro i
  change (a.val i + b.val i) + c.val i = a.val i + (b.val i + c.val i)
  omega

theorem before_disjoint {a b : Word} (h : Before a b) : Disjoint a b := by
  intro i
  by_cases ha : a.val i = 0
  · exact Or.inl ha
  · by_cases hb : b.val i = 0
    · exact Or.inr hb
    · have := h i i ha hb
      omega

theorem reduce_comp (a : Word) (r s : Nat) :
    reduce r (reduce s a) = reduce (r+s) a := by
  apply Word.ext
  intro i
  change a.val i - s - r = a.val i - (r+s)
  omega

theorem reduce_add {a b : Word} (h : Disjoint a b) (r : Nat) :
    reduce r (add a b) = add (reduce r a) (reduce r b) := by
  apply Word.ext
  intro i
  change a.val i + b.val i - r = (a.val i-r)+(b.val i-r)
  rcases h i with ha | hb <;> omega

theorem rank_reduce {a : Word} {k : Nat} (ha : Rank k a) (r : Nat) :
    Rank (k-r) (reduce r a) := by
  refine ⟨?_,?_⟩
  · intro i
    change a.val i-r ≤ k-r
    have := ha.1 i
    omega
  · obtain ⟨i,hi⟩ := ha.2
    exact ⟨i,by change a.val i-r = k-r; rw [hi]⟩

theorem rank_add {a b : Word} {k l : Nat} (ha : Rank k a) (hb : Rank l b)
    (hd : Disjoint a b) : Rank (max k l) (add a b) := by
  refine ⟨?_,?_⟩
  · intro i
    change a.val i+b.val i ≤ max k l
    have h1 := ha.1 i
    have h2 := hb.1 i
    rcases hd i with h | h <;> omega
  · by_cases h : k ≤ l
    · obtain ⟨i,hi⟩ := hb.2
      refine ⟨i,?_⟩
      change a.val i+b.val i = max k l
      have h1 := ha.1 i
      rcases hd i with h0 | h0 <;> omega
    · obtain ⟨i,hi⟩ := ha.2
      refine ⟨i,?_⟩
      change a.val i+b.val i = max k l
      have h2 := hb.1 i
      rcases hd i with h0 | h0 <;> omega

theorem max_coordinate_survives {a : Word} {k r i : Nat}
    (h : a.val i = k) (hr : r < k) : (reduce r a).val i ≠ 0 := by
  change a.val i-r ≠ 0
  omega

theorem reduce_before {a b : Word} (h : Before a b) (r s : Nat) :
    Before (reduce r a) (reduce s b) := by
  intro i j hi hj
  change a.val i-r ≠ 0 at hi
  change b.val j-s ≠ 0 at hj
  exact h i j (by omega) (by omega)

def singleton (k j : Nat) : Word :=
  ⟨fun i => if i=j then k else 0, ⟨j+1, by
    intro i hi
    have hne : i ≠ j := by omega
    simp [hne]⟩⟩

theorem singleton_rank (k j : Nat) : Rank k (singleton k j) := by
  constructor
  · intro i
    change (if i=j then k else 0) ≤ k
    split <;> omega
  · exact ⟨j,by simp [singleton]⟩

end Gowers.Concrete
