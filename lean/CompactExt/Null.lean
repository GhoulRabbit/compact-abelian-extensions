import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

/-! Divisibility with one neighborhood working for every root order. -/
namespace CompactExt
variable {G : Type*} [AddCommGroup G]

def Null (U : ℕ → AddSubgroup G) (x : ℕ → G) : Prop :=
  ∀ n, ∃ N, ∀ i ≥ N, x i ∈ U n

def AllRoots (G : Type*) [AddCommGroup G] : Prop :=
  ∀ (m : ℕ), 0 < m → ∀ x : G, ∃ y : G, m • y = x

def SmallRoots (U : ℕ → AddSubgroup G) : Prop :=
  ∀ n, ∃ k, ∀ x ∈ U k, ∀ m : ℕ, 0 < m → ∃ y ∈ U n, m • y = x

def LiftNull (U : ℕ → AddSubgroup G) : Prop :=
  ∀ x, Null U x → ∀ m : ℕ → ℕ, (∀ i, 0 < m i) →
    ∃ y, Null U y ∧ ∀ i, m i • y i = x i

variable {U : ℕ → AddSubgroup G}

/-- Choose the deepest available root through depth i at the i-th step. -/
theorem lift_from_small (ant : Antitone U) (h0 : ∀ x, x ∈ U 0)
    (ha : AllRoots G) (hs : SmallRoots U) : LiftNull U := by
  classical
  intro x hx m hm
  let P (i n : ℕ) := ∃ y ∈ U n, m i • y = x i
  let depth (i : ℕ) := Nat.findGreatest (P i) i
  have hd (i : ℕ) : P i (depth i) := by
    obtain ⟨y, hy⟩ := ha (m i) (hm i) (x i)
    exact Nat.findGreatest_spec (Nat.zero_le i) ⟨y, h0 y, hy⟩
  have hex (i : ℕ) : ∃ y ∈ U (depth i), m i • y = x i := hd i
  choose y hy he using hex
  refine ⟨y, ?_, he⟩
  intro n
  obtain ⟨k, hk⟩ := hs n
  obtain ⟨N, hN⟩ := hx k
  refine ⟨max N n, fun i hi => ?_⟩
  have hi' : P i n := hk (x i) (hN i (le_trans (le_max_left _ _) hi)) (m i) (hm i)
  have hn : n ≤ depth i := Nat.le_findGreatest (le_trans (le_max_right _ _) hi) hi'
  exact ant hn (hy i)

/-- A failure for one fixed neighborhood yields a diagonal counterexample. -/
theorem small_from_lift (ant : Antitone U) (hl : LiftNull U) : SmallRoots U := by
  classical
  intro n
  by_contra h
  push_neg at h
  choose x hx m hm hbad using h
  have hn : Null U x := fun k => ⟨k, fun i hi => ant hi (hx i)⟩
  obtain ⟨y, hy, he⟩ := hl x hn m hm
  obtain ⟨N, hN⟩ := hy n
  exact hbad N (y N) (hN N le_rfl) (he N)

theorem all_from_lift (hl : LiftNull U) : AllRoots G := by
  intro m hm x
  let v : ℕ → G := fun i => if i = 0 then x else 0
  have hv : Null U v := by
    intro n
    refine ⟨1, fun i hi => ?_⟩
    simpa [v, Nat.ne_of_gt hi] using (U n).zero_mem
  obtain ⟨y, _, h⟩ := hl v hv (fun _ => m) (fun _ => hm)
  exact ⟨y 0, by simpa [v] using h 0⟩

theorem lift_iff (ant : Antitone U) (h0 : ∀ x, x ∈ U 0) :
    LiftNull U ↔ AllRoots G ∧ SmallRoots U :=
  ⟨fun h => ⟨all_from_lift h, small_from_lift ant h⟩,
   fun h => lift_from_small ant h0 h.1 h.2⟩

end CompactExt
