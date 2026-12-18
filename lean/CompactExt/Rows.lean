import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Choose

/-! A discrete column of a convergent row is coded by a point of A.
The terminal finite-support condition is the case of constant limit zero. -/
namespace CompactExt

variable {K A V : Type*} [TopologicalSpace K] [TopologicalSpace A]

/-- Compactness supplies a single cutoff for all points of K. -/
theorem row_uniform [CompactSpace K] [DiscreteTopology A]
    (u : A → ℕ → V) (l : A → V) (eventual : ∀ a, ∃ N, ∀ i ≥ N, u a i = l a)
    {f : K → A} (hf : Continuous f) :
    ∃ N, ∀ i ≥ N, (fun x => u (f x) i) = (fun x => l (f x)) := by
  choose cutoff h using eventual
  obtain ⟨N, hN⟩ := ((isCompact_range hf).finite_of_discrete.image cutoff).bddAbove
  refine ⟨N, fun i hi => funext fun x => h (f x) i (le_trans ?_ hi)⟩
  exact hN ⟨f x, ⟨x, rfl⟩, rfl⟩

/-- Finite dependence on discrete coordinates gives continuity
into an arbitrary topology on the row space. -/
theorem finite_dependence {W : Type*} [TopologicalSpace W] [DiscreteTopology W]
    {g : K → W} (hg : Continuous g) {f : K → A}
    (dep : ∀ x y, g x = g y → f x = f y) : Continuous f := by
  rw [continuous_def]
  intro s _
  have eq : f ⁻¹' s = g ⁻¹' (g '' (f ⁻¹' s)) := by
    ext x
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, h⟩
      change f y ∈ s at hy
      change f x ∈ s
      rw [← dep y x h]
      exact hy
  rw [eq]
  exact (isOpen_discrete _).preimage hg

theorem row_continuous [TopologicalSpace V] [DiscreteTopology V] (u : A → ℕ → V)
    (hu : Function.Injective u) {f : K → A}
    (h : ∀ i, Continuous fun x => u (f x) i)
    (N : ℕ) (tail : ∀ x, ∀ i ≥ N, u (f x) i = u (f x) N) :
    Continuous f := by
  let front (x : K) (i : Fin (N+1)) := u (f x) i
  have hp : Continuous front := continuous_pi (fun i => h i)
  apply finite_dependence hp
  intro x y hxy
  apply hu
  funext i
  by_cases hi : i < N+1
  · exact congrFun hxy ⟨i,hi⟩
  · have hn : N ≤ i := le_trans (Nat.le_succ _) (Nat.le_of_not_lt hi)
    rw [tail x i hn, tail y i hn]
    exact congrFun hxy ⟨N,Nat.lt_succ_self _⟩

end CompactExt
