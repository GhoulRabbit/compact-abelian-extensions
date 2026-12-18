import CompactExt.Null
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Basic

/-! The cyclic retract argument in the profinite test theorem. -/
namespace CompactExt
variable {G : Type*} [AddCommGroup G] {U : ℕ → AddSubgroup G}
variable {orders : ℕ → Prop}

/-- Every desired order divides an order of a cyclic retract. -/
def Cofinal (orders : ℕ → Prop) : Prop :=
  ∀ m : ℕ, 0 < m → ∃ M : ℕ, orders M ∧ 0 < M ∧ m ∣ M

/-- The same level k works for all retract orders M. -/
def Stable (orders : ℕ → Prop) (U : ℕ → AddSubgroup G) : Prop :=
  ∀ n, ∃ k, ∀ M : ℕ, orders M → 0 < M → ∀ y : G, M • y ∈ U k →
    ∃ z : G, M • z = 0 ∧ y - z ∈ U n

theorem all_of_retracts (hc : Cofinal orders)
    (hd : ∀ M : ℕ, orders M → 0 < M → ∀ x : G, ∃ y : G, M • y = x) :
    AllRoots G := by
  intro m hm x
  obtain ⟨M, hM, hp, hdiv⟩ := hc m hm
  obtain ⟨y, hy⟩ := hd M hM hp x
  obtain ⟨q, rfl⟩ := hdiv
  exact ⟨q • y, by rw [smul_smul, hy]⟩

theorem small_of_stable (hc : Cofinal orders) (ha : AllRoots G)
    (hs : Stable orders U) : SmallRoots U := by
  intro n
  obtain ⟨k, hk⟩ := hs n
  refine ⟨k, ?_⟩
  intro x hx m hm
  obtain ⟨M, hM, hp, hdiv⟩ := hc m hm
  obtain ⟨y, hy⟩ := ha M hp x
  obtain ⟨z, hz, hw⟩ := hk M hM hp y (hy.symm ▸ hx)
  obtain ⟨q, rfl⟩ := hdiv
  refine ⟨q • (y-z), (U n).nsmul_mem hw q, ?_⟩
  rw [smul_smul, smul_sub, hy, hz, sub_zero]

theorem stable_of_small (hs : SmallRoots U) : Stable orders U := by
  intro n
  obtain ⟨k, hk⟩ := hs n
  refine ⟨k, ?_⟩
  intro M _ hp y hy
  obtain ⟨v, hv, he⟩ := hk _ hy M hp
  exact ⟨y - v, by rw [smul_sub, he, sub_self], by simpa using hv⟩

theorem null_lifting_criterion (ant : Antitone U) (h0 : ∀ x, x ∈ U 0)
    (hc : Cofinal orders) :
    LiftNull U ↔ AllRoots G ∧ Stable orders U := by
  rw [lift_iff ant h0]
  exact ⟨fun h => ⟨h.1, stable_of_small h.2⟩,
    fun h => ⟨h.1, small_of_stable hc h.1 h.2⟩⟩

end CompactExt
