import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Push

/-! The cokernel of the difference map on a tower of countable groups.
Reachability along finite segments removes the need to choose composites.
The converse uses diagonalization at the stages with strict image drop. -/
namespace CompactExt
variable {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]
variable (r : ∀ i, H (i+1) →+ H i)

def diff (z : ∀ i, H i) (i : ℕ) : H i := z i - r i (z (i+1))

def Reach (a : ∀ i, H i) (n j : ℕ) (x : H n) : Prop :=
  ∃ z : ∀ i, H i, z n = x ∧ ∀ i, n ≤ i → i < j → diff r z i = a i

def ML : Prop := ∀ n, ∃ j ≥ n, ∀ k ≥ j, ∀ x : H n, Reach r 0 n j x → Reach r 0 n k x

variable {r}
theorem reach_mono {n j k : ℕ} {a : ∀ i, H i} {x : H n}
    (h : Reach r a n k x) (hj : j ≤ k) : Reach r a n j x := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨z,hz,fun i hi hik => he i hi (lt_of_lt_of_le hik hj)⟩

theorem reach_nonempty (r : ∀ i, H (i+1) →+ H i) (a : ∀ i, H i) (n j : ℕ) :
    ∃ x : H n, Reach r a n j x := by
  suffices ∀ t i : ℕ, ∃ z : ∀ i, H i, ∀ k, i ≤ k → k < i+t → diff r z k = a k by
    obtain ⟨z,hz⟩ := this j n
    exact ⟨z n,z,rfl,fun k h hl => hz k h (by omega)⟩
  intro t
  induction t with
  | zero => exact fun i => ⟨0, fun k h hl => by omega⟩
  | succ t ih =>
    intro i
    obtain ⟨z,hz⟩ := ih (i+1)
    refine ⟨Function.update z i (a i + r i (z (i+1))), ?_⟩
    intro k hk hlt
    by_cases he : k = i
    · subst k
      simp [diff]
    · unfold diff
      rw [Function.update_of_ne he, Function.update_of_ne (show k+1 ≠ i by omega)]
      exact hz k (by omega) (by omega)

theorem reach_sub {n j : ℕ} {a : ∀ i, H i} {x y : H n}
    (hx : Reach r a n j x) (hy : Reach r a n j y) : Reach r 0 n j (x-y) := by
  obtain ⟨u,hu,heu⟩ := hx
  obtain ⟨v,hv,hev⟩ := hy
  refine ⟨u-v,by simp [hu,hv],fun i h1 h2 => ?_⟩
  have e : diff r (u-v) i = diff r u i - diff r v i := by
    simp only [diff,Pi.sub_apply,map_sub]
    abel
  rw [e,heu i h1 h2,hev i h1 h2,sub_self,Pi.zero_apply]

theorem reach_add {n j : ℕ} {a : ∀ i, H i} {x y : H n}
    (hx : Reach r a n j x) (hy : Reach r 0 n j y) : Reach r a n j (x+y) := by
  obtain ⟨u,hu,heu⟩ := hx
  obtain ⟨v,hv,hev⟩ := hy
  refine ⟨u+v,by simp [hu,hv],fun i h1 h2 => ?_⟩
  have e : diff r (u+v) i = diff r u i + diff r v i := by
    simp only [diff,Pi.add_apply,map_add]
    abel
  rw [e,heu i h1 h2,hev i h1 h2,Pi.zero_apply,add_zero]

theorem affine_stable (hm : ML r) (a : ∀ i, H i) (n : ℕ) :
    ∃ j ≥ n, ∀ k ≥ j, ∀ x : H n, Reach r a n j x → Reach r a n k x := by
  obtain ⟨j,hj,hs⟩ := hm n
  refine ⟨j,hj,fun k hk x hx => ?_⟩
  obtain ⟨y,hy⟩ := reach_nonempty r a n k
  have h := reach_add hy (hs k hk _ (reach_sub hx (reach_mono hy hk)))
  rwa [add_sub_cancel] at h

theorem ml_surj (hm : ML r) : Function.Surjective (diff r) := by
  intro a
  let F (n : ℕ) := {x : H n // ∀ j, Reach r a n j x}
  have hs (n : ℕ) (x : F n) : ∃ y : F (n+1), x.val - r n y.val = a n := by
    obtain ⟨j,hj,h⟩ := affine_stable hm a (n+1)
    obtain ⟨z,hz,hz'⟩ := x.property j
    have e : Reach r a (n+1) j (z (n+1)) := ⟨z,rfl,fun i h1 => hz' i (by omega)⟩
    refine ⟨⟨z (n+1),fun t => reach_mono (h (max t j) (le_max_right _ _) _ e)
        (le_max_left _ _)⟩, ?_⟩
    rw [← hz]
    exact hz' n le_rfl hj
  obtain ⟨j,_,hs0⟩ := affine_stable hm a 0
  obtain ⟨v,hv⟩ := reach_nonempty r a 0 j
  let x0 : F 0 := ⟨v, fun t => reach_mono (hs0 (max t j) (le_max_right _ _) _ hv)
      (le_max_left _ _)⟩
  choose next hnext using hs
  let z : ∀ n, F n := Nat.rec (motive := F) x0 next
  exact ⟨fun i => (z i).val,funext fun i => hnext i (z i)⟩

end CompactExt
