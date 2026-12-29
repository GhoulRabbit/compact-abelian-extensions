import CompactExt.Tower
import CompactExt.Comparison
import Mathlib.Data.Nat.Init

/-! Lifting a stable image to a coherent element. -/
namespace CompactExt
variable {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]
variable {r : ∀ i, H (i+1) →+ H i}

theorem extend_below (n : ℕ) (z : ∀ i, H i) (h : ∀ i ≥ n, r i (z (i+1)) = z i) :
    ∃ v, Coherent r v ∧ ∀ i ≥ n, v i = z i := by
  induction n generalizing z with
  | zero => exact ⟨z,fun i => h i (Nat.zero_le i), fun _ _ => rfl⟩
  | succ n ih =>
    let w := Function.update z n (r n (z (n+1)))
    have eq (i : ℕ) (hi : n < i) : w i = z i :=
      Function.update_of_ne (ne_of_gt hi) _ _
    have hw (i : ℕ) (hi : n ≤ i) : r i (w (i+1)) = w i := by
      rw [eq (i+1) (by omega)]
      by_cases he : i = n
      · subst i
        exact (Function.update_self n _ z).symm
      · rw [eq i (by omega),h i (by omega)]
    obtain ⟨v,hv,ev⟩ := ih w hw
    exact ⟨v,hv,fun i hi => (ev i (by omega)).trans (eq i hi)⟩

/-- A single finite cutoff suffices for every element at the given level. -/
theorem lift_stable (hm : ML r) (n : ℕ) :
    ∃ j ≥ n, ∀ x : H n, Reach r 0 n j x ↔ ∃ v, Coherent r v ∧ v n = x := by
  obtain ⟨j,hj,hs⟩ := hm n
  let F (i : ℕ) := {x : H i // ∀ k, Reach r 0 i k x}
  have step (i : ℕ) (x : F i) : ∃ y : F (i+1), r i y.val = x.val := by
    obtain ⟨k,hk,h⟩ := hm (i+1)
    obtain ⟨z,hz,hz'⟩ := x.property k
    have e : Reach r 0 (i+1) k (z (i+1)) := ⟨z,rfl,fun t h1 => hz' t (by omega)⟩
    refine ⟨⟨z (i+1),fun t => reach_mono (h (max t k) (le_max_right _ _) _ e)
        (le_max_left _ _)⟩, ?_⟩
    exact (sub_eq_zero.mp (hz' i le_rfl hk)).symm.trans hz
  choose next hnext using step
  refine ⟨j,hj,fun x => ?_⟩
  constructor
  · intro h
    let u : F n := ⟨x,fun k => reach_mono (hs (max k j) (le_max_right _ _) x h)
      (le_max_left _ _)⟩
    let v (i : ℕ) (hi : n ≤ i) : F i :=
      Nat.leRec (motive := fun i _ => F i) u (fun ⦃k⦄ _ => next k) hi
    let w : ∀ i, H i := fun i => if hi : n ≤ i then (v i hi).val else 0
    have hw (i : ℕ) (hi : n ≤ i) : r i (w (i+1)) = w i := by
      unfold w v
      rw [dite_eq_left (show n ≤ i+1 by omega), dite_eq_left hi, Nat.leRec_succ _ _ hi]
      exact hnext i _
    obtain ⟨z,hz,hv⟩ := extend_below n w hw
    refine ⟨z,hz,?_⟩
    rw [hv n le_rfl]
    unfold w v
    rw [dite_eq_left (le_refl n),Nat.leRec_self]
  · rintro ⟨v,hv,hn⟩
    refine ⟨v,hn,fun i _ _ => ?_⟩
    simp [diff,hv i]

end CompactExt
