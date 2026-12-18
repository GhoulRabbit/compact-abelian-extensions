import CompactExt.Tower
import Mathlib.Order.Monotone.Basic

/-! A diagonal obstruction to surjectivity, using only countability of
the level at which stabilization fails. -/
namespace CompactExt
variable {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]
variable (r : ∀ i, H (i+1) →+ H i)

def DropAt (n j : ℕ) : Prop :=
  ∃ x : H n, Reach r 0 n j x ∧ ¬ Reach r 0 n (j+1) x

variable {r}

theorem drops_unbounded (h : ¬ ML r) :
    ∃ n, ∀ t, ∃ j ≥ t, DropAt r n j := by
  unfold ML at h
  push_neg at h
  obtain ⟨n,hn⟩ := h
  refine ⟨n,fun t => ?_⟩
  by_contra he
  push_neg at he
  obtain ⟨j,hj,x,hx,hx'⟩ := hn (max t n) (le_max_right _ _)
  apply hx'
  clear hx'
  induction j, hj using Nat.le_induction with
  | base => exact hx
  | succ i hi ih =>
    by_contra hh
    exact he i (le_trans (le_max_left _ _) hi) ⟨x,ih,hh⟩

/-- At a strict drop one new right-hand-side coordinate excludes any
prescribed value of the variable at level n, regardless of the prefix. -/
theorem exclude_value {n j : ℕ} (h : DropAt r n j) (a : ∀ i, H i) (x : H n) :
    ∃ b : H j, ¬ Reach r (Function.update a j b) n (j+1) x := by
  obtain ⟨y,⟨w,hw,hwe⟩,hn⟩ := h
  by_contra hall
  push_neg at hall
  obtain ⟨u,hu,hue⟩ := hall (diff r w j)
  obtain ⟨v,hv,hve⟩ := hall 0
  apply hn
  refine ⟨w-(u-v),by simp [hw,hu,hv],fun i hi hij => ?_⟩
  have e : diff r (w-(u-v)) i = diff r w i - (diff r u i - diff r v i) := by
    simp only [diff,Pi.sub_apply,map_sub]
    abel
  rw [e,hue i hi hij,hve i hi hij]
  by_cases eq : i = j
  · subst i
    simp
  · rw [Function.update_of_ne eq, Function.update_of_ne eq,sub_self,sub_zero]
    exact hwe i hi (by omega)

theorem diagonal_avoids {n : ℕ} (goal : ℕ → H n) :
    ∃ a : ∀ i, H i, ∀ j, DropAt r n j → ¬ Reach r a n (j+1) (goal j) := by
  have hc (j : ℕ) (a : ∀ i, H i) :
      ∃ b : H j, DropAt r n j → ¬ Reach r (Function.update a j b) n (j+1) (goal j) := by
    by_cases hd : DropAt r n j
    · obtain ⟨b,hb⟩ := exclude_value hd a (goal j)
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0,fun h => (hd h).elim⟩
  choose b hb using hc
  let front : ℕ → (∀ i, H i) :=
    Nat.rec (motive := fun _ => ∀ i, H i) 0 fun j a => Function.update a j (b j a)
  let a : ∀ i, H i := fun i => front (i+1) i
  have freeze (i k : ℕ) (hi : i+1 ≤ k) : front k i = a i := by
    induction k, hi using Nat.le_induction with
    | base => rfl
    | succ k ih e =>
      change Function.update (front k) k _ i = _
      rw [Function.update_of_ne (show i ≠ k by omega)]
      exact e
  refine ⟨a,fun j hd hj => hb j (front j) hd ?_⟩
  change Reach r (front (j+1)) n (j+1) (goal j)
  obtain ⟨z,hz,he⟩ := hj
  exact ⟨z,hz,fun i hi hij => (he i hi hij).trans (freeze i (j+1) hij).symm⟩

theorem surj_ml [∀ i, Countable (H i)] (hs : Function.Surjective (diff r)) : ML r := by
  classical
  by_contra h
  obtain ⟨n,hn⟩ := drops_unbounded h
  choose pick hge hd using hn
  let f : ℕ → ℕ := Nat.rec (pick 0) (fun _ j => pick (j+1))
  have hf : StrictMono f := strictMono_nat_of_lt_succ fun i => hge (f i + 1)
  have hdrop (i : ℕ) : DropAt r n (f i) := by
    cases i with
    | zero => exact hd 0
    | succ i => exact hd (f i + 1)
  obtain ⟨e,he⟩ := exists_surjective_nat (H n)
  let goal := fun j => e (Function.invFun f j)
  obtain ⟨a,ha⟩ := diagonal_avoids (r := r) goal
  obtain ⟨z,hz⟩ := hs a
  obtain ⟨i,hi⟩ := he (z n)
  apply ha (f i) (hdrop i)
  have eq : goal (f i) = z n := by
    unfold goal
    rw [Function.leftInverse_invFun hf.injective i,hi]
  exact ⟨z,eq.symm,fun j _ _ => congrFun hz j⟩

theorem diff_surj_iff_ml [∀ i, Countable (H i)] :
    Function.Surjective (diff r) ↔ ML r :=
  ⟨surj_ml,ml_surj⟩

end CompactExt
