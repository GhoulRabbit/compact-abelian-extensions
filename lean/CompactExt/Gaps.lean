import CompactExt.Heights
import Mathlib.Tactic.Abel

/-! Cyclic summands and the finite intervals missing from their orders. -/
namespace CompactExt
variable {D : Type*} [AddCommGroup D]

/-- The index k denotes order p^(k+1). -/
def SummandWitness (D : Type*) [AddCommGroup D] (p k : ℕ) : Prop :=
  ∃ x : D, p^(k+1) • x = 0 ∧ GapAt p k x

theorem step_iff_no_witness (p k : ℕ) :
    (∀ x : D, p^(k+1) • x = 0 → ∃ y z : D,
       p^(k+2) • y = 0 ∧ p^k • z = 0 ∧ x = p • y + z) ↔ ¬ SummandWitness D p k := by
  constructor
  · rintro h ⟨x,hx,hw⟩
    obtain ⟨y,z,_,hz,h⟩ := h x hx
    apply hw
    exact ⟨y, by rw [h, smul_add, hz, add_zero, smul_smul, pow_succ p k]⟩
  · intro h x hx
    have h' : ∃ y : D, p^(k+1) • y = p^k • x := by
      by_contra hn
      exact h ⟨x,hx,hn⟩
    obtain ⟨y,hy⟩ := h'
    refine ⟨y, x - p • y, ?_, ?_, by abel⟩
    · rw [show k+2 = 1+(k+1) by omega, pow_add, pow_one, mul_smul, hy,
          smul_smul, ← pow_succ', hx]
    · rw [smul_sub, smul_smul, ← pow_succ, hy, sub_self]

theorem gap_step (p r s : ℕ) (hrs : r ≤ s)
    (h : ∀ j : ℕ, r ≤ j → j < s → ¬ SummandWitness D p j)
    (x : D) (hx : p^s • x = 0) :
    ∃ y z : D, p^(s+1) • y = 0 ∧ p^r • z = 0 ∧ x = p • y + z := by
  induction s, hrs using Nat.le_induction generalizing x with
  | base => exact ⟨0,x,smul_zero _,hx, by rw [smul_zero,zero_add]⟩
  | succ s hrs ih =>
    obtain ⟨u,v,hu,hv,hx'⟩ :=
      (step_iff_no_witness p s).mpr (h s hrs (Nat.lt_succ_self s)) x hx
    obtain ⟨w,z,hw,hz,hv'⟩ := ih (fun j h1 h2 => h j h1 (by omega)) v hv
    refine ⟨u+w,z,?_,hz,?_⟩
    · rw [smul_add, hu, zero_add, pow_succ', mul_smul, hw, smul_zero]
    · rw [hx',hv',smul_add,add_assoc]

/-- Between consecutive summand orders, characters split into one
liftable summand and a remainder at the previous order. -/
theorem missing_interval (p r s t : ℕ) (hrs : r ≤ s) (hst : s ≤ t)
    (h : ∀ j : ℕ, r ≤ j → j < t → ¬ SummandWitness D p j)
    (x : D) (hx : p^s • x = 0) :
    ∃ y z : D, p^t • y = 0 ∧ p^r • z = 0 ∧ x = p^(t-s) • y + z := by
  induction t, hst using Nat.le_induction with
  | base => exact ⟨x,0,hx,smul_zero _, by simp⟩
  | succ t hst ih =>
    obtain ⟨y,z,hy,hz,hxy⟩ := ih (fun j h1 h2 => h j h1 (by omega))
    obtain ⟨u,v,hu,hv,hy'⟩ := gap_step p r t (le_trans hrs hst)
      (fun j h1 h2 => h j h1 (by omega)) y hy
    refine ⟨u,p^(t-s) • v+z,hu,?_,?_⟩
    · rw [smul_add, smul_comm, hv, hz, smul_zero, zero_add]
    · rw [hxy,hy',smul_add,smul_smul,← pow_succ,
          show t+1-s=t-s+1 by omega,add_assoc]

end CompactExt
