import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Abel

/-! The least-order witness and stabilization in the converse test. -/
namespace CompactExt
variable {D : Type*} [AddCommGroup D]

def GapAt (p k : ℕ) (x : D) :=
  ¬ ∃ y : D, p^(k+1) • y = p^k • x

theorem gap_sub (p k : ℕ) {x : D} (h : GapAt p k x) (b : D) :
    GapAt p k (x - p • b) := by
  rintro ⟨y, hy⟩
  apply h
  refine ⟨y + b, ?_⟩
  rw [smul_add, hy, smul_sub, smul_smul, pow_succ]
  abel

/-- The image of a minimum-order witness has full order already in
the corresponding bounded quotient. -/
theorem minimal_order (p k : ℕ) (hp : ∀ x : D, ∃ n : ℕ, p^n • x = 0)
    (jump : ∃ x : D, GapAt p k x) :
    ∃ j : ℕ, k ≤ j ∧ ∃ x : D, p^(j+1) • x = 0 ∧ GapAt p j x := by
  classical
  let P (n : ℕ) := ∃ x : D, p^n • x = 0 ∧ GapAt p k x
  have ex : ∃ n, P n := by
    obtain ⟨x, hx⟩ := jump
    obtain ⟨n, hn⟩ := hp x
    exact ⟨n, x, hn, hx⟩
  have hs := Nat.find_spec ex
  have hmin := fun {m : ℕ} (hm : m < Nat.find ex) => Nat.find_min ex hm
  generalize Nat.find ex = n at hs hmin
  obtain ⟨x, hx, hxk⟩ := hs
  have hlt : k < n := by
    by_contra h
    have hn : n ≤ k := Nat.le_of_not_lt h
    apply hxk
    refine ⟨0, ?_⟩
    rw [smul_zero, ← Nat.pow_sub_mul_pow p hn, mul_smul, hx, smul_zero]
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero k hlt)
  | succ j =>
    refine ⟨j, Nat.le_of_lt_succ hlt, x, hx, ?_⟩
    rintro ⟨b, hb⟩
    apply hmin (Nat.lt_succ_self j)
    refine ⟨x - p • b, ?_, gap_sub p k hxk b⟩
    rw [smul_sub, smul_smul, ← pow_succ, hb, sub_self]

/-- Divisibility at one depth stabilizes all subsequent images. -/
theorem stable_power (p e : ℕ)
    (hs : ∀ x : D, ∃ y : D, p^(e+1) • y = p^e • x) (n : ℕ) (x : D) :
    ∃ y : D, p^(e+n) • y = p^e • x := by
  induction n with
  | zero => exact ⟨x, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨z, hz⟩ := hs y
    refine ⟨z, ?_⟩
    calc
      _ = p^n • p^(e+1) • z := by
        rw [smul_smul, ← pow_add, Nat.add_comm n (e+1), Nat.add_right_comm e 1 n, Nat.add_assoc]
      _ = p^n • p^e • y := by rw [hz]
      _ = p^e • x := by rw [smul_smul, ← pow_add, Nat.add_comm n e, hy]

end CompactExt
