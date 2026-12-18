import CompactExt.Null
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.Abel

/-! The p-adic character presentation and its localization test. -/
namespace CompactExt
variable {G : Type*} [AddCommGroup G] {U : ℕ → AddSubgroup G}

def numer (p : ℕ) (x : ℕ → G) : ℕ → G
  | 0 => 0
  | n+1 => p • numer p x n + x n

def remainder (p : ℕ) (x : ℕ → G) (g : G) (n : ℕ) :=
  p^n • g - numer p x n

def Relation (p : ℕ) (x y : ℕ → G) :=
  ∀ i, p • y i - y (i+1) = x i

theorem remainder_step (p : ℕ) (x : ℕ → G) (g : G) (n : ℕ) :
    remainder p x g (n+1) = p • remainder p x g n - x n := by
  unfold remainder
  rw [numer, pow_succ', mul_smul, smul_sub]
  abel

theorem relation_iff (p : ℕ) (x y : ℕ → G) :
    Relation p x y ↔ ∀ n, y n = remainder p x (y 0) n := by
  constructor
  · intro h n
    induction n with
    | zero => simp [remainder, numer]
    | succ n ih =>
      rw [remainder_step, ← ih, ← h n]
      abel
  · intro h n
    rw [h (n+1), h n, remainder_step]
    abel

/-- Past a levelwise support bound, the numerators simply scale modulo V. -/
theorem tail_scale (p : ℕ) (x : ℕ → G) (g : G) (V : AddSubgroup G) (N : ℕ)
    (hN : ∀ i ≥ N, x i ∈ V) (k : ℕ) :
    remainder p x g (N+k) - p^k • remainder p x g N ∈ V := by
  induction k with
  | zero => simpa using V.zero_mem
  | succ k ih =>
    rw [← Nat.add_assoc, remainder_step, pow_succ', mul_smul]
    have h := V.sub_mem (V.nsmul_mem ih p) (hN (N+k) (Nat.le_add_right _ _))
    rw [smul_sub] at h
    convert h using 1
    abel

/-- Equality to g after localization is tested after clearing denominators
and allowing an extra p-power at each finite quotient. -/
def LocalEq (p : ℕ) (U : ℕ → AddSubgroup G) (x : ℕ → G) (g : G) :=
  ∀ j, ∃ N : ℕ, (∀ i ≥ N, x i ∈ U j) ∧ ∃ k : ℕ, p^k • remainder p x g N ∈ U j

theorem local_iff_null (p : ℕ) {x : ℕ → G} (hx : Null U x) (g : G) :
    LocalEq p U x g ↔ Null U (remainder p x g) := by
  constructor
  · intro h j
    obtain ⟨N, hxN, k, hk⟩ := h j
    have hNK : remainder p x g (N+k) ∈ U j := by
      simpa using (U j).add_mem (tail_scale p x g (U j) N hxN k) hk
    refine ⟨N+k, fun i hi => ?_⟩
    have ht := tail_scale p x g (U j) (N+k)
      (fun l hl => hxN l (le_trans (Nat.le_add_right _ _) hl)) (i-(N+k))
    rw [Nat.add_sub_of_le hi] at ht
    simpa using (U j).add_mem ht ((U j).nsmul_mem hNK (p^(i-(N+k))))
  · intro h j
    obtain ⟨M, hM⟩ := hx j
    obtain ⟨N, hN⟩ := h j
    exact ⟨max M N, fun i hi => hM i (le_trans (le_max_left _ _) hi),
      0, by simpa using hN (max M N) (le_max_right _ _)⟩

theorem localization_test (p : ℕ) {x : ℕ → G} (hx : Null U x) :
    (∃ y, Null U y ∧ Relation p x y) ↔ ∃ g, LocalEq p U x g := by
  constructor
  · rintro ⟨y, hy, h⟩
    have eq : y = remainder p x (y 0) := funext ((relation_iff p x y).mp h)
    exact ⟨y 0, (local_iff_null p hx _).mpr (eq ▸ hy)⟩
  · rintro ⟨g, hg⟩
    refine ⟨remainder p x g, (local_iff_null p hx g).mp hg, fun i => ?_⟩
    rw [remainder_step]
    abel

end CompactExt
