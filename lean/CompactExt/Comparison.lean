import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Choose

/-! Passage to the inverse limit of the comparison sequence. -/
namespace CompactExt
variable {A B C : ℕ → Type*}
  [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)] [∀ n, AddCommGroup (C n)]

def Coherent (r : ∀ n, A (n+1) →+ A n) (x : ∀ n, A n) : Prop :=
  ∀ n, r n (x (n+1)) = x n

variable (ra : ∀ n, A (n+1) →+ A n) (rb : ∀ n, B (n+1) →+ B n)
  (rc : ∀ n, C (n+1) →+ C n) (f : ∀ n, A n →+ B n) (g : ∀ n, B n →+ C n)

/-- Uniqueness on the left forces compatibility of the corrections. -/
theorem kernel_limit
    (hf : ∀ n, Function.Injective (f n))
    (sq : ∀ n x, rb n (f (n+1) x) = f n (ra n x))
    (ex : ∀ n y, g n y = 0 ↔ ∃ x, f n x = y)
    (y : ∀ n, B n) (hy : Coherent rb y) :
    (∀ n, g n (y n) = 0) ↔ ∃ x, Coherent ra x ∧ ∀ n, f n (x n) = y n := by
  constructor
  · intro h
    choose x hx using fun n => (ex n _).mp (h n)
    refine ⟨x, fun n => hf n ?_, hx⟩
    rw [← sq, hx, hy n, hx]
  · rintro ⟨x, _, hx⟩ n
    exact (ex n _).mpr ⟨x n, hx n⟩

/-- A one-step lift in the fiber over a fixed compatible family. -/
theorem comparison_step (sur : ∀ n, Function.Surjective (ra n))
    (sq : ∀ n x, rb n (f (n+1) x) = f n (ra n x))
    (tr : ∀ n y, rc n (g (n+1) y) = g n (rb n y))
    (ex : ∀ n y, g n y = 0 ↔ ∃ x, f n x = y)
    (sg : ∀ n, Function.Surjective (g n))
    (z : ∀ n, C n) (hz : Coherent rc z) (n : ℕ)
    (u : {b : B n // g n b = z n}) :
    ∃ v : {b : B (n+1) // g (n+1) b = z (n+1)}, rb n v.val = u.val := by
  obtain ⟨b, hb⟩ := sg (n+1) (z (n+1))
  have h : g n (rb n b - u.val) = 0 := by
    rw [map_sub, ← tr, hb, hz n, u.property, sub_self]
  obtain ⟨a, ha⟩ := (ex n _).mp h
  obtain ⟨a', ha'⟩ := sur n a
  have h0 := (ex (n+1) (f (n+1) a')).mpr ⟨a', rfl⟩
  refine ⟨⟨b - f (n+1) a', by rw [map_sub, h0, sub_zero, hb]⟩, ?_⟩
  change rb n (b - f (n+1) a') = u.val
  rw [map_sub, sq, ha', ha, sub_sub_cancel]

theorem comparison_surjective (sur : ∀ n, Function.Surjective (ra n))
    (sq : ∀ n x, rb n (f (n+1) x) = f n (ra n x))
    (tr : ∀ n y, rc n (g (n+1) y) = g n (rb n y))
    (ex : ∀ n y, g n y = 0 ↔ ∃ x, f n x = y)
    (sg : ∀ n, Function.Surjective (g n))
    (z : ∀ n, C n) (hz : Coherent rc z) :
    ∃ y, Coherent rb y ∧ ∀ n, g n (y n) = z n := by
  let F (n : ℕ) := {b : B n // g n b = z n}
  obtain ⟨b, hb⟩ := sg 0 (z 0)
  have hs : ∀ n, ∀ u : F n, ∃ v : F (n+1), rb n v.val = u.val :=
    comparison_step ra rb rc f g sur sq tr ex sg z hz
  choose step hstep using hs
  let s : ∀ n, F n := Nat.rec (motive := F) ⟨b,hb⟩ step
  exact ⟨fun n => (s n).val, fun n => hstep n (s n), fun n => (s n).property⟩

end CompactExt
