import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel

/-! The algebraic comparison of the two presentations at one level. -/
namespace CompactExt
variable {Y X C Z : Type*} [AddCommGroup Y] [AddCommGroup X] [AddCommGroup C] [AddCommGroup Z]
  (d : Y →+ X) (b : Y →+ C) (c : X →+ Z) (δ : C →+ Z)

/-- When the carry class of x vanishes, any given primitive can be
matched by adding a relation whose carry is zero. -/
theorem comparison_kernel
    (sq : ∀ y, c (d y) = δ (b y))
    (lift : ∀ f, δ f = 0 → ∃ y, d y = 0 ∧ b y = f)
    (detect : ∀ x f, c x = δ f → ∃ y, d y = x)
    (x : X) (f : C) :
    c x + δ f = 0 ↔ ∃ y, d y = x ∧ -(b y) = f := by
  constructor
  · intro h
    have h1 : c x = δ (-f) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h
    obtain ⟨y, hy⟩ := detect x (-f) h1
    have h2 : δ (b y + f) = 0 := by rw [map_add, ← sq, hy, h]
    obtain ⟨w, hw, hb⟩ := lift _ h2
    refine ⟨y-w, ?_, ?_⟩
    · rw [map_sub, hw, sub_zero, hy]
    · rw [map_sub, hb]; abel
  · rintro ⟨y, rfl, rfl⟩
    rw [sq, map_neg, add_neg_cancel]

theorem comparison_injective (h : ∀ y, d y = 0 → b y = 0 → y = 0) :
    Function.Injective (fun y => (d y, -(b y))) := by
  intro y z e
  have h1 : d y = d z := congrArg Prod.fst e
  have h2 : -(b y) = -(b z) := congrArg Prod.snd e
  apply sub_eq_zero.mp
  apply h
  · rw [map_sub, h1, sub_self]
  · rw [map_sub, neg_injective h2, sub_self]

/-- Characterization of split representatives in a comparison quotient. -/
theorem comparison_split
    (ex : ∀ x f, c x + δ f = 0 ↔ ∃ y, d y = x ∧ -(b y) = f)
    (x : X) (f : C) :
    (∃ h, c x + δ f = δ h) ↔ ∃ y, d y = x := by
  constructor
  · rintro ⟨h, hh⟩
    have h0 : c x + δ (f - h) = 0 := by rw [map_sub, ← add_sub_assoc, hh, sub_self]
    obtain ⟨y, hy, _⟩ := (ex _ _).mp h0
    exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    have h0 := (ex x (-(b y))).mpr ⟨y, hy, rfl⟩
    rw [map_neg, ← sub_eq_add_neg] at h0
    exact ⟨b y + f, by rw [map_add, sub_eq_zero.mp h0]⟩

end CompactExt
