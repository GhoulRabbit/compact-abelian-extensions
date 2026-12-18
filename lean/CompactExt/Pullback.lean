import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose

/-! Pulling a character-valued map back through a group extension. -/
namespace CompactExt
variable {P G E V : Type*} [AddCommGroup P] [AddCommGroup G]
  [AddCommGroup E] [AddCommGroup V]

def delta {A : Type*} [AddCommGroup A] (t : P → A) (x y : P) : A :=
  t x + t y - t (x+y)

/-- The algebraic identity holds pointwise, without regularity assumptions. -/
theorem delta_cycle (t : P → E) (x y z : P) :
    delta t x y + delta t (x+y) z = delta t x (y+z) + delta t y z := by
  simp only [delta, add_assoc x y z]
  abel

theorem delta_symmetric (t : P → E) (x y : P) : delta t x y = delta t y x := by
  unfold delta
  rw [add_comm (t x), add_comm x]

/-- For an additive quotient character, the defect lies in the kernel. -/
theorem delta_kernel (q : E →+ V) (t : P → E) (φ : P →+ V)
    (ht : ∀ x, q (t x) = φ x) (x y : P) : q (delta t x y) = 0 := by
  simp [delta, ht, map_add, map_sub]

/-- An algebraic primitive in the kernel is equivalent to a homomorphic lift. -/
theorem split_iff_lift (i : G →+ E) (q : E →+ V)
    (hi : Function.Injective i)
    (hex : ∀ e, q e = 0 ↔ ∃ g, i g = e)
    (t : P → E) (φ : P →+ V) (ht : ∀ x, q (t x) = φ x)
    (c : P → P → G) (hc : ∀ x y, i (c x y) = delta t x y) :
    (∃ b : P → G, ∀ x y, c x y = delta b x y) ↔
      ∃ l : P →+ E, ∀ x, q (l x) = φ x := by
  constructor
  · rintro ⟨b, hb⟩
    let f (x : P) := t x - i (b x)
    have hf (x y : P) : f (x+y) = f x + f y := by
      have h := hc x y
      rw [hb, delta, map_sub, map_add, delta] at h
      dsimp [f]
      calc
        _ = t x + t y - (i (b x) + i (b y)) +
            (i (b x) + i (b y) - i (b (x+y))) -
            (t x + t y - t (x+y)) := by abel
        _ = _ := by rw [h]; abel
    have hzero : f 0 = 0 := by
      have h := hf 0 0
      rw [zero_add] at h
      exact add_left_cancel (h.symm.trans (add_zero _).symm)
    let l : P →+ E := ⟨⟨f, hzero⟩, hf⟩
    refine ⟨l, fun x => ?_⟩
    change q (t x - i (b x)) = _
    rw [map_sub, ht, (hex _).mpr ⟨b x, rfl⟩, sub_zero]
  · rintro ⟨l, hl⟩
    have h (x : P) : ∃ g, i g = t x - l x :=
      (hex _).mp (by rw [map_sub, ht, hl, sub_self])
    choose b hb using h
    refine ⟨b, fun x y => hi ?_⟩
    rw [hc, delta, delta, map_sub, map_add, hb, hb, hb, map_add]
    abel

end CompactExt
