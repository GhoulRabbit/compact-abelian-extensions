import CompactExt.Gaps
import CompactExt.Null

/-! Uniformity across primes and the stationary tower. -/
namespace CompactExt
variable {G : Type*} [AddCommGroup G] {U : ℕ → AddSubgroup G}
variable {S R : ℕ → ℕ → Prop}

def UniformOrders (U : ℕ → AddSubgroup G) (S : ℕ → ℕ → Prop) : Prop :=
  ∀ n, ∃ k, ∀ p s, S p s → ∀ x ∈ U k, ∃ y ∈ U n, p^s • y = x

theorem iterate_orders (hs : UniformOrders U S) (c n : ℕ) :
    ∃ k, ∀ p s, S p s → ∀ x ∈ U k, ∃ y ∈ U n, p^(c*s) • y = x := by
  induction c with
  | zero =>
    refine ⟨n, fun p s _ x hx => ⟨x, hx, ?_⟩⟩
    rw [zero_mul,pow_zero,one_smul]
  | succ c ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨j,hj⟩ := hs k
    refine ⟨j, fun p s h x hx => ?_⟩
    obtain ⟨u,hu,hux⟩ := hj p s h x hx
    obtain ⟨y,hy,hyu⟩ := hk p s h u hu
    refine ⟨y,hy,?_⟩
    rw [Nat.succ_mul,Nat.add_comm,pow_add,mul_smul,hyu,hux]

/-- The same factor c bounds all finite exponents at once. -/
theorem transfer_orders (hs : UniformOrders U S) (c : ℕ)
    (h : ∀ p r, R p r → ∃ s, S p s ∧ r ≤ c*s) : UniformOrders U R := by
  intro n
  obtain ⟨k,hk⟩ := iterate_orders hs c n
  refine ⟨k, fun p r hr x hx => ?_⟩
  obtain ⟨s,hs',le⟩ := h p r hr
  obtain ⟨y,hy,hxy⟩ := hk p s hs' x hx
  exact ⟨p^(c*s-r) • y,(U n).nsmul_mem hy _, by
    rw [smul_smul, ← pow_add,Nat.add_sub_of_le le,hxy]⟩

variable {D : Type*} [AddCommGroup D]

/-- Equality after one block of length e is already equality at one step. -/
theorem block_iff (p e j : ℕ) (he : 0 < e) :
    (∀ x : D, ∃ y : D, p^((j+1)*e) • y = p^(j*e) • x) ↔
      (∀ x : D, ∃ y : D, p^(j*e+1) • y = p^(j*e) • x) := by
  rw [Nat.succ_mul]
  constructor
  · intro h x
    obtain ⟨y,hy⟩ := h x
    refine ⟨p^(e-1) • y, ?_⟩
    rw [smul_smul,← pow_add,show j*e+1+(e-1) = j*e+e by omega,hy]
  · intro h
    exact stable_power p (j*e) h e

/-- On a p-primary group the absence of any longer cyclic witness
is equivalent to stabilization of all the subsequent powers. -/
theorem stable_iff_no_higher (p k : ℕ)
    (hp : ∀ x : D, ∃ n : ℕ, p^n • x = 0) :
    (∀ x : D, ∃ y : D, p^(k+1) • y = p^k • x) ↔
      ∀ j ≥ k, ¬ SummandWitness D p j := by
  constructor
  · rintro h j le ⟨x,_,hx⟩
    obtain ⟨y,hy⟩ := h x
    apply hx
    refine ⟨y,?_⟩
    have e := congrArg (fun z : D => p^(j-k) • z) hy
    dsimp at e
    rw [smul_smul, smul_smul, ← pow_add, ← pow_add,
        show j-k+(k+1) = j+1 by omega,Nat.sub_add_cancel le] at e
    exact e
  · intro h x
    by_contra hx
    obtain ⟨j,le,hj⟩ := minimal_order p k hp ⟨x,hx⟩
    exact h j le hj

end CompactExt
