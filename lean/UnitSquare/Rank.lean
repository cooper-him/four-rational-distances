module

public import UnitSquare.Descent
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Detecting rank zero without a known bound on generators or on Sha

This file models the order formula obtained by combining the Kummer exact
sequence with the Mordell–Weil decomposition. The formula is an explicit
hypothesis. Finiteness is required only for the 2-primary part of Sha.

The algorithm sees Selmer orders, never the rank or the order of Sha.
-/

@[expose] public section

namespace UnitSquare.Descent

variable {A : Type*} [AddCommGroup A]

/-- The subgroup killed by 2^(k+1). -/
def killed (A : Type*) [AddCommGroup A] (k : ℕ) : Set A :=
  {x | (2 : ℕ) ^ (k + 1) • x = 0}

theorem killed_subset (k : ℕ) : killed A k ⊆ primaryPart A 2 :=
  fun _ hx => ⟨k + 1, hx⟩

theorem killed_pos (hf : (primaryPart A 2).Finite) (k : ℕ) :
    0 < Nat.card (killed A k) := by
  have : Finite (killed A k) := (hf.subset (killed_subset _)).to_subtype
  have : Nonempty (killed A k) := ⟨⟨0, nsmul_zero _⟩⟩
  exact Nat.card_pos

theorem two_primary_finite {m : ℕ} (hf : LocalFiniteness A (2 * m)) :
    (primaryPart A 2).Finite :=
  hf 2 Nat.prime_two (dvd_mul_right _ _)

/-- Arithmetic input. For the application, t(k) is the size of the
quotient of the rational torsion subgroup by 2^(k+1) times that subgroup,
and b may be taken to be the order of the rational torsion subgroup. -/
structure OrderFormula (A : Type*) [AddCommGroup A] (rank : ℕ)
    (selmerSize : ℕ → ℕ) : Prop where
  counts : ∃ (t : ℕ → ℕ) (b : ℕ), (∀ k, 0 < t k ∧ t k ≤ b) ∧
    ∀ k, selmerSize k = (2 ^ (k + 1)) ^ rank * t k * Nat.card (killed A k)

/-- Existence of a small Selmer order is equivalent to rank zero. -/
theorem small_order_iff {r : ℕ} {size : ℕ → ℕ}
    (hf : (primaryPart A 2).Finite) (f : OrderFormula A r size) :
    (∃ k : ℕ, size k < 2 ^ (k + 1)) ↔ r = 0 := by
  obtain ⟨t, b, bounds, formula⟩ := f.counts
  constructor
  · rintro ⟨k, hk⟩
    by_contra hr
    have hpos : 0 < (2 : ℕ) ^ (k + 1) := Nat.pow_pos (by decide)
    have hpow := Nat.pow_le_pow_right hpos (Nat.one_le_iff_ne_zero.mpr hr)
    rw [pow_one] at hpow
    rw [formula] at hk
    have h₁ := Nat.le_mul_of_pos_right ((2 ^ (k + 1)) ^ r) (bounds k).1
    have h₂ := Nat.le_mul_of_pos_right ((2 ^ (k + 1)) ^ r * t k) (killed_pos hf k)
    exact (Nat.not_le_of_gt hk) (hpow.trans (h₁.trans h₂))
  · intro hr
    let k := b * Nat.card (primaryPart A 2)
    refine ⟨k, ?_⟩
    rw [formula, hr, pow_zero, one_mul]
    have hle : t k * Nat.card (killed A k) ≤ k :=
      Nat.mul_le_mul (bounds k).2 (Nat.card_mono hf (killed_subset k))
    exact lt_of_le_of_lt hle (lt_trans (Nat.lt_succ_self k) Nat.lt_two_pow_self)

/-- A positive rank supplies a rational point outside every finite deletion.
The infinitude at positive rank is the only group-theoretic input here. -/
theorem outside_finite {P : Type*} {r : ℕ} {deleted : Set P}
    (hdel : deleted.Finite) (hinf : 0 < r → Infinite P) (hr : 0 < r) :
    ∃ x : P, x ∉ deleted := by
  have := hinf hr
  obtain ⟨x, _, hx⟩ := Set.infinite_univ.exists_notMem_finite hdel
  exact ⟨x, hx⟩

end UnitSquare.Descent
