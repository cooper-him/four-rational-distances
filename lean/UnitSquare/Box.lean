module

public import UnitSquare.Distance
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp

/-!
# Bounded search for rational distance tuples

The search checks the integral homogeneous equations for a common positive
denominator and four bounded numerator magnitudes. The specification uses
signed numerators, since all equations depend only on their squares.
-/

@[expose] public section

namespace UnitSquare.Box

open UnitSquare.Distance

/-- A rational tuple represented by four signed numerators over one denominator. -/
def ofFractions (n : ℕ) (a b c d : ℤ) : Distances :=
  ⟨(a : ℚ) / (n : ℚ), (b : ℚ) / (n : ℚ), (c : ℚ) / (n : ℚ), (d : ℚ) / (n : ℚ)⟩

/-- The four distances have a common denominator in [1, B]
and signed integer numerators with magnitudes at most B. -/
def Bounded (B : ℕ) (r : Distances) : Prop :=
  ∃ (n : ℕ) (a b c d : ℤ), 0 < n ∧ n ≤ B ∧
    a.natAbs ≤ B ∧ b.natAbs ≤ B ∧ c.natAbs ≤ B ∧ d.natAbs ≤ B ∧
    r = ofFractions n a b c d

abbrev Quadratic (a b c d : ℤ) : Prop :=
  a ^ 2 + c ^ 2 = b ^ 2 + d ^ 2

abbrev Quartic (n : ℕ) (a b d : ℤ) : Prop :=
  (a ^ 2 - b ^ 2 + (n : ℤ) ^ 2) ^ 2 + (a ^ 2 - d ^ 2 + (n : ℤ) ^ 2) ^ 2 =
    4 * a ^ 2 * (n : ℤ) ^ 2

def IntegerModel (n : ℕ) (a b c d : ℤ) : Prop :=
  Quadratic a b c d ∧ Quartic n a b d

private theorem affineModel_ofFractions_iff {n : ℕ} (hn : 0 < n) (a b c d : ℤ) :
    AffineModel (ofFractions n a b c d) ↔ IntegerModel n a b c d := by
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hdiff (e : ℤ) :
      ((a : ℚ) / (n : ℚ)) ^ 2 - ((e : ℚ) / (n : ℚ)) ^ 2 + 1 =
        ((a : ℚ) ^ 2 - (e : ℚ) ^ 2 + (n : ℚ) ^ 2) / (n : ℚ) ^ 2 := by
    field_simp
  have hscale :
      4 * ((a : ℚ) ^ 2 / (n : ℚ) ^ 2) =
        (4 * (a : ℚ) ^ 2 * (n : ℚ) ^ 2) / ((n : ℚ) ^ 2) ^ 2 := by
    field_simp
  simp only [AffineModel, ofFractions, IntegerModel, Quadratic, Quartic]
  rw [hdiff b, hdiff d]
  simp only [div_pow, ← add_div]
  rw [hscale]
  simp only [div_left_inj₀ (pow_ne_zero 2 hnq),
    div_left_inj₀ (pow_ne_zero 2 (pow_ne_zero 2 hnq))]
  constructor <;> rintro ⟨hq, hf⟩ <;>
    exact ⟨by exact_mod_cast hq, by exact_mod_cast hf⟩

private theorem IntegerModel.natAbs {n : ℕ} {a b c d : ℤ} (h : IntegerModel n a b c d) :
    IntegerModel n (a.natAbs : ℤ) (b.natAbs : ℤ) (c.natAbs : ℤ) (d.natAbs : ℤ) := by
  simpa only [IntegerModel, Quadratic, Quartic, Int.natCast_natAbs, sq_abs] using h

/-- Search the bounded box using integer arithmetic. The quartic is tested
before enumerating the numerator of the distance to the opposite corner. -/
def search (B : ℕ) : Bool :=
  let magnitudes := List.range (B + 1)
  (List.range B).any fun k =>
    magnitudes.any fun a =>
      magnitudes.any fun b =>
        magnitudes.any fun d =>
          decide (Quartic (k + 1) a b d) &&
            magnitudes.any fun c => decide (Quadratic a b c d)

private theorem search_eq_true_iff (B : ℕ) :
    search B = true ↔
      ∃ n a b c d : ℕ, 0 < n ∧ n ≤ B ∧ a ≤ B ∧ b ≤ B ∧ c ≤ B ∧ d ≤ B ∧
        IntegerModel n (a : ℤ) (b : ℤ) (c : ℤ) (d : ℤ) := by
  simp only [search, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Nat.lt_succ_iff]
  constructor
  · rintro ⟨k, hk, a, ha, b, hb, d, hd, hf, c, hc, hq⟩
    exact ⟨k + 1, a, b, c, d, Nat.succ_pos k, Nat.succ_le_of_lt hk, ha, hb, hc, hd, hq, hf⟩
  · rintro ⟨n, a, b, c, d, hn, hnB, ha, hb, hc, hd, hq, hf⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    exact ⟨k, Nat.lt_of_succ_le hnB, a, ha, b, hb, d, hd, hf, c, hc, hq⟩

/-- The executable search succeeds exactly when there is an affine model point
with a bounded signed common-denominator representation. -/
theorem search_spec (B : ℕ) :
    search B = true ↔ ∃ r : Distances, AffineModel r ∧ Bounded B r := by
  rw [search_eq_true_iff]
  constructor
  · rintro ⟨n, a, b, c, d, hn, hnB, ha, hb, hc, hd, hm⟩
    refine ⟨ofFractions n a b c d, (affineModel_ofFractions_iff hn _ _ _ _).2 hm, ?_⟩
    exact ⟨n, a, b, c, d, hn, hnB, by simpa using ha, by simpa using hb,
      by simpa using hc, by simpa using hd, rfl⟩
  · rintro ⟨r, hr, n, a, b, c, d, hn, hnB, ha, hb, hc, hd, rfl⟩
    have hm := (affineModel_ofFractions_iff hn a b c d).1 hr
    exact ⟨n, a.natAbs, b.natAbs, c.natAbs, d.natAbs, hn, hnB, ha, hb, hc, hd, hm.natAbs⟩

private theorem exp_nat_le_three_pow (T : ℕ) :
    Real.exp (T : ℝ) ≤ (3 : ℝ) ^ T := by
  calc
    Real.exp (T : ℝ) = Real.exp 1 ^ T := by
      simpa only [mul_one] using Real.exp_nat_mul 1 T
    _ ≤ (3 : ℝ) ^ T := pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_three.le _

/-- Complex norm data from the Gaussian presentation give a box of size
2 * 3^T. The signed numerators are indexed in the A, B, C, D order of Distances.
The hypotheses supply the four norm identities and the common denominator. -/
theorem bounded_of_gaussian_norms (T : ℕ) (r : Distances) (C D : ℂ)
    (η : Fin 4 → ℂ) (W : ℕ) (z : Fin 4 → ℤ)
    (hW : 0 < W) (hC : ‖C‖ ≤ Real.exp (T : ℝ)) (hD : ‖D‖ ≤ Real.exp (T : ℝ))
    (hden : ‖D‖ = Real.sqrt 2 * (W : ℝ)) (hη : ∀ i, ‖η i‖ = 1)
    (hz : ∀ i, ‖C - η i * D‖ = ((z i).natAbs : ℝ))
    (hr : r = ofFractions (2 * W) (z 0) (z 1) (z 2) (z 3)) :
    Bounded (2 * 3 ^ T) r := by
  have hExp := exp_nat_le_three_pow T
  have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hWreal : (W : ℝ) ≤ (3 : ℝ) ^ T := calc
    (W : ℝ) = 1 * (W : ℝ) := (one_mul _).symm
    _ ≤ Real.sqrt 2 * (W : ℝ) := mul_le_mul_of_nonneg_right hsqrt (Nat.cast_nonneg _)
    _ = ‖D‖ := hden.symm
    _ ≤ (3 : ℝ) ^ T := hD.trans hExp
  have hWnat : W ≤ 3 ^ T := by exact_mod_cast hWreal
  have hnum (i : Fin 4) : (z i).natAbs ≤ 2 * 3 ^ T := by
    have hi : ((z i).natAbs : ℝ) ≤ 2 * (3 : ℝ) ^ T := calc
      ((z i).natAbs : ℝ) = ‖C - η i * D‖ := (hz i).symm
      _ ≤ ‖C‖ + ‖η i * D‖ := norm_sub_le _ _
      _ = ‖C‖ + ‖D‖ := by rw [norm_mul, hη i, one_mul]
      _ ≤ 2 * (3 : ℝ) ^ T := by
        rw [two_mul]
        exact add_le_add (hC.trans hExp) (hD.trans hExp)
    exact_mod_cast hi
  exact ⟨2 * W, z 0, z 1, z 2, z 3, Nat.mul_pos (by decide) hW,
    Nat.mul_le_mul_left 2 hWnat, hnum 0, hnum 1, hnum 2, hnum 3, hr⟩

end UnitSquare.Box
