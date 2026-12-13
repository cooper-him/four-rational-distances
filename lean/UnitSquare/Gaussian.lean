module

public import UnitSquare.Height
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Primitive Gaussian coordinates and a finite search bound

For the coordinate u = (1-i)(x+iy)-1, clear the rational denominators and
divide the resulting Gaussian integer pair by its Euclidean gcd. The
height bound then gives a box for the four integer coordinates.
-/

@[expose] public section

namespace UnitSquare.Gaussian

/-- Dividing by the Euclidean gcd leaves a denominator and a Bézout identity. -/
private theorem normalized_pair (A B : GaussianInt) (hB : B ≠ 0) :
    ∃ g C D : GaussianInt, g ≠ 0 ∧ D ≠ 0 ∧ A = g * C ∧ B = g * D ∧
      EuclideanDomain.gcdA A B * C + EuclideanDomain.gcdB A B * D = 1 := by
  let g := EuclideanDomain.gcd A B
  have hg : g ≠ 0 := fun h => hB (EuclideanDomain.gcd_eq_zero_iff.mp h).2
  obtain ⟨C, hC⟩ := EuclideanDomain.gcd_dvd_left A B
  obtain ⟨D, hD⟩ := EuclideanDomain.gcd_dvd_right A B
  change A = g * C at hC
  change B = g * D at hD
  have hd : D ≠ 0 := by
    intro h
    apply hB
    calc
      B = g * D := hD
      _ = 0 := by rw [h, mul_zero]
  refine ⟨g, C, D, hg, hd, hC, hD, mul_left_cancel₀ hg ?_⟩
  calc
    g * (EuclideanDomain.gcdA A B * C + EuclideanDomain.gcdB A B * D) =
        (g * C) * EuclideanDomain.gcdA A B + (g * D) * EuclideanDomain.gcdB A B := by ring
    _ = A * EuclideanDomain.gcdA A B + B * EuclideanDomain.gcdB A B :=
      congrArg₂ (fun x y => x * EuclideanDomain.gcdA A B + y * EuclideanDomain.gcdB A B)
        hC.symm hD.symm
    _ = g * 1 := by
      rw [mul_one]
      exact (EuclideanDomain.gcd_eq_gcd_ab A B).symm

private theorem num_eq_mul_den (q : ℚ) : (q.num : ℝ) = (q : ℝ) * (q.den : ℝ) := by
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  exact (div_eq_iff hd).mp (Rat.cast_def q).symm

/-- Every rational candidate admits primitive Gaussian numerator and denominator data. -/
theorem exists_coordinates (p : Height.Candidate) : Nonempty (Height.GaussianCoordinates p) := by
  let u := p.x + p.y - 1
  let v := p.y - p.x
  let A : GaussianInt := ⟨u.num * (v.den : ℤ), v.num * (u.den : ℤ)⟩
  let B : GaussianInt := ⟨(u.den : ℤ) * (v.den : ℤ), 0⟩
  let w : ℂ := ⟨(u : ℝ), (v : ℝ)⟩
  have hB : B ≠ 0 := by
    intro h
    have hr : (u.den : ℤ) * (v.den : ℤ) = 0 := by
      simpa only [B, Zsqrtd.re_zero] using congrArg Zsqrtd.re h
    have hu : (u.den : ℤ) ≠ 0 := by exact_mod_cast u.den_ne_zero
    have hv : (v.den : ℤ) ≠ 0 := by exact_mod_cast v.den_ne_zero
    exact (mul_ne_zero hu hv) hr
  obtain ⟨g, C, D, hg, hd, hC, hD, hBezout⟩ := normalized_pair A B hB
  have hCleared : (A : ℂ) = w * (B : ℂ) := by
    apply Complex.ext
    · simp only [A, B, w, GaussianInt.re_toComplex, GaussianInt.im_toComplex,
        Complex.mul_re, Int.cast_mul, Int.cast_natCast, Int.cast_zero, mul_zero, sub_zero]
      rw [num_eq_mul_den]
      ring
    · simp only [A, B, w, GaussianInt.re_toComplex, GaussianInt.im_toComplex,
        Complex.mul_im, Int.cast_mul, Int.cast_natCast, Int.cast_zero, mul_zero, zero_add]
      rw [num_eq_mul_den]
      ring
  have hw : (C : ℂ) = w * (D : ℂ) := by
    have hg' : (g : ℂ) ≠ 0 := fun h => hg (GaussianInt.toComplex_eq_zero.mp h)
    apply mul_left_cancel₀ hg'
    calc
      (g : ℂ) * (C : ℂ) = (A : ℂ) := by rw [hC, GaussianInt.toComplex_mul]
      _ = w * (B : ℂ) := hCleared
      _ = (g : ℂ) * (w * (D : ℂ)) := by rw [hD, GaussianInt.toComplex_mul]; ring
  refine ⟨{
    cRe := C.re
    cIm := C.im
    dRe := D.re
    dIm := D.im
    denominatorNonzero := ?_
    cRe_eq := ?_
    cIm_eq := ?_
    primitive := ?_ }⟩
  · by_contra! h
    apply hd
    exact Zsqrtd.ext h.1 h.2
  · have hre : (C.re : ℝ) = (u : ℝ) * D.re - (v : ℝ) * D.im := by
      simpa only [w, Complex.mul_re, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
        using congrArg Complex.re hw
    exact_mod_cast hre
  · have him : (C.im : ℝ) = (u : ℝ) * D.im + (v : ℝ) * D.re := by
      simpa only [w, Complex.mul_im, ← GaussianInt.intCast_re, ← GaussianInt.intCast_im]
        using congrArg Complex.im hw
    exact_mod_cast him
  · let a := EuclideanDomain.gcdA A B
    let b := EuclideanDomain.gcdB A B
    refine ⟨a.re, a.im, b.re, b.im, ?_, ?_⟩
    · have hre := congrArg Zsqrtd.re hBezout
      simp only [Zsqrtd.re_add, Zsqrtd.re_mul, neg_one_mul, Zsqrtd.re_one] at hre
      change a.re * C.re + -a.im * C.im + (b.re * D.re + -b.im * D.im) = 1 at hre
      linarith only [hre]
    · simpa only [a, b, Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.im_one, add_assoc]
        using congrArg Zsqrtd.im hBezout

/-- A choice of the primitive Gaussian coordinates used in the height theorem. -/
noncomputable def coords (p : Height.Candidate) : Height.GaussianCoordinates p :=
  Classical.choice (exists_coordinates p)

/-- A natural-number height bound controls both squared Gaussian moduli. -/
theorem norms_le {p : Height.Candidate} (z : Height.GaussianCoordinates p) (T : ℕ)
    (hz : z.height ≤ (T : ℝ)) :
    z.cRe ^ 2 + z.cIm ^ 2 ≤ (3 : ℤ) ^ (2 * T) ∧
      z.dRe ^ 2 + z.dIm ^ 2 ≤ (3 : ℤ) ^ (2 * T) := by
  let cNorm : ℝ := (z.cRe : ℝ) ^ 2 + (z.cIm : ℝ) ^ 2
  let dNorm : ℝ := (z.dRe : ℝ) ^ 2 + (z.dIm : ℝ) ^ 2
  have hd : 0 < dNorm := by
    have hd := z.denominatorNonzero
    rcases hd with hr | hi
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (by exact_mod_cast hr)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (by exact_mod_cast hi))
  have hmax : 0 < max cNorm dNorm := hd.trans_le (le_max_right _ _)
  change Real.log (max cNorm dNorm) / 2 ≤ (T : ℝ) at hz
  have hlog : Real.log (max cNorm dNorm) ≤ ((2 * T : ℕ) : ℝ) := by
    push_cast
    linarith
  have hbound : max cNorm dNorm ≤ (3 : ℝ) ^ (2 * T) := calc
    max cNorm dNorm = Real.exp (Real.log (max cNorm dNorm)) := (Real.exp_log hmax).symm
    _ ≤ Real.exp ((2 * T : ℕ) : ℝ) := Real.exp_le_exp.mpr hlog
    _ = Real.exp 1 ^ (2 * T) := by simpa only [mul_one] using Real.exp_nat_mul 1 (2 * T)
    _ ≤ (3 : ℝ) ^ (2 * T) := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hc := (le_max_left cNorm dNorm).trans hbound
  have hd := (le_max_right cNorm dNorm).trans hbound
  dsimp only [cNorm, dNorm] at hc hd
  exact ⟨by exact_mod_cast hc, by exact_mod_cast hd⟩

/-- Each component of a Gaussian pair of height at most T belongs to
the integer interval from -3^T to 3^T. -/
theorem components_le {p : Height.Candidate} (z : Height.GaussianCoordinates p) (T : ℕ)
    (hz : z.height ≤ (T : ℝ)) :
    |z.cRe| ≤ (3 : ℤ) ^ T ∧ |z.cIm| ≤ (3 : ℤ) ^ T ∧
      |z.dRe| ≤ (3 : ℤ) ^ T ∧ |z.dIm| ≤ (3 : ℤ) ^ T := by
  obtain ⟨hc, hd⟩ := norms_le z T hz
  rw [Nat.mul_comm 2 T, pow_mul] at hc hd
  have habs (a : ℤ) (ha : a ^ 2 ≤ ((3 : ℤ) ^ T) ^ 2) : |a| ≤ (3 : ℤ) ^ T := by
    simpa only [abs_of_nonneg (show (0 : ℤ) ≤ (3 : ℤ) ^ T by positivity)] using sq_le_sq.mp ha
  exact ⟨habs _ (le_trans (le_add_of_nonneg_right (sq_nonneg z.cIm)) hc),
    habs _ (le_trans (le_add_of_nonneg_left (sq_nonneg z.cRe)) hc),
    habs _ (le_trans (le_add_of_nonneg_right (sq_nonneg z.dIm)) hd),
    habs _ (le_trans (le_add_of_nonneg_left (sq_nonneg z.dRe)) hd)⟩

end UnitSquare.Gaussian
