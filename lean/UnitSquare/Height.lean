module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Unit-square height absorption

This file formalizes the numerical implication in Section 12 and the contact
budget used from Section 10. Heights are logarithmic. Geometric descent,
production of a low-height equation, and the contact estimates are explicit
inputs to the final theorem. The construction of those inputs, including
the single-target finite obstruction, is outside this file.
-/

@[expose] public section

namespace UnitSquare.Height

open scoped BigOperators

/-- The squared-distance equations for a rational point with signed distances. -/
structure Candidate where
  x : ℚ
  y : ℚ
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  sq_a : a ^ 2 = x ^ 2 + y ^ 2
  sq_b : b ^ 2 = (x - 1) ^ 2 + y ^ 2
  sq_c : c ^ 2 = (x - 1) ^ 2 + (y - 1) ^ 2
  sq_d : d ^ 2 = x ^ 2 + (y - 1) ^ 2


/-- The signed distances satisfy the two projective equations on the chart t = 1. -/
theorem Candidate.surface_equations (p : Candidate) :
    p.a ^ 2 + p.c ^ 2 = p.b ^ 2 + p.d ^ 2 ∧
      (p.a ^ 2 - p.b ^ 2 + 1) ^ 2 + (p.a ^ 2 - p.d ^ 2 + 1) ^ 2 = 4 * p.a ^ 2 := by
  constructor
  · linear_combination p.sq_a + p.sq_c - p.sq_b - p.sq_d
  · have hx : p.a ^ 2 - p.b ^ 2 + 1 = 2 * p.x := by linear_combination p.sq_a - p.sq_b
    have hy : p.a ^ 2 - p.d ^ 2 + 1 = 2 * p.y := by linear_combination p.sq_a - p.sq_d
    rw [hx, hy]
    linear_combination -4 * p.sq_a

/-- Primitive Gaussian coordinates C/D for u = (1-i)(x+iy)-1.
The primitiveness field is a Gaussian integer Bézout identity. -/
structure GaussianCoordinates (p : Candidate) where
  cRe : ℤ
  cIm : ℤ
  dRe : ℤ
  dIm : ℤ
  denominatorNonzero : dRe ≠ 0 ∨ dIm ≠ 0
  cRe_eq : (cRe : ℚ) = (p.x + p.y - 1) * dRe - (p.y - p.x) * dIm
  cIm_eq : (cIm : ℚ) = (p.x + p.y - 1) * dIm + (p.y - p.x) * dRe
  primitive : ∃ a b c d : ℤ,
    a * cRe - b * cIm + c * dRe - d * dIm = 1 ∧
    a * cIm + b * cRe + c * dIm + d * dRe = 0

/-- The logarithm of max(|C|, |D|), computed from the squared moduli. -/
noncomputable def GaussianCoordinates.height {p : Candidate} (z : GaussianCoordinates p) : ℝ :=
  Real.log (max ((z.cRe : ℝ) ^ 2 + (z.cIm : ℝ) ^ 2)
    ((z.dRe : ℝ) ^ 2 + (z.dIm : ℝ) ^ 2)) / 2

/-- Logarithmic height of a reduced rational number. -/
noncomputable def rationalHeight (t : ℚ) : ℝ :=
  Real.log ((max t.num.natAbs t.den : ℕ) : ℝ)

theorem rationalHeight_nonneg (t : ℚ) : 0 ≤ rationalHeight t := by
  have h : 1 ≤ max t.num.natAbs t.den := le_trans t.den_pos (le_max_right _ _)
  exact Real.log_nonneg (by exact_mod_cast h)

/-- The recursion a ↦ binom(a + 2, 3) in Sections 7 and 8. -/
def eliminationBound (a : ℕ) : ℕ → ℕ
  | 0 => a
  | j + 1 => ((eliminationBound a j) + 2).choose 3

/-- The coefficient height threshold from Section 6. -/
def xi (L : ℕ) : ℕ :=
  let B := 2 ^ L ^ 1000
  let K := 2 ^ B ^ 5
  let X := K ^ 8 * B
  2 ^ X ^ 3

private theorem le_two_pow (a : ℕ) : a ≤ 2 ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hp : 0 < (2 : ℕ) ^ a := by positivity
    rw [pow_succ]
    omega

private theorem self_le_power (a k : ℕ) (hk : 0 < k) : a ≤ a ^ k := by
  by_cases ha : a = 0
  · simp [ha]
  · calc
      a = a ^ 1 := (pow_one a).symm
      _ ≤ a ^ k := pow_le_pow_right' (by omega) hk

theorem le_xi (L : ℕ) : L ≤ xi L := by
  let B : ℕ := 2 ^ L ^ 1000
  let K : ℕ := 2 ^ B ^ 5
  have hB : L ≤ B := (self_le_power L 1000 (by decide)).trans (le_two_pow _)
  have hK : 0 < K := by dsimp [K]; positivity
  have hX : B ≤ K ^ 8 * B := by
    simpa using Nat.mul_le_mul_right B (Nat.succ_le_iff.mpr (pow_pos hK _))
  exact hB.trans (hX.trans ((self_le_power _ 3 (by decide)).trans (le_two_pow _)))

/-- The degree parameter E from Section 7. -/
def equationBound : ℕ :=
  let s := 29
  let A := 640 * 10 ^ 16
  let M := eliminationBound (10 * A) (s - 1) + 2 * s
  (s + 2) * M + 10 * A

/-- The least allowed L in the low-height equation input. -/
def equationMinParameter (E : ℕ) : ℕ := (100 * E) ^ 10

/-- The lower-count error for split marks in Section 8. -/
def splitCountConstant (D R : ℕ) : ℕ :=
  let Z := 10 ^ 4 * (D + R + 1)
  let s := 2 ^ Z ^ 100
  let A := s ^ 10
  let E := eliminationBound (3 * A) (s - 1) + 2 * s
  D * xi ((100 * E) ^ 10)

/-- The error after reduction from arbitrary marks to split marks. -/
def markCountConstant (M : ℕ) : ℕ :=
  let f := M.factorial
  let C₀ := splitCountConstant (M + 1) (2 * M * f)
  let Lₙ := 2 * (4 * (M + 1) ^ 2) ^ M
  let Lᵣ := 3 * M * f * Lₙ
  let Lₐ := (2 * f + 1) * Lᵣ + 2 * f
  let Lw := M * (Lᵣ + 2 * Lₙ + 1)
  let Lᵥ := (M * f + 1) * Lw + 2 * M * f
  (1 + 2 * M * Lₙ) * C₀ + M * Lₐ + Lᵣ + M * Lᵥ

/-- The uniform plane degree bound from the descent. -/
def planeDegreeBound (E : ℕ) : ℕ := (2 * E + 10) ^ 4

/-- The uniform loss in the descent comparisons. -/
def descentFactor (E : ℕ) : ℕ := (2 * E + 10) ^ 40

/-- The value V used to bound the contact error and the mark height. -/
def upperCountConstant (N : ℕ) : ℕ := 2 ^ N ^ 1000

/-- The coefficient P₀ in the normalized point height bound. -/
def pointFactor (N V C : ℕ) : ℕ := 10 * N * (V + 1) * (C + 1)

/-- The coefficient W in the bound relative to the original equation. -/
def absorptionFactor (F P₀ : ℕ) : ℕ := 4 * F ^ 2 * (P₀ + 1)

private theorem cast_absorptionFactor (F P₀ : ℕ) :
    (absorptionFactor F P₀ : ℝ) = 4 * (F : ℝ) ^ 2 * ((P₀ : ℝ) + 1) := by
  simp only [absorptionFactor, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one]

/-- W with the numerical constants of Section 12 substituted. -/
def uniformLoss (E : ℕ) : ℕ :=
  let N := planeDegreeBound E
  let V := upperCountConstant N
  let C := markCountConstant (N * (N - 1))
  absorptionFactor (descentFactor E) (pointFactor N V C)

/-- L is chosen once, before quantifying over candidate points. -/
def workingParameter (E : ℕ) : ℕ :=
  max (equationMinParameter E) (10 * uniformLoss E)

/-- The final numerical height threshold for the specified equation degree parameter. -/
def isolatedHeightBound (E : ℕ) : ℕ := xi (workingParameter E)

/-- The upper slope of the truncated contact count in Section 10. -/
noncomputable def upperSlope (n g r : ℕ) : ℝ :=
  (r : ℝ) - 2 - (2 * (g : ℝ) - 2) / n + 1 / (4 * (n : ℝ))

/-- The lower slope supplied by the moving-mark inequality. -/
noncomputable def lowerSlope (n r : ℕ) : ℝ :=
  (r : ℝ) - 2 - 1 / (2 * (n : ℝ))

/-- The two contact slopes differ by at least 5/(4n) for genus at least two. -/
theorem contact_slope_gap {n g r : ℕ} (hn : 0 < n) (hg : 2 ≤ g) :
    5 / (4 * (n : ℝ)) ≤ lowerSlope n r - upperSlope n g r := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have h := div_le_div_of_nonneg_right
    (show (2 : ℝ) ≤ 2 * (g : ℝ) - 2 by linarith) hn'.le
  have hfrac : (2 : ℝ) / n - 1 / (2 * (n : ℝ)) - 1 / (4 * (n : ℝ)) =
      5 / (4 * (n : ℝ)) := by
    field_simp
    ring
  unfold lowerSlope upperSlope
  linarith

/-- The ramification count in Section 10, expressed without truncated subtraction. -/
theorem branch_count_ratio {n g r m : ℕ} (hn : 0 < n)
    (hRH : m + 2 * g + 2 * n = n * r + 2) :
    (m : ℝ) / n = (r : ℝ) - 2 - (2 * (g : ℝ) - 2) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (m : ℝ) + 2 * (g : ℝ) + 2 * (n : ℝ) = (n : ℝ) * (r : ℝ) + 2 := by
    exact_mod_cast hRH
  apply (div_eq_iff (ne_of_gt hn')).2
  field_simp
  linear_combination h

/-- The exact auxiliary degree-to-vanishing ratio in Section 10. -/
theorem auxiliary_degree_ratio {n m : ℕ} (hn : 0 < n) :
    ((8 * n * m + n : ℕ) : ℝ) / ((8 * n ^ 2 : ℕ) : ℝ) =
      (m : ℝ) / n + 1 / (8 * (n : ℝ)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  field_simp

/-- A finite prime-power certificate gives the contact estimate for a nonzero evaluation. -/
theorem contact_of_prime_power_certificate
    {good : Finset ℕ} {order degree value : ℕ} {R T bad err : ℝ}
    (hgood : ∀ q ∈ good, 0 < q) (horder : 0 < order) (hvalue : 0 < value)
    (hdiv : (∏ q ∈ good, q) ^ order ∣ value)
    (hcontact : R ≤ (∑ q ∈ good, Real.log (q : ℝ)) + bad)
    (hsize : Real.log value ≤ (degree : ℝ) * T + err) :
    R ≤ (degree : ℝ) / order * T + (bad + err / order) := by

  have hp : (0 : ℝ) < ∏ q ∈ good, (q : ℝ) :=
    Finset.prod_pos fun q hq => by exact_mod_cast hgood q hq
  have hdle : (∏ q ∈ good, q) ^ order ≤ value := Nat.le_of_dvd hvalue hdiv
  have hdle' : (∏ q ∈ good, (q : ℝ)) ^ order ≤ (value : ℝ) := by
    simpa only [Nat.cast_pow, Nat.cast_prod] using (Nat.cast_le (α := ℝ)).2 hdle
  have hz : (0 : ℝ) < order := by exact_mod_cast horder
  have hlog := Real.log_le_log (pow_pos hp _) hdle'
  rw [Real.log_pow, Real.log_prod (fun q hq => by exact_mod_cast (hgood q hq).ne')] at hlog
  have hsum : (∑ q ∈ good, Real.log (q : ℝ)) ≤ ((degree : ℝ) * T + err) / order := by
    apply (le_div_iff₀ hz).2
    linarith
  rw [add_div, mul_div_right_comm] at hsum
  linarith


/-- The integer numerator certificate gives the upper slope of Section 10.
The geometric input supplies the branch count and the good-prime divisibility. -/
theorem upper_contact_of_nonzero_auxiliary
    {n g r m value : ℕ} {good : Finset ℕ} {T R bad err budget : ℝ}
    (hn : 0 < n) (hRH : m + 2 * g + 2 * n = n * r + 2)
    (hT : 0 ≤ T) (hgood : ∀ q ∈ good, 0 < q) (hvalue : 0 < value)
    (hdiv : (∏ q ∈ good, q) ^ (8 * n ^ 2) ∣ value)
    (hcount : R ≤ (∑ q ∈ good, Real.log (q : ℝ)) + bad)
    (hsize : Real.log value ≤ ((8 * n * m + n : ℕ) : ℝ) * T + err)
    (hbudget : bad + err / ((8 * n ^ 2 : ℕ) : ℝ) ≤ budget) :
    R ≤ upperSlope n g r * T + budget := by
  have hb : 0 < 8 * n ^ 2 := by positivity
  have ha := contact_of_prime_power_certificate hgood hb hvalue hdiv hcount hsize
  rw [auxiliary_degree_ratio hn, branch_count_ratio hn hRH] at ha
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsmall : 1 / (8 * (n : ℝ)) ≤ 1 / (4 * (n : ℝ)) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hs := mul_le_mul_of_nonneg_right hsmall hT
  unfold upperSlope
  linarith only [ha, hs, hbudget]

/-- If the auxiliary evaluation vanishes, the resultant root bound pays for
the entire contact count. The resultant and its coefficient bound are inputs. -/
theorem upper_contact_of_vanishing_auxiliary
    {n g r m : ℕ} {T R rootHeight trivialError budget : ℝ}
    (hn : 0 < n) (hRH : m + 2 * g + 2 * n = n * r + 2)
    (hT : 0 ≤ T) (hroot : T ≤ rootHeight)
    (hcount : R ≤ (r : ℝ) * T + trivialError)
    (hbudget : (r : ℝ) * rootHeight + trivialError ≤ budget) :
    R ≤ upperSlope n g r * T + budget := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbase : 0 ≤ upperSlope n g r := by
    unfold upperSlope
    rw [← branch_count_ratio hn hRH]
    positivity
  have hr := mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg (α := ℝ) r)
  linarith only [hr, hcount, hbudget, mul_nonneg hbase hT]

/-- Strict normalization steps inside a quotient of dimension at most n*d
terminate within n*d steps. The dimension and strictness claims are inputs. -/
theorem normalization_step_bound {n d steps : ℕ} (dimension : ℕ → ℕ)
    (hstrict : ∀ i < steps, dimension i < dimension (i + 1))
    (hcap : dimension steps ≤ n * d) :
    steps ≤ n * d := by
  have hr : ∀ i ≤ steps, i ≤ dimension i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      have hstep := hstrict i (by omega)
      have hprev := ih (by omega)
      omega
  exact (hr steps le_rfl).trans hcap

/-- Both contact estimates bound the projection height with the error in Section 12. -/
theorem projection_height_bound {n g r : ℕ} {T R V C hG hU : ℝ}
    (hn : 0 < n) (hg : 2 ≤ g) (hT : 0 ≤ T) (hC : 0 ≤ C) (hG₀ : 0 ≤ hG)
    (hmarks : hU ≤ V * (1 + hG))
    (hupper : R ≤ upperSlope n g r * T + V * (1 + hG))
    (hlower : lowerSlope n r * T - C * (1 + hU) ≤ R) :
    5 / (4 * (n : ℝ)) * T ≤ (V + C * (1 + V)) * (1 + hG) := by
  have hgap := mul_le_mul_of_nonneg_right (contact_slope_gap (r := r) hn hg) hT
  have hmarkLoss := mul_le_mul_of_nonneg_left (add_le_add_left hmarks 1) hC
  linarith only [hgap, hmarkLoss, hupper, hlower,
    mul_nonneg hC hG₀]


/-- The projection bound and the affine point comparison give the coefficient P₀. -/
theorem model_point_height_bound {n g r N V C : ℕ} {T R hG hU hP : ℝ}
    (hn : 4 ≤ n) (hnN : n ≤ N) (hg : 2 ≤ g)
    (hT : 0 ≤ T) (hG₀ : 0 ≤ hG)
    (hmarks : hU ≤ (V : ℝ) * (1 + hG))
    (hupper : R ≤ upperSlope n g r * T + (V : ℝ) * (1 + hG))
    (hlower : lowerSlope n r * T - (C : ℝ) * (1 + hU) ≤ R)
    (hpoint : hP ≤ T + 2 * hG + 4 * Real.log ((n : ℝ) + 1)) :
    hP ≤ (pointFactor N V C : ℝ) * (1 + hG) := by
  have hn₀ : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn₀
  have hnN' : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hβ : 0 ≤ 1 + hG := by linarith
  let A : ℝ := ((V : ℝ) + 1) * ((C : ℝ) + 1)
  have hV : (1 : ℝ) ≤ (V : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) V]
  have hC : (1 : ℝ) ≤ (C : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) C]
  have hA : 1 ≤ A := by
    simpa only [one_mul] using mul_le_mul hV hC zero_le_one (zero_le_one.trans hV)
  have hc : (V : ℝ) + (C : ℝ) * (1 + V) ≤ A := by dsimp [A]; linarith
  have hgap := projection_height_bound hn₀ hg hT (by positivity) hG₀ hmarks hupper hlower
  have hscaled : 5 * T ≤ (4 * (n : ℝ)) * (A * (1 + hG)) := by
    calc
      5 * T = (5 / (4 * (n : ℝ)) * T) * (4 * (n : ℝ)) := by
        field_simp
      _ ≤ (A * (1 + hG)) * (4 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (hgap.trans (mul_le_mul_of_nonneg_right hc hβ)) (by positivity)
      _ = _ := mul_comm _ _
  have hTA : T ≤ (N : ℝ) * A * (1 + hG) := by
    have hm := mul_le_mul_of_nonneg_right hnN' (show 0 ≤ A * (1 + hG) by positivity)
    linarith only [hscaled, hm, hT]
  have hNA : (N : ℝ) ≤ (N : ℝ) * A := by
    simpa using mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ N by positivity)
  have hlog : Real.log ((n : ℝ) + 1) ≤ n := by
    simpa using Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by positivity)
  have herror : 2 * hG + 4 * Real.log ((n : ℝ) + 1) ≤ 4 * ((N : ℝ) * A) * (1 + hG) := by
    have hm := mul_le_mul_of_nonneg_right (hN.trans hNA) hG₀
    linarith only [hlog, hnN', hNA, hm, hG₀]
  unfold pointFactor
  push_cast
  rw [show 10 * (N : ℝ) * ((V : ℝ) + 1) * ((C : ℝ) + 1) = 10 * (N : ℝ) * A by
    dsimp only [A]
    ring]
  linarith only [hpoint, hTA, herror, mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ N) (zero_le_one.trans hA)) hβ]

/-- A high-genus model bound transfers to the original point and equation. -/
theorem descent_height_absorption {H hJ hG hP F P₀ : ℝ}
    (hJ₀ : 0 ≤ hJ) (hF : 1 ≤ F) (hP₀ : 0 ≤ P₀)
    (hcurve : hG ≤ F * (1 + hJ)) (hpoint : hP ≤ P₀ * (1 + hG))
    (hdescent : H ≤ F * (1 + hP + hJ)) :
    H ≤ (4 * F ^ 2 * (P₀ + 1)) * (1 + hJ) := by
  let β := 1 + hJ
  have hβ : 1 ≤ β := by dsimp [β]; linarith
  have hFβ : β ≤ F * β := by
    simpa using mul_le_mul_of_nonneg_right hF (zero_le_one.trans hβ)
  have htwo : 1 + hG ≤ 2 * (F * β) := by
    change hG ≤ F * β at hcurve
    linarith only [hcurve, hβ, hFβ]
  have hlinear : 1 + hP + hJ ≤ F * β + P₀ * (2 * (F * β)) := by
    have hh := hpoint.trans (mul_le_mul_of_nonneg_left htwo hP₀)
    change β ≤ F * β at hFβ
    linarith only [hh, hFβ, show β = 1 + hJ by rfl]
  calc
    H ≤ F * (1 + hP + hJ) := hdescent
    _ ≤ F * (F * β + P₀ * (2 * (F * β))) := mul_le_mul_of_nonneg_left hlinear (zero_le_one.trans hF)
    _ = (F ^ 2 * β) * (1 + 2 * P₀) := by ring
    _ ≤ (F ^ 2 * β) * (4 * (P₀ + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hP₀]) (by positivity)
    _ = _ := by change _ = (4 * F ^ 2 * (P₀ + 1)) * β; ring

/-- A loss of W(1 + hJ) can be absorbed at a parameter L ≥ 10W. -/
theorem absorb_low_equation_height {H hJ W L : ℝ}
    (hH : 0 ≤ H) (hW : 0 ≤ W) (hL : 0 < L) (hparameter : 10 * W ≤ L)
    (heq : hJ ≤ 3 * H / L) (hloss : H ≤ W * (1 + hJ)) :
    H ≤ 10 * W / 7 := by
  have hsmall : W * (3 * H / L) ≤ 3 * H / 10 := by
    have hs := mul_le_mul_of_nonneg_right hparameter (show 0 ≤ 3 * H by positivity)
    rw [← mul_div_assoc, div_le_iff₀ hL]
    linarith only [hs]
  have hstep := mul_le_mul_of_nonneg_left heq hW
  linarith only [hloss, hsmall, hstep]

/-- The equation interface for the existence input of Section 7. -/
structure EquationData (Equation : Type*) where
  degree : Equation → ℕ
  height : Equation → ℝ
  primitiveNonzero : Equation → Prop
  vanishesAt : Equation → Candidate → Prop

/-- The plane model and its discriminant marks in the contact estimates. -/
structure PlaneData (Model Mark : Type*) where
  degree : Model → ℕ
  genus : Model → ℕ
  height : Model → ℝ
  pointHeight : ℚ → ℚ → ℝ
  geometricallyIntegral : Model → Prop
  regularProjection : Model → Prop
  onModel : Model → ℚ → ℚ → Prop
  modelsCandidate : Model → ℚ → ℚ → Candidate → Prop
  discriminantNonzero : Model → ℚ → Prop
  hasDiscriminantMarks : Model → Mark → Prop
  markDegree : Mark → ℕ
  markHeight : Mark → ℝ
  avoidsMarks : Mark → ℚ → Prop
  contact : Mark → ℚ → ℝ

/-- A rational point on the regular affine projection used for the upper count. -/
structure ProjectionAt {Model Mark : Type*} (P : PlaneData Model Mark)
    (G : Model) (U : Mark) (t y : ℚ) : Prop where
  integralModel : P.geometricallyIntegral G
  regularProjection : P.regularProjection G
  onModel : P.onModel G t y
  goodFiber : P.discriminantNonzero G t
  discriminantMarks : P.hasDiscriminantMarks G U
  avoidsMarks : P.avoidsMarks U t
  markDegreeLower : 3 ≤ P.markDegree U
  markDegreeUpper : P.markDegree U ≤ P.degree G * (P.degree G - 1)

/-- The data defining the fixed family of low-genus exceptions. -/
structure ExceptionData (Curve : Type*) where
  degree : Curve → ℕ
  genus : Curve → ℕ
  rationallyDefined : Curve → Prop
  geometricallyIntegral : Curve → Prop
  entersDistanceOpen : Curve → Prop
  smoothContains : Curve → Candidate → Prop

/-- The curve belongs to the fixed geometric family in Section 1. -/
def IsException {Curve : Type*} (X : ExceptionData Curve) (C : Curve) : Prop :=
  X.rationallyDefined C ∧ X.geometricallyIntegral C ∧ X.entersDistanceOpen C ∧ X.genus C ≤ 1

/-- The available evidence for the high-genus side of the descent. -/
structure HighGenusEvidence {Model Mark : Type*} (P : PlaneData Model Mark)
    (N : ℕ) (F : ℝ) (p : Candidate) (H hJ : ℝ) where
  model : Model
  marks : Mark
  t : ℚ
  y : ℚ
  projection : ProjectionAt P model marks t y
  correspondsTo : P.modelsCandidate model t y p
  degreeLower : 4 ≤ P.degree model
  degreeUpper : P.degree model ≤ N
  genusLower : 2 ≤ P.genus model
  heightNonneg : 0 ≤ P.height model
  modelHeightBound : P.height model ≤ F * (1 + hJ)
  originalHeightBound : H ≤ F * (1 + P.pointHeight t y + hJ)

/-- The three possible outputs of curve descent, with witnesses for both curve branches. -/
inductive DescentEvidence {Model Mark Curve : Type*}
    (P : PlaneData Model Mark) (X : ExceptionData Curve) (N : ℕ) (F : ℝ)
    (p : Candidate) (H hJ : ℝ) : Prop where
  | bounded (heightBound : H ≤ F * (1 + hJ))
  | lowGenus (C : Curve) (exceptional : IsException X C) (smooth : X.smoothContains C p)
  | highGenus (data : HighGenusEvidence P N F p H hJ)

/-- Each bound in the upper contact estimate applies uniformly on regular projections up to N. -/
structure UpperContactInput {Model Mark : Type*} (P : PlaneData Model Mark) (N V : ℕ) :
    Prop where
  markHeight : ∀ G U t y, ProjectionAt P G U t y →
    4 ≤ P.degree G → P.degree G ≤ N → 2 ≤ P.genus G →
    P.markHeight U ≤ (V : ℝ) * (1 + P.height G)
  upperCount : ∀ G U t y, ProjectionAt P G U t y →
    4 ≤ P.degree G → P.degree G ≤ N → 2 ≤ P.genus G →
    P.contact U t ≤ upperSlope (P.degree G) (P.genus G) (P.markDegree U) * rationalHeight t +
      (V : ℝ) * (1 + P.height G)
  pointHeight : ∀ G U t y, ProjectionAt P G U t y →
    P.pointHeight t y ≤ rationalHeight t + 2 * P.height G + 4 * Real.log ((P.degree G : ℝ) + 1)

/-- Sections 8 and 9 after splitting the discriminant marks, uniformly in U and t. -/
def LowerContactInput {Model Mark : Type*} (P : PlaneData Model Mark) (N C : ℕ) : Prop :=
  ∀ (n : ℕ) (U : Mark) (t : ℚ), 4 ≤ n → n ≤ N →
    3 ≤ P.markDegree U → P.markDegree U ≤ N * (N - 1) → P.avoidsMarks U t →
    lowerSlope n (P.markDegree U) * rationalHeight t - (C : ℝ) * (1 + P.markHeight U) ≤
      P.contact U t

/-- Section 7 produces a point-dependent equation at every allowed L. -/
def LowEquationInput {Equation : Type*} (J : EquationData Equation)
    (H : Candidate → ℝ) (E : ℕ) : Prop :=
  ∀ L : ℕ, equationMinParameter E ≤ L → ∀ p : Candidate,
    (xi L : ℝ) < H p → ∃ f : Equation, J.primitiveNonzero f ∧ J.vanishesAt f p ∧
      J.degree f ≤ 2 * E ∧ 0 ≤ J.height f ∧ J.height f ≤ 3 * H p / (L : ℝ)

/-- The curve descent applies to each equation occurrence and signed point. -/
def CurveDescentInput {Equation Model Mark Curve : Type*}
    (J : EquationData Equation) (P : PlaneData Model Mark) (X : ExceptionData Curve)
    (H : Candidate → ℝ) (E N F : ℕ) : Prop :=
  ∀ (p : Candidate) (f : Equation), J.primitiveNonzero f → J.vanishesAt f p →
    J.degree f ≤ 2 * E → DescentEvidence P X N (F : ℝ) p (H p) (J.height f)

/-- At a common parameter L, the two bounded branches cannot contain a point
of height exceeding xi(L). -/
theorem height_or_low_genus_at_parameter
    {Equation Model Mark Curve : Type*}
    (J : EquationData Equation) (P : PlaneData Model Mark) (X : ExceptionData Curve)
    (H : Candidate → ℝ) (E N F V C L : ℕ)
    (hF₀ : 1 ≤ F) (hL₀ : equationMinParameter E ≤ L)
    (hWL : 10 * absorptionFactor F (pointFactor N V C) ≤ L)
    (hEquation : LowEquationInput J H E) (hDescent : CurveDescentInput J P X H E N F)
    (hUpper : UpperContactInput P N V) (hLower : LowerContactInput P N C) :
    ∀ p : Candidate, H p ≤ (xi L : ℝ) ∨
      ∃ B : Curve, IsException X B ∧ X.smoothContains B p := by
  let P₀ := pointFactor N V C
  let W := absorptionFactor F P₀
  have hF : (1 : ℝ) ≤ F := by exact_mod_cast hF₀

  have hW : (W : ℝ) = 4 * (F : ℝ) ^ 2 * ((P₀ : ℝ) + 1) := cast_absorptionFactor F P₀
  have hFW : (F : ℝ) ≤ W := by
    have hh : (F : ℝ) ≤ (F : ℝ) ^ 2 := by
      simpa [pow_two] using mul_le_mul_of_nonneg_right hF (zero_le_one.trans hF)
    rw [hW]
    nlinarith only [hF, hh, mul_nonneg (sq_nonneg (F : ℝ)) (Nat.cast_nonneg (α := ℝ) P₀)]
  have hW₀ : (0 : ℝ) < W := lt_of_lt_of_le (by positivity : (0 : ℝ) < 1) (hF.trans hFW)
  have hWL' : 10 * (W : ℝ) ≤ L := by exact_mod_cast hWL
  have hL : (0 : ℝ) < L := lt_of_lt_of_le (by positivity) hWL'
  have hXi : (L : ℝ) ≤ xi L := by exact_mod_cast le_xi L
  intro p
  by_cases hp : H p ≤ (xi L : ℝ)
  · exact Or.inl hp
  have hhigh : (xi L : ℝ) < H p := lt_of_not_ge hp
  obtain ⟨f, hf, hz, hd, hhf, hsmall⟩ := hEquation L hL₀ p hhigh
  have hb (hloss : H p ≤ (W : ℝ) * (1 + J.height f)) : False := by
    have hH : 0 ≤ H p := (Nat.cast_nonneg (α := ℝ) (xi L)).trans hhigh.le
    have h := absorb_low_equation_height hH hW₀.le hL hWL' hsmall hloss
    have : H p ≤ L := by linarith only [h, hWL', hW₀]
    exact hhigh.not_ge (this.trans hXi)
  cases hDescent p f hf hz hd with
  | bounded h =>
    have hh := mul_le_mul_of_nonneg_right hFW (show 0 ≤ 1 + J.height f by linarith)
    exact False.elim (hb (h.trans hh))
  | lowGenus B hB hs => exact Or.inr ⟨B, hB, hs⟩
  | highGenus D =>
    have hmarks := hUpper.markHeight D.model D.marks D.t D.y D.projection
      D.degreeLower D.degreeUpper D.genusLower
    have hu := hUpper.upperCount D.model D.marks D.t D.y D.projection
      D.degreeLower D.degreeUpper D.genusLower
    have hn₁ : P.markDegree D.marks ≤ N * (N - 1) :=
      D.projection.markDegreeUpper.trans <|
        Nat.mul_le_mul D.degreeUpper (Nat.sub_le_sub_right D.degreeUpper 1)
    have hl := hLower (P.degree D.model) D.marks D.t D.degreeLower D.degreeUpper
      D.projection.markDegreeLower hn₁ D.projection.avoidsMarks
    have hpt := model_point_height_bound D.degreeLower D.degreeUpper D.genusLower
      (rationalHeight_nonneg D.t) D.heightNonneg hmarks hu hl
      (hUpper.pointHeight D.model D.marks D.t D.y D.projection)
    have hh := descent_height_absorption hhf hF (Nat.cast_nonneg (α := ℝ) P₀)
      D.modelHeightBound hpt D.originalHeightBound
    apply False.elim
    apply hb
    rw [hW]
    exact hh


/-- Section 12 with its numerical constants substituted. The inputs are uniform
in equations, models, marks, and points, and E precedes the choice of L. -/
theorem height_or_low_genus
    {Equation Model Mark Curve : Type*}
    (J : EquationData Equation) (P : PlaneData Model Mark) (X : ExceptionData Curve)
    (H : Candidate → ℝ) (E : ℕ)
    (hEquation : LowEquationInput J H E)
    (hDescent : CurveDescentInput J P X H E (planeDegreeBound E) (descentFactor E))
    (hUpper : UpperContactInput P (planeDegreeBound E) (upperCountConstant (planeDegreeBound E)))
    (hLower : LowerContactInput P (planeDegreeBound E)
      (markCountConstant (planeDegreeBound E * (planeDegreeBound E - 1)))) :
    ∀ p : Candidate, H p ≤ (isolatedHeightBound E : ℝ) ∨
      ∃ B : Curve, IsException X B ∧ X.smoothContains B p := by
  have hF : 1 ≤ descentFactor E := by
    apply Nat.succ_le_iff.mpr
    change 0 < (2 * E + 10) ^ 40
    exact pow_pos (by omega) _
  exact height_or_low_genus_at_parameter J P X H E _ _ _ _ (workingParameter E)
    hF (le_max_left _ _) (le_max_right _ _) hEquation hDescent hUpper hLower


/-- The threshold H_iso with the fixed equation bound of Section 7. -/
def squareHeightBound : ℕ := isolatedHeightBound equationBound

/-- Section 12 specialized to primitive Gaussian logarithmic heights and the
fixed equation degree bound of Section 7. -/
theorem square_height_or_low_genus
    {Equation Model Mark Curve : Type*}
    (J : EquationData Equation) (P : PlaneData Model Mark) (X : ExceptionData Curve)
    (z : ∀ p : Candidate, GaussianCoordinates p)
    (hEquation : LowEquationInput J (fun p => (z p).height) equationBound)
    (hDescent : CurveDescentInput J P X (fun p => (z p).height) equationBound
      (planeDegreeBound equationBound) (descentFactor equationBound))
    (hUpper : UpperContactInput P (planeDegreeBound equationBound)
      (upperCountConstant (planeDegreeBound equationBound)))
    (hLower : LowerContactInput P (planeDegreeBound equationBound)
      (markCountConstant (planeDegreeBound equationBound * (planeDegreeBound equationBound - 1)))) :
    ∀ p : Candidate, (z p).height ≤ (squareHeightBound : ℝ) ∨
      ∃ B : Curve, IsException X B ∧ X.smoothContains B p :=
  height_or_low_genus J P X (fun p => (z p).height) equationBound hEquation hDescent hUpper hLower

/-- Positive degrees convert a total degree bound into a bound on the number of curves. -/
theorem exception_count_lt {Curve : Type*} (curves : Finset Curve) (degree : Curve → ℕ)
    (hpositive : ∀ C ∈ curves, 1 ≤ degree C)
    (htotal : (∑ C ∈ curves, degree C) < 10 ^ 93) :
    curves.card < 10 ^ 93 := by
  calc
    curves.card = ∑ _C ∈ curves, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ C ∈ curves, degree C := Finset.sum_le_sum hpositive
    _ < 10 ^ 93 := htotal

/-- A uniform total degree bound on all finite subfamilies yields a single
finite family containing every eligible curve, with cardinality below 10^93. -/
theorem finite_exception_family {Curve : Type*} (X : ExceptionData Curve)
    (hpositive : ∀ C : {B : Curve // IsException X B}, 1 ≤ X.degree C.val)
    (htotal : ∀ s : Finset {B : Curve // IsException X B},
      (∑ C ∈ s, X.degree C.val) < 10 ^ 93) :
    ∃ s : Finset {B : Curve // IsException X B}, (∀ C, C ∈ s) ∧ s.card < 10 ^ 93 := by
  classical
  have hcard (s : Finset {B : Curve // IsException X B}) : s.card < 10 ^ 93 :=
    exception_count_lt s (fun C => X.degree C.val) (fun C _ => hpositive C) (htotal s)
  let _ : Finite {B : Curve // IsException X B} := by
    by_contra h
    let _ : Infinite {B : Curve // IsException X B} := not_finite_iff_infinite.mp h
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq {B : Curve // IsException X B} (10 ^ 93)
    exact (hcard s).ne hs
  let _ : Fintype {B : Curve // IsException X B} := Fintype.ofFinite _
  exact ⟨Finset.univ, Finset.mem_univ, hcard Finset.univ⟩

end UnitSquare.Height
