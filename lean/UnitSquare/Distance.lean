module

public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.LinearCombination

/-!
# Rational distances from the corners of the unit square

The corners A, B, C, D are (0,0), (1,0), (1,1), (0,1), in cyclic order.
The affine model is the chart t = 1 of the quadratic–quartic model in
the signed distances. Real distances use the Euclidean square-root formula.
The results cover affine elimination, the nonzero locus, and Cartesian denominators.
-/

@[expose] public section

namespace UnitSquare.Distance

/-- Signed rational distances to A, B, C, D, in cyclic order. -/
structure Distances where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

/-- Change the signed distances to their nonnegative representatives. -/
def Distances.abs (r : Distances) : Distances :=
  ⟨|r.a|, |r.b|, |r.c|, |r.d|⟩

/-- The horizontal coordinate recovered from the distances to A and B. -/
def Distances.x (r : Distances) : ℚ :=
  (r.a ^ 2 - r.b ^ 2 + 1) / 2

/-- The vertical coordinate recovered from the distances to A and D. -/
def Distances.y (r : Distances) : ℚ :=
  (r.a ^ 2 - r.d ^ 2 + 1) / 2

/-- The quadratic and quartic equations in the chart t = 1. -/
def AffineModel (r : Distances) : Prop :=
  r.a ^ 2 + r.c ^ 2 = r.b ^ 2 + r.d ^ 2 ∧
    (r.a ^ 2 - r.b ^ 2 + 1) ^ 2 + (r.a ^ 2 - r.d ^ 2 + 1) ^ 2 = 4 * r.a ^ 2

/-- The affine equations give a decidable test of a given rational tuple. -/
instance (r : Distances) : Decidable (AffineModel r) := by
  unfold AffineModel
  infer_instance

/-- The open locus where all four signed distances are nonzero. -/
def AllNonzero (r : Distances) : Prop :=
  r.a ≠ 0 ∧ r.b ≠ 0 ∧ r.c ≠ 0 ∧ r.d ≠ 0

/-- Squared Euclidean distance in Cartesian coordinates. -/
def distanceSquared {R : Type*} [CommRing R] (x y u v : R) : R :=
  (x - u) ^ 2 + (y - v) ^ 2

/-- The four squared-distance equations before eliminating the plane coordinates. -/
def SquaredDistances {R : Type*} [CommRing R] (x y a b c d : R) : Prop :=
  distanceSquared x y 0 0 = a ^ 2 ∧
    distanceSquared x y 1 0 = b ^ 2 ∧
    distanceSquared x y 1 1 = c ^ 2 ∧
    distanceSquared x y 0 1 = d ^ 2

/-- The ordinary Euclidean distance between two real plane points. -/
noncomputable def distanceTo (x y u v : ℝ) : ℝ :=
  Real.sqrt (distanceSquared x y u v)

/-- The four ordinary real distances are the casts of the recorded rationals. -/
def Realizes (x y : ℝ) (r : Distances) : Prop :=
  distanceTo x y 0 0 = (r.a : ℝ) ∧
    distanceTo x y 1 0 = (r.b : ℝ) ∧
    distanceTo x y 1 1 = (r.c : ℝ) ∧
    distanceTo x y 0 1 = (r.d : ℝ)

/-- A point of the full real plane has four rational distances. -/
def HasRationalDistances (x y : ℝ) : Prop :=
  ∃ r : Distances, Realizes x y r

/-- Subtracting the adjacent squared-distance equations determines both coordinates. -/
theorem SquaredDistances.coordinates {K : Type*} [Field K] [CharZero K]
    {x y a b c d : K} (h : SquaredDistances x y a b c d) :
    x = (a ^ 2 - b ^ 2 + 1) / 2 ∧ y = (a ^ 2 - d ^ 2 + 1) / 2 := by
  obtain ⟨ha, hb, _, hd⟩ := h
  simp only [distanceSquared, sub_zero] at ha hb hd
  have htwo : (2 : K) ≠ 0 := by norm_num
  constructor
  · apply (eq_div_iff htwo).2
    linear_combination ha - hb
  · apply (eq_div_iff htwo).2
    linear_combination ha - hd

/-- The affine equations are equivalent to the four squared-distance equations
at the recovered rational plane coordinates. -/
theorem affineModel_iff_squaredDistances (r : Distances) :
    AffineModel r ↔ SquaredDistances r.x r.y r.a r.b r.c r.d := by
  have hx : 2 * r.x = r.a ^ 2 - r.b ^ 2 + 1 := by
    unfold Distances.x
    ring
  have hy : 2 * r.y = r.a ^ 2 - r.d ^ 2 + 1 := by
    unfold Distances.y
    ring
  unfold AffineModel
  simp only [SquaredDistances, distanceSquared, sub_zero]
  rw [← hx, ← hy]
  constructor
  · rintro ⟨hquad, hquart⟩
    have ha : r.x ^ 2 + r.y ^ 2 = r.a ^ 2 := by
      linear_combination hquart / 4
    refine ⟨ha, ?_, ?_, ?_⟩
    · linear_combination ha - hx
    · linear_combination ha - hx - hy - hquad
    · linear_combination ha - hy
  · rintro ⟨ha, hb, hc, hd⟩
    constructor
    · linear_combination -ha + hb - hc + hd
    · linear_combination 4 * ha

/-- Elimination of the plane coordinates from any rational squared-distance solution. -/
theorem affineModel_of_squaredDistances {r : Distances} {x y : ℚ}
    (h : SquaredDistances x y r.a r.b r.c r.d) : AffineModel r := by
  obtain ⟨hx, hy⟩ := h.coordinates
  change x = r.x at hx
  change y = r.y at hy
  rw [hx, hy] at h
  exact (affineModel_iff_squaredDistances r).2 h

/-- The square of the Euclidean distance is its Cartesian squared-distance polynomial. -/
theorem distanceTo_sq (x y u v : ℝ) :
    distanceTo x y u v ^ 2 = distanceSquared x y u v :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- A signed squared-distance solution gives the ordinary distance by absolute value. -/
theorem distanceTo_eq_abs_iff {x y u v z : ℝ} :
    distanceTo x y u v = |z| ↔ distanceSquared x y u v = z ^ 2 := by
  constructor
  · intro h
    rw [← distanceTo_sq, h, sq_abs]
  · intro h
    rw [distanceTo, h, Real.sqrt_sq_eq_abs]

/-- Taking the absolute values of the signed data gives precisely real realizability
of the squared-distance equations. -/
theorem realizes_abs_iff_squaredDistances {x y : ℝ} {r : Distances} :
    Realizes x y r.abs ↔ SquaredDistances x y (r.a : ℝ) (r.b : ℝ) (r.c : ℝ) (r.d : ℝ) := by
  simp only [Realizes, Distances.abs, Rat.cast_abs, distanceTo_eq_abs_iff, SquaredDistances]

/-- Rational and real squared-distance equations agree under the inclusion ℚ → ℝ. -/
theorem squaredDistances_ratCast_iff (x y : ℚ) (r : Distances) :
    SquaredDistances (x : ℝ) (y : ℝ) (r.a : ℝ) (r.b : ℝ) (r.c : ℝ) (r.d : ℝ) ↔
      SquaredDistances x y r.a r.b r.c r.d := by
  simp only [SquaredDistances, distanceSquared, sub_zero]
  constructor <;> rintro ⟨ha, hb, hc, hd⟩ <;>
    exact ⟨by exact_mod_cast ha, by exact_mod_cast hb,
      by exact_mod_cast hc, by exact_mod_cast hd⟩

/-- The squares of the actual distances satisfy the real polynomial equations. -/
theorem Realizes.squaredDistances {x y : ℝ} {r : Distances} (h : Realizes x y r) :
    SquaredDistances x y (r.a : ℝ) (r.b : ℝ) (r.c : ℝ) (r.d : ℝ) := by
  obtain ⟨ha, hb, hc, hd⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← distanceTo_sq, ha]
  · rw [← distanceTo_sq, hb]
  · rw [← distanceTo_sq, hc]
  · rw [← distanceTo_sq, hd]

/-- A real point with rational distances has the recovered rational coordinates. -/
theorem Realizes.coordinates {x y : ℝ} {r : Distances} (h : Realizes x y r) :
    x = (r.x : ℝ) ∧ y = (r.y : ℝ) := by
  simpa [Distances.x, Distances.y] using h.squaredDistances.coordinates

/-- Rational distances of a real point supply an affine model point. -/
theorem Realizes.affineModel {x y : ℝ} {r : Distances} (h : Realizes x y r) :
    AffineModel r := by
  obtain ⟨hx, hy⟩ := h.coordinates
  have hs := h.squaredDistances
  rw [hx, hy] at hs
  exact (affineModel_iff_squaredDistances r).2 ((squaredDistances_ratCast_iff r.x r.y r).1 hs)

/-- A signed tuple solves the affine equations exactly when its absolute values are
realized at its recovered coordinates. -/
theorem affineModel_iff_realizes_abs (r : Distances) :
    AffineModel r ↔ Realizes (r.x : ℝ) (r.y : ℝ) r.abs := by
  rw [realizes_abs_iff_squaredDistances, squaredDistances_ratCast_iff]
  exact affineModel_iff_squaredDistances r

/-- Every signed affine solution realizes the absolute values at the recovered point. -/
theorem AffineModel.realizes {r : Distances} (h : AffineModel r) :
    Realizes (r.x : ℝ) (r.y : ℝ) r.abs :=
  (affineModel_iff_realizes_abs r).1 h

/-- Pointwise equivalence, with explicit coordinates on the affine-model side. -/
theorem hasRationalDistances_iff (x y : ℝ) :
    HasRationalDistances x y ↔
      ∃ r : Distances, AffineModel r ∧ x = (r.x : ℝ) ∧ y = (r.y : ℝ) := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r, hr.affineModel, hr.coordinates⟩
  · rintro ⟨r, hr, rfl, rfl⟩
    exact ⟨r.abs, hr.realizes⟩

/-- The existence of a point anywhere in the real plane with four rational distances
is equivalent to the existence of a rational point of the affine (2,4) model. -/
theorem exists_real_iff_exists_affineModel :
    (∃ x y : ℝ, HasRationalDistances x y) ↔ ∃ r : Distances, AffineModel r := by
  constructor
  · rintro ⟨x, y, r, hr⟩
    exact ⟨r, hr.affineModel⟩
  · rintro ⟨r, hr⟩
    exact ⟨(r.x : ℝ), (r.y : ℝ), r.abs, hr.realizes⟩

/-- Neither sign of the square root of 2 is rational. -/
theorem rat_sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro h
  have hreal : (q : ℝ) ^ 2 = 2 := by exact_mod_cast h
  apply irrational_sqrt_two
  refine ⟨|q|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, hreal]

/-- If one distance vanishes, the opposite distance would have square 2. -/
theorem AffineModel.allNonzero {r : Distances} (h : AffineModel r) : AllNonzero r := by
  obtain ⟨ha, hb, hc, hd⟩ := (affineModel_iff_squaredDistances r).1 h
  simp only [distanceSquared, sub_zero] at ha hb hc hd
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hz
    have hzero : r.x ^ 2 + r.y ^ 2 = 0 := by simpa [hz] using ha
    obtain ⟨hx, hy⟩ := sq_add_sq_eq_zero.1 hzero
    exact rat_sq_ne_two r.c (by norm_num [hx, hy] at hc ⊢; exact hc.symm)
  · intro hz
    have hzero : (r.x - 1) ^ 2 + r.y ^ 2 = 0 := by simpa [hz] using hb
    obtain ⟨hx, hy⟩ := sq_add_sq_eq_zero.1 hzero
    have hx' : r.x = 1 := sub_eq_zero.mp hx
    exact rat_sq_ne_two r.d (by norm_num [hx', hy] at hd ⊢; exact hd.symm)
  · intro hz
    have hzero : (r.x - 1) ^ 2 + (r.y - 1) ^ 2 = 0 := by simpa [hz] using hc
    obtain ⟨hx, hy⟩ := sq_add_sq_eq_zero.1 hzero
    have hx' : r.x = 1 := sub_eq_zero.mp hx
    have hy' : r.y = 1 := sub_eq_zero.mp hy
    exact rat_sq_ne_two r.a (by norm_num [hx', hy'] at ha ⊢; exact ha.symm)
  · intro hz
    have hzero : r.x ^ 2 + (r.y - 1) ^ 2 = 0 := by simpa [hz] using hd
    obtain ⟨hx, hy⟩ := sq_add_sq_eq_zero.1 hzero
    have hy' : r.y = 1 := sub_eq_zero.mp hy
    exact rat_sq_ne_two r.b (by norm_num [hx, hy'] at hb ⊢; exact hb.symm)

/-- The affine rational locus already lies in the open locus where abcd is nonzero. -/
theorem affineModel_iff_open (r : Distances) :
    AffineModel r ↔ AffineModel r ∧ AllNonzero r :=
  ⟨fun h => ⟨h, h.allNonzero⟩, And.left⟩

/-- The planar existence question is equivalent to rational existence on the nonzero locus. -/
theorem exists_real_iff_exists_open_affineModel :
    (∃ x y : ℝ, HasRationalDistances x y) ↔
      ∃ r : Distances, AffineModel r ∧ AllNonzero r := by
  rw [exists_real_iff_exists_affineModel]
  exact exists_congr affineModel_iff_open

/-- All four vertices are excluded from the rational-distance problem. -/
theorem HasRationalDistances.not_vertex {x y : ℝ} (h : HasRationalDistances x y) :
    ¬ ((x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1)) := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨hna, hnb, hnc, hnd⟩ := hr.affineModel.allNonzero
  obtain ⟨ha, hb, hc, hd⟩ := hr
  rintro ⟨hx | hx, hy | hy⟩
  · apply hna
    exact_mod_cast (by simp [distanceTo, distanceSquared, hx, hy] at ha; exact ha.symm :
      (r.a : ℝ) = 0)
  · apply hnd
    exact_mod_cast (by simp [distanceTo, distanceSquared, hx, hy] at hd; exact hd.symm :
      (r.d : ℝ) = 0)
  · apply hnb
    exact_mod_cast (by simp [distanceTo, distanceSquared, hx, hy] at hb; exact hb.symm :
      (r.b : ℝ) = 0)
  · apply hnc
    exact_mod_cast (by simp [distanceTo, distanceSquared, hx, hy] at hc; exact hc.symm :
      (r.c : ℝ) = 0)

private theorem fraction_mul_den (q : ℚ) {n : ℕ} (hn : n ≠ 0) :
    ((q.num * (n : ℤ) : ℤ) : ℚ) / ((q.den * n : ℕ) : ℚ) = q := by
  calc
    _ = (q.num : ℚ) / (q.den : ℚ) := by
      push_cast
      exact mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hn)
    _ = q := Rat.num_div_den q

/-- Two rational coordinates can be written with a common positive integral denominator. -/
theorem exists_common_denominator (x y : ℚ) :
    ∃ (n : ℕ) (X Y : ℤ), 0 < n ∧
      x = (X : ℚ) / (n : ℚ) ∧ y = (Y : ℚ) / (n : ℚ) := by
  refine ⟨x.den * y.den, x.num * y.den, y.num * x.den, Nat.mul_pos x.den_pos y.den_pos, ?_, ?_⟩
  · exact (fraction_mul_den x y.den_ne_zero).symm
  · rw [Nat.mul_comm]
    exact (fraction_mul_den y x.den_ne_zero).symm

/-- A real point has two rational coordinates exactly when it has integer Cartesian
numerators over a single positive denominator. -/
theorem rational_coordinates_iff_common_denominator (x y : ℝ) :
    (∃ u v : ℚ, x = (u : ℝ) ∧ y = (v : ℝ)) ↔
      ∃ (n : ℕ) (X Y : ℤ), 0 < n ∧
        x = (X : ℝ) / (n : ℝ) ∧ y = (Y : ℝ) / (n : ℝ) := by
  constructor
  · rintro ⟨u, v, rfl, rfl⟩
    obtain ⟨n, X, Y, hn, hX, hY⟩ := exists_common_denominator u v
    exact ⟨n, X, Y, hn, by exact_mod_cast hX, by exact_mod_cast hY⟩
  · rintro ⟨n, X, Y, _, rfl, rfl⟩
    exact ⟨(X : ℚ) / (n : ℚ), (Y : ℚ) / (n : ℚ), by push_cast; rfl, by push_cast; rfl⟩

/-- A point with four rational distances admits a common Cartesian denominator. -/
theorem HasRationalDistances.exists_common_denominator {x y : ℝ}
    (h : HasRationalDistances x y) :
    ∃ (n : ℕ) (X Y : ℤ), 0 < n ∧
      x = (X : ℝ) / (n : ℝ) ∧ y = (Y : ℝ) / (n : ℝ) := by
  obtain ⟨r, hr⟩ := h
  exact (rational_coordinates_iff_common_denominator x y).1 ⟨r.x, r.y, hr.coordinates⟩

end UnitSquare.Distance
