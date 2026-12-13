module

public import UnitSquare.Box
public import UnitSquare.Gaussian
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# From Gaussian height to the finite search, without parity assumptions

If n * q² is integral, the square of the reduced denominator of q divides n.
Thus the same holds for the lcm of any finite collection of such denominators.
Here n = 2 N(D) works simultaneously for the four signed distances. This
argument does not need the stronger odd-prime or dyadic properties of D.
-/

@[expose] public section

namespace UnitSquare.Clear

open UnitSquare.Height UnitSquare.Distance

def distances (p : Candidate) : Distances := ⟨p.a, p.b, p.c, p.d⟩

theorem affine (p : Candidate) : AffineModel (distances p) :=
  p.surface_equations

def candidate (r : Distances) (hr : AffineModel r) : Candidate := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := (affineModel_iff_squaredDistances r).mp hr
  exact ⟨r.x, r.y, r.a, r.b, r.c, r.d,
    by simpa [distanceSquared] using h₁.symm,
    by simpa [distanceSquared] using h₂.symm,
    by simpa [distanceSquared] using h₃.symm,
    by simpa [distanceSquared] using h₄.symm⟩

theorem real_iff : (∃ x y : ℝ, HasRationalDistances x y) ↔ Nonempty Candidate := by
  rw [exists_real_iff_exists_affineModel]
  exact ⟨fun ⟨r, h⟩ => ⟨candidate r h⟩, fun ⟨p⟩ => ⟨distances p, affine p⟩⟩

theorem den_square_dvd {n : ℕ} (hn : 0 < n) (q : ℚ) (z : ℤ)
    (hz : (n : ℚ) * q ^ 2 = z) : q.den ^ 2 ∣ n := by
  have h : Rat.divInt z (n : ℤ) = q ^ 2 := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, div_eq_iff (by positivity : (n : ℚ) ≠ 0)]
    exact hz.symm.trans (mul_comm ..)
  have hd := Rat.den_dvd z (n : ℤ)
  rw [h, Rat.den_pow] at hd
  exact Int.ofNat_dvd.mp hd

theorem lcm_square_dvd {a b n : ℕ} (ha : 0 < a) (hb : 0 < b) (hn : 0 < n)
    (h₁ : a ^ 2 ∣ n) (h₂ : b ^ 2 ∣ n) : (a.lcm b) ^ 2 ∣ n := by
  have h₁' := (Nat.factorization_le_iff_dvd (pow_ne_zero _ ha.ne') hn.ne').mpr h₁
  have h₂' := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hb.ne') hn.ne').mpr h₂
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ (Nat.lcm_pos ha hb).ne') hn.ne').mp
  rw [Nat.factorization_pow, Nat.factorization_lcm ha.ne' hb.ne']
  rw [Nat.factorization_pow] at h₁' h₂'
  intro p
  have hu := h₁' p
  have hv := h₂' p
  simp only [Finsupp.smul_apply, Finsupp.sup_apply, smul_eq_mul] at hu hv ⊢
  change 2 * max (a.factorization p) (b.factorization p) ≤ n.factorization p
  omega

/-- A nonnegative integer bound on the integral squared norm. -/
def NormData (n B : ℕ) (q : ℚ) : Prop :=
  ∃ z : ℤ, (n : ℚ) * q ^ 2 = z ∧ z ≤ (B : ℤ) ^ 2

private theorem one_coordinate {n B e : ℕ} {q : ℚ} (hn : 0 < n) (he : 0 < e)
    (hes : e ^ 2 ∣ n) (hd : q.den ∣ e) (data : NormData n B q) :
    ∃ a : ℤ, a.natAbs ≤ B ∧ q = (a : ℚ) / e := by
  obtain ⟨z, heq, hb⟩ := data
  obtain ⟨k, hk⟩ := hd
  let a : ℤ := q.num * k
  have ha : (a : ℚ) = (e : ℚ) * q := by
    dsimp [a]
    rw [hk, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.den_mul_eq_num]
    ring
  refine ⟨a, ?_, (eq_div_iff (by positivity : (e : ℚ) ≠ 0)).mpr ?_⟩
  · have hle : (e : ℚ) ^ 2 ≤ n := by exact_mod_cast Nat.le_of_dvd hn hes
    have hb' : (z : ℚ) ≤ (B : ℚ) ^ 2 := by exact_mod_cast hb
    have hs : (a : ℚ) ^ 2 ≤ (B : ℚ) ^ 2 := calc
      _ = (e : ℚ) ^ 2 * q ^ 2 := by rw [ha, mul_pow]
      _ ≤ (n : ℚ) * q ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = z := heq
      _ ≤ _ := hb'
    have hs' : a ^ 2 ≤ (B : ℤ) ^ 2 := by exact_mod_cast hs
    have hu := sq_le_sq.mp hs'
    rw [abs_of_nonneg (Int.natCast_nonneg _), ← Int.natCast_natAbs] at hu
    exact_mod_cast hu
  · rw [ha, mul_comm]

theorem common_box {n B : ℕ} (hn : 0 < n) (hB : n ≤ B ^ 2)
    (r : Distances) (ha : NormData n B r.a) (hb : NormData n B r.b)
    (hc : NormData n B r.c) (hd : NormData n B r.d) :
    Box.Bounded B r := by
  have dv {q : ℚ} (h : NormData n B q) : q.den ^ 2 ∣ n := by
    obtain ⟨z, hz, _⟩ := h
    exact den_square_dvd hn q z hz
  let u := r.a.den.lcm r.b.den
  let v := r.c.den.lcm r.d.den
  let e := u.lcm v
  have hu : 0 < u := Nat.lcm_pos r.a.den_pos r.b.den_pos
  have hv : 0 < v := Nat.lcm_pos r.c.den_pos r.d.den_pos
  have he : 0 < e := Nat.lcm_pos hu hv
  have hs : e ^ 2 ∣ n := lcm_square_dvd hu hv hn
    (lcm_square_dvd r.a.den_pos r.b.den_pos hn (dv ha) (dv hb))
    (lcm_square_dvd r.c.den_pos r.d.den_pos hn (dv hc) (dv hd))
  have bu : u ∣ e := Nat.dvd_lcm_left u v
  have bv : v ∣ e := Nat.dvd_lcm_right u v
  obtain ⟨a, ba, ea⟩ := one_coordinate hn he hs ((Nat.dvd_lcm_left ..).trans bu) ha
  obtain ⟨b, bb, eb⟩ := one_coordinate hn he hs ((Nat.dvd_lcm_right ..).trans bu) hb
  obtain ⟨c, bc, ec⟩ := one_coordinate hn he hs ((Nat.dvd_lcm_left ..).trans bv) hc
  obtain ⟨d, bd, ed⟩ := one_coordinate hn he hs ((Nat.dvd_lcm_right ..).trans bv) hd
  refine ⟨e, a, b, c, d, he,
    (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp ((Nat.le_of_dvd hn hs).trans hB),
    ba, bb, bc, bd, ?_⟩
  cases r
  simp_all only [Box.ofFractions]

private theorem bound_add {x y u v M : ℤ} (hc : x ^ 2 + y ^ 2 ≤ M ^ 2)
    (hd : u ^ 2 + v ^ 2 ≤ M ^ 2) :
    (x + u) ^ 2 + (y + v) ^ 2 ≤ (2 * M) ^ 2 := by
  linarith only [hc, hd, sq_nonneg (x - u), sq_nonneg (y - v)]

/-- All four norm identities together yield a square-divisibility
certificate for a common denominator at most 2 * 3^T. -/
theorem bounded_of_height (p : Candidate) (z : GaussianCoordinates p) (T : ℕ)
    (hz : z.height ≤ (T : ℝ)) : Box.Bounded (2 * 3 ^ T) (distances p) := by
  let n : ℕ := (2 * (z.dRe ^ 2 + z.dIm ^ 2)).toNat
  have hdpos : 0 < z.dRe ^ 2 + z.dIm ^ 2 := by
    rcases z.denominatorNonzero with hr | hi
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi)
  have hcast : (n : ℤ) = 2 * (z.dRe ^ 2 + z.dIm ^ 2) :=
    Int.toNat_of_nonneg (by positivity)
  have hn : 0 < n := by omega
  have hnq : (n : ℚ) = 2 * ((z.dRe : ℚ) ^ 2 + (z.dIm : ℚ) ^ 2) := by
    exact_mod_cast hcast
  obtain ⟨hc, hd⟩ := Gaussian.norms_le z T hz
  rw [Nat.mul_comm 2 T, pow_mul] at hc hd
  have hB : n ≤ (2 * 3 ^ T) ^ 2 := by
    have hb : (n : ℤ) ≤ (2 * (3 : ℤ) ^ T) ^ 2 := by
      rw [hcast]
      linarith only [hd, sq_nonneg ((3 : ℤ) ^ T)]
    exact_mod_cast hb
  apply common_box hn hB
  · refine ⟨(z.cRe + z.dRe)^2 + (z.cIm + z.dIm)^2, ?_, ?_⟩
    · change (n : ℚ) * p.a ^ 2 = _
      push_cast
      rw [hnq, p.sq_a, z.cRe_eq, z.cIm_eq]
      ring
    · push_cast
      exact bound_add hc hd
  · refine ⟨(z.cRe - z.dIm)^2 + (z.cIm + z.dRe)^2, ?_, ?_⟩
    · change (n : ℚ) * p.b ^ 2 = _
      push_cast
      rw [hnq, p.sq_b, z.cRe_eq, z.cIm_eq]
      ring
    · push_cast
      exact (by simpa only [sub_eq_add_neg] using
        bound_add (u := -z.dIm) (v := z.dRe) hc (by simpa [add_comm] using hd))
  · refine ⟨(z.cRe - z.dRe)^2 + (z.cIm - z.dIm)^2, ?_, ?_⟩
    · change (n : ℚ) * p.c ^ 2 = _
      push_cast
      rw [hnq, p.sq_c, z.cRe_eq, z.cIm_eq]
      ring
    · push_cast
      exact (by simpa only [sub_eq_add_neg] using
        bound_add (u := -z.dRe) (v := -z.dIm) hc (by simpa using hd))
  · refine ⟨(z.cRe + z.dIm)^2 + (z.cIm - z.dRe)^2, ?_, ?_⟩
    · change (n : ℚ) * p.d ^ 2 = _
      push_cast
      rw [hnq, p.sq_d, z.cRe_eq, z.cIm_eq]
      ring
    · push_cast
      exact (by simpa only [sub_eq_add_neg] using
        bound_add (u := z.dIm) (v := -z.dRe) hc (by simpa [add_comm] using hd))

end UnitSquare.Clear
