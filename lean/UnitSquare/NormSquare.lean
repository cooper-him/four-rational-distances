module

public import UnitSquare.Clear

/-!
# Exact denominator and odd Gaussian norm squares

This file proves the norm-square assertion in Section 7 from the rational
distance equations and the Gaussian Bézout identity. The four square roots
are the signed distances multiplied by their least common denominator.
-/

@[expose] public section

namespace UnitSquare.NormSquare

open UnitSquare.Height

/-- The least common multiple of the four reduced rational denominators. -/
def commonDenominator (p : Candidate) : ℕ :=
  (p.a.den.lcm p.b.den).lcm (p.c.den.lcm p.d.den)

/-- A natural number is a multiple of the common denominator exactly when
it is a multiple of each reduced denominator. -/
theorem commonDenominator_dvd_iff (p : Candidate) (m : ℕ) :
    commonDenominator p ∣ m ↔ p.a.den ∣ m ∧ p.b.den ∣ m ∧ p.c.den ∣ m ∧ p.d.den ∣ m := by
  simp only [commonDenominator, Nat.lcm_dvd_iff, and_assoc]

/-- The Gaussian norm of the denominator D. -/
def denominatorNorm {p : Candidate} (z : GaussianCoordinates p) : ℤ :=
  z.dRe ^ 2 + z.dIm ^ 2

/-- The Gaussian norm of C + D for the corner (0, 0). -/
def normA {p : Candidate} (z : GaussianCoordinates p) : ℤ :=
  (z.cRe + z.dRe) ^ 2 + (z.cIm + z.dIm) ^ 2

/-- The Gaussian norm of C + iD for the corner (1, 0). -/
def normB {p : Candidate} (z : GaussianCoordinates p) : ℤ :=
  (z.cRe - z.dIm) ^ 2 + (z.cIm + z.dRe) ^ 2

/-- The Gaussian norm of C - D for the corner (1, 1). -/
def normC {p : Candidate} (z : GaussianCoordinates p) : ℤ :=
  (z.cRe - z.dRe) ^ 2 + (z.cIm - z.dIm) ^ 2

/-- The Gaussian norm of C - iD for the corner (0, 1). -/
def normD {p : Candidate} (z : GaussianCoordinates p) : ℤ :=
  (z.cRe + z.dIm) ^ 2 + (z.cIm - z.dRe) ^ 2

private theorem norm_identities (p : Candidate) (z : GaussianCoordinates p) :
    2 * (denominatorNorm z : ℚ) * p.a ^ 2 = (normA z : ℚ) ∧
    2 * (denominatorNorm z : ℚ) * p.b ^ 2 = (normB z : ℚ) ∧
    2 * (denominatorNorm z : ℚ) * p.c ^ 2 = (normC z : ℚ) ∧
    2 * (denominatorNorm z : ℚ) * p.d ^ 2 = (normD z : ℚ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [p.sq_a]
    unfold denominatorNorm normA
    push_cast
    rw [z.cRe_eq, z.cIm_eq]
    ring
  · rw [p.sq_b]
    unfold denominatorNorm normB
    push_cast
    rw [z.cRe_eq, z.cIm_eq]
    ring
  · rw [p.sq_c]
    unfold denominatorNorm normC
    push_cast
    rw [z.cRe_eq, z.cIm_eq]
    ring
  · rw [p.sq_d]
    unfold denominatorNorm normD
    push_cast
    rw [z.cRe_eq, z.cIm_eq]
    ring

/-- If a difference of squares is twice k, then k is even. -/
private theorem even_of_square_difference {a b k : ℤ}
    (h : 4 * k = 2 * (a ^ 2 - b ^ 2)) : k % 2 = 0 := by
  have hmodTwo : a ^ 2 % 2 = b ^ 2 % 2 := by omega
  have hmodFour : a ^ 2 % 4 = b ^ 2 % 4 := by
    rw [Int.sq_emod_four, Int.sq_emod_four]
    simpa only [Int.sq_emod_two] using hmodTwo
  omega

/-- Twice the denominator norm is the square of the positive even least
common denominator. Each corner norm is the square of the corresponding
signed integer numerator over that denominator, and each numerator is odd. -/
theorem norm_square (p : Candidate) (z : GaussianCoordinates p) :
    let e := commonDenominator p
    0 < e ∧ Even e ∧ 2 * denominatorNorm z = (e : ℤ) ^ 2 ∧
      ∃ nA nB nC nD : ℤ,
        ((nA : ℚ) = (e : ℚ) * p.a ∧ Odd nA ∧ normA z = nA ^ 2) ∧
        ((nB : ℚ) = (e : ℚ) * p.b ∧ Odd nB ∧ normB z = nB ^ 2) ∧
        ((nC : ℚ) = (e : ℚ) * p.c ∧ Odd nC ∧ normC z = nC ^ 2) ∧
        ((nD : ℚ) = (e : ℚ) * p.d ∧ Odd nD ∧ normD z = nD ^ 2) := by
  let e := commonDenominator p
  let nc := z.cRe ^ 2 + z.cIm ^ 2
  let nd := denominatorNorm z
  let re := z.cRe * z.dRe + z.cIm * z.dIm
  let im := z.cIm * z.dRe - z.cRe * z.dIm
  have he : 0 < e :=
    Nat.lcm_pos (Nat.lcm_pos p.a.den_pos p.b.den_pos) (Nat.lcm_pos p.c.den_pos p.d.den_pos)
  have hdPos : 0 < nd := by
    rcases z.denominatorNonzero with hr | hi
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi)
  let n := (2 * nd).toNat
  have hnInt : (n : ℤ) = 2 * nd := Int.toNat_of_nonneg (by omega)
  have hn : 0 < n := by omega
  have hnRat : (n : ℚ) = 2 * (denominatorNorm z : ℚ) := by
    change (n : ℚ) = 2 * (nd : ℚ)
    exact_mod_cast hnInt
  obtain ⟨ha, hb, hc, hd⟩ := norm_identities p z
  rw [← hnRat] at ha hb hc hd
  have heDvd : e ^ 2 ∣ n := by
    apply Clear.lcm_square_dvd (Nat.lcm_pos p.a.den_pos p.b.den_pos)
      (Nat.lcm_pos p.c.den_pos p.d.den_pos) hn
    · exact Clear.lcm_square_dvd p.a.den_pos p.b.den_pos hn
        (Clear.den_square_dvd hn p.a _ ha) (Clear.den_square_dvd hn p.b _ hb)
    · exact Clear.lcm_square_dvd p.c.den_pos p.d.den_pos hn
        (Clear.den_square_dvd hn p.c _ hc) (Clear.den_square_dvd hn p.d _ hd)
  obtain ⟨g, hg⟩ := heDvd
  have hscale : 2 * nd = (g : ℤ) * (e : ℤ) ^ 2 := calc
    _ = (n : ℤ) := hnInt.symm
    _ = (e : ℤ) ^ 2 * (g : ℤ) := by exact_mod_cast hg
    _ = _ := mul_comm _ _
  have hgRat : (n : ℚ) = (e : ℚ) ^ 2 * (g : ℚ) := by exact_mod_cast hg
  have scaled {q : ℚ} {N : ℤ} (hq : q.den ∣ e) (hN : (n : ℚ) * q ^ 2 = (N : ℚ)) :
      ∃ m : ℤ, (m : ℚ) = (e : ℚ) * q ∧ N = (g : ℤ) * m ^ 2 := by
    obtain ⟨k, hk⟩ := hq
    let m : ℤ := q.num * (k : ℤ)
    have hm : (m : ℚ) = (e : ℚ) * q := by
      dsimp only [m]
      rw [hk, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.den_mul_eq_num]
      ring
    have hscaled : (N : ℚ) = (g : ℚ) * (m : ℚ) ^ 2 := calc
      _ = (n : ℚ) * q ^ 2 := hN.symm
      _ = _ := by rw [hgRat, hm]; ring
    exact ⟨m, hm, by exact_mod_cast hscaled⟩
  obtain ⟨haDvd, hbDvd, hcDvd, hdDvd⟩ := (commonDenominator_dvd_iff p e).mp (dvd_refl e)
  obtain ⟨nA, hnA, hNA⟩ := scaled haDvd ha
  obtain ⟨nB, hnB, hNB⟩ := scaled hbDvd hb
  obtain ⟨nC, hnC, hNC⟩ := scaled hcDvd hc
  obtain ⟨nD, hnD, hND⟩ := scaled hdDvd hd
  have hA : nc + nd + 2 * re = (g : ℤ) * nA ^ 2 := by
    calc
      _ = normA z := by dsimp only [normA, nc, nd, re, denominatorNorm]; ring
      _ = _ := hNA
  have hB : nc + nd + 2 * im = (g : ℤ) * nB ^ 2 := by
    calc
      _ = normB z := by dsimp only [normB, nc, nd, im, denominatorNorm]; ring
      _ = _ := hNB
  have hC : nc + nd - 2 * re = (g : ℤ) * nC ^ 2 := by
    calc
      _ = normC z := by dsimp only [normC, nc, nd, re, denominatorNorm]; ring
      _ = _ := hNC
  have hD : nc + nd - 2 * im = (g : ℤ) * nD ^ 2 := by
    calc
      _ = normD z := by dsimp only [normD, nc, nd, im, denominatorNorm]; ring
      _ = _ := hND

  -- Take the Gaussian norm of the Bézout identity.
  obtain ⟨uRe, uIm, vRe, vIm, hre, him⟩ := z.primitive
  let uNorm := uRe ^ 2 + uIm ^ 2
  let vNorm := vRe ^ 2 + vIm ^ 2
  let coefRe := uRe * vRe + uIm * vIm
  let coefIm := uRe * vIm - uIm * vRe
  have hBezout :
      (1 : ℤ) = uNorm * nc + vNorm * nd + 2 * (coefRe * re + coefIm * im) := calc
    _ = (uRe * z.cRe - uIm * z.cIm + vRe * z.dRe - vIm * z.dIm) ^ 2 +
        (uRe * z.cIm + uIm * z.cRe + vRe * z.dIm + vIm * z.dRe) ^ 2 := by
          rw [hre, him]
          norm_num
    _ = _ := by
      dsimp only [uNorm, vNorm, coefRe, coefIm, nc, nd, re, im, denominatorNorm]
      ring
  have hTwoNC : 2 * nc = (g : ℤ) * (nA ^ 2 + nC ^ 2 - (e : ℤ) ^ 2) := by
    linear_combination hA + hC - hscale
  have hFourRe : 4 * re = (g : ℤ) * (nA ^ 2 - nC ^ 2) := by
    linear_combination hA - hC
  have hFourIm : 4 * im = (g : ℤ) * (nB ^ 2 - nD ^ 2) := by
    linear_combination hB - hD
  have hgDvdInt : (g : ℤ) ∣ 2 := by
    refine ⟨uNorm * (nA ^ 2 + nC ^ 2 - (e : ℤ) ^ 2) + vNorm * (e : ℤ) ^ 2 +
      coefRe * (nA ^ 2 - nC ^ 2) + coefIm * (nB ^ 2 - nD ^ 2), ?_⟩
    linear_combination 2 * hBezout + uNorm * hTwoNC + vNorm * hscale +
      coefRe * hFourRe + coefIm * hFourIm
  have hgDvd : g ∣ (2 : ℕ) := Int.ofNat_dvd.mp hgDvdInt
  have hgLe : g ≤ 2 := Nat.le_of_dvd (by decide) hgDvd
  have hgNe : g ≠ 0 := by
    intro h
    simp [h] at hgDvd
  have nc_odd_of_nd_even (hDe : nd % 2 = 0) : nc % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one nc with hCe | hCo
    · have huEven : (uNorm * nc) % 2 = 0 := by
        simp only [Int.mul_emod, hCe, mul_zero, Int.zero_emod]
      have hvEven : (vNorm * nd) % 2 = 0 := by
        simp only [Int.mul_emod, hDe, mul_zero, Int.zero_emod]
      omega
    · exact hCo

  -- A cofactor of two forces both cross terms and then both norms to be even.
  have hgOne : g = 1 := by
    by_contra hgNotOne
    have hgTwo : g = 2 := by omega
    have hReEven := even_of_square_difference (a := nA) (b := nC)
      (by simpa [hgTwo] using hFourRe)
    have hImEven := even_of_square_difference (a := nB) (b := nD)
      (by simpa [hgTwo] using hFourIm)
    have hProd : nc * nd = re ^ 2 + im ^ 2 := by
      dsimp only [nc, nd, re, im, denominatorNorm]
      ring
    have hProdMod : (nc % 2 * (nd % 2)) % 2 = 0 := by
      rw [← Int.mul_emod, hProd, Int.add_emod, Int.sq_emod_two, Int.sq_emod_two,
        hReEven, hImEven]
      decide
    have hSumEven : (nc + nd) % 2 = 0 := by
      have hA₂ : nc + nd + 2 * re = 2 * nA ^ 2 := by simpa [hgTwo] using hA
      omega
    have hCe : nc % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one nc with hC₀ | hC₁
      · exact hC₀
      · have hD₁ : nd % 2 = 1 := by omega
        simp [hC₁, hD₁] at hProdMod
    have hDe : nd % 2 = 0 := by omega
    have hCo := nc_odd_of_nd_even hDe
    omega

  have heSq : 2 * nd = (e : ℤ) ^ 2 := by simpa [hgOne] using hscale
  have heMod : (e : ℤ) % 2 = 0 := by
    rw [← Int.sq_emod_two, ← heSq]
    omega
  have heEven : Even e := even_iff_two_dvd.mpr
    (Int.ofNat_dvd.mp (Int.dvd_iff_emod_eq_zero.mpr heMod))
  have hDe : nd % 2 = 0 := by
    have hmod : (2 * nd) % 4 = 0 := by rw [heSq, Int.sq_emod_four, heMod]
    omega
  have hCo := nc_odd_of_nd_even hDe
  have odd_root {m k : ℤ} (h : nc + nd + 2 * k = m ^ 2) : Odd m := by
    rw [Int.odd_iff, ← Int.sq_emod_two, ← h]
    omega
  simp only [hgOne, Nat.cast_one, one_mul] at hA hB hC hD hNA hNB hNC hND
  exact ⟨he, heEven, heSq, nA, nB, nC, nD,
    ⟨hnA, odd_root hA, hNA⟩,
    ⟨hnB, odd_root hB, hNB⟩,
    ⟨hnC, odd_root (k := -re) (by simpa only [mul_neg, ← sub_eq_add_neg] using hC), hNC⟩,
    ⟨hnD, odd_root (k := -im) (by simpa only [mul_neg, ← sub_eq_add_neg] using hD), hND⟩⟩

end UnitSquare.NormSquare
