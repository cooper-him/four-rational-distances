module

public import UnitSquare.JetBounds
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Fin

/-!
# Stopped intersection degrees

The numerical part of Section 4.
The inputs record the weighted Bézout recurrence, the contributions of
stopped components, the generic-fiber counts, and the degree estimates
for lifts of base curves.
-/

@[expose] public section

namespace UnitSquare.Intersections

open scoped BigOperators
open Finset

set_option autoImplicit false

/-- The normalized contributions of the stopped components sum to at most one.
Level `i + 1` is indexed by `i` in the sum. No cut is needed after level `n`. -/
theorem normalized_stopped_sum_le_one (n : ℕ) {D : ℚ} (hD : 0 < D)
    (B C : ℕ → ℚ) (hfirst : B 1 ≤ D)
    (hstopped : ∀ c, 0 < c → c ≤ n → C c ≤ B c)
    (hcut : ∀ c, 0 < c → c < n → B (c + 1) ≤ D * (B c - C c)) :
    (∑ i ∈ range n, C (i + 1) / D ^ (i + 1)) ≤ 1 := by
  have hprefix : ∀ k, k < n →
      (∑ i ∈ range k, C (i + 1) / D ^ (i + 1)) + B (k + 1) / D ^ (k + 1) ≤ 1 := by
    intro k
    induction k with
    | zero =>
        intro _
        simpa using (div_le_one hD).mpr hfirst
    | succ k ih =>
        intro hk
        have hnext : B (k + 1 + 1) / D ^ (k + 1 + 1) ≤
            B (k + 1) / D ^ (k + 1) - C (k + 1) / D ^ (k + 1) := by
          calc
            _ ≤ (D * (B (k + 1) - C (k + 1))) / (D ^ (k + 1) * D) := by
              rw [← pow_succ]
              exact div_le_div_of_nonneg_right (hcut _ (Nat.succ_pos k) hk)
                (pow_nonneg hD.le _)
            _ = _ := by
              rw [mul_comm D, mul_div_mul_right _ _ hD.ne', sub_div]
        rw [sum_range_succ, add_assoc]
        refine le_trans (add_le_add_right (add_le_add_right hnext _) _) ?_
        rw [add_comm (C (k + 1) / D ^ (k + 1)), sub_add_cancel]
        exact ih (Nat.lt_of_succ_lt hk)
  cases n with
  | zero => simp
  | succ k =>
      rw [sum_range_succ]
      exact le_trans
        (add_le_add_right
          (div_le_div_of_nonneg_right (hstopped _ (Nat.succ_pos k) le_rfl)
            (pow_nonneg hD.le _)) _)
        (hprefix k (Nat.lt_succ_self k))

/-- A common bound on `D^c / L_c` bounds the sum of `C_c / L_c`. -/
theorem stopped_quotient_sum_le (n : ℕ) {D M : ℚ} (hD : 0 < D) (hM : 0 ≤ M)
    (B C L : ℕ → ℚ) (hfirst : B 1 ≤ D)
    (hnonneg : ∀ c, 0 < c → c ≤ n → 0 ≤ C c)
    (hstopped : ∀ c, 0 < c → c ≤ n → C c ≤ B c)
    (hcut : ∀ c, 0 < c → c < n → B (c + 1) ≤ D * (B c - C c))
    (hratio : ∀ c, 0 < c → c ≤ n → D ^ c / L c ≤ M) :
    (∑ i ∈ range n, C (i + 1) / L (i + 1)) ≤ M := by
  calc
    _ ≤ ∑ i ∈ range n, (C (i + 1) / D ^ (i + 1)) * M := by
      apply sum_le_sum
      intro i hi
      have hc : i + 1 ≤ n := Nat.succ_le_of_lt (mem_range.mp hi)
      calc
        C (i + 1) / L (i + 1) =
            (C (i + 1) / D ^ (i + 1)) * (D ^ (i + 1) / L (i + 1)) := by
          rw [div_mul_div_comm, mul_comm (D ^ (i + 1)), mul_div_mul_right _ _ (pow_ne_zero _ hD.ne')]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hratio _ (Nat.succ_pos i) hc)
          (div_nonneg (hnonneg _ (Nat.succ_pos i) hc) (pow_nonneg hD.le _))
    _ = (∑ i ∈ range n, C (i + 1) / D ^ (i + 1)) * M := (sum_mul ..).symm
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right
      (normalized_stopped_sum_le_one n hD B C hfirst hstopped hcut) hM
    _ = M := one_mul M

/-- Each of the `n` stopped components contributes at least `L` to `C`. -/
theorem stopped_count_le_quotient {n : ℕ} {C L : ℚ}
    (weight : Fin n → ℚ) (hL : 0 < L) (hweight : ∀ i, L ≤ weight i)
    (htotal : (∑ i, weight i) ≤ C) : (n : ℚ) ≤ C / L := by
  apply (le_div_iff₀ hL).mpr
  calc
    (n : ℚ) * L = ∑ _ : Fin n, L := by simp [nsmul_eq_mul]
    _ ≤ ∑ i, weight i := sum_le_sum fun i _ => hweight i
    _ ≤ C := htotal

def thresholdGap (c i : ℕ) : ℚ :=
  ((c : ℚ) / 29) ^ 5 - ((i : ℚ) / 29) ^ 5

def weightRatio (j : ℕ) : ℚ :=
  (1 + 100 * (j : ℚ)) / (31 - (j : ℚ))

def levelFactor (c : ℕ) : ℚ :=
  ((List.range c).map (thresholdGap c)).prod * ((List.range c).map weightRatio).prod

/-- The lower bound `L_c` for the weighted contribution of a stopped component,
with `a_i = scale * (i / 29)^5` and weight ratios `(1 + 100*j)/(31 - j)`. -/
def stoppedContribution (scale : ℚ) (c : ℕ) : ℚ :=
  scale ^ c * levelFactor c

/-- The product in Section 4, expressed with the thresholds `a_i`. -/
theorem stoppedContribution_eq (scale : ℚ) (c : ℕ) :
    stoppedContribution scale c =
      ((List.range c).map fun i : ℕ =>
        scale * ((c : ℚ) / 29) ^ 5 - scale * ((i : ℚ) / 29) ^ 5).prod *
      ((List.range c).map fun j : ℕ => (1 + 100 * (j : ℚ)) / (31 - (j : ℚ))).prod := by
  simp only [← mul_sub]
  change scale ^ c * levelFactor c =
    ((List.range c).map fun i => scale * thresholdGap c i).prod *
      ((List.range c).map weightRatio).prod
  rw [List.prod_map_mul]
  simp [levelFactor, List.prod_replicate, mul_assoc]

private theorem levelFactor_pos {c : ℕ} (hc : c ≤ 29) : 0 < levelFactor c := by
  unfold levelFactor
  apply mul_pos
  · apply List.prod_pos
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hic : (i : ℚ) < (c : ℚ) := Nat.cast_lt.mpr (List.mem_range.mp hi)
    apply sub_pos.mpr
    exact pow_lt_pow_left₀ ((div_lt_div_iff_of_pos_right (by decide : (0 : ℚ) < 29)).mpr hic)
      (div_nonneg (Nat.cast_nonneg _) (by decide)) (by decide)
  · apply List.prod_pos
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hjc : j < c := List.mem_range.mp hj
    have hj31 : (j : ℚ) < (31 : ℚ) := Nat.cast_lt.mpr (by omega : j < 31)
    apply div_pos _ (sub_pos.mpr hj31)
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by decide) (Nat.cast_nonneg _))

/-- The stopped-component bound is positive at each of the 29 levels. -/
theorem stoppedContribution_pos {scale : ℚ} {c : ℕ} (hscale : 0 < scale) (hc : c ≤ 29) :
    0 < stoppedContribution scale c :=
  mul_pos (pow_pos hscale _) (levelFactor_pos hc)

/-- The rounded bound `D / scale ≤ 66560.1` gives the ratio checked by `JetBounds`. -/
theorem degree_pow_div_contribution_le_ratio {D scale : ℚ} (hD : 0 < D)
    (hscale : 0 < scale) (hcap : D / scale ≤ 665601 / 10) {c : ℕ} (hc : c ≤ 29) :
    D ^ c / stoppedContribution scale c ≤ JetBounds.intersectionRatio c := by
  change D ^ c / (scale ^ c * levelFactor c) ≤ ((665601 : ℚ) / 10) ^ c / levelFactor c
  rw [div_mul_eq_div_div, ← div_pow]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (div_nonneg hD.le hscale.le) hcap _) (levelFactor_pos hc).le

/-- The maximum of the 29 codimension ratios, denoted `M_*` in the paper. -/
def maxRatio : ℚ :=
  (univ : Finset (Fin 29)).sup' ⟨0, mem_univ 0⟩
    (fun i => JetBounds.intersectionRatio (i.val + 1))

/-- Each of the 29 ratios is bounded by `M_*`. -/
theorem intersectionRatio_le_maxRatio {c : ℕ} (hc0 : 0 < c) (hc29 : c ≤ 29) :
    JetBounds.intersectionRatio c ≤ maxRatio := by
  let i : Fin 29 := ⟨c - 1, by omega⟩
  have hi : i.val + 1 = c := by dsimp [i]; omega
  rw [← hi, maxRatio]
  exact le_sup' (fun j : Fin 29 => JetBounds.intersectionRatio (j.val + 1)) (mem_univ i)

/-- The single maximum bounds `D^c / L_c` for every codimension from 1 to 29. -/
theorem degree_pow_div_contribution_le_maxRatio {D scale : ℚ} (hD : 0 < D)
    (hscale : 0 < scale) (hcap : D / scale ≤ 665601 / 10) {c : ℕ}
    (hc0 : 0 < c) (hc29 : c ≤ 29) :
    D ^ c / stoppedContribution scale c ≤ maxRatio :=
  (degree_pow_div_contribution_le_ratio hD hscale hcap hc29).trans
    (intersectionRatio_le_maxRatio hc0 hc29)

private theorem maxRatio_nonneg : 0 ≤ maxRatio :=
  le_trans (by decide +kernel : 0 ≤ JetBounds.intersectionRatio 1)
    (intersectionRatio_le_maxRatio (by decide) (by decide))

/-- The strict bound follows from the individual certificates in `JetBounds.intersection_bound`. -/
theorem scaled_maxRatio_lt : 32 * maxRatio < (10 : ℚ) ^ 93 := by
  rw [mul_comm]
  apply (lt_div_iff₀ (by decide : (0 : ℚ) < 32)).mp
  unfold maxRatio
  apply (sup'_lt_iff ..).mpr
  intro i _
  apply (lt_div_iff₀ (by decide : (0 : ℚ) < 32)).mpr
  rw [mul_comm]
  exact JetBounds.intersection_bound _ (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt)

private theorem ratio_lt_at_other_levels :
    ∀ i : Fin 29, i.val + 1 ≠ 28 →
      JetBounds.intersectionRatio (i.val + 1) < JetBounds.intersectionRatio 28 := by
  decide +kernel

/-- Codimension 28 attains `M_*`. -/
theorem maxRatio_eq_ratio_28 : maxRatio = JetBounds.intersectionRatio 28 := by
  refine le_antisymm ?_ (intersectionRatio_le_maxRatio (by decide) (by decide))
  unfold maxRatio
  apply (sup'_le_iff ..).mpr
  intro i _
  by_cases hi : i.val + 1 = 28
  · rw [hi]
  · exact (ratio_lt_at_other_levels i hi).le

/-- The two numerical comparisons for `32 M_*` in the paper. -/
theorem scaled_maxRatio_interval :
    (3164 : ℚ) * 10 ^ 89 < 32 * maxRatio ∧ 32 * maxRatio < (3165 : ℚ) * 10 ^ 89 := by
  rw [maxRatio_eq_ratio_28]
  decide +kernel

/-- Weighted Bézout and the component contributions for one of the two
generic-fiber calculations. The intersection estimates are inputs at each level. -/
structure ProjectionData where
  degree : ℚ
  scale : ℚ
  degree_pos : 0 < degree
  scale_pos : 0 < scale
  degree_cap : degree / scale ≤ 665601 / 10
  total : ℕ → ℚ
  stopped : ℕ → ℚ
  first_le : total 1 ≤ degree
  stopped_nonneg : ∀ c, 0 < c → c ≤ 29 → 0 ≤ stopped c
  stopped_le : ∀ c, 0 < c → c ≤ 29 → stopped c ≤ total c
  cut_le : ∀ c, 0 < c → c < 29 → total (c + 1) ≤ degree * (total c - stopped c)
  count : ℕ → ℕ
  weight : (c : ℕ) → Fin (count c) → ℚ
  weight_lower : ∀ c, 0 < c → c ≤ 29 → ∀ i, stoppedContribution scale c ≤ weight c i
  weight_sum_le : ∀ c, 0 < c → c ≤ 29 → (∑ i, weight c i) ≤ stopped c

/-- Each calculation has at most `M_*` stopped components across its 29 levels. -/
theorem ProjectionData.count_le (P : ProjectionData) :
    (∑ i ∈ range 29, (P.count (i + 1) : ℚ)) ≤ maxRatio := by
  calc
    _ ≤ ∑ i ∈ range 29, P.stopped (i + 1) / stoppedContribution P.scale (i + 1) := by
      apply sum_le_sum
      intro i hi
      have hc0 : 0 < i + 1 := Nat.succ_pos i
      have hc29 : i + 1 ≤ 29 := Nat.succ_le_of_lt (mem_range.mp hi)
      exact stopped_count_le_quotient (P.weight (i + 1))
        (stoppedContribution_pos P.scale_pos hc29)
        (P.weight_lower _ hc0 hc29) (P.weight_sum_le _ hc0 hc29)
    _ ≤ maxRatio := stopped_quotient_sum_le 29 P.degree_pos maxRatio_nonneg
      P.total P.stopped (stoppedContribution P.scale) P.first_le P.stopped_nonneg
      P.stopped_le P.cut_le fun c hc0 hc29 =>
        degree_pow_div_contribution_le_maxRatio P.degree_pos P.scale_pos P.degree_cap hc0 hc29

/-- Projection degrees on one base image and the degrees of the chosen lifts.
The lift inequality is the pole estimate, with the covering degree accounting
for pullback. The two groups use opposite orientations for the larger degree. -/
structure BaseImage where
  larger : ℕ
  smaller : ℕ
  smaller_le : smaller ≤ larger
  liftCount : ℕ
  coverDegree : Fin liftCount → ℕ
  projectiveDegree : Fin liftCount → ℕ
  cover_sum_le : (∑ i, (coverDegree i : ℚ)) ≤ 16
  lift_degree_le : ∀ i,
    (projectiveDegree i : ℚ) ≤ (coverDegree i : ℚ) * ((larger : ℚ) + smaller) / 2

/-- The sum of the two projection degrees of a base image. -/
def BaseImage.projectionSum (A : BaseImage) : ℚ := (A.larger : ℚ) + A.smaller

/-- The total projective degree of the chosen lifts of a base image. -/
def BaseImage.liftDegreeSum (A : BaseImage) : ℚ := ∑ i, (A.projectiveDegree i : ℚ)

private theorem BaseImage.liftDegreeSum_le (A : BaseImage) :
    A.liftDegreeSum ≤ 8 * A.projectionSum := by
  have hnonneg : 0 ≤ A.projectionSum := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hfactor : (16 : ℚ) / 2 = 8 := by decide +kernel
  calc
    A.liftDegreeSum ≤ ∑ i, (A.coverDegree i : ℚ) * A.projectionSum / 2 :=
      sum_le_sum fun i _ => A.lift_degree_le i
    _ = (∑ i, (A.coverDegree i : ℚ)) * (A.projectionSum / 2) := by
      simp only [mul_div_assoc, sum_mul]
    _ ≤ 16 * (A.projectionSum / 2) :=
      mul_le_mul_of_nonneg_right A.cover_sum_le (div_nonneg hnonneg (by decide))
    _ = 8 * A.projectionSum := by
      rw [← mul_div_assoc, mul_comm (16 : ℚ), mul_div_assoc, ← hfactor, mul_comm]

private theorem projection_sum_le {α : Type*} (s : Finset α) (A : α → BaseImage)
    (P : ProjectionData)
    (hfiber : (∑ b ∈ s, ((A b).larger : ℚ)) ≤ ∑ i ∈ range 29, (P.count (i + 1) : ℚ)) :
    (∑ b ∈ s, (A b).projectionSum) ≤ 2 * maxRatio := by
  calc
    _ ≤ ∑ b ∈ s, (((A b).larger : ℚ) + (A b).larger) := by
      exact sum_le_sum fun b _ =>
        add_le_add_right (Nat.cast_le.mpr (A b).smaller_le) _
    _ = 2 * (∑ b ∈ s, ((A b).larger : ℚ)) := by rw [sum_add_distrib, two_mul]
    _ ≤ 2 * maxRatio := mul_le_mul_of_nonneg_left (hfiber.trans P.count_le) (by decide)

/-- The two generic-fiber counts bound the bidegree sum of the distinct base
images by `4 M_*`. Each count is supplied as an inequality for the larger degrees. -/
theorem two_projection_degree_sum_le {α β : Type*} (s : Finset α) (t : Finset β)
    (A : α → BaseImage) (B : β → BaseImage) (P Q : ProjectionData)
    (hfiberA : (∑ b ∈ s, ((A b).larger : ℚ)) ≤ ∑ i ∈ range 29, (P.count (i + 1) : ℚ))
    (hfiberB : (∑ b ∈ t, ((B b).larger : ℚ)) ≤ ∑ i ∈ range 29, (Q.count (i + 1) : ℚ)) :
    (∑ b ∈ s, (A b).projectionSum) + (∑ b ∈ t, (B b).projectionSum) ≤ 4 * maxRatio := by
  calc
    _ ≤ 2 * maxRatio + 2 * maxRatio :=
      add_le_add (projection_sum_le s A P hfiberA) (projection_sum_le t B Q hfiberB)
    _ = 4 * maxRatio := by rw [← add_mul, show (2 : ℚ) + 2 = 4 by decide +kernel]

/-- The sum of projective degrees of the chosen lifts in both groups is
strictly below `10^93`, given the geometric inputs in `ProjectionData`,
`BaseImage` and the two generic-fiber inequalities. -/
theorem total_projective_degree_lt {α β : Type*} (s : Finset α) (t : Finset β)
    (A : α → BaseImage) (B : β → BaseImage) (P Q : ProjectionData)
    (hfiberA : (∑ b ∈ s, ((A b).larger : ℚ)) ≤ ∑ i ∈ range 29, (P.count (i + 1) : ℚ))
    (hfiberB : (∑ b ∈ t, ((B b).larger : ℚ)) ≤ ∑ i ∈ range 29, (Q.count (i + 1) : ℚ)) :
    (∑ b ∈ s, (A b).liftDegreeSum) + (∑ b ∈ t, (B b).liftDegreeSum) < (10 : ℚ) ^ 93 := by
  calc
    _ ≤ (∑ b ∈ s, 8 * (A b).projectionSum) + (∑ b ∈ t, 8 * (B b).projectionSum) :=
      add_le_add (sum_le_sum fun b _ => (A b).liftDegreeSum_le)
        (sum_le_sum fun b _ => (B b).liftDegreeSum_le)
    _ = 8 * ((∑ b ∈ s, (A b).projectionSum) + (∑ b ∈ t, (B b).projectionSum)) := by
      simp only [mul_add, mul_sum]
    _ ≤ 8 * (4 * maxRatio) := mul_le_mul_of_nonneg_left
      (two_projection_degree_sum_le s t A B P Q hfiberA hfiberB) (by decide)
    _ = 32 * maxRatio := by rw [← mul_assoc, show (8 : ℚ) * 4 = 32 by decide +kernel]
    _ < (10 : ℚ) ^ 93 := scaled_maxRatio_lt

end UnitSquare.Intersections
