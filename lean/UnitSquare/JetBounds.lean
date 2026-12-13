module

public import Init.Data.Rat.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Numerical certificates for the length-29 jet bound

This file checks the rational expressions from Sections 3 and 4
and the supplemental exact rational computation. The statements concern the node-volume margin
and the codimension ratios.
-/

@[expose] public section

namespace UnitSquare.JetBounds

/-- The Section 4 ratio at codimension `c` for `s = 29` and
`100 q = 665601 / 10`. Both products range over `0, …, c - 1`. -/
def intersectionRatio (c : Nat) : Rat :=
  let thresholdGaps := (List.range c).map fun (i : Nat) =>
    ((c : Rat) / 29) ^ 5 - ((i : Rat) / 29) ^ 5
  let weightRatios := (List.range c).map fun (j : Nat) =>
    (1 + 100 * (j : Rat)) / (31 - (j : Rat))
  ((665601 : Rat) / 10) ^ c / (thresholdGaps.prod * weightRatios.prod)

private theorem intersectionBoundsFin :
    ∀ i : Fin 29, 32 * intersectionRatio (i.val + 1) < (10 : Rat) ^ 93 := by
  decide +kernel

/-- Each of the 29 codimension ratios, multiplied by 32, is below `10^93`. -/
theorem intersection_bound (c : Nat) (hc0 : 0 < c) (hc29 : c ≤ 29) :
    32 * intersectionRatio c < (10 : Rat) ^ 93 := by
  have hi : c - 1 < 29 := by omega
  have hc : c - 1 + 1 = c := by omega
  simpa only [hc] using intersectionBoundsFin ⟨c - 1, hi⟩

/-- The positive part of the vertex value `1 - i h` for `h = 1 / 15`. -/
def positiveVertex (i : Nat) : Rat :=
  max 0 (1 - (i : Rat) / 15)

/-- The first divided difference of `x ↦ max(0,x)^58` at
`1` and `1 - i / 15`. At `i = 0` it is the derivative at 1. -/
def dividedSlope (i : Nat) : Rat :=
  if i = 0 then 58
  else (1 - positiveVertex i ^ 58) / ((i : Rat) / 15)

/-- The second divided difference at `1, 1 - i / 15, 1 - j / 15`
divided by `57 * 58`. The repeated nodes use the derivative limits. -/
def triangleVolume (i j : Nat) : Rat :=
  if i = j then
    if i = 0 then 1 / 2
    else (dividedSlope i - 58 * positiveVertex i ^ 57) / ((i : Rat) / 15 * 57 * 58)
  else
    (dividedSlope i - dividedSlope j) /
      (((j : Rat) - (i : Rat)) / 15 * 57 * 58)

/-- The inclusion-exclusion coefficient using the executable binomial formula. -/
def signedBinomial (i : Nat) : Rat :=
  (-1 : Rat) ^ i * (Nat.fast_choose 28 i : Rat)

/-- The executable coefficient equals the coefficient in the inclusion-exclusion sum. -/
theorem signedBinomial_eq (i : Nat) :
    signedBinomial i = (-1 : Rat) ^ i * (Nat.choose 28 i : Rat) := by
  rw [signedBinomial, Nat.choose_eq_fast_choose]

/-- The incoming triangular volume in the node count.
Both indices range from 0 to 28 and the triangle scale is `4 h^2`. -/
def incomingVolume : Rat :=
  let indices := List.range 29
  let weightedSum := (indices.map fun i =>
    (indices.map fun j =>
      signedBinomial i * signedBinomial j * triangleVolume (2 * i) (2 * j)).sum).sum
  4 / (15 : Rat) ^ 2 * weightedSum

/-- The volume subtracted in the node count.
The first index ranges from 1 to 28 and the second from 0 to 28. -/
def removedVolume : Rat :=
  let weightedSum := ((List.range' 1 28).map fun i =>
    ((List.range 29).map fun j =>
      signedBinomial i * signedBinomial j * triangleVolume i (i + j)).sum).sum
  (-4 : Rat) / (15 : Rat) ^ 2 * weightedSum

/-- The first harmonic sum `H_28`. -/
def harmonicSum : Rat :=
  ((List.range' 1 28).map fun (j : Nat) => 1 / (j : Rat)).sum

/-- The reciprocal-square sum `S_28`. -/
def harmonicSquareSum : Rat :=
  ((List.range' 1 28).map fun (j : Nat) => 1 / (j : Rat) ^ 2).sum

/-- The per-node cost in the node count with `m = 28`. -/
def nodeCost : Rat :=
  2 * harmonicSquareSum / (57 * 58) + incomingVolume - removedVolume

/-- The length-29 margin `E(ab) - 2 ξ E(a) - 5 C` with `ξ = 1 / 640`. -/
def nodeMargin : Rat :=
  harmonicSum ^ 2 / (57 * 58) - (2 / 640) * (harmonicSum / 57) - 5 * nodeCost

/-- The length-29 node-volume margin strictly exceeds `66 / 10^7`. -/
theorem volume_margin_bound : (66 : Rat) / 10 ^ 7 < nodeMargin := by
  decide +kernel

/-- All three intervals printed in the evaluation of the margin. -/
theorem volume_intervals :
    (8707222 < 10 ^ 11 * incomingVolume ∧ 10 ^ 11 * incomingVolume < 8707224) ∧
    (17235410 < 10 ^ 11 * removedVolume ∧ 10 ^ 11 * removedVolume < 17235413) ∧
    (66795862231873677 < 10 ^ 22 * nodeMargin ∧
      10 ^ 22 * nodeMargin < 66795862231873678) := by
  decide +kernel

/-- With δ ≤ 1624/A and t₀ ≥ A/2, this is the uniform upper estimate
for the finite-mesh and triangle-count errors. -/
def meshError : Rat :=
  let A : Rat := 640 * 10 ^ 16
  let δ := 1624 / A
  let e := (1 + δ) ^ 56 - 1
  (16 + 2 / 640) * (20 * e + 60 * δ) + 612 / A

theorem mesh_bound : meshError < 1 / (10 : Rat) ^ 7 := by
  decide +kernel

theorem section_surplus : 0 < nodeMargin - meshError := by
  decide +kernel

end UnitSquare.JetBounds
