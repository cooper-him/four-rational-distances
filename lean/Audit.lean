import UnitSquare

/-!
Run with 'lake env lean Audit.lean' after 'lake build'.
Check dependencies of the key statements and exercise two small finite tests.
No command in this file evaluates the large constants in the paper.
-/

#print axioms UnitSquare.Distance.exists_real_iff_exists_affineModel
#print axioms UnitSquare.Distance.AffineModel.allNonzero
#print axioms UnitSquare.Gaussian.exists_coordinates
#print axioms UnitSquare.Gaussian.norms_le
#print axioms UnitSquare.Box.search_spec
#print axioms UnitSquare.Clear.bounded_of_height
#print axioms UnitSquare.NormSquare.commonDenominator_dvd_iff
#print axioms UnitSquare.NormSquare.norm_square
#print axioms UnitSquare.JetBounds.volume_margin_bound
#print axioms UnitSquare.JetBounds.volume_intervals
#print axioms UnitSquare.JetBounds.mesh_bound
#print axioms UnitSquare.JetBounds.section_surplus
#print axioms UnitSquare.JetBounds.intersection_bound
#print axioms UnitSquare.Intersections.scaled_maxRatio_interval
#print axioms UnitSquare.Intersections.total_projective_degree_lt
#print axioms UnitSquare.Height.finite_exception_family
#print axioms UnitSquare.Height.contact_slope_gap
#print axioms UnitSquare.Height.square_height_or_low_genus
#print axioms UnitSquare.Descent.uniform_exponent
#print axioms UnitSquare.Descent.some_empty_level
#print axioms UnitSquare.Descent.TorsorTest.detection
#print axioms UnitSquare.Descent.small_order_iff
#print axioms UnitSquare.Decision.Search.run_spec
#print axioms UnitSquare.Decision.runList_spec
#print axioms UnitSquare.Reduction.conditional_decision

-- Inspect every remaining argument of the final implication.
#check UnitSquare.Reduction.conditional_decision

-- A box of size four is a small executable test only.
#guard UnitSquare.Box.search 4 == false

-- The first three stages of this example see no certificate.
private def delayed (b : Bool) : UnitSquare.Decision.Search where
  goal := b = true
  yes k := b && decide (k = 3)
  no k := !b && decide (k = 5)
  positive := by cases b <;> simp
  negative := by cases b <;> simp

#guard (delayed true).run == true
#guard (delayed false).run == false
#guard UnitSquare.Decision.runList [delayed false, delayed true] == true
