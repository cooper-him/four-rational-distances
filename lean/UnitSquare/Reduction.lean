module

public import UnitSquare.Clear
public import UnitSquare.Decision

/-!
# Conditional reduction of the full unit-square question

The inputs include the component list and normalization data, arithmetic
algorithms on curves, and four separately stated height inputs. The
arithmetic algorithms are used via specific tests, rather than a presumed
decision procedure for the open subset. Neither a proof of the external
one-target obstruction nor the computation of the geometric list is part
of this Lean library.

The program has a natural number argument T. The main theorem instantiates
T with the paper's symbolic threshold. It should never be evaluated at
that threshold on a physical computer.
-/

@[expose] public section

namespace UnitSquare.Reduction

open UnitSquare.Height UnitSquare.Distance UnitSquare.Descent UnitSquare.Decision

/-- The allowed points are those not above deleted singular or boundary
points. In the first case, emptiness is witnessed by a local failure. -/
inductive Method {P : Type} (allowed : P → Bool) where
  | localFailure (localPoints : Type) (loc : P → localPoints) (empty : IsEmpty localPoints)
  | genusZero (localTest : Bool) (hasse : localTest = true ↔ Nonempty P)
      (parametrization : Nonempty P → Infinite P)
  | unpointed (allGood : ∀ p, allowed p = true) (enum : Enumeration P)
      {A : Type} [AddCommGroup A] {m : ℕ} (D : TorsorTest A m (Nonempty P))
      (positive : 0 < m) (hf : LocalFiniteness A (2 * m))
  | pointed (enum : Enumeration P) (tors : List P) (size : ℕ → ℕ)
      {A : Type} [AddCommGroup A] {r : ℕ} (counts : OrderFormula A r size)
      (hf : (primaryPart A 2).Finite)
      (pos : 0 < r → Infinite P) (zero : r = 0 → ∀ x, x ∈ tors)

/-- Run a single normalization. The mathematical structure of the curve
is used only in the proofs of correctness of the stage tests. -/
def Method.search {P : Type} {allowed : P → Bool} (method : Method allowed)
    (fin : {x | allowed x ≠ true}.Finite) : Search :=
  match method with
  | .localFailure _ loc empty =>
    checked (∃ x, allowed x = true) false
      ⟨fun h => False.elim (by contradiction), fun ⟨x, _⟩ => (empty.false (loc x)).elim⟩
  | .genusZero test hasse param => conic allowed fin test hasse param
  | @Method.unpointed _ _ allGood e A inst m D hm hf =>
    @Decision.torsor P A inst m allowed allGood e D hm hf
  | @Method.pointed _ _ e tors size A inst r counts hf pos zero =>
    @Decision.pointed P A inst allowed fin e tors size r counts hf pos zero

theorem Method.search_goal {P : Type} {allowed : P → Bool} (method : Method allowed)
    (fin : {x | allowed x ≠ true}.Finite) :
    (method.search fin).goal ↔ ∃ x, allowed x = true := by
  cases method <;> exact Iff.rfl

variable {Curve : Type*} (X : ExceptionData Curve)

/-- An arithmetic normalization interface. Its rational points may be an
empty type. The image of the allowed locus is exactly the smooth part of
the given component in the open distance surface. -/
structure Normalization (c : Curve) where
  points : Type
  allowed : points → Bool
  finiteDeletion : {x | allowed x ≠ true}.Finite
  graph : points → Candidate → Prop
  forward : ∀ x, allowed x = true → ∃ p, graph x p ∧ X.smoothContains c p
  backward : ∀ p, X.smoothContains c p → ∃ x, graph x p ∧ allowed x = true
  method : Method allowed

/-- Finite algebraic enumeration is an input, separated from the
conditional arithmetic tests on the individual normalizations. -/
structure Family where
  components : List {c : Curve // IsException X c}
  exhaustive : ∀ c, c ∈ components
  data : ∀ c : {c : Curve // IsException X c}, Normalization X c.val

variable {X}

def Family.jobs (L : Family X) : List Search :=
  L.components.map fun c => (L.data c).method.search (L.data c).finiteDeletion

theorem Family.jobs_spec (L : Family X) :
    runList L.jobs = true ↔ ∃ c, IsException X c ∧ ∃ p, X.smoothContains c p := by
  simp only [runList_spec, Family.jobs, List.mem_map]
  constructor
  · rintro ⟨s, ⟨c, _, rfl⟩, hs⟩
    obtain ⟨x, hx⟩ := (Method.search_goal _ _).mp hs
    obtain ⟨p, _, hp⟩ := (L.data c).forward x hx
    exact ⟨c.val, c.property, p, hp⟩
  · rintro ⟨c, hc, p, hp⟩
    let b : {c : Curve // IsException X c} := ⟨c, hc⟩
    obtain ⟨x, _, hx⟩ := (L.data b).backward p hp
    refine ⟨_, ⟨b, L.exhaustive b, rfl⟩, ?_⟩
    exact (Method.search_goal _ _).mpr ⟨x, hx⟩

/-- The two finite branches, conditional on the supplied data.
The second branch is evaluated only if the finite box is empty. -/
def procedure (T : ℕ) (L : Family X) : Bool :=
  Box.search (2 * 3 ^ T) || runList L.jobs

theorem procedure_spec (T : ℕ) (L : Family X)
    (height : ∀ p : Candidate, (Gaussian.coords p).height ≤ (T : ℝ) ∨
      ∃ c, IsException X c ∧ X.smoothContains c p) :
    procedure T L = true ↔ ∃ x y : ℝ, HasRationalDistances x y := by
  rw [procedure, Bool.or_eq_true, Box.search_spec, L.jobs_spec, Clear.real_iff]
  constructor
  · rintro (⟨r, hr, _⟩ | ⟨_, _, p, _⟩)
    · exact ⟨Clear.candidate r hr⟩
    · exact ⟨p⟩
  · rintro ⟨p⟩
    rcases height p with h | ⟨c, hc, hp⟩
    · exact Or.inl ⟨Clear.distances p, Clear.affine p, Clear.bounded_of_height p _ T h⟩
    · exact Or.inr ⟨c, hc, p, hp⟩

/-- Main implication. It uses the four specified mathematical inputs
individually, not a height dichotomy or an answer to the original problem. -/
theorem conditional_decision
    {Equation Model Mark : Type*}
    (J : EquationData Equation) (P : PlaneData Model Mark) (L : Family X)
    (hEquation : LowEquationInput J (fun p => (Gaussian.coords p).height) equationBound)
    (hDescent : CurveDescentInput J P X (fun p => (Gaussian.coords p).height) equationBound
      (planeDegreeBound equationBound) (descentFactor equationBound))
    (hUpper : UpperContactInput P (planeDegreeBound equationBound)
      (upperCountConstant (planeDegreeBound equationBound)))
    (hLower : LowerContactInput P (planeDegreeBound equationBound)
      (markCountConstant (planeDegreeBound equationBound * (planeDegreeBound equationBound - 1)))) :
    procedure squareHeightBound L = true ↔ ∃ x y : ℝ, HasRationalDistances x y :=
  procedure_spec _ L
    (square_height_or_low_genus J P X Gaussian.coords hEquation hDescent hUpper hLower)

end UnitSquare.Reduction
