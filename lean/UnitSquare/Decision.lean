module

public import UnitSquare.Rank

/-!
# A terminating schedule for open subsets of genus-zero and genus-one curves

Each search stage uses Boolean tests with explicit specifications, not an
oracle deciding the original question. The stage tests themselves (e.g.
an n-descent or an enumeration of the rational torsion points) are inputs.
The data passed to 'Nat.find' do not include an upper bound on the first
successful stage.

Use 'torsor' if the deleted finite set has no rational point, 'pointed'
if a rational point has already been found, and 'conic' for genus zero.
A failed local test is a separate finite rejection.
-/

@[expose] public section

namespace UnitSquare.Decision

open UnitSquare.Descent

/-- An enumerator may skip stages. Every object must appear somewhere. -/
structure Enumeration (P : Type*) where
  get : ℕ → Option P
  complete : ∀ x : P, ∃ k, get k = some x

def hit {P : Type*} (e : Enumeration P) (good : P → Bool) (k : ℕ) : Bool :=
  (e.get k).any good

theorem hit_iff {P : Type*} (e : Enumeration P) (good : P → Bool) :
    (∃ k, hit e good k = true) ↔ ∃ x, good x = true := by
  constructor
  · rintro ⟨k, hk⟩
    unfold hit at hk
    cases h : e.get k with
    | none => simp [h] at hk
    | some x => exact ⟨x, by simpa [h] using hk⟩
  · rintro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := e.complete x
    exact ⟨k, by simp [hit, hk, hx]⟩

/-- Two enumerable sets of stages with complementary nonemptiness. -/
structure Search where
  goal : Prop
  yes : ℕ → Bool
  no : ℕ → Bool
  positive : (∃ k, yes k = true) ↔ goal
  negative : (∃ k, no k = true) ↔ ¬ goal

theorem Search.stops (s : Search) : ∃ k, (s.yes k || s.no k) = true := by
  by_cases h : s.goal
  · obtain ⟨k, hk⟩ := s.positive.mpr h
    exact ⟨k, by simp [hk]⟩
  · obtain ⟨k, hk⟩ := s.negative.mpr h
    exact ⟨k, by simp [hk]⟩

/-- Executable, testing k = 0, 1, 2, ... . The stopping proof is erased. -/
def Search.run (s : Search) : Bool := s.yes (Nat.find s.stops)

theorem Search.run_spec (s : Search) : s.run = true ↔ s.goal := by
  constructor
  · exact fun h => s.positive.mp ⟨_, h⟩
  · intro hg
    rcases (Bool.or_eq_true ..).mp (Nat.find_spec s.stops) with h | h
    · exact h
    · exact False.elim (s.negative.mp ⟨_, h⟩ hg)

/-- A finite decision, e.g. for an isolated point or a failed local test. -/
def checked (goal : Prop) (value : Bool) (spec : value = true ↔ goal) : Search where
  goal := goal
  yes := fun _ => value
  no := fun _ => !value
  positive := by simpa using spec
  negative := by simp [← spec]

/-- A genus-zero normalization with a finite deletion. Once C(Q) is
nonempty, a rational parametrization gives infinitely many points. -/
def conic {P : Type*} (good : P → Bool)
    (deleted : {x | good x ≠ true}.Finite)
    (localTest : Bool) (hasse : localTest = true ↔ Nonempty P)
    (parametrization : Nonempty P → Infinite P) : Search :=
  checked (∃ x, good x = true) localTest (by
    rw [hasse]
    constructor
    · intro hp
      have := parametrization hp
      obtain ⟨x, _, hx⟩ := Set.infinite_univ.exists_notMem_finite deleted
      exact ⟨x, not_not.mp hx⟩
    · rintro ⟨x, _⟩
      exact ⟨x⟩)

/-- Genus one, locally soluble, with no rational points among the deleted
points. Here enumeration may run on the entire projective curve. -/
def torsor {P A : Type*} [AddCommGroup A] {m : ℕ}
    (good : P → Bool) (allGood : ∀ x, good x = true)
    (e : Enumeration P) (D : TorsorTest A m (Nonempty P))
    (hm : 0 < m) (hf : LocalFiniteness A (2 * m)) : Search where
  goal := ∃ x, good x = true
  yes := hit e good
  no := fun k => !D.soluble k
  positive := hit_iff _ _
  negative := by
    have h : (∃ x, good x = true) ↔ Nonempty P :=
      ⟨fun ⟨x, _⟩ => ⟨x⟩, fun ⟨x⟩ => ⟨x, allGood x⟩⟩
    rw [h, ← D.detection hm hf]
    simp

/-- Genus one with a known rational origin. 'tors' is an exact list of
rational torsion points, not a list of all the rational points. Only in
rank zero is its exhaustiveness on the whole group used. -/
def pointed {P A : Type*} [AddCommGroup A] (good : P → Bool)
    (deleted : {x | good x ≠ true}.Finite)
    (e : Enumeration P) (tors : List P) (size : ℕ → ℕ)
    {r : ℕ} (counts : OrderFormula A r size) (hf : (primaryPart A 2).Finite)
    (pos : 0 < r → Infinite P) (zero : r = 0 → ∀ x, x ∈ tors) : Search where
  goal := ∃ x, good x = true
  yes := hit e good
  no := fun k => !(tors.any good) && decide (size k < 2 ^ (k + 1))
  positive := hit_iff _ _
  negative := by
    constructor
    · rintro ⟨k, hk⟩ ⟨x, hx⟩
      obtain ⟨ht, hs⟩ := Bool.and_eq_true_iff.mp hk
      have hzero := (small_order_iff hf counts).mp ⟨k, of_decide_eq_true hs⟩
      have hyes : tors.any good = true := List.any_eq_true.mpr ⟨x, zero hzero x, hx⟩
      simp [hyes] at ht
    · intro hx
      have hzero : r = 0 := by
        by_contra hn
        obtain ⟨x, h⟩ := outside_finite deleted pos (Nat.pos_of_ne_zero hn)
        exact hx ⟨x, not_not.mp h⟩
      obtain ⟨k, hk⟩ := (small_order_iff hf counts).mpr hzero
      have ht : tors.any good = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨x, _, hx'⟩ := List.any_eq_true.mp h
        exact hx ⟨x, hx'⟩
      exact ⟨k, by simp [ht, hk]⟩

/-- One finite family suffices, even if its length is not known in advance. -/
def runList (tasks : List Search) : Bool := tasks.any Search.run

theorem runList_spec (tasks : List Search) :
    runList tasks = true ↔ ∃ s ∈ tasks, s.goal := by
  simp only [runList, List.any_eq_true, Search.run_spec]

end UnitSquare.Decision
