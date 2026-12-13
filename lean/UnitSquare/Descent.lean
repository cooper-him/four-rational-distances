module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Nat.Find

/-!
# What is needed from the Tate–Shafarevich group

The group below is arbitrary. The intended instance is Sha(J/Q), where J is
the Jacobian of a surviving genus-one normalization. No part of BSD, the
Kummer sequence, or the computation of a Selmer set is assumed as a Lean
axiom. Those arithmetic inputs are parameters of the application.

The proof uses no bound supplied by a height search for a generator.
Even when the group is infinite, finiteness of its p-primary parts at the
primes dividing N suffices for the obstruction to N-power division.
-/

@[expose] public section

namespace UnitSquare.Descent

variable {A : Type*} [AddCommGroup A]

/-- The subgroup killed elementwise by powers of n, viewed as a set. -/
def primaryPart (A : Type*) [AddCommGroup A] (n : ℕ) : Set A :=
  {x | ∃ k : ℕ, n ^ k • x = 0}

/-- Only these primary parts are required. -/
def LocalFiniteness (A : Type*) [AddCommGroup A] (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → (primaryPart A p).Finite

theorem of_finite [Finite A] (n : ℕ) : LocalFiniteness A n :=
  fun _ _ _ => Set.toFinite _

theorem kill_later (p : ℕ) {u v : ℕ} {x : A} (h : p ^ u • x = 0)
    (huv : u ≤ v) : p ^ v • x = 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le huv
  rw [Nat.pow_add, mul_nsmul, h, nsmul_zero]

/-- On a finite set, elementwise annihilation by p-powers is uniform. -/
theorem uniform_on_finite (p : ℕ) {S : Set A} (hf : S.Finite)
    (ht : S ⊆ primaryPart A p) : ∃ u : ℕ, ∀ x ∈ S, p ^ u • x = 0 := by
  induction S, hf using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a S _ _ ih =>
    obtain ⟨u, hu⟩ := ht (Set.mem_insert a S)
    obtain ⟨v, hv⟩ := ih (fun _ hx => ht (Set.mem_insert_of_mem a hx))
    refine ⟨max u v, ?_⟩
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | h
    · exact kill_later p hu (le_max_left ..)
    · exact kill_later p (hv x h) (le_max_right ..)

/-- The induction does not need a factorization oracle or coprime factors.
If (p*m)^k kills x, then m^k*x is p-primary. A bounded p-power
therefore moves x into the m-primary part. -/
theorem uniform_exponent (n : ℕ) (hn : 0 < n) (hf : LocalFiniteness A n) :
    ∃ u : ℕ, ∀ x ∈ primaryPart A n, n ^ u • x = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst n
      refine ⟨0, ?_⟩
      rintro x ⟨j, hj⟩
      simpa using hj
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
    let m := n / p
    have hm : p * m = n := Nat.mul_div_cancel' hd
    have hm0 : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hd) hp.pos
    have hm_lt : m < n := Nat.div_lt_self hn hp.one_lt
    have hfm : LocalFiniteness A m := by
      intro q hq hqm
      apply hf q hq
      rw [← hm]
      exact dvd_mul_of_dvd_right hqm _
    obtain ⟨u, hu⟩ := uniform_on_finite p (hf p hp hd) (fun _ h => h)
    obtain ⟨v, hv⟩ := ih m hm_lt hm0 hfm
    refine ⟨max u v, ?_⟩
    rintro x ⟨k, hk⟩
    rw [← hm, Nat.mul_pow, Nat.mul_comm, mul_nsmul] at hk
    have ha := hu (m ^ k • x) ⟨k, hk⟩
    have hb : m ^ k • (p ^ u • x) = 0 := by
      rw [← mul_nsmul, Nat.mul_comm, mul_nsmul]
      exact ha
    have hc := kill_later m (hv (p ^ u • x) ⟨k, hb⟩) (le_max_right u v)
    rw [← mul_nsmul, Nat.mul_comm, mul_nsmul] at hc
    have hz := kill_later p hc (le_max_left u v)
    rw [← hm, Nat.mul_pow, Nat.mul_comm, mul_nsmul]
    exact hz

/-- If the torsor class is nonzero and killed by m, some level of the
(2m)^k descent must fail. The quantified source is needed to represent
the existence of a locally soluble covering torsor. -/
theorem some_empty_level {m : ℕ} (hm : 0 < m) (hf : LocalFiniteness A (2 * m))
    {c : A} (hc : m • c = 0) (hne : c ≠ 0) :
    ∃ k : ℕ, ¬ ∃ b : A, (2 * m) ^ (k + 1) • b = c := by
  obtain ⟨u, hu⟩ := uniform_exponent (2 * m) (by omega) hf
  refine ⟨u, ?_⟩
  rintro ⟨b, hb⟩
  have ht : b ∈ primaryPart A (2 * m) := by
    refine ⟨u + 1 + 1, ?_⟩
    rw [Nat.pow_succ, mul_nsmul, hb, Nat.mul_comm, mul_nsmul, hc, nsmul_zero]
  exact hne (hb.symm.trans (kill_later (2 * m) (hu b ht) (by omega)))

/-- Data for the locally soluble torsor, with a Boolean Selmer-set test.
The parameter is one less than the actual exponent. -/
structure TorsorTest (A : Type*) [AddCommGroup A] (m : ℕ) (hasPoint : Prop) where
  cls : A
  period : m • cls = 0
  trivial : hasPoint ↔ cls = 0
  soluble : ℕ → Bool
  spec : ∀ k, soluble k = true ↔ ∃ b : A, (2 * m) ^ (k + 1) • b = cls

theorem TorsorTest.detection {m : ℕ} {hasPoint : Prop} (D : TorsorTest A m hasPoint)
    (hm : 0 < m) (hf : LocalFiniteness A (2 * m)) :
    (∃ k, D.soluble k = false) ↔ ¬ hasPoint := by
  constructor
  · rintro ⟨k, hk⟩ hx
    have h := (D.spec k).mpr ⟨0, by rw [nsmul_zero, D.trivial.mp hx]⟩
    rw [hk] at h
    contradiction
  · intro hx
    obtain ⟨k, hk⟩ := some_empty_level hm hf D.period (fun h => hx (D.trivial.mpr h))
    exact ⟨k, Bool.eq_false_iff.mpr (fun h => hk ((D.spec k).mp h))⟩

end UnitSquare.Descent
