module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# The first change of the optimal set in Erdős problem 856

Fix `k ≥ 3`. Among the subsets of `{1, ..., N}` without `k` distinct members whose pairwise
least common multiples all coincide, we look for the largest sum of reciprocals. Up to an
explicit threshold the unique optimal set consists of the integers whose number of distinct
prime factors is not `k - 1`. At the threshold a single integer `x` is replaced by its
multiples `x * p`, with `p` running through the primes up to `T / x` that do not divide `x`.
The growth of the optimum as `N` tends to infinity is outside the scope of these statements.
-/

namespace FirstChange856
open Finset

-- Source: google-deepmind/formal-conjectures, FormalConjectures/ErdosProblems/856.lean
-- Copyright 2026 The Formal Conjectures Authors. Apache License, Version 2.0.
-- HasEqualLcmTuple and f are reproduced in a separate namespace.
-- No proposed answer or conjecture is imported.
/-- Some k-element subset has a single common LCM for every pair of distinct members. -/
def HasEqualLcmTuple (k : ℕ) (A : Finset ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ A ∧ S.card = k ∧ ∃ L : ℕ, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.lcm a b = L

/-- Supremum of reciprocal sums over subsets of [1,N] avoiding such k-tuples. -/
noncomputable def f (k N : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ¬ HasEqualLcmTuple k A ∧
    s = ∑ n ∈ A, (n : ℝ)⁻¹}

/-- `S` avoids such `k`-tuples in `[1, N]` and strictly beats every other set that does. -/
def IsUniqueMax (k N : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Icc 1 N ∧ ¬ HasEqualLcmTuple k S ∧
  ∀ B : Finset ℕ, B ⊆ Icc 1 N → ¬ HasEqualLcmTuple k B → B ≠ S →
    (∑ n ∈ B, (n : ℝ)⁻¹) < ∑ n ∈ S, (n : ℝ)⁻¹

/-- The primes `p ≤ t` that do not divide `x`. -/
def freshPrimes (x t : ℕ) : Finset ℕ := (Icc 1 t).filter fun p => p.Prime ∧ ¬ p ∣ x

/-- The sum of `1 / p` over the primes `p ≤ t` that do not divide `x`. -/
def primeSum (x t : ℕ) : ℚ := ∑ p ∈ freshPrimes x t, (p : ℚ)⁻¹

/-- The integer `x` has exactly `k - 2` distinct prime factors, and the primes up to `N / x`
that do not divide `x` have reciprocal sum greater than 1. -/
def IsCritical (k N x : ℕ) : Prop :=
  x.primeFactors.card + 2 = k ∧ 1 < primeSum x (N / x)

/-- `T` is the least bound for which some integer is critical. -/
def IsThreshold (k T : ℕ) : Prop := IsLeast {N | ∃ x, IsCritical k N x} T

/-- The integers up to `N` whose number of distinct prime factors is not `k - 1`. -/
def baseSet (k N : ℕ) : Finset ℕ := (Icc 1 N).filter fun n => n.primeFactors.card + 1 ≠ k

/-- The set `baseSet k N` with `x` replaced by its multiples `x * p`, where `p ≤ N / x` runs
through the primes not dividing `x`. -/
def swapSet (k N x : ℕ) : Finset ℕ :=
  (baseSet k N).erase x ∪ (freshPrimes x (N / x)).image (x * ·)

variable {k N T : ℕ}

/-- The threshold exists for each `k ≥ 3`. -/
theorem exists_threshold (hk : 3 ≤ k) : ∃ T, IsThreshold k T := by
  sorry

/-- The threshold is at most five times the product of any `k - 2` distinct primes above 5. -/
theorem threshold_le {R : Finset ℕ} (hT : IsThreshold k T) (hR : ∀ p ∈ R, p.Prime ∧ 5 < p)
    (hc : R.card + 2 = k) : T ≤ 5 * ∏ p ∈ R, p := by
  sorry

/-- Below the threshold `baseSet k N` is the unique optimal set. -/
theorem before_threshold (hk : 3 ≤ k) (hT : IsThreshold k T) (hN : N < T) :
    IsUniqueMax k N (baseSet k N) := by
  sorry

/-- At the threshold `T = x * q` the unique optimal set replaces one integer `x`. Here `x` is
the critical number with the largest gain, and the optimum increases by exactly that gain. -/
theorem at_threshold (hk : 3 ≤ k) (hT : IsThreshold k T) :
    ∃ x q : ℕ, q.Prime ∧ ¬ q ∣ x ∧ Squarefree x ∧ T = x * q ∧ IsCritical k T x ∧
      IsUniqueMax k T (swapSet k T x) ∧
      (∀ y, IsCritical k T y → y ≠ x →
        (primeSum y (T / y) - 1) / y < (primeSum x q - 1) / x) ∧
      f k T = f k (T - 1) + (((primeSum x q - 1) / x : ℚ) : ℝ) := by
  sorry

/-- The threshold is the first bound at which `baseSet k N` is not the unique optimal set. -/
theorem first_change (hk : 3 ≤ k) (hT : IsThreshold k T) :
    IsLeast {N | ¬ IsUniqueMax k N (baseSet k N)} T := by
  sorry

/-- For triples the threshold is 35. -/
theorem threshold_three : IsThreshold 3 35 := by
  sorry

/-- For quadruples the threshold is 385. -/
theorem threshold_four : IsThreshold 4 385 := by
  sorry

/-- For triples, the optimal set at 35 replaces 7 by 14, 21 and 35, with gain `1 / 210`. -/
theorem triples_at_thirty_five :
    IsUniqueMax 3 35 ((baseSet 3 35).erase 7 ∪ {14, 21, 35}) ∧ f 3 35 = f 3 34 + 1 / 210 := by
  sorry

/-- The values 35 and 385 suggest five times the product of `k - 2` consecutive primes from 7
on. For `k = 10` the threshold is smaller than that. -/
theorem threshold_ten_lt (hT : IsThreshold 10 T) :
    T < 5 * (7 * 11 * 13 * 17 * 19 * 23 * 29 * 31) := by
  sorry

end FirstChange856
end
