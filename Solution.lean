module

public import FirstChange.Threshold
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-!
# The first change of the optimal set in Erdős problem 856

The modules in `FirstChange` contain the argument, for sums of rational numbers. This file
adds the supremum `f` and the strict form of uniqueness, and states the results.
-/

namespace FirstChange856
open Finset

-- Source: google-deepmind/formal-conjectures, FormalConjectures/ErdosProblems/856.lean
-- Copyright 2026 The Formal Conjectures Authors. Apache License, Version 2.0.
-- f is reproduced in a separate namespace. No proposed answer or conjecture is imported.
/-- Supremum of reciprocal sums over subsets of [1,N] avoiding such k-tuples. -/
noncomputable def f (k N : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ ¬ HasEqualLcmTuple k A ∧
    s = ∑ n ∈ A, (n : ℝ)⁻¹}

/-- `S` avoids such `k`-tuples in `[1, N]` and strictly beats every other set that does. -/
def IsUniqueMax (k N : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Icc 1 N ∧ ¬ HasEqualLcmTuple k S ∧
  ∀ B : Finset ℕ, B ⊆ Icc 1 N → ¬ HasEqualLcmTuple k B → B ≠ S →
    (∑ n ∈ B, (n : ℝ)⁻¹) < ∑ n ∈ S, (n : ℝ)⁻¹

variable {k N T : ℕ}

theorem cast_weight (S : Finset ℕ) : ((weight S : ℚ) : ℝ) = ∑ n ∈ S, (n : ℝ)⁻¹ := by
  unfold weight
  push_cast
  rfl

theorem Optimal.value {S : Finset ℕ} (h : Optimal k N S) : f k N = ((weight S : ℚ) : ℝ) := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨S, h.sub, h.free, cast_weight S⟩, ?_⟩
  rintro s ⟨B, hB, hf, rfl⟩
  rw [← cast_weight]
  exact_mod_cast h.max B hB hf

theorem isUniqueMax_of_iff {S : Finset ℕ} (h : ∀ A, Optimal k N A ↔ A = S) :
    IsUniqueMax k N S := by
  have hS : Optimal k N S := (h S).mpr rfl
  refine ⟨hS.sub, hS.free, fun B hB hf hne => ?_⟩
  have h1 := hS.max B hB hf
  have h2 : weight B ≠ weight S := fun e =>
    hne ((h B).mp ⟨hB, hf, fun C hC hf' => (hS.max C hC hf').trans e.ge⟩)
  rw [← cast_weight, ← cast_weight]
  exact_mod_cast lt_of_le_of_ne h1 h2

theorem optimal_iff_baseSet (hk : 3 ≤ k) (hT : IsThreshold k T) (hN : N < T) (A : Finset ℕ) :
    Optimal k N A ↔ A = baseSet k N := by
  have hs := hT.smallRange.mono hN.le
  have hno : ∀ x, ¬ IsCritical k N x := fun x hx => hN.not_ge (hT.2 ⟨x, hx⟩)
  refine ⟨fun h => h.eq_baseSet hs hk hno, fun e => ?_⟩
  obtain ⟨B, hB⟩ := exists_optimal (k := k) (by omega) N
  rw [e, ← hB.eq_baseSet hs hk hno]
  exact hB

/-- The threshold is at most five times the product of any `k - 2` distinct primes above 5. -/
theorem threshold_le {R : Finset ℕ} (hT : IsThreshold k T) (hR : ∀ p ∈ R, p.Prime ∧ 5 < p)
    (hc : R.card + 2 = k) : T ≤ 5 * ∏ p ∈ R, p := hT.smallRange R hR hc

/-- Below the threshold `baseSet k N` is the unique optimal set. -/
theorem before_threshold (hk : 3 ≤ k) (hT : IsThreshold k T) (hN : N < T) :
    IsUniqueMax k N (baseSet k N) :=
  isUniqueMax_of_iff (optimal_iff_baseSet hk hT hN)

theorem card_threshold {x q : ℕ} (hq : q.Prime) (hqx : ¬ q ∣ x) (hx0 : 0 < x)
    (hTq : T = x * q) (hr : x.primeFactors.card + 2 = k) : T.primeFactors.card + 1 = k := by
  rw [hTq, card_mul_prime hx0 hq hqx]
  exact hr

theorem baseSet_pred (hr : T.primeFactors.card + 1 = k) :
    baseSet k (T - 1) = baseSet k T := by
  ext n
  simp only [mem_baseSet, mem_Icc]
  constructor
  · rintro ⟨⟨h2, h3⟩, h4⟩
    exact ⟨⟨h2, by omega⟩, h4⟩
  · rintro ⟨⟨h2, h3⟩, h4⟩
    have h5 : n ≠ T := by
      rintro rfl
      exact h4 hr
    exact ⟨⟨h2, by omega⟩, h4⟩

/-- At the threshold `T = x * q` the unique optimal set replaces one integer `x`. Here `x` is
the critical number with the largest gain, and the optimum increases by exactly that gain. -/
theorem at_threshold (hk : 3 ≤ k) (hT : IsThreshold k T) :
    ∃ x q : ℕ, q.Prime ∧ ¬ q ∣ x ∧ Squarefree x ∧ T = x * q ∧ IsCritical k T x ∧
      IsUniqueMax k T (swapSet k T x) ∧
      (∀ y, IsCritical k T y → y ≠ x →
        (primeSum y (T / y) - 1) / y < (primeSum x q - 1) / x) ∧
      f k T = f k (T - 1) + (((primeSum x q - 1) / x : ℚ) : ℝ) := by
  obtain ⟨x, hx, hmin, hiff⟩ := hT.optimal_iff hk
  obtain ⟨q, hq, hqx, hTq, -, hsq⟩ := hT.critical hk hx
  have hx0 := hx.pos hk
  have hq' : T / x = q := Nat.div_eq_of_eq_mul_right hx0 hTq
  refine ⟨x, q, hq, hqx, hsq, hTq, hx, isUniqueMax_of_iff hiff, fun y hy hne => ?_, ?_⟩
  · rw [← hq', hT.gain_eq hk hy, hT.gain_eq hk hx]
    linarith [hmin y hy hne]
  · have hT0 : T - 1 < T := by
      have := hx0.trans_le hx.le
      omega
    rw [((hiff _).mpr rfl).value, ((optimal_iff_baseSet hk hT hT0 _).mpr rfl).value,
      weight_swapSet hx0 hx.le hx.1, hq', baseSet_pred (card_threshold hq hqx hx0 hTq hx.1)]
    exact Rat.cast_add _ _

/-- The threshold is the first bound at which `baseSet k N` is not the unique optimal set. -/
theorem first_change (hk : 3 ≤ k) (hT : IsThreshold k T) :
    IsLeast {N | ¬ IsUniqueMax k N (baseSet k N)} T := by
  constructor
  · intro h
    obtain ⟨x, q, hq, hqx, -, hTq, hx, hmax, -, -⟩ := at_threshold hk hT
    have hx0 := hx.pos hk
    have h1 : T ∈ swapSet k T x := mem_swapSet.mpr (Or.inr ⟨q,
      mem_freshPrimes.mpr ⟨hq, (Nat.div_eq_of_eq_mul_right hx0 hTq).ge, hqx⟩, hTq.symm⟩)
    have h2 : T ∉ baseSet k T := fun h2 =>
      (mem_baseSet.mp h2).2 (card_threshold hq hqx hx0 hTq hx.1)
    have hne : swapSet k T x ≠ baseSet k T := fun e => h2 (e ▸ h1)
    exact lt_asymm (h.2.2 _ hmax.1 hmax.2.1 hne) (hmax.2.2 _ h.1 h.2.1 hne.symm)
  · intro N hN
    by_contra h
    exact hN (before_threshold hk hT (not_le.mp h))

theorem freshPrimes_seven_five : freshPrimes 7 5 = {2, 3, 5} := by
  ext p
  simp only [mem_freshPrimes, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h1, h2, -⟩
    by_contra hno
    simp only [not_or] at hno
    have := prime_gt_five h1 hno.1 hno.2.1 hno.2.2
    omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨Nat.prime_two, by omega, by omega⟩
    · exact ⟨Nat.prime_three, by omega, by omega⟩
    · exact ⟨Nat.prime_five, by omega, by omega⟩

/-- For triples, the optimal set at 35 replaces 7 by 14, 21 and 35, with gain `1 / 210`. -/
theorem triples_at_thirty_five :
    IsUniqueMax 3 35 ((baseSet 3 35).erase 7 ∪ {14, 21, 35}) ∧ f 3 35 = f 3 34 + 1 / 210 := by
  obtain ⟨x, q, hq, -, -, hTq, hx, hmax, -, hf⟩ := at_threshold le_rfl threshold_three
  have hq5 := threshold_three.le_five le_rfl hx hTq hq (by omega)
  have h1 : q = 5 ∧ x = 7 := by
    have h2 := hq.two_le
    rcases (show q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 by omega) with h | h | h | h <;>
      rw [h] at hTq <;> omega
  obtain ⟨rfl, rfl⟩ := h1
  constructor
  · have h3 : swapSet 3 35 7 = (baseSet 3 35).erase 7 ∪ {14, 21, 35} := by
      have h4 : (35 : ℕ) / 7 = 5 := by norm_num
      rw [swapSet, h4, freshPrimes_seven_five]
      rfl
    rwa [h3] at hmax
  · have h3 : primeSum 7 5 = 31 / 30 := by
      rw [primeSum, freshPrimes_seven_five, sum_insert (by decide), sum_insert (by decide),
        sum_singleton]
      norm_num
    rw [hf, h3]
    norm_num

end FirstChange856
end
