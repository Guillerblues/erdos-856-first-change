module

public import FirstChange.Critical
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-!
# Finite checks

`approx x t` and `approxLow x t` are integer bounds for `10 ^ 6 * primeSum x t`, from above
and from below. The kernel evaluates them for a few `x`. This gives the thresholds 35 for
`k = 3` and 385 for `k = 4`, and shows that a critical `x` there satisfies `T / x ≤ 5`.
For `k = 10` it gives a critical number below five times the product of the primes from 7
to 31, so the pattern `5 * 7`, `5 * 7 * 11` does not continue forever.
-/

namespace FirstChange856
open Finset

/-- Trial division. It is true for each prime. -/
def sieve (n : ℕ) : Bool := (List.range n).all fun d => d < 2 || n % d != 0

theorem sieve_of_prime {p : ℕ} (hp : p.Prime) : sieve p = true := by
  rw [sieve, List.all_eq_true]
  intro d hd
  have h1 := List.mem_range.mp hd
  by_cases h2 : d < 2
  · simp [h2]
  · have h3 : p % d ≠ 0 := fun h4 => by
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h4) with h5 | h5 <;> omega
    simp [h3]

/-- An integer upper bound for `10 ^ 6 * primeSum x t`. -/
def approx (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => approx x t +
      if (x % (t + 1) != 0 && sieve (t + 1)) = true then 10 ^ 6 / (t + 1) + 1 else 0

theorem primeSum_le_approx (x t : ℕ) : primeSum x t * 10 ^ 6 ≤ approx x t := by
  induction t with
  | zero => simp [primeSum_zero, approx]
  | succ t ih =>
    by_cases h : (t + 1).Prime ∧ ¬ (t + 1) ∣ x
    · have h1 : x % (t + 1) ≠ 0 := fun h2 => h.2 (Nat.dvd_of_mod_eq_zero h2)
      have h2 : ((t + 1 : ℕ) : ℚ)⁻¹ * 10 ^ 6 ≤ ((10 ^ 6 / (t + 1) + 1 : ℕ) : ℚ) := by
        have h3 := (Nat.lt_mul_div_succ (10 ^ 6) (Nat.succ_pos t)).le
        have h4 : ((10 ^ 6 : ℕ) : ℚ) ≤ ((t + 1 : ℕ) : ℚ) * ((10 ^ 6 / (t + 1) + 1 : ℕ) : ℚ) := by
          exact_mod_cast h3
        have h5 : (0 : ℚ) < ((t + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos t
        rw [inv_mul_le_iff₀ h5]
        exact le_trans (by norm_num) h4
      have h6 : (x % (t + 1) != 0 && sieve (t + 1)) = true := by
        simp [h1, sieve_of_prime h.1]
      rw [primeSum_step h.1 h.2, approx, ite_eq_left h6, Nat.add_sub_cancel, add_mul]
      push_cast at h2 ⊢
      linarith
    · rw [primeSum_stay h, Nat.add_sub_cancel, approx, Nat.cast_add]
      exact ih.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem prime_of_sieve {p : ℕ} (h2 : 2 ≤ p) (h : sieve p = true) : p.Prime := by
  rw [sieve, List.all_eq_true] at h
  refine Nat.prime_def_lt'.mpr ⟨h2, fun m hm hmp hd => ?_⟩
  have h4 := h m (List.mem_range.mpr hmp)
  simp [not_lt.mpr hm, Nat.mod_eq_zero_of_dvd hd] at h4

/-- An integer lower bound for `10 ^ 6 * primeSum x t`. -/
def approxLow (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => approxLow x t +
      if x % (t + 1) ≠ 0 ∧ 2 ≤ t + 1 ∧ sieve (t + 1) = true then 10 ^ 6 / (t + 1) else 0

theorem approxLow_le_primeSum (x t : ℕ) : (approxLow x t : ℚ) ≤ primeSum x t * 10 ^ 6 := by
  induction t with
  | zero => simp [primeSum_zero, approxLow]
  | succ t ih =>
    by_cases h : x % (t + 1) ≠ 0 ∧ 2 ≤ t + 1 ∧ sieve (t + 1) = true
    · have h1 : ¬ (t + 1) ∣ x := fun h2 => h.1 (Nat.mod_eq_zero_of_dvd h2)
      have h2 : ((10 ^ 6 / (t + 1) : ℕ) : ℚ) ≤ ((t + 1 : ℕ) : ℚ)⁻¹ * 10 ^ 6 := by
        have h3 : 10 ^ 6 / (t + 1) * (t + 1) ≤ 10 ^ 6 := Nat.div_mul_le_self _ _
        have h4 : ((10 ^ 6 / (t + 1) : ℕ) : ℚ) * ((t + 1 : ℕ) : ℚ) ≤ 10 ^ 6 := by
          exact_mod_cast h3
        have h5 : (0 : ℚ) < ((t + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos t
        rw [inv_mul_eq_div, le_div_iff₀ h5]
        exact h4
      rw [primeSum_step (prime_of_sieve h.2.1 h.2.2) h1, approxLow, ite_eq_left h,
        Nat.add_sub_cancel, add_mul, Nat.cast_add]
      exact add_le_add ih h2
    · rw [approxLow, ite_eq_right h, add_zero]
      exact ih.trans (mul_le_mul_of_nonneg_right (primeSum_mono (Nat.le_succ t)) (by norm_num))

/-- An upper bound for the number of distinct prime factors of `x`. -/
def rankBound (x : ℕ) : ℕ :=
  ((range (x + 1)).filter fun p => 2 ≤ p ∧ x % p = 0 ∧ sieve p = true).card

theorem card_le_rankBound {x : ℕ} (hx : 0 < x) : x.primeFactors.card ≤ rankBound x := by
  apply card_le_card
  intro p hp
  obtain ⟨h1, h2, -⟩ := Nat.mem_primeFactors.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hx h2)), h1.two_le,
    Nat.mod_eq_zero_of_dvd h2, sieve_of_prime h1⟩

theorem not_critical_of_check {k N m x : ℕ}
    (h : ∀ x ∈ Icc 1 m, k ≤ rankBound x + 2 → approx x (N / x) ≤ 10 ^ 6) (hx : x ∈ Icc 1 m) :
    ¬ IsCritical k N x := by
  rintro ⟨h1, h2⟩
  have h3 := h x hx (by have := card_le_rankBound (mem_Icc.mp hx).1; omega)
  have h4 := primeSum_le_approx x (N / x)
  have h5 : (approx x (N / x) : ℚ) ≤ 10 ^ 6 := by exact_mod_cast h3
  linarith

theorem check_three : ∀ x ∈ Icc 1 5, 3 ≤ rankBound x + 2 → approx x (35 / x) ≤ 10 ^ 6 := by
  decide +kernel

theorem check_four : ∀ x ∈ Icc 1 55, 4 ≤ rankBound x + 2 → approx x (385 / x) ≤ 10 ^ 6 := by
  decide +kernel

variable {k T x q : ℕ}

theorem prime_seven : Nat.Prime 7 := by norm_num

theorem prime_eleven : Nat.Prime 11 := by norm_num

theorem critical_three : IsCritical 3 35 7 := by
  have h := critical_prod (k := 3) (R := {7}) (by
    intro p hp
    rw [mem_singleton.mp hp]
    exact ⟨prime_seven, by omega⟩) rfl
  rwa [prod_singleton] at h

theorem critical_four : IsCritical 4 385 77 := by
  have h := critical_prod (k := 4) (R := {7, 11}) (by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact ⟨prime_seven, by omega⟩
    · rw [mem_singleton.mp hp]
      exact ⟨prime_eleven, by omega⟩) rfl
  rwa [prod_pair (by omega)] at h

/-- For `k = 3` and `k = 4` a critical number at the threshold has cofactor at most 5. -/
theorem IsThreshold.le_five (hT : IsThreshold k T) (hk : 3 ≤ k) (hx : IsCritical k T x)
    (hTq : T = x * q) (hq : q.Prime) (hk4 : k ≤ 4) : q ≤ 5 := by
  by_contra hq5
  have hq7 : 7 ≤ q := by
    have h6 : q ≠ 6 := by
      rintro rfl
      exact absurd hq (by norm_num)
    omega
  have hx0 := hx.pos hk
  have h7 : x * 7 ≤ T := by rw [hTq]; exact Nat.mul_le_mul_left x hq7
  obtain rfl | rfl : k = 3 ∨ k = 4 := by omega
  · have h1 : T ≤ 35 := hT.2 ⟨7, critical_three⟩
    exact not_critical_of_check check_three (mem_Icc.mpr ⟨hx0, by omega⟩) (hx.mono h1)
  · have h1 : T ≤ 385 := hT.2 ⟨77, critical_four⟩
    exact not_critical_of_check check_four (mem_Icc.mpr ⟨hx0, by omega⟩) (hx.mono h1)

theorem check_thirty_four :
    ∀ x ∈ Icc 1 34, 3 ≤ rankBound x + 2 → approx x (34 / x) ≤ 10 ^ 6 := by
  decide +kernel

theorem check_three_eighty_four :
    ∀ x ∈ Icc 1 384, 4 ≤ rankBound x + 2 → approx x (384 / x) ≤ 10 ^ 6 := by
  decide +kernel

/-- No integer is critical below the bound `n + 1`, by the finite check at `n`. -/
theorem threshold_of_check {n : ℕ} (hk : 3 ≤ k) (hx : IsCritical k (n + 1) x)
    (h : ∀ x ∈ Icc 1 n, k ≤ rankBound x + 2 → approx x (n / x) ≤ 10 ^ 6) :
    IsThreshold k (n + 1) := by
  refine ⟨⟨x, hx⟩, ?_⟩
  rintro N ⟨y, hy⟩
  by_contra hN
  have h1 := hy.mono (show N ≤ n by omega)
  exact not_critical_of_check h (mem_Icc.mpr ⟨hy.pos hk, h1.le⟩) h1

theorem threshold_three : IsThreshold 3 35 :=
  threshold_of_check le_rfl critical_three check_thirty_four

theorem threshold_four : IsThreshold 4 385 :=
  threshold_of_check (by omega) critical_four check_three_eighty_four

theorem check_ten : 10 ^ 6 < approxLow 111546435 277 := by decide +kernel

theorem critical_ten : IsCritical 10 (111546435 * 277) 111546435 := by
  have h1 : ∏ p ∈ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), p = 111546435 := by
    decide +kernel
  have h2 : ∀ p ∈ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), 2 ≤ p ∧ sieve p = true := by
    decide +kernel
  have h3 := Nat.primeFactors_prod fun p hp => prime_of_sieve (h2 p hp).1 (h2 p hp).2
  rw [h1] at h3
  refine ⟨by rw [h3]; rfl, ?_⟩
  rw [Nat.mul_div_cancel_left _ (by norm_num)]
  have h4 := approxLow_le_primeSum 111546435 277
  have h5 : (10 ^ 6 : ℚ) < approxLow 111546435 277 := by exact_mod_cast check_ten
  linarith

/-- For `k = 10` the threshold is below five times the product of the primes from 7 to 31. -/
theorem threshold_ten_lt (hT : IsThreshold 10 T) :
    T < 5 * (7 * 11 * 13 * 17 * 19 * 23 * 29 * 31) :=
  (hT.2 ⟨_, critical_ten⟩).trans_lt (by norm_num)

end FirstChange856
end
