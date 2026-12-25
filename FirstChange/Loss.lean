module

public import FirstChange.Structure
public import FirstChange.Small

@[expose] public section

/-!
# Losses at the threshold

At the threshold `T = x * q`, replacing a critical `x` changes the reciprocal sum by
`1 / T - loss T x`, where `loss T x = (1 - ∑ 1 / p) / x` over the primes `p < q` not
dividing `x`. The loss is positive, and distinct critical numbers have distinct losses.
-/

namespace FirstChange856
open Finset

variable {k T x : ℕ} {A : Finset ℕ}

/-- The part of `1 / x` not recovered by the multiples `x * p` with `p < T / x`. -/
def loss (T x : ℕ) : ℚ := (1 - primeSum x (T / x - 1)) / x

theorem IsThreshold.loss_pos (hT : IsThreshold k T) (hk : 3 ≤ k) (hx : IsCritical k T x) :
    0 < loss T x := by
  obtain ⟨q, -, -, hTq, hlt, -⟩ := hT.critical hk hx
  have hx0 := hx.pos hk
  rw [loss, Nat.div_eq_of_eq_mul_right hx0 hTq]
  exact div_pos (by linarith) (by exact_mod_cast hx0)

theorem IsThreshold.gain_eq (hT : IsThreshold k T) (hk : 3 ≤ k) (hx : IsCritical k T x) :
    (primeSum x (T / x) - 1) / x = (T : ℚ)⁻¹ - loss T x := by
  obtain ⟨q, hq, hqx, hTq, -, -⟩ := hT.critical hk hx
  have hx0 := hx.pos hk
  have hx1 : (x : ℚ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hq1 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  rw [loss, Nat.div_eq_of_eq_mul_right hx0 hTq, primeSum_step hq hqx, hTq]
  push_cast
  field_simp
  ring

/-- Two factorizations `x * q = y * r` with `q < r` prime have different losses. -/
theorem loss_ne_of_lt {x y q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hT : x * q = y * r)
    (hx0 : 0 < x) (hy0 : 0 < y) (hlt : primeSum x (q - 1) < 1) (hqr : q < r) :
    (1 - primeSum x (q - 1)) / x ≠ (1 - primeSum y (r - 1)) / y := by
  intro h
  have hsub : freshPrimes x (q - 1) ⊆ freshPrimes y (r - 1) := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := mem_freshPrimes.mp hp
    refine mem_freshPrimes.mpr ⟨h1, by omega, fun h4 => ?_⟩
    have h5 : p ∣ x * q := by rw [hT]; exact h4.mul_right r
    rcases h1.dvd_mul.mp h5 with h6 | h6
    · exact h3 h6
    · have h7 := (Nat.prime_dvd_prime_iff_eq h1 hq).mp h6
      have := hq.pos
      omega
  have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy0.ne'
  have hT' : (x : ℚ) * q = y * r := by exact_mod_cast hT
  have h1 : (1 - primeSum x (q - 1)) * q = (1 - primeSum y (r - 1)) * r := by
    rw [div_eq_div_iff hx' hy'] at h
    apply mul_left_cancel₀ hx'
    calc (x : ℚ) * ((1 - primeSum x (q - 1)) * q)
        = (1 - primeSum x (q - 1)) * (x * q) := by ring
      _ = (1 - primeSum x (q - 1)) * y * r := by rw [hT']; ring
      _ = x * ((1 - primeSum y (r - 1)) * r) := by rw [h]; ring
  have h2 : ∑ p ∈ freshPrimes y (r - 1),
      (((if p ∈ freshPrimes x (q - 1) then (q : ℤ) else 0) - r : ℤ) : ℚ) / p =
      ((q - r : ℤ) : ℚ) := by
    calc ∑ p ∈ freshPrimes y (r - 1),
          (((if p ∈ freshPrimes x (q - 1) then (q : ℤ) else 0) - r : ℤ) : ℚ) / p
        = ∑ p ∈ freshPrimes y (r - 1),
          ((if p ∈ freshPrimes x (q - 1) then (q : ℚ) * (p : ℚ)⁻¹ else 0) - r * (p : ℚ)⁻¹) := by
          apply sum_congr rfl
          intro p _
          split_ifs <;> push_cast <;> ring
      _ = q * primeSum x (q - 1) - r * primeSum y (r - 1) := by
          rw [sum_sub_distrib, sum_ite_mem, inter_eq_right.mpr hsub, ← mul_sum, ← mul_sum]
          rfl
      _ = ((q - r : ℤ) : ℚ) := by push_cast; linarith
  have h4 : freshPrimes y (r - 1) ⊆ freshPrimes x (q - 1) := by
    intro p hp
    by_contra hpn
    have h5 := prime_dvd_of_sum (fun p hp => (mem_freshPrimes.mp hp).1)
      (fun p => (if p ∈ freshPrimes x (q - 1) then (q : ℤ) else 0) - r) _ h2 hp
    simp only [hpn, ite_false, zero_sub, dvd_neg] at h5
    obtain ⟨h7, h8, -⟩ := mem_freshPrimes.mp hp
    have h9 := (Nat.prime_dvd_prime_iff_eq h7 hr).mp (by exact_mod_cast h5)
    have := hr.pos
    omega
  have h5 : primeSum x (q - 1) = primeSum y (r - 1) := by
    rw [primeSum, primeSum, Subset.antisymm hsub h4]
  rw [← h5] at h1
  have h6 : (q : ℚ) < r := by exact_mod_cast hqr
  have h7 : 0 < (1 - primeSum x (q - 1)) * ((r : ℚ) - q) :=
    mul_pos (by linarith) (by linarith)
  linarith

theorem IsThreshold.loss_injective (hT : IsThreshold k T) (hk : 3 ≤ k) {y : ℕ}
    (hx : IsCritical k T x) (hy : IsCritical k T y) (h : loss T x = loss T y) : x = y := by
  obtain ⟨q, hq, -, hTq, hlt, -⟩ := hT.critical hk hx
  obtain ⟨r, hr, -, hTr, hlt', -⟩ := hT.critical hk hy
  have hx0 := hx.pos hk
  have hy0 := hy.pos hk
  rw [loss, loss, Nat.div_eq_of_eq_mul_right hx0 hTq, Nat.div_eq_of_eq_mul_right hy0 hTr] at h
  have hqr : x * q = y * r := hTq.symm.trans hTr
  rcases lt_trichotomy q r with h1 | h1 | h1
  · exact (loss_ne_of_lt hq hr hqr hx0 hy0 hlt h1 h).elim
  · rw [h1] at hqr
    exact Nat.eq_of_mul_eq_mul_right hr.pos hqr
  · exact (loss_ne_of_lt hr hq hqr.symm hy0 hx0 hlt' h1 h.symm).elim

end FirstChange856
end
