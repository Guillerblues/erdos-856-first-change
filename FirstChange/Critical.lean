module

public import FirstChange.Exchange
public import FirstChange.Rank
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section

/-!
# Critical numbers at the threshold

The threshold is the least `T` for which some integer is critical. It exists, and it is at
most five times the product of any `k - 2` primes above 5. If `x` is critical at the
threshold, then `x` is squarefree and `T = x * q` with `q` a prime not dividing `x`. The
sum of `1 / p` over the primes `p < q` not dividing `x` is still below 1.
-/

namespace FirstChange856
open Finset

/-- `T` is the least bound for which some integer is critical. -/
def IsThreshold (k T : ℕ) : Prop := IsLeast {N | ∃ x, IsCritical k N x} T

variable {k N T x : ℕ}

theorem primeSum_zero (x : ℕ) : primeSum x 0 = 0 := by simp [primeSum, freshPrimes]

theorem IsCritical.pos (hk : 3 ≤ k) (h : IsCritical k N x) : 0 < x := by
  apply Nat.pos_of_ne_zero
  rintro rfl
  have h1 := h.1
  rw [Nat.primeFactors_zero, card_empty] at h1
  omega

theorem IsCritical.le (h : IsCritical k N x) : x ≤ N := by
  by_contra h1
  have h2 := h.2
  rw [Nat.div_eq_of_lt (not_le.mp h1), primeSum_zero] at h2
  linarith

theorem IsCritical.mono {M : ℕ} (h : IsCritical k N x) (hM : N ≤ M) : IsCritical k M x :=
  ⟨h.1, h.2.trans_le (primeSum_mono (Nat.div_le_div_right hM))⟩

/-- A product of `k - 2` primes above 5 is critical at five times itself, because
`1/2 + 1/3 + 1/5 > 1`. -/
theorem critical_prod {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime ∧ 5 < p) (hc : R.card + 2 = k) :
    IsCritical k (5 * ∏ p ∈ R, p) (∏ p ∈ R, p) := by
  have hpos : 0 < ∏ p ∈ R, p := prod_pos fun p hp => (hR p hp).1.pos
  have hpf : (∏ p ∈ R, p).primeFactors = R := Nat.primeFactors_prod fun p hp => (hR p hp).1
  refine ⟨by rw [hpf, hc], ?_⟩
  rw [Nat.mul_div_cancel _ hpos]
  have h1 : ({2, 3, 5} : Finset ℕ) ⊆ freshPrimes (∏ p ∈ R, p) 5 := by
    intro p hp
    have h2 : p.Prime ∧ p ≤ 5 := by
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨Nat.prime_two, by omega⟩
      · exact ⟨Nat.prime_three, by omega⟩
      · exact ⟨Nat.prime_five, le_rfl⟩
    refine mem_freshPrimes.mpr ⟨h2.1, h2.2, fun h3 => ?_⟩
    have h4 : p ∈ R := by
      rw [← hpf]
      exact Nat.mem_primeFactors.mpr ⟨h2.1, h3, hpos.ne'⟩
    have := (hR p h4).2
    omega
  have h2 : ∑ p ∈ ({2, 3, 5} : Finset ℕ), (p : ℚ)⁻¹ ≤ primeSum (∏ p ∈ R, p) 5 :=
    sum_le_sum_of_subset_of_nonneg h1 fun p _ _ => by positivity
  have h3 : ∑ p ∈ ({2, 3, 5} : Finset ℕ), (p : ℚ)⁻¹ = 31 / 30 := by
    rw [sum_insert (by decide), sum_insert (by decide), sum_singleton]
    norm_num
  rw [h3] at h2
  linarith

theorem IsThreshold.smallRange (hT : IsThreshold k T) : SmallRange k T :=
  fun _ h1 h2 => hT.2 ⟨_, critical_prod h1 h2⟩

theorem exists_primes (n : ℕ) :
    ∃ R : Finset ℕ, (∀ p ∈ R, p.Prime ∧ 5 < p) ∧ R.card = n := by
  induction n with
  | zero => exact ⟨∅, fun p hp => (notMem_empty p hp).elim, rfl⟩
  | succ n ih =>
    obtain ⟨R, h1, h2⟩ := ih
    obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (R.sup id + 6)
    have h3 : p ∉ R := fun h => by
      have h4 : p ≤ R.sup id := le_sup (f := id) h
      omega
    refine ⟨insert p R, ?_, by rw [card_insert_of_notMem h3, h2]⟩
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact ⟨hp', by omega⟩
    · exact h1 q hq

theorem exists_threshold (hk : 3 ≤ k) : ∃ T, IsThreshold k T := by
  classical
  obtain ⟨R, h1, h2⟩ := exists_primes (k - 2)
  have h3 : ∃ N, ∃ x, IsCritical k N x := ⟨_, _, critical_prod h1 (by omega)⟩
  exact ⟨Nat.find h3, Nat.find_spec h3, fun n hn => Nat.find_min' h3 hn⟩

/-- The shape of a critical number at the threshold. -/
theorem IsThreshold.critical (hT : IsThreshold k T) (hk : 3 ≤ k) (hx : IsCritical k T x) :
    ∃ q, q.Prime ∧ ¬ q ∣ x ∧ T = x * q ∧ primeSum x (q - 1) < 1 ∧ Squarefree x := by
  have hx0 := hx.pos hk
  have hT0 : 0 < T := hx0.trans_le hx.le
  obtain ⟨t, rfl⟩ : ∃ t, T = t + 1 := ⟨T - 1, by omega⟩
  have hprev : primeSum x (t / x) ≤ 1 := by
    by_contra h
    have h1 : t + 1 ≤ t := hT.2 ⟨x, hx.1, not_le.mp h⟩
    omega
  have hdvd : x ∣ t + 1 := by
    by_contra h
    have h1 := hx.2
    rw [Nat.succ_div_of_not_dvd h] at h1
    linarith
  have hq2 := Nat.succ_div_of_dvd hdvd
  obtain ⟨q, hq⟩ := hdvd
  have hq1 : (t + 1) / x = q := by rw [hq, Nat.mul_div_cancel_left _ hx0]
  have hq3 : t / x = q - 1 := by rw [← hq1, hq2, Nat.add_sub_cancel]
  have h1 := hx.2
  rw [hq1] at h1
  rw [hq3] at hprev
  have hqp : q.Prime ∧ ¬ q ∣ x := by
    by_contra h
    rw [primeSum_stay h] at h1
    linarith
  refine ⟨q, hqp.1, hqp.2, hq, lt_of_le_of_ne hprev primeSum_ne_one, ?_⟩
  rw [Nat.squarefree_iff_prime_squarefree]
  rintro p hp ⟨w, hw⟩
  have hw0 : 0 < p * w := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [mul_assoc, h, mul_zero] at hw
    omega
  have hr : ∀ r, r.Prime → (r ∣ x ↔ r ∣ p * w) := by
    intro r hr
    rw [hw, mul_assoc]
    constructor
    · intro h
      rcases hr.dvd_mul.mp h with h | h
      · exact h.mul_right w
      · exact h
    · exact fun h => h.mul_left p
  have hpf : x.primeFactors = (p * w).primeFactors := by
    ext r
    simp only [Nat.mem_primeFactors]
    constructor
    · rintro ⟨h2, h3, -⟩
      exact ⟨h2, (hr r h2).mp h3, hw0.ne'⟩
    · rintro ⟨h2, h3, -⟩
      exact ⟨h2, (hr r h2).mpr h3, hx0.ne'⟩
  have h2 : t + 1 ≤ p * w * q := hT.2 ⟨p * w, by rw [← hpf]; exact hx.1, by
    rw [Nat.mul_div_cancel_left _ hw0, ← primeSum_congr (x := x) fun r h _ => hr r h]
    exact h1⟩
  have h3 : 2 * (p * w * q) ≤ t + 1 := by
    calc 2 * (p * w * q) ≤ p * (p * w * q) := Nat.mul_le_mul_right _ hp.two_le
      _ = p * p * w * q := by ring
      _ = t + 1 := by rw [hq, ← hw]
  have h4 : 0 < p * w * q := Nat.mul_pos hw0 hqp.1.pos
  omega

end FirstChange856
end
