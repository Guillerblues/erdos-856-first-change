module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reciprocal sums of primes and of primitive sets

`primeSum x t` adds `1 / p` over the primes `p ≤ t` that do not divide `x`.
Two facts are used later. An integral combination `∑ c p / p` over distinct primes can only
be an integer when each `p` divides `c p`. A primitive set of integers above 1 whose prime
factors lie in `P` has reciprocal sum at most `∑ p ∈ P, 1 / p`, provided the latter is at most 1.
The second fact also follows from work of Banks and Martin on optimal primitive sets.
-/

namespace FirstChange856
open Finset

/-- The primes `p ≤ t` that do not divide `x`. -/
def freshPrimes (x t : ℕ) : Finset ℕ := (Icc 1 t).filter fun p => p.Prime ∧ ¬ p ∣ x

/-- The sum of `1 / p` over the primes `p ≤ t` that do not divide `x`. -/
def primeSum (x t : ℕ) : ℚ := ∑ p ∈ freshPrimes x t, (p : ℚ)⁻¹

theorem mem_freshPrimes {x t p : ℕ} :
    p ∈ freshPrimes x t ↔ p.Prime ∧ p ≤ t ∧ ¬ p ∣ x := by
  simp only [freshPrimes, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨_, h⟩, hp, hx⟩
    exact ⟨hp, h, hx⟩
  · rintro ⟨hp, h, hx⟩
    exact ⟨⟨hp.pos, h⟩, hp, hx⟩

/-- If `∑ c p / p` over distinct primes is an integer, then each `p` divides `c p`. -/
theorem prime_dvd_of_sum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (c : ℕ → ℤ) (n : ℤ)
    (h : ∑ p ∈ P, (c p : ℚ) / p = n) {q : ℕ} (hq : q ∈ P) : (q : ℤ) ∣ c q := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hP q hq).ne_zero
  obtain ⟨K, hK⟩ : ∃ K : ℤ,
      (∑ p ∈ P.erase q, (c p : ℚ) / p) * ∏ p ∈ P.erase q, (p : ℚ) = K := by
    refine ⟨∑ p ∈ P.erase q, c p * ∏ r ∈ (P.erase q).erase p, (r : ℤ), ?_⟩
    rw [sum_mul]
    push_cast
    apply sum_congr rfl
    intro p hp
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hP p (mem_of_mem_erase hp)).ne_zero
    rw [← mul_prod_erase (P.erase q) (fun r => (r : ℚ)) hp]
    field_simp
  have h1 : (c q : ℚ) * ∏ p ∈ P.erase q, (p : ℚ) =
      q * (n * ∏ p ∈ P.erase q, (p : ℚ) - K) := by
    rw [← hK, ← h, ← add_sum_erase P _ hq]
    field_simp
    ring
  have h2 : c q * ∏ p ∈ P.erase q, (p : ℤ) =
      q * (n * ∏ p ∈ P.erase q, (p : ℤ) - K) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    exact h1
  have hcop : IsCoprime (q : ℤ) (∏ p ∈ P.erase q, (p : ℤ)) := by
    apply IsCoprime.prod_right
    intro p hp
    exact Nat.isCoprime_iff_coprime.mpr
      ((Nat.coprime_primes (hP q hq) (hP p (mem_of_mem_erase hp))).mpr
        (ne_of_mem_erase hp).symm)
  exact hcop.dvd_of_dvd_mul_right ⟨_, h2⟩

section Primitive

variable {P E : Finset ℕ}

theorem sum_multiples_split (h0 : ∀ e ∈ E, e ≠ 0) (hE : ∀ e ∈ E, e.primeFactors ⊆ P)
    {m : ℕ} (hm : m ∉ E) :
    ∑ e ∈ E with m ∣ e, (e : ℚ)⁻¹ ≤ ∑ p ∈ P, ∑ e ∈ E with m * p ∣ e, (e : ℚ)⁻¹ := by
  have hnn : ∀ e p : ℕ, (0 : ℚ) ≤ if m * p ∣ e then (e : ℚ)⁻¹ else 0 := by
    intro e p
    split_ifs <;> positivity
  calc ∑ e ∈ E with m ∣ e, (e : ℚ)⁻¹
      ≤ ∑ e ∈ E, ∑ p ∈ P, if m * p ∣ e then (e : ℚ)⁻¹ else 0 := by
        rw [sum_filter]
        apply sum_le_sum
        intro e he
        split_ifs with hd
        · obtain ⟨c, rfl⟩ := hd
          have hc : c ≠ 1 := by
            rintro rfl
            exact hm (by simpa using he)
          obtain ⟨p, hp, hpc⟩ := Nat.exists_prime_and_dvd hc
          have hpP : p ∈ P :=
            hE _ he (Nat.mem_primeFactors.mpr ⟨hp, hpc.mul_left m, h0 _ he⟩)
          have h2 := single_le_sum
            (f := fun p => if m * p ∣ m * c then ((m * c : ℕ) : ℚ)⁻¹ else 0)
            (fun q _ => hnn (m * c) q) hpP
          simpa [mul_dvd_mul_left m hpc] using h2
        · exact sum_nonneg fun q _ => hnn e q
    _ = ∑ p ∈ P, ∑ e ∈ E with m * p ∣ e, (e : ℚ)⁻¹ := by
        rw [sum_comm]
        simp only [sum_filter]

theorem sum_multiples_le {t : ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hS : ∑ p ∈ P, (p : ℚ)⁻¹ ≤ 1) (h0 : ∀ e ∈ E, e ≠ 0) (ht : ∀ e ∈ E, e ≤ t)
    (hE : ∀ e ∈ E, e.primeFactors ⊆ P) (hprim : ∀ d ∈ E, ∀ e ∈ E, d ∣ e → d = e) :
    ∀ n m : ℕ, 1 ≤ m → t < m + n → ∑ e ∈ E with m ∣ e, (e : ℚ)⁻¹ ≤ (m : ℚ)⁻¹ := by
  intro n
  induction n with
  | zero =>
    intro m hm hn
    rw [filter_eq_empty_iff.mpr, sum_empty]
    · positivity
    · intro e he hd
      have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero (h0 e he)) hd
      have h3 := ht e he
      omega
  | succ n ih =>
    intro m hm hn
    by_cases hmE : m ∈ E
    · have hone : E.filter (m ∣ ·) = {m} := by
        ext e
        simp only [mem_filter, mem_singleton]
        constructor
        · exact fun h => (hprim m hmE e h.1 h.2).symm
        · rintro rfl
          exact ⟨hmE, dvd_rfl⟩
      rw [hone, sum_singleton]
    · calc ∑ e ∈ E with m ∣ e, (e : ℚ)⁻¹
          ≤ ∑ p ∈ P, ∑ e ∈ E with m * p ∣ e, (e : ℚ)⁻¹ := sum_multiples_split h0 hE hmE
        _ ≤ ∑ p ∈ P, ((m * p : ℕ) : ℚ)⁻¹ := by
            apply sum_le_sum
            intro p hp
            have h2 := (hP p hp).two_le
            have h3 : m * 2 ≤ m * p := Nat.mul_le_mul_left m h2
            exact ih (m * p) (by omega) (by omega)
        _ = (m : ℚ)⁻¹ * ∑ p ∈ P, (p : ℚ)⁻¹ := by
            rw [mul_sum]
            apply sum_congr rfl
            intro p _
            push_cast
            rw [mul_inv]
        _ ≤ (m : ℚ)⁻¹ := mul_le_of_le_one_right (by positivity) hS

/-- A primitive set of integers above 1 with all prime factors in `P` has reciprocal sum at
most that of `P`, when the latter is at most 1. -/
theorem primitive_sum_le (hP : ∀ p ∈ P, p.Prime) (hS : ∑ p ∈ P, (p : ℚ)⁻¹ ≤ 1)
    (h1 : ∀ e ∈ E, 1 < e) (hE : ∀ e ∈ E, e.primeFactors ⊆ P)
    (hprim : ∀ d ∈ E, ∀ e ∈ E, d ∣ e → d = e) :
    ∑ e ∈ E, (e : ℚ)⁻¹ ≤ ∑ p ∈ P, (p : ℚ)⁻¹ := by
  have h0 : ∀ e ∈ E, e ≠ 0 := fun e he => by have := h1 e he; omega
  have hone : (1 : ℕ) ∉ E := fun h => lt_irrefl _ (h1 1 h)
  calc ∑ e ∈ E, (e : ℚ)⁻¹ = ∑ e ∈ E with 1 ∣ e, (e : ℚ)⁻¹ := by simp
    _ ≤ ∑ p ∈ P, ∑ e ∈ E with 1 * p ∣ e, (e : ℚ)⁻¹ := sum_multiples_split h0 hE hone
    _ ≤ ∑ p ∈ P, (p : ℚ)⁻¹ := by
        apply sum_le_sum
        intro p hp
        have h2 := sum_multiples_le (t := E.sup id) hP hS h0
          (fun e he => le_sup (f := id) he) hE hprim (E.sup id + 1) (1 * p)
          (by have := (hP p hp).pos; omega) (by omega)
        simpa using h2

end Primitive

section PrimeSum

variable {x t : ℕ}

theorem primeSum_nonneg : 0 ≤ primeSum x t := sum_nonneg fun p _ => by positivity

theorem freshPrimes_mono {s : ℕ} (h : s ≤ t) : freshPrimes x s ⊆ freshPrimes x t := by
  intro p hp
  obtain ⟨h1, h2, h3⟩ := mem_freshPrimes.mp hp
  exact mem_freshPrimes.mpr ⟨h1, h2.trans h, h3⟩

theorem primeSum_mono {s : ℕ} (h : s ≤ t) : primeSum x s ≤ primeSum x t :=
  sum_le_sum_of_subset_of_nonneg (freshPrimes_mono h) fun p _ _ => by positivity

theorem primeSum_ne_one : primeSum x t ≠ 1 := by
  intro h
  have hne : (freshPrimes x t).Nonempty := by
    by_contra hno
    rw [primeSum, not_nonempty_iff_eq_empty.mp hno, sum_empty] at h
    exact zero_ne_one h
  obtain ⟨q, hq⟩ := hne
  have h2 := prime_dvd_of_sum (P := freshPrimes x t)
    (fun p hp => (mem_freshPrimes.mp hp).1) (fun _ => 1) 1
    (by simpa [primeSum, div_eq_mul_inv] using h) hq
  have h3 : q ∣ 1 := by exact_mod_cast h2
  exact (mem_freshPrimes.mp hq).1.one_lt.ne' (Nat.dvd_one.mp h3)

theorem primeSum_step {q : ℕ} (hq : q.Prime) (hx : ¬ q ∣ x) :
    primeSum x q = primeSum x (q - 1) + (q : ℚ)⁻¹ := by
  have h1 : freshPrimes x q = insert q (freshPrimes x (q - 1)) := by
    ext p
    simp only [mem_insert, mem_freshPrimes]
    have := hq.pos
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases h4 : p = q
      · exact Or.inl h4
      · exact Or.inr ⟨h1, by omega, h3⟩
    · rintro (rfl | ⟨h1, h2, h3⟩)
      · exact ⟨hq, le_rfl, hx⟩
      · exact ⟨h1, by omega, h3⟩
  have h2 : q ∉ freshPrimes x (q - 1) := fun h => by
    have h3 := (mem_freshPrimes.mp h).2.1
    have := hq.pos
    omega
  rw [primeSum, h1, sum_insert h2, add_comm, primeSum]

theorem primeSum_stay {q : ℕ} (h : ¬ (q.Prime ∧ ¬ q ∣ x)) :
    primeSum x q = primeSum x (q - 1) := by
  have h1 : freshPrimes x q = freshPrimes x (q - 1) := by
    ext p
    simp only [mem_freshPrimes]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 : p ≠ q := by
        rintro rfl
        exact h ⟨h1, h3⟩
      exact ⟨h1, by omega, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by omega, h3⟩
  rw [primeSum, h1, primeSum]

theorem primeSum_congr {y : ℕ} (h : ∀ p, p.Prime → p ≤ t → (p ∣ x ↔ p ∣ y)) :
    primeSum x t = primeSum y t := by
  have h1 : freshPrimes x t = freshPrimes y t := by
    ext p
    simp only [mem_freshPrimes]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun h4 => h3 ((h p h1 h2).mpr h4)⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun h4 => h3 ((h p h1 h2).mp h4)⟩
  rw [primeSum, h1, primeSum]

end PrimeSum

end FirstChange856
end
