module

public import FirstChange.Tuples
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-!
# Prime factors of integers in a small range

The only numerical input is `SmallRange k N`: five times the product of any `k - 2` primes
above 5 is at least `N`. An integer up to `N` then has at most `k` distinct prime factors.
If it has `k`, then 2, 3 and 5 are among them, and it is not divisible by the squares of
`k - 2` of its primes. The last statement needs one further small prime, which is found among
the factors of three pairwise coprime numbers, as in Euclid's proof.
-/

namespace FirstChange856
open Finset

/-- `N` is at most five times the product of any `k - 2` distinct primes above 5. -/
def SmallRange (k N : ℕ) : Prop :=
  ∀ R : Finset ℕ, (∀ p ∈ R, p.Prime ∧ 5 < p) → R.card + 2 = k → N ≤ 5 * ∏ p ∈ R, p

variable {k N : ℕ}

theorem SmallRange.mono {M : ℕ} (h : SmallRange k N) (hM : M ≤ N) : SmallRange k M :=
  fun R h1 h2 => hM.trans (h R h1 h2)

theorem prime_gt_five {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) :
    5 < p := by
  by_contra hno
  have h1 := hp.two_le
  have h6 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (by omega)
  omega

theorem gt_five_of_mem_sdiff {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {p : ℕ}
    (hp : p ∈ Q \ {2, 3, 5}) : p.Prime ∧ 5 < p := by
  have h2 := mem_sdiff.mp hp
  simp only [mem_insert, mem_singleton, not_or] at h2
  exact ⟨hQ p h2.1, prime_gt_five (hQ p h2.1) h2.2.1 h2.2.2.1 h2.2.2.2⟩

theorem six_le_mul {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≠ b) : 6 ≤ a * b := by
  have ha2 := ha.two_le
  have hb2 := hb.two_le
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · calc 6 = 2 * 3 := rfl
      _ ≤ a * b := Nat.mul_le_mul ha2 (by omega)
  · calc 6 = 3 * 2 := rfl
      _ ≤ a * b := Nat.mul_le_mul (by omega) hb2

theorem card_two_three_five : ({2, 3, 5} : Finset ℕ).card = 3 := rfl

/-- In a small range, an integer with at least `k` distinct prime factors has exactly `k`,
and they include 2, 3 and 5. -/
theorem SmallRange.rank (hN : SmallRange k N) (hk : 2 ≤ k) {m : ℕ} (hm : 0 < m) (hmN : m ≤ N)
    (hr : k ≤ m.primeFactors.card) :
    m.primeFactors.card = k ∧ ({2, 3, 5} : Finset ℕ) ⊆ m.primeFactors := by
  have hpr : ∀ p ∈ m.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hcard : (m.primeFactors \ {2, 3, 5}).card + 2 < k := by
    by_contra hno
    obtain ⟨R, hR, hRc⟩ := exists_subset_card_eq
      (show k - 2 ≤ (m.primeFactors \ {2, 3, 5}).card by omega)
    have hRQ : R ⊆ m.primeFactors := hR.trans sdiff_subset
    have h1 := hN R (fun p hp => gt_five_of_mem_sdiff hpr (hR hp)) (by omega)
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp
      (show 1 < (m.primeFactors \ R).card by rw [card_sdiff_of_subset hRQ]; omega)
    have h3 : a * b ≤ ∏ p ∈ m.primeFactors \ R, p := by
      rw [← prod_pair (f := fun p => p) hab]
      exact Nat.le_of_dvd (prod_pos fun p hp => (hpr p (mem_sdiff.mp hp).1).pos)
        (prod_dvd_prod_of_subset _ _ _ (insert_subset ha (singleton_subset_iff.mpr hb)))
    have h4 := six_le_mul (hpr a (mem_sdiff.mp ha).1) (hpr b (mem_sdiff.mp hb).1) hab
    have h5 : (∏ p ∈ m.primeFactors \ R, p) * ∏ p ∈ R, p = ∏ p ∈ m.primeFactors, p :=
      prod_sdiff hRQ
    have h6 : ∏ p ∈ m.primeFactors, p ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
    have h7 : 0 < ∏ p ∈ R, p := prod_pos fun p hp => (hpr p (hRQ hp)).pos
    have h8 : 6 * ∏ p ∈ R, p ≤ m := by
      calc 6 * ∏ p ∈ R, p ≤ (∏ p ∈ m.primeFactors \ R, p) * ∏ p ∈ R, p :=
            Nat.mul_le_mul_right _ (h4.trans h3)
        _ ≤ m := by rw [h5]; exact h6
    omega
  have h1 := card_sdiff_add_card_inter m.primeFactors {2, 3, 5}
  have h2 := card_two_three_five
  have h3 : (m.primeFactors ∩ {2, 3, 5}).card ≤ 3 := card_le_card inter_subset_right
  refine ⟨by omega, ?_⟩
  exact inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right (by omega))

section NewPrime

theorem coprime_of_eq {a b r s : ℕ} (h : r * a + 1 = s * b) : Nat.Coprime a b := by
  have h1 : Nat.gcd a b ∣ r * a := (Nat.gcd_dvd_left a b).mul_left r
  have h2 : Nat.gcd a b ∣ r * a + 1 := by rw [h]; exact (Nat.gcd_dvd_right a b).mul_left s
  exact Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h2)

theorem coprime_of_eq_three {a b r s : ℕ} (h : r * a + 3 = s * b) (h3 : ¬ 3 ∣ b) :
    Nat.Coprime a b := by
  have h1 : Nat.gcd a b ∣ r * a := (Nat.gcd_dvd_left a b).mul_left r
  have h2 : Nat.gcd a b ∣ r * a + 3 := by rw [h]; exact (Nat.gcd_dvd_right a b).mul_left s
  rcases (Nat.dvd_prime Nat.prime_three).mp ((Nat.dvd_add_right h1).mp h2) with e | e
  · exact e
  · exact (h3 (by rw [← e]; exact Nat.gcd_dvd_right a b)).elim

theorem new_prime_of_three {a b c u : ℕ} {D : Finset ℕ} (hD : D.card ≤ 2)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c)
    (ha' : a < 6 * u) (hb' : b < 6 * u) (hc' : c < 6 * u)
    (hau : Nat.Coprime a u) (hbu : Nat.Coprime b u) (hcu : Nat.Coprime c u)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c) :
    ∃ q, q.Prime ∧ q < 6 * u ∧ Nat.Coprime q u ∧ q ∉ D := by
  by_contra! h
  have key : ∀ n, 1 < n → n < 6 * u → Nat.Coprime n u → n.minFac ∈ D := by
    intro n hn hn' hnu
    exact h _ (Nat.minFac_prime (by omega)) ((Nat.minFac_le (by omega)).trans_lt hn')
      (Nat.Coprime.coprime_dvd_left (Nat.minFac_dvd n) hnu)
  have hne : ∀ m n, 1 < m → Nat.Coprime m n → m.minFac ≠ n.minFac := by
    intro m n hm hmn e
    have h1 := Nat.minFac_prime (show m ≠ 1 by omega)
    exact h1.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hmn (Nat.minFac_dvd m)
      (by rw [e]; exact Nat.minFac_dvd n))
  have h3 : ({a.minFac, b.minFac, c.minFac} : Finset ℕ).card = 3 :=
    card_eq_three.mpr ⟨_, _, _, hne a b ha hab, hne a c ha hac, hne b c hb hbc, rfl⟩
  have h4 : ({a.minFac, b.minFac, c.minFac} : Finset ℕ) ⊆ D := by
    intro p hp
    simp only [mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact key a ha ha' hau
    · exact key b hb hb' hbu
    · exact key c hc hc' hcu
  have := card_le_card h4
  omega

/-- For `u ≥ 2`, some prime below `6 * u` is coprime to `u` and avoids two given numbers. -/
theorem exists_new_prime {u : ℕ} (hu : 2 ≤ u) {D : Finset ℕ} (hD : D.card ≤ 2) :
    ∃ q, q.Prime ∧ q < 6 * u ∧ Nat.Coprime q u ∧ q ∉ D := by
  obtain ⟨w, rfl⟩ : ∃ w, u = w + 2 := ⟨u - 2, by omega⟩
  have hau : Nat.Coprime (2 * w + 3) (w + 2) := coprime_of_eq (r := 1) (s := 2) (by ring)
  have hbu : Nat.Coprime (2 * w + 5) (w + 2) :=
    (coprime_of_eq (r := 2) (s := 1) (by ring)).symm
  have hab : Nat.Coprime (2 * w + 3) (2 * w + 5) :=
    coprime_of_eq (r := w + 3) (s := w + 2) (by ring)
  by_cases h : w % 3 = 2
  · exact new_prime_of_three (a := 2 * w + 3) (b := 2 * w + 5) (c := 4 * w + 9) hD
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hau hbu
      (coprime_of_eq (r := 4) (s := 1) (by ring)).symm hab
      (coprime_of_eq_three (r := 2) (s := 1) (by ring) (by omega))
      (coprime_of_eq (r := 1) (s := 2) (by ring)).symm
  · exact new_prime_of_three (a := 2 * w + 3) (b := 2 * w + 5) (c := 4 * w + 7) hD
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hau hbu
      (coprime_of_eq (r := 1) (s := 4) (by ring)) hab
      (coprime_of_eq (r := 2) (s := 1) (by ring))
      (coprime_of_eq_three (r := 1) (s := 2) (by ring) (by omega)).symm

end NewPrime

theorem prod_mul_prod_dvd {m : ℕ} {W : Finset ℕ} (hWQ : W ⊆ m.primeFactors)
    (hW : ∀ p ∈ W, p * p ∣ m) : (∏ p ∈ W, p) * ∏ p ∈ m.primeFactors, p ∣ m := by
  have hpr : ∀ p ∈ m.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  obtain ⟨v, hv⟩ := Nat.prod_primeFactors_dvd m
  have hdv : ∏ p ∈ W, p ∣ v := by
    apply prod_primes_dvd v fun p hp => (hpr p (hWQ hp)).prime
    intro p hp
    have hp1 := hpr p (hWQ hp)
    have h1 : p * p ∣ (∏ r ∈ m.primeFactors, r) * v := by rw [← hv]; exact hW p hp
    rw [← mul_prod_erase m.primeFactors (fun r => r) (hWQ hp), mul_assoc] at h1
    rcases hp1.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hp1.pos h1) with h2 | h2
    · obtain ⟨r, hr, hpr'⟩ := hp1.prime.exists_mem_finset_dvd h2
      exact (ne_of_mem_erase hr ((Nat.prime_dvd_prime_iff_eq hp1
        (hpr r (mem_of_mem_erase hr))).mp hpr').symm).elim
    · exact h2
  have h2 := Nat.mul_dvd_mul_left (∏ r ∈ m.primeFactors, r) hdv
  rwa [← hv, mul_comm] at h2

/-- In a small range, an integer with `k` distinct prime factors is not divisible by the
squares of `k - 2` of them. -/
theorem SmallRange.square_bound (hN : SmallRange k N) (hk : 3 ≤ k) {m : ℕ} (hm : 0 < m)
    (hr : m.primeFactors.card = k) (h235 : ({2, 3, 5} : Finset ℕ) ⊆ m.primeFactors)
    {W : Finset ℕ} (hW : ∀ p ∈ W, p.Prime ∧ p * p ∣ m) (hc : k ≤ W.card + 2) : N < m := by
  have hpr : ∀ p ∈ m.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hWQ : W ⊆ m.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(hW p hp).1, dvd_of_mul_right_dvd (hW p hp).2, hm.ne'⟩
  obtain ⟨w, hw⟩ : W.Nonempty := card_pos.mp (by omega)
  have hu0 : 0 < ∏ p ∈ W, p := prod_pos fun p hp => (hW p hp).1.pos
  have hu : 2 ≤ ∏ p ∈ W, p :=
    (hW w hw).1.two_le.trans (Nat.le_of_dvd hu0 (dvd_prod_of_mem (fun p => p) hw))
  obtain ⟨q, hq, hq6, hqu, hqD⟩ := exists_new_prime hu (D := m.primeFactors \ W)
    (by rw [card_sdiff_of_subset hWQ]; omega)
  have hqQ : q ∉ m.primeFactors := by
    intro h
    by_cases h1 : q ∈ W
    · exact hq.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hqu dvd_rfl
        (dvd_prod_of_mem (fun p => p) h1))
    · exact hqD (mem_sdiff.mpr ⟨h, h1⟩)
  have hqR : q ∉ m.primeFactors \ {2, 3, 5} := fun h => hqQ (mem_sdiff.mp h).1
  have h1 := hN (insert q (m.primeFactors \ {2, 3, 5})) (by
    intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · refine ⟨hq, prime_gt_five hq ?_ ?_ ?_⟩ <;> rintro rfl <;>
        exact hqQ (h235 (by decide))
    · exact gt_five_of_mem_sdiff hpr hp) (by
    rw [card_insert_of_notMem hqR, card_sdiff_of_subset h235, card_two_three_five]
    omega)
  rw [prod_insert hqR] at h1
  have h2 : (∏ p ∈ m.primeFactors \ {2, 3, 5}, p) * ∏ p ∈ ({2, 3, 5} : Finset ℕ), p =
      ∏ p ∈ m.primeFactors, p := prod_sdiff h235
  have h3 : ∏ p ∈ ({2, 3, 5} : Finset ℕ), p = 30 := by decide
  have h5 := Nat.le_of_dvd hm (prod_mul_prod_dvd hWQ fun p hp => (hW p hp).2)
  rw [← h2, h3] at h5
  have h6 : 0 < ∏ p ∈ m.primeFactors \ {2, 3, 5}, p :=
    prod_pos fun p hp => (hpr p (mem_sdiff.mp hp).1).pos
  have h7 := Nat.mul_lt_mul_of_pos_right hq6 h6
  linarith

end FirstChange856
end
