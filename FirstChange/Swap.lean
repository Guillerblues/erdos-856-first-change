module

public import FirstChange.Admissible

@[expose] public section

/-!
# The replacement set is admissible

Let `x` be squarefree with `k - 2` prime factors and `N ≤ x * q`. Consider a set in `[1, N]`
that omits `x` and whose members with `k - 1` distinct prime factors all have the form
`x * p`, with `p` a prime not dividing `x`. Such a set is admissible, provided `q ≤ 5` in the
cases `k = 3` and `k = 4`.
-/

namespace FirstChange856
open Finset

variable {k N L : ℕ} {A C : Finset ℕ}

namespace CofactorTuple

/-- A forbidden tuple whose LCM has `k - 1` prime factors contains `x`. -/
theorem no_short (h : CofactorTuple k A L C) (hk : 3 ≤ k) {x : ℕ}
    (hL : L.primeFactors.card + 1 = k) (hxA : x ∉ A)
    (hmid : ∀ y ∈ A, y.primeFactors.card + 1 = k → ∃ p, p.Prime ∧ ¬ p ∣ x ∧ y = x * p) :
    False := by
  have hgt : ∀ c ∈ C.erase 1, 1 < c := fun c hc => by
    have h1 := (mem_erase.mp hc).1
    have h2 := h.cof_pos (mem_of_mem_erase hc)
    omega
  have hsub : ∀ c ∈ C.erase 1, c.primeFactors ⊆ L.primeFactors := fun c hc =>
    Nat.primeFactors_mono (h.dvd c (mem_of_mem_erase hc)) h.pos.ne'
  have hco : ∀ c ∈ C.erase 1, ∀ d ∈ C.erase 1, c ≠ d → Nat.Coprime c d := fun c hc d hd =>
    h.coprime c (mem_of_mem_erase hc) d (mem_of_mem_erase hd)
  have h1 : 1 ∈ C := by
    by_contra h1
    have h2 := card_le_of_coprime hgt hsub hco
    rw [erase_eq_of_notMem h1, h.card] at h2
    omega
  have hcard : (C.erase 1).card + 1 = k := by
    rw [card_erase_of_mem h1, h.card]
    omega
  have hLA := h.mem 1 h1
  rw [Nat.div_one] at hLA
  obtain ⟨p, hp, hpx, hLp⟩ := hmid L hLA hL
  have hpL : p ∈ L.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, by rw [hLp]; exact dvd_mul_left p x, h.pos.ne'⟩
  obtain ⟨c, hc, hpc⟩ : ∃ c ∈ C.erase 1, p ∣ c := by
    by_contra! hno
    have h2 := card_le_of_coprime (P := L.primeFactors.erase p) hgt (fun c hc =>
      subset_erase.mpr ⟨hsub c hc, fun h3 => hno c hc (Nat.dvd_of_mem_primeFactors h3)⟩) hco
    rw [card_erase_of_mem hpL] at h2
    omega
  have hcC := mem_of_mem_erase hc
  have h3 : c.primeFactors.card ≤ 1 := by
    have h4 := card_le_of_coprime (C := (C.erase 1).erase c)
      (P := L.primeFactors \ c.primeFactors) (fun d hd => hgt d (mem_of_mem_erase hd))
      (fun d hd => subset_sdiff.mpr ⟨hsub d (mem_of_mem_erase hd),
        (hco d (mem_of_mem_erase hd) c hc (ne_of_mem_erase hd)).disjoint_primeFactors⟩)
      (fun d hd e he => hco d (mem_of_mem_erase hd) e (mem_of_mem_erase he))
    rw [card_sdiff_of_subset (hsub c hc), card_erase_of_mem hc] at h4
    have h5 := card_le_card (hsub c hc)
    omega
  have h6 : Nat.Coprime c x := by
    by_contra h7
    obtain ⟨r, hr, hrc, hrx⟩ := Nat.Prime.not_coprime_iff_dvd.mp h7
    have hc0 := (h.cof_pos hcC).ne'
    have h8 : r = p := card_le_one.mp h3 r (Nat.mem_primeFactors.mpr ⟨hr, hrc, hc0⟩)
      p (Nat.mem_primeFactors.mpr ⟨hp, hpc, hc0⟩)
    exact hpx (h8 ▸ hrx)
  have h7 : c ∣ p := h6.dvd_of_dvd_mul_left (by rw [← hLp]; exact h.dvd c hcC)
  have h8 : c = p := ((Nat.dvd_prime hp).mp h7).resolve_left (hgt c hc).ne'
  have h9 := h.mem c hcC
  rw [hLp, h8, Nat.mul_div_cancel _ hp.pos] at h9
  exact hxA h9

/-- A cofactor other than 1 and `c1` is divisible by `p`, unless its member has only `k - 2`
prime factors. Here the member of `c1` is `x * p` with `x` squarefree. -/
theorem dvd_of_not_low (h : CofactorTuple k A L C) {x p c1 : ℕ} (hx : Squarefree x)
    (hL : L.primeFactors.card = k) (hc1 : c1 ∈ C) (hp : p.Prime) (hy : L / c1 = x * p)
    (hmid : ∀ y ∈ A, y.primeFactors.card + 1 = k → ∃ p, p.Prime ∧ ¬ p ∣ x ∧ y = x * p)
    {c : ℕ} (hc : c ∈ C) (h1c : c ≠ 1) (hcc : c ≠ c1)
    (hlow : ¬ (L / c).primeFactors.card + 2 = k) : p ∣ c := by
  by_contra hpc
  have h1 : c ∣ x * p := by rw [← hy]; exact h.dvd_member hc hc1 hcc
  have h2 : c ∣ x := (((Nat.Prime.coprime_iff_not_dvd hp).mpr hpc).symm).dvd_of_dvd_mul_right h1
  obtain ⟨l, hl, hlc⟩ := Nat.exists_prime_and_dvd h1c
  have hlL : l ∈ L.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hl, hlc.trans (h.dvd c hc), h.pos.ne'⟩
  have h3 : l ∉ (L / c).primeFactors := by
    intro h4
    have h5 := h.sq_dvd_member hc hc1 hcc hlc (Nat.dvd_of_mem_primeFactors h4)
    rw [hy] at h5
    have h6 : Nat.Coprime l p :=
      (Nat.coprime_primes hl hp).mpr (by rintro rfl; exact hpc hlc)
    have h7 := (h6.mul_left h6).dvd_of_dvd_mul_right h5
    exact hl.one_lt.ne' (Nat.isUnit_iff.mp (hx l h7))
  have h4 : (L / c).primeFactors.card < k := by
    rw [← hL]
    exact card_lt_card ((ssubset_iff_of_subset (h.primeFactors_subset hc)).mpr ⟨l, hlL, h3⟩)
  have h5 := h.le_rank hc
  obtain ⟨r, hr, -, hy2⟩ := hmid _ (h.mem c hc) (by omega)
  have hx0 : 0 < x := Nat.pos_of_ne_zero hx.ne_zero
  have h6 : c * r = c1 * p := by
    have h7 : c * (x * r) = c1 * (x * p) := by
      rw [← hy2, h.mul_member hc, ← hy, h.mul_member hc1]
    apply Nat.eq_of_mul_eq_mul_left hx0
    calc x * (c * r) = c * (x * r) := by ring
      _ = c1 * (x * p) := h7
      _ = x * (c1 * p) := by ring
  have h7 : p ∣ c * r := by rw [h6]; exact dvd_mul_left p c1
  have h8 := (Nat.prime_dvd_prime_iff_eq hp hr).mp ((hp.dvd_mul.mp h7).resolve_left hpc)
  rw [← h8] at h6
  exact hcc (Nat.eq_of_mul_eq_mul_right hp.pos h6)

/-- There is no forbidden tuple whose LCM has `k` prime factors. -/
theorem no_long (h : CofactorTuple k A L C) (hN : SmallRange k N) (hk : 3 ≤ k)
    (hA : A ⊆ Icc 1 N) {x q : ℕ} (hx : Squarefree x) (hxN : N ≤ x * q) (hq : k ≤ 4 → q ≤ 5)
    (hL : L.primeFactors.card = k)
    (hmid : ∀ y ∈ A, y.primeFactors.card + 1 = k → ∃ p, p.Prime ∧ ¬ p ∣ x ∧ y = x * p) :
    False := by
  obtain ⟨c1, hc1, hr1⟩ := h.exists_middle hN hk hA
  obtain ⟨p, hp, hpx, hy⟩ := hmid _ (h.mem c1 hc1) hr1
  have hx0 : 0 < x := Nat.pos_of_ne_zero hx.ne_zero
  have hL1 : L = c1 * (x * p) := by rw [← hy, h.mul_member hc1]
  have hlow := h.low_card hL
  have hone : (C.filter fun c => p ∣ c).card ≤ 1 := card_le_one.mpr (by
    intro a ha b hb
    obtain ⟨ha1, ha2⟩ := mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := mem_filter.mp hb
    by_contra hab
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes (h.coprime a ha1 b hb1 hab) ha2 hb2))
  have hcount : k ≤ (if 1 ∈ C then 1 else 0) +
      (C.filter fun c => (L / c).primeFactors.card + 2 = k).card + 1 +
      (C.filter fun c => p ∣ c).card := by
    calc k = ∑ c ∈ C, 1 := by rw [← card_eq_sum_ones, h.card]
      _ ≤ ∑ c ∈ C, ((if c = 1 then 1 else 0) +
            (if (L / c).primeFactors.card + 2 = k then 1 else 0) +
            (if c = c1 then 1 else 0) + if p ∣ c then 1 else 0) := by
          apply sum_le_sum
          intro c hc
          by_cases e1 : c = 1
          · rw [ite_eq_left e1]
            omega
          by_cases e2 : (L / c).primeFactors.card + 2 = k
          · rw [ite_eq_left e2]
            omega
          by_cases e3 : c = c1
          · rw [ite_eq_left e3]
            omega
          rw [ite_eq_left (h.dvd_of_not_low hx hL hc1 hp hy hmid hc e1 e3 e2)]
          omega
      _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_ite_eq', sum_ite_eq',
            ite_eq_left hc1, ← card_filter, ← card_filter]
  have h1 : 1 ∈ C := by
    by_contra h1
    rw [ite_eq_right h1] at hlow hcount
    omega
  rw [ite_eq_left h1] at hlow hcount
  have hq5 := hq (by omega)
  have hLA := h.mem 1 h1
  rw [Nat.div_one] at hLA
  have hLN := (mem_Icc.mp (hA hLA)).2
  obtain ⟨r, hrL, hry⟩ : ∃ r ∈ L.primeFactors, r ∉ (L / c1).primeFactors := by
    by_contra! hno
    have h2 : L.primeFactors ⊆ (L / c1).primeFactors := hno
    have h3 := card_le_card h2
    omega
  obtain ⟨hr, hrd, -⟩ := Nat.mem_primeFactors.mp hrL
  have hrxp : ¬ r ∣ x * p := fun h2 => hry (by
    rw [hy]
    exact Nat.mem_primeFactors.mpr ⟨hr, h2, (Nat.mul_pos hx0 hp.pos).ne'⟩)
  have hrc : r ∣ c1 := by
    rw [hL1] at hrd
    exact (hr.dvd_mul.mp hrd).resolve_right hrxp
  have hrp : r ≠ p := by
    rintro rfl
    exact hrxp (dvd_mul_left r x)
  have h2 : 6 ≤ c1 * p := (six_le_mul hr hp hrp).trans
    (Nat.mul_le_mul_right p (Nat.le_of_dvd (h.cof_pos hc1) hrc))
  have h3 : x * 6 ≤ x * (c1 * p) := Nat.mul_le_mul_left x h2
  have h4 : x * q ≤ x * 5 := Nat.mul_le_mul_left x hq5
  have h5 : L = x * (c1 * p) := by rw [hL1]; ring
  omega

end CofactorTuple

theorem free_of_middle_multiples (hN : SmallRange k N) (hk : 3 ≤ k) (hA : A ⊆ Icc 1 N)
    {x q : ℕ} (hx : Squarefree x) (hxN : N ≤ x * q) (hq : k ≤ 4 → q ≤ 5) (hxA : x ∉ A)
    (hmid : ∀ y ∈ A, y.primeFactors.card + 1 = k → ∃ p, p.Prime ∧ ¬ p ∣ x ∧ y = x * p) :
    ¬ HasEqualLcmTuple k A := by
  intro ht
  obtain ⟨L, C, h⟩ := exists_cofactors (by omega) (fun a ha => (mem_Icc.mp (hA ha)).1) ht
  obtain ⟨c1, hc1, hr1⟩ := h.exists_middle hN hk hA
  have hle := h.lcm_rank hN hk hA
  have hle1 := card_le_card (h.primeFactors_subset hc1)
  by_cases hL : L.primeFactors.card = k
  · exact h.no_long hN hk hA hx hxN hq hL hmid
  · exact h.no_short hk (by omega) hxA hmid

end FirstChange856
end
