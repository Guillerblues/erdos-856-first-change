module

public import FirstChange.Rank
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Squarefree.Basic

@[expose] public section

/-!
# Two admissible sets

In a small range each forbidden `k`-tuple has a member with exactly `k - 1` distinct prime
factors. Hence a set without such numbers is admissible. The second statement concerns a set
whose members with `k - 1` distinct prime factors are all of the form `x * p`, for one fixed
squarefree `x` that is itself left out.
-/

namespace FirstChange856
open Finset

variable {k N L : ℕ} {A C : Finset ℕ}

namespace CofactorTuple

theorem primeFactors_subset (h : CofactorTuple k A L C) {c : ℕ} (hc : c ∈ C) :
    (L / c).primeFactors ⊆ L.primeFactors :=
  Nat.primeFactors_mono (Nat.div_dvd_of_dvd (h.dvd c hc)) h.pos.ne'

theorem member_card_le (h : CofactorTuple k A L C) (hN : SmallRange k N) (hk : 3 ≤ k)
    (hA : A ⊆ Icc 1 N) {c : ℕ} (hc : c ∈ C) : (L / c).primeFactors.card ≤ k := by
  by_contra h1
  have h2 := mem_Icc.mp (hA (h.mem c hc))
  have := (hN.rank (by omega) h2.1 h2.2 (by omega)).1
  omega

/-- The common LCM of a forbidden tuple in a small range has at most `k` prime factors. -/
theorem lcm_rank (h : CofactorTuple k A L C) (hN : SmallRange k N) (hk : 3 ≤ k)
    (hA : A ⊆ Icc 1 N) : L.primeFactors.card ≤ k := by
  by_contra hno
  obtain ⟨e, he⟩ : ∃ e, L.primeFactors.card = k + e := ⟨L.primeFactors.card - k, by omega⟩
  have hle := fun c (hc : c ∈ C) => h.member_card_le hN hk hA hc
  have hoc : ∀ c ∈ C, (L.primeFactors \ (L / c).primeFactors).card +
      (L / c).primeFactors.card = k + e := fun c hc => by
    rw [card_sdiff_add_card_eq_card (h.primeFactors_subset hc), he]
  have ho : ∀ c ∈ C, L.primeFactors \ (L / c).primeFactors ⊆ c.primeFactors := by
    intro c hc p hp
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hp
    obtain ⟨hp1, hp2, -⟩ := Nat.mem_primeFactors.mp h1
    rw [← h.mul_member hc] at hp2
    rcases hp1.dvd_mul.mp hp2 with h3 | h3
    · exact Nat.mem_primeFactors.mpr ⟨hp1, h3, (h.cof_pos hc).ne'⟩
    · exact (h2 (Nat.mem_primeFactors.mpr ⟨hp1, h3, (h.member_pos hc).ne'⟩)).elim
  have h1 : ∑ c ∈ C, (L.primeFactors \ (L / c).primeFactors).card ≤ k + e := by
    rw [← he]
    exact sum_card_le (fun c => L.primeFactors \ (L / c).primeFactors) ho
      (fun c _ => sdiff_subset) h.coprime
  have h2 : k * e + (C.filter fun c => ¬ (L / c).primeFactors.card = k).card ≤ k + e := by
    refine le_trans ?_ h1
    calc k * e + (C.filter fun c => ¬ (L / c).primeFactors.card = k).card
        = ∑ c ∈ C, (e + if ¬ (L / c).primeFactors.card = k then 1 else 0) := by
          rw [sum_add_distrib, sum_const, smul_eq_mul, card_filter, h.card]
      _ ≤ _ := by
          apply sum_le_sum
          intro c hc
          have h3 := hoc c hc
          have h4 := hle c hc
          split_ifs <;> omega
  have h3 := card_filter_add_card_filter_not (s := C) fun c => (L / c).primeFactors.card = k
  rw [h.card] at h3
  have he1 : e = 1 := by
    by_contra hne
    have he2 : 2 ≤ e := by omega
    nlinarith
  obtain ⟨d, hd⟩ : (C.filter fun c => (L / c).primeFactors.card = k).Nonempty :=
    card_pos.mp (by rw [he1] at h2; omega)
  have h235 : ∀ c ∈ C.filter (fun c => (L / c).primeFactors.card = k),
      ({2, 3, 5} : Finset ℕ) ⊆ (L / c).primeFactors := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := mem_filter.mp hc
    have h4 := mem_Icc.mp (hA (h.mem c hc1))
    exact (hN.rank (by omega) h4.1 h4.2 hc2.ge).2
  have h4 := sum_card_le (C := C.filter fun c => (L / c).primeFactors.card = k)
    (P := L.primeFactors \ {2, 3, 5}) (fun c => L.primeFactors \ (L / c).primeFactors)
    (fun c hc => ho c (mem_filter.mp hc).1)
    (fun c hc => sdiff_subset_sdiff Subset.rfl (h235 c hc))
    (fun c hc d hd => h.coprime c (mem_filter.mp hc).1 d (mem_filter.mp hd).1)
  have h5 : (C.filter fun c => (L / c).primeFactors.card = k).card ≤
      ∑ c ∈ C.filter (fun c => (L / c).primeFactors.card = k),
        (L.primeFactors \ (L / c).primeFactors).card := by
    rw [card_eq_sum_ones]
    apply sum_le_sum
    intro c hc
    have h6 := hoc c (mem_filter.mp hc).1
    have h7 := (mem_filter.mp hc).2
    omega
  rw [card_sdiff_of_subset ((h235 d hd).trans (h.primeFactors_subset (mem_filter.mp hd).1)),
    card_two_three_five, he] at h4
  rw [he1] at h2 h4
  omega

/-- If the common LCM has `k` prime factors, then at most one member has only `k - 2`, and
that requires the LCM itself to be a member. -/
theorem low_card (h : CofactorTuple k A L C) (hL : L.primeFactors.card = k) :
    (C.filter fun c => (L / c).primeFactors.card + 2 = k).card ≤ if 1 ∈ C then 1 else 0 := by
  have h1 : ∑ c ∈ C, c.primeFactors.card ≤ k := by
    rw [← hL]
    exact sum_card_le Nat.primeFactors (fun _ _ => Subset.rfl)
      (fun c hc => Nat.primeFactors_mono (h.dvd c hc) h.pos.ne') h.coprime
  have h2 : k + (C.filter fun c => (L / c).primeFactors.card + 2 = k).card ≤
      ∑ c ∈ C, c.primeFactors.card + if 1 ∈ C then 1 else 0 := by
    calc k + (C.filter fun c => (L / c).primeFactors.card + 2 = k).card
        = ∑ c ∈ C, (1 + if (L / c).primeFactors.card + 2 = k then 1 else 0) := by
          rw [sum_add_distrib, ← card_eq_sum_ones, card_filter, h.card]
      _ ≤ ∑ c ∈ C, (c.primeFactors.card + if c = 1 then 1 else 0) := by
          apply sum_le_sum
          intro c hc
          by_cases hc1 : c = 1
          · rw [hc1, Nat.div_one, ite_eq_right (by omega), ite_eq_left rfl]
            omega
          · have h3 : 0 < c.primeFactors.card := card_pos.mpr
              (Nat.nonempty_primeFactors.mpr (by have := h.cof_pos hc; omega))
            have h4 : L.primeFactors.card ≤ c.primeFactors.card + (L / c).primeFactors.card := by
              conv_lhs => rw [← h.mul_member hc]
              rw [Nat.primeFactors_mul (h.cof_pos hc).ne' (h.member_pos hc).ne']
              exact card_union_le _ _
            rw [ite_eq_right hc1]
            split_ifs <;> omega
      _ = _ := by rw [sum_add_distrib, sum_ite_eq']
  omega

/-- If a prime divides two factors of `L`, one of them a cofactor, then its square divides
every other member. -/
theorem sq_dvd_member (h : CofactorTuple k A L C) {c d p : ℕ} (hc : c ∈ C) (hd : d ∈ C)
    (hcd : c ≠ d) (hpc : p ∣ c) (hpm : p ∣ L / c) : p * p ∣ L / d := by
  have h1 : p * p ∣ d * (L / d) := by
    rw [h.mul_member hd, ← h.mul_member hc]
    exact Nat.mul_dvd_mul hpc hpm
  have h2 : Nat.Coprime p d := Nat.Coprime.coprime_dvd_left hpc (h.coprime c hc d hd hcd)
  exact (h2.mul_left h2).dvd_of_dvd_mul_left h1

/-- In a small range each forbidden tuple has a member with `k - 1` distinct prime factors. -/
theorem exists_middle (h : CofactorTuple k A L C) (hN : SmallRange k N) (hk : 3 ≤ k)
    (hA : A ⊆ Icc 1 N) : ∃ c ∈ C, (L / c).primeFactors.card + 1 = k := by
  by_contra! hno
  have hle := h.lcm_rank hN hk hA
  have hle' : ∀ c ∈ C, (L / c).primeFactors.card ≤ L.primeFactors.card := fun c hc =>
    card_le_card (h.primeFactors_subset hc)
  have hge := fun c (hc : c ∈ C) => h.le_rank hc
  obtain ⟨d, hd⟩ : C.Nonempty := card_pos.mp (by rw [h.card]; omega)
  by_cases hL : L.primeFactors.card = k
  · have hlow := h.low_card hL
    obtain ⟨c0, hc0, hr0, hne⟩ : ∃ c0 ∈ C, (L / c0).primeFactors.card = k ∧
        ∀ c ∈ C, c ≠ c0 → c ≠ 1 := by
      by_cases h1 : 1 ∈ C
      · exact ⟨1, h1, by rw [Nat.div_one]; exact hL, fun c _ hc => hc⟩
      · rw [ite_eq_right h1] at hlow
        refine ⟨d, hd, ?_, fun c hc _ => ?_⟩
        · have h2 : ¬ (L / d).primeFactors.card + 2 = k := by
            intro e
            have h3 := card_pos.mpr
              ⟨d, mem_filter (p := fun c => (L / c).primeFactors.card + 2 = k).mpr ⟨hd, e⟩⟩
            omega
          have h3 := hno d hd
          have h4 := hle' d hd
          have h5 := hge d hd
          omega
        · rintro rfl
          exact h1 hc
    have hlow1 : (C.filter fun c => (L / c).primeFactors.card + 2 = k).card ≤ 1 :=
      hlow.trans (by split_ifs <;> omega)
    have h0 := mem_Icc.mp (hA (h.mem c0 hc0))
    have h1 := card_filter_add_card_filter_not (s := C.erase c0)
      fun c => (L / c).primeFactors.card = k
    have h2 : ((C.erase c0).filter fun c => ¬ (L / c).primeFactors.card = k).card ≤
        (C.filter fun c => (L / c).primeFactors.card + 2 = k).card := by
      apply card_le_card
      intro c hc
      obtain ⟨h3, h4⟩ := mem_filter.mp hc
      have h5 := mem_of_mem_erase h3
      refine mem_filter.mpr ⟨h5, ?_⟩
      have h6 := hno c h5
      have h7 := hle' c h5
      have h8 := hge c h5
      omega
    have h3 : (((C.erase c0).filter fun c => (L / c).primeFactors.card = k).image
        Nat.minFac).card = ((C.erase c0).filter fun c => (L / c).primeFactors.card = k).card := by
      apply card_image_of_injOn
      intro a ha b hb hab
      have ha1 := mem_erase.mp (mem_filter.mp ha).1
      have hb1 := mem_erase.mp (mem_filter.mp hb).1
      by_contra hne'
      have h4 := h.coprime a ha1.2 b hb1.2 hne'
      have h5 := Nat.minFac_prime (hne a ha1.2 ha1.1)
      have hab' : a.minFac = b.minFac := hab
      exact h5.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h4 (Nat.minFac_dvd a)
        (by rw [hab']; exact Nat.minFac_dvd b))
    have h4 := hN.square_bound hk h0.1 hr0 (hN.rank (by omega) h0.1 h0.2 hr0.ge).2
      (W := ((C.erase c0).filter fun c => (L / c).primeFactors.card = k).image Nat.minFac)
      (by
        intro p hp
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hp
        obtain ⟨hc1, hc2⟩ := mem_filter.mp hc
        obtain ⟨hc3, hc4⟩ := mem_erase.mp hc1
        have hpr := Nat.minFac_prime (hne c hc4 hc3)
        refine ⟨hpr, h.sq_dvd_member hc4 hc0 hc3 (Nat.minFac_dvd c) ?_⟩
        have h5 := eq_of_subset_of_card_le (h.primeFactors_subset hc4) (by rw [hc2, hL])
        apply Nat.dvd_of_mem_primeFactors
        rw [h5]
        exact Nat.mem_primeFactors.mpr
          ⟨hpr, (Nat.minFac_dvd c).trans (h.dvd c hc4), h.pos.ne'⟩)
      (by
        rw [h3]
        rw [card_erase_of_mem hc0, h.card] at h1
        omega)
    omega
  · have low : ∀ c ∈ C, (L / c).primeFactors.card + 2 = k := by
      intro c hc
      have h6 := hno c hc
      have h7 := hle' c hc
      have h8 := hge c hc
      omega
    have h1 := (h.extremal hd (low d hd)).1
    exact (h.extremal h1 (low 1 h1)).2.1 rfl

end CofactorTuple

/-- In a small range, a set without numbers of exactly `k - 1` distinct prime factors is
admissible. -/
theorem free_of_no_middle (hN : SmallRange k N) (hk : 3 ≤ k) (hA : A ⊆ Icc 1 N)
    (hmid : ∀ y ∈ A, y.primeFactors.card + 1 ≠ k) : ¬ HasEqualLcmTuple k A := by
  intro ht
  obtain ⟨L, C, h⟩ := exists_cofactors (by omega) (fun a ha => (mem_Icc.mp (hA ha)).1) ht
  obtain ⟨c, hc, hr⟩ := h.exists_middle hN hk hA
  exact hmid _ (h.mem c hc) hr

end FirstChange856
end
