module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Equal-LCM tuples through complementary divisors

A set of `k` distinct positive integers in which every pair has least common
multiple `L` is the same thing as a set `C` of `k` pairwise coprime divisors of `L`.
The members are the numbers `L / c` for `c ∈ C`. All arguments about forbidden
tuples are made in terms of `C`, where disjoint sets of primes can be counted.
-/

namespace FirstChange856
open Finset

-- Source: google-deepmind/formal-conjectures, FormalConjectures/ErdosProblems/856.lean
-- Copyright 2026 The Formal Conjectures Authors. Apache License, Version 2.0.
-- HasEqualLcmTuple is reproduced in a separate namespace.
/-- Some k-element subset has a single common LCM for every pair of distinct members. -/
def HasEqualLcmTuple (k : ℕ) (A : Finset ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ A ∧ S.card = k ∧ ∃ L : ℕ, ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Nat.lcm a b = L

/-- `C` consists of `k` pairwise coprime divisors `c` of `L` with every `L / c` in `A`. -/
structure CofactorTuple (k : ℕ) (A : Finset ℕ) (L : ℕ) (C : Finset ℕ) : Prop where
  pos : 0 < L
  card : C.card = k
  dvd : ∀ c ∈ C, c ∣ L
  mem : ∀ c ∈ C, L / c ∈ A
  coprime : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → Nat.Coprime c d

variable {k L : ℕ} {A C : Finset ℕ}

theorem div_injOn {c d : ℕ} (hL : 0 < L) (hc : c ∣ L) (hd : d ∣ L)
    (h : L / c = L / d) : c = d := by
  rw [← Nat.div_div_self hc hL.ne', h, Nat.div_div_self hd hL.ne']

theorem lcm_div_div {c d : ℕ} (hL : 0 < L) (hc : c ∣ L) (hd : d ∣ L)
    (h : Nat.Coprime c d) : Nat.lcm (L / c) (L / d) = L := by
  obtain ⟨m, rfl⟩ := h.mul_dvd_of_dvd_of_dvd hc hd
  have hc0 : 0 < c := Nat.pos_of_dvd_of_pos hc hL
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hL
  have e1 : c * d * m / c = d * m := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ hc0]
  have e2 : c * d * m / d = c * m := by
    rw [mul_comm c d, mul_assoc, Nat.mul_div_cancel_left _ hd0]
  rw [e1, e2, Nat.lcm_mul_right, h.symm.lcm_eq_mul]
  ring

theorem coprime_div_div {a b : ℕ} (hL : 0 < L) (ha : a ∣ L) (hb : b ∣ L)
    (h : Nat.lcm a b = L) : Nat.Coprime (L / a) (L / b) := by
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left (L / a) (L / b)
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right (L / a) (L / b)
  have hg : 0 < Nat.gcd (L / a) (L / b) := Nat.gcd_pos_of_pos_left _
    (Nat.div_pos (Nat.le_of_dvd hL ha) (Nat.pos_of_dvd_of_pos ha hL))
  unfold Nat.Coprime
  generalize Nat.gcd (L / a) (L / b) = g at hu hv hg ⊢
  have h1 : L = g * (a * u) := by
    calc L = a * (L / a) := (Nat.mul_div_cancel' ha).symm
      _ = g * (a * u) := by rw [hu]; ring
  have h2 : L = g * (b * v) := by
    calc L = b * (L / b) := (Nat.mul_div_cancel' hb).symm
      _ = g * (b * v) := by rw [hv]; ring
  have h3 : a * u = b * v := Nat.eq_of_mul_eq_mul_left hg (h1.symm.trans h2)
  have h4 : L ∣ a * u := by
    rw [← h]
    exact Nat.lcm_dvd (Dvd.intro u rfl) (h3 ▸ Dvd.intro v rfl)
  have h5 : 0 < a * u := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at h1; omega
  have h6 := Nat.le_of_dvd h5 h4
  by_contra hne
  have h7 : 2 ≤ g := by omega
  have h8 : 2 * (a * u) ≤ g * (a * u) := Nat.mul_le_mul_right _ h7
  omega

/-- A family of coprime cofactors gives a forbidden tuple. -/
theorem CofactorTuple.hasTuple (h : CofactorTuple k A L C) : HasEqualLcmTuple k A := by
  refine ⟨C.image (L / ·), ?_, ?_, L, ?_⟩
  · intro a ha
    obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
    exact h.mem c hc
  · rw [card_image_of_injOn, h.card]
    intro c hc d hd e
    exact div_injOn h.pos (h.dvd c hc) (h.dvd d hd) e
  · intro a ha b hb hab
    obtain ⟨c, hc, rfl⟩ := mem_image.mp ha
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hb
    exact lcm_div_div h.pos (h.dvd c hc) (h.dvd d hd)
      (h.coprime c hc d hd fun e => hab (by rw [e]))

/-- Every forbidden tuple of positive integers arises from coprime cofactors. -/
theorem exists_cofactors (hk : 2 ≤ k) (hA : ∀ a ∈ A, 0 < a)
    (h : HasEqualLcmTuple k A) : ∃ L C, CofactorTuple k A L C := by
  obtain ⟨S, hS, hc, L, hL⟩ := h
  have hdvd : ∀ a ∈ S, a ∣ L := by
    intro a ha
    obtain ⟨b, hb, hba⟩ := exists_mem_ne (show 1 < S.card by omega) a
    rw [← hL a ha b hb hba.symm]
    exact Nat.dvd_lcm_left a b
  have hpos : 0 < L := by
    obtain ⟨a, ha⟩ : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨b, hb, hba⟩ := exists_mem_ne (show 1 < S.card by omega) a
    rw [← hL a ha b hb hba.symm]
    exact Nat.lcm_pos (hA a (hS ha)) (hA b (hS hb))
  refine ⟨L, S.image (L / ·), hpos, ?_, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn, hc]
    intro a ha b hb e
    exact div_injOn hpos (hdvd a ha) (hdvd b hb) e
  · intro c hc'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hc'
    exact Nat.div_dvd_of_dvd (hdvd a ha)
  · intro c hc'
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hc'
    rw [Nat.div_div_self (hdvd a ha) hpos.ne']
    exact hS ha
  · intro c hc' d hd' hcd
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hc'
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hd'
    exact coprime_div_div hpos (hdvd a ha) (hdvd b hb)
      (hL a ha b hb fun e => hcd (by rw [e]))

/-- Disjoint sets of primes chosen from pairwise coprime numbers fit into any common superset. -/
theorem sum_card_le {P : Finset ℕ} (g : ℕ → Finset ℕ)
    (hg : ∀ c ∈ C, g c ⊆ c.primeFactors) (hP : ∀ c ∈ C, g c ⊆ P)
    (hp : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → Nat.Coprime c d) :
    ∑ c ∈ C, (g c).card ≤ P.card := by
  rw [← card_biUnion]
  · exact card_le_card (biUnion_subset.mpr hP)
  · intro c hc d hd hcd
    exact Disjoint.mono (hg c hc) (hg d hd) (hp c hc d hd hcd).disjoint_primeFactors

theorem card_le_of_coprime {P : Finset ℕ} (h1 : ∀ c ∈ C, 1 < c)
    (hP : ∀ c ∈ C, c.primeFactors ⊆ P)
    (hp : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → Nat.Coprime c d) : C.card ≤ P.card := by
  calc C.card = ∑ c ∈ C, 1 := by simp
    _ ≤ ∑ c ∈ C, c.primeFactors.card :=
      sum_le_sum fun c hc => card_pos.mpr (Nat.nonempty_primeFactors.mpr (h1 c hc))
    _ ≤ P.card := sum_card_le Nat.primeFactors (fun _ _ => Subset.rfl) hP hp

namespace CofactorTuple

theorem cof_pos (h : CofactorTuple k A L C) {c : ℕ} (hc : c ∈ C) : 0 < c :=
  Nat.pos_of_dvd_of_pos (h.dvd c hc) h.pos

theorem member_pos (h : CofactorTuple k A L C) {c : ℕ} (hc : c ∈ C) : 0 < L / c :=
  Nat.div_pos (Nat.le_of_dvd h.pos (h.dvd c hc)) (h.cof_pos hc)

theorem mul_member (h : CofactorTuple k A L C) {c : ℕ} (hc : c ∈ C) : c * (L / c) = L :=
  Nat.mul_div_cancel' (h.dvd c hc)

/-- Every cofactor divides each of the other members. -/
theorem dvd_member (h : CofactorTuple k A L C) {c d : ℕ} (hc : c ∈ C) (hd : d ∈ C)
    (hcd : c ≠ d) : c ∣ L / d := by
  have h1 : c ∣ d * (L / d) := by rw [h.mul_member hd]; exact h.dvd c hc
  exact (h.coprime c hc d hd hcd).dvd_of_dvd_mul_left h1

theorem others (h : CofactorTuple k A L C) {d : ℕ} (hd : d ∈ C) :
    (∀ c ∈ (C.erase d).erase 1, 1 < c) ∧
    (∀ c ∈ (C.erase d).erase 1, c.primeFactors ⊆ (L / d).primeFactors) ∧
    (∀ c ∈ (C.erase d).erase 1, ∀ e ∈ (C.erase d).erase 1, c ≠ e → Nat.Coprime c e) ∧
    k ≤ ((C.erase d).erase 1).card + 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    have h1 := (mem_erase.mp hc).1
    have h2 := h.cof_pos (mem_of_mem_erase (mem_of_mem_erase hc))
    omega
  · intro c hc
    have h2 := mem_erase.mp (mem_of_mem_erase hc)
    exact Nat.primeFactors_mono (h.dvd_member h2.2 hd h2.1) (h.member_pos hd).ne'
  · intro c hc e he hce
    exact h.coprime c (mem_of_mem_erase (mem_of_mem_erase hc)) e
      (mem_of_mem_erase (mem_of_mem_erase he)) hce
  · have h1 := pred_card_le_card_erase (s := C.erase d) (a := 1)
    have h2 := card_erase_of_mem hd
    have h3 := h.card
    omega

/-- A member of a forbidden `k`-tuple has at least `k - 2` distinct prime factors. -/
theorem le_rank (h : CofactorTuple k A L C) {d : ℕ} (hd : d ∈ C) :
    k ≤ (L / d).primeFactors.card + 2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.others hd
  have := card_le_of_coprime h1 h2 h3
  omega

/-- If a member has exactly `k - 2` distinct prime factors, then the common LCM is itself
a member and the cofactor is coprime to the member. -/
theorem extremal (h : CofactorTuple k A L C) {d : ℕ} (hd : d ∈ C)
    (hr : (L / d).primeFactors.card + 2 = k) :
    1 ∈ C ∧ d ≠ 1 ∧ Nat.Coprime d (L / d) := by
  obtain ⟨h1, h2, h3, h4⟩ := h.others hd
  have hone : 1 ∈ C.erase d := by
    by_contra hno
    rw [erase_eq_of_notMem hno] at h1 h2 h3
    have h5 := card_le_of_coprime h1 h2 h3
    have h6 := card_erase_of_mem hd
    have h7 := h.card
    have h8 : 0 < C.card := card_pos.mpr ⟨d, hd⟩
    omega
  refine ⟨mem_of_mem_erase hone, (mem_erase.mp hone).1.symm, ?_⟩
  by_contra hco
  obtain ⟨p, hp, hpd, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hco
  have hmem : p ∈ (L / d).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpm, (h.member_pos hd).ne'⟩
  have h5 : ∀ c ∈ (C.erase d).erase 1, c.primeFactors ⊆ (L / d).primeFactors.erase p := by
    intro c hc
    refine subset_erase.mpr ⟨h2 c hc, fun hpc => ?_⟩
    have h6 := mem_erase.mp (mem_of_mem_erase hc)
    have h7 := h.coprime c h6.2 d hd h6.1
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h7 (Nat.dvd_of_mem_primeFactors hpc) hpd)
  have h8 := card_le_of_coprime h1 h5 h3
  have h9 := card_erase_of_mem hmem
  have h10 : 0 < (L / d).primeFactors.card := card_pos.mpr ⟨p, hmem⟩
  omega

theorem mono {B : Finset ℕ} (h : CofactorTuple k A L C)
    (hB : ∀ c ∈ C, L / c ∈ B) : CofactorTuple k B L C :=
  ⟨h.pos, h.card, h.dvd, hB, h.coprime⟩

end CofactorTuple

end FirstChange856
end
