module

public import FirstChange.Tuples
public import FirstChange.PrimeSums
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

/-!
# The exchange argument

Suppose that an optimal set omits some `x` with exactly `k - 2` distinct prime factors.
Inserting `x` and deleting the multiples that would complete a forbidden tuple cannot help.
Those multiples are `x * d` with `d` running through a primitive set coprime to `x`, so the
primes up to `N / x` which do not divide `x` have reciprocal sum above 1. We then call `x`
critical.
-/

namespace FirstChange856
open Finset

/-- Sum of the reciprocals of the members of `S`, as a rational number. -/
def weight (S : Finset ℕ) : ℚ := ∑ i ∈ S, (i : ℚ)⁻¹

/-- `A` attains the largest reciprocal sum among the admissible subsets of `[1, N]`. -/
structure Optimal (k N : ℕ) (A : Finset ℕ) : Prop where
  sub : A ⊆ Icc 1 N
  free : ¬ HasEqualLcmTuple k A
  max : ∀ B ⊆ Icc 1 N, ¬ HasEqualLcmTuple k B → weight B ≤ weight A

/-- The integer `x` has exactly `k - 2` distinct prime factors, and the primes up to `N / x`
that do not divide `x` have reciprocal sum greater than 1. -/
def IsCritical (k N x : ℕ) : Prop :=
  x.primeFactors.card + 2 = k ∧ 1 < primeSum x (N / x)

variable {k N L : ℕ} {A B C : Finset ℕ}

theorem HasEqualLcmTuple.mono (h : HasEqualLcmTuple k A) (hs : A ⊆ B) :
    HasEqualLcmTuple k B := by
  obtain ⟨S, hS, hr⟩ := h
  exact ⟨S, hS.trans hs, hr⟩

theorem Optimal.pos (h : Optimal k N A) {a : ℕ} (ha : a ∈ A) : 0 < a :=
  (mem_Icc.mp (h.sub ha)).1

/-- A tuple created by inserting `x` has `x` among its members. -/
theorem exists_member_of_insert {x : ℕ} (hfree : ¬ HasEqualLcmTuple k A)
    (h : CofactorTuple k (insert x A) L C) : ∃ d ∈ C, L / d = x := by
  by_contra hno
  have hno' : ∀ c ∈ C, L / c ≠ x := fun c hc e => hno ⟨c, hc, e⟩
  exact hfree
    (h.mono fun c hc => (mem_insert.mp (h.mem c hc)).resolve_left (hno' c hc)).hasTuple

/-- An omitted number with exactly `k - 2` distinct prime factors is critical. -/
theorem Optimal.exchange (hk : 3 ≤ k) (h : Optimal k N A) {x : ℕ} (hx : x ∈ Icc 1 N)
    (hr : x.primeFactors.card + 2 = k) (hxA : x ∉ A) : IsCritical k N x := by
  classical
  refine ⟨hr, ?_⟩
  obtain ⟨hx1, hxN⟩ := mem_Icc.mp hx
  let E : Finset ℕ := (Icc 2 (N / x)).filter
    fun d => ∃ C, CofactorTuple k (insert x A) (x * d) C ∧ d ∈ C
  have hne : ∀ d, 2 ≤ d → x * d ≠ x := by
    intro d hd e
    have h2 : x * 2 ≤ x * d := Nat.mul_le_mul_left x hd
    omega
  have hE : ∀ d ∈ E, 2 ≤ d ∧ d ≤ N / x ∧ Nat.Coprime d x ∧ x * d ∈ A := by
    intro d hd
    obtain ⟨hd1, C, hC, hdC⟩ := mem_filter.mp hd
    obtain ⟨h2, h3⟩ := mem_Icc.mp hd1
    have hxd : x * d / d = x := Nat.mul_div_cancel _ (by omega)
    obtain ⟨h1C, -, hco⟩ := hC.extremal hdC (by rw [hxd]; exact hr)
    rw [hxd] at hco
    have hm := hC.mem 1 h1C
    rw [Nat.div_one] at hm
    exact ⟨h2, h3, hco, (mem_insert.mp hm).resolve_left (hne d h2)⟩
  have hfree : ¬ HasEqualLcmTuple k (insert x (A \ E.image (x * ·))) := by
    intro ht
    obtain ⟨L, C, hC⟩ := exists_cofactors (by omega) (by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact hx1
      · exact h.pos (mem_sdiff.mp ha).1) ht
    obtain ⟨d, hd, hdx⟩ :=
      exists_member_of_insert (fun h' => h.free (h'.mono sdiff_subset)) hC
    obtain ⟨h1C, hd1, hco⟩ := hC.extremal hd (by rw [hdx]; exact hr)
    have hL : L = x * d := by rw [← hC.mul_member hd, hdx, mul_comm]
    have hd0 := hC.cof_pos hd
    have hd2 : 2 ≤ d := by omega
    have hm := hC.mem 1 h1C
    rw [Nat.div_one] at hm
    have hm2 := mem_sdiff.mp ((mem_insert.mp hm).resolve_left (hL ▸ hne d hd2))
    apply hm2.2
    rw [hL]
    refine mem_image.mpr ⟨d, mem_filter.mpr ⟨mem_Icc.mpr ⟨hd2, ?_⟩, C, ?_, hd⟩, rfl⟩
    · rw [Nat.le_div_iff_mul_le hx1, mul_comm, ← hL]
      exact (mem_Icc.mp (h.sub hm2.1)).2
    · rw [← hL]
      refine hC.mono fun c hc => ?_
      rcases mem_insert.mp (hC.mem c hc) with e | e
      · exact mem_insert.mpr (Or.inl e)
      · exact mem_insert_of_mem (mem_sdiff.mp e).1
  have hprim : ∀ d ∈ E, ∀ e ∈ E, d ∣ e → d = e := by
    intro d hd e he hde
    by_contra hneq
    obtain ⟨hd2, -, -, hdA⟩ := hE d hd
    obtain ⟨he1, C, hC, heC⟩ := mem_filter.mp he
    have he2 := (mem_Icc.mp he1).1
    have hxe : x * e / e = x := Nat.mul_div_cancel _ (by omega)
    obtain ⟨c, rfl⟩ := hde
    have hc1 : c ≠ 1 := by
      rintro rfl
      exact hneq (mul_one d).symm
    have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at he2)
    have hcnot : c ∉ C.erase (d * c) := by
      intro hc
      obtain ⟨h3, h4⟩ := mem_erase.mp hc
      exact hc1 (Nat.eq_one_of_dvd_coprimes (hC.coprime c h4 _ heC h3) dvd_rfl
        (Dvd.intro_left d rfl))
    have key : ∀ b ∈ C.erase (d * c), Nat.Coprime c b := by
      intro b hb
      obtain ⟨h3, h4⟩ := mem_erase.mp hb
      exact Nat.Coprime.coprime_dvd_left (Dvd.intro_left d rfl)
        (hC.coprime _ heC b h4 h3.symm)
    apply h.free
    refine CofactorTuple.hasTuple (L := x * (d * c)) (C := insert c (C.erase (d * c)))
      ⟨hC.pos, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hcnot, card_erase_of_mem heC]
      have h3 : 0 < C.card := card_pos.mpr ⟨_, heC⟩
      have h4 := hC.card
      omega
    · intro b hb
      rcases mem_insert.mp hb with e | hb
      · rw [e]
        exact Dvd.intro_left (x * d) (by ring)
      · exact hC.dvd b (mem_of_mem_erase hb)
    · intro b hb
      rcases mem_insert.mp hb with e | hb
      · rw [e, ← mul_assoc, Nat.mul_div_cancel _ hc0]
        exact hdA
      · refine (mem_insert.mp (hC.mem b (mem_of_mem_erase hb))).resolve_left fun e => ?_
        exact (mem_erase.mp hb).1 (div_injOn hC.pos (hC.dvd b (mem_of_mem_erase hb))
          (hC.dvd _ heC) (e.trans hxe.symm))
    · intro a ha b hb hab
      rcases mem_insert.mp ha with e | ha <;> rcases mem_insert.mp hb with e' | hb
      · exact (hab (e.trans e'.symm)).elim
      · rw [e]
        exact key b hb
      · rw [e']
        exact (key a ha).symm
      · exact hC.coprime a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab
  have hsub : E.image (x * ·) ⊆ A := by
    intro a ha
    obtain ⟨d, hd, rfl⟩ := mem_image.mp ha
    exact (hE d hd).2.2.2
  have hw := h.max _ (insert_subset hx (sdiff_subset.trans h.sub)) hfree
  have hx0 : (0 : ℚ) < (x : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast hx1)
  have hsum : 1 ≤ ∑ d ∈ E, (d : ℚ)⁻¹ := by
    have h2 : weight (A \ E.image (x * ·)) + weight (E.image (x * ·)) = weight A :=
      sum_sdiff hsub
    have h3 : weight (E.image (x * ·)) = (x : ℚ)⁻¹ * ∑ d ∈ E, (d : ℚ)⁻¹ := by
      unfold weight
      rw [sum_image (fun a _ b _ e => Nat.eq_of_mul_eq_mul_left hx1 e), mul_sum]
      apply sum_congr rfl
      intro d _
      push_cast
      rw [mul_inv]
    have h4 : weight (insert x (A \ E.image (x * ·))) =
        (x : ℚ)⁻¹ + weight (A \ E.image (x * ·)) :=
      sum_insert fun h' => hxA (mem_sdiff.mp h').1
    have h5 : (x : ℚ)⁻¹ * 1 ≤ (x : ℚ)⁻¹ * ∑ d ∈ E, (d : ℚ)⁻¹ := by linarith
    exact le_of_mul_le_mul_left h5 hx0
  by_contra hno
  have hle : primeSum x (N / x) ≤ 1 := not_lt.mp hno
  have hP : ∀ d ∈ E, d.primeFactors ⊆ freshPrimes x (N / x) := by
    intro d hd p hp
    obtain ⟨hp1, hp2, -⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨h2, h3, h4, -⟩ := hE d hd
    exact mem_freshPrimes.mpr ⟨hp1, (Nat.le_of_dvd (by omega) hp2).trans h3,
      fun hpx => hp1.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h4 hp2 hpx)⟩
  have hfin := primitive_sum_le (fun p hp => (mem_freshPrimes.mp hp).1) hle
    (fun d hd => (hE d hd).1) hP hprim
  exact primeSum_ne_one (le_antisymm hle (hsum.trans hfin))

/-- A number `y` with exactly `k - 1` distinct prime factors forms a forbidden tuple with any
choice of quotients `y / p ^ e`, one for each prime `p` dividing `y`, with `e ≥ 1`. -/
theorem quotient_tuple {y : ℕ} (hy : 0 < y) (hr : y.primeFactors.card + 1 = k) (hyA : y ∈ A)
    (hq : ∀ p ∈ y.primeFactors, ∃ e, 1 ≤ e ∧ p ^ e ∣ y ∧ y / p ^ e ∈ A) :
    HasEqualLcmTuple k A := by
  choose! e he1 he2 he3 using hq
  have hpr : ∀ p ∈ y.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hgt : ∀ p ∈ y.primeFactors, 1 < p ^ e p := fun p hp =>
    Nat.one_lt_pow (by have := he1 p hp; omega) (hpr p hp).one_lt
  have hco : ∀ p ∈ y.primeFactors, ∀ q ∈ y.primeFactors, p ≠ q →
      Nat.Coprime (p ^ e p) (q ^ e q) := fun p hp q hq hpq =>
    Nat.Coprime.pow _ _ ((Nat.coprime_primes (hpr p hp) (hpr q hq)).mpr hpq)
  have hinj : Set.InjOn (fun p => p ^ e p) (y.primeFactors : Set ℕ) := by
    intro p hp q hq hpq
    by_contra hne
    have h1 := hco p hp q hq hne
    have h2 : p ^ e p = q ^ e q := hpq
    rw [h2, Nat.coprime_self] at h1
    exact (hgt q hq).ne' h1
  have hone : 1 ∉ y.primeFactors.image fun p => p ^ e p := by
    intro h1
    obtain ⟨p, hp, hp1⟩ := mem_image.mp h1
    exact (hgt p hp).ne' hp1
  refine CofactorTuple.hasTuple (L := y)
    (C := insert 1 (y.primeFactors.image fun p => p ^ e p)) ⟨hy, ?_, ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem hone, card_image_of_injOn hinj, hr]
  · intro c hc
    rcases mem_insert.mp hc with rfl | hc
    · exact one_dvd y
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
      exact he2 p hp
  · intro c hc
    rcases mem_insert.mp hc with rfl | hc
    · rwa [Nat.div_one]
    · obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
      exact he3 p hp
  · intro c hc d hd hcd
    rcases mem_insert.mp hc with rfl | hc
    · exact Nat.coprime_one_left d
    · rcases mem_insert.mp hd with rfl | hd
      · exact Nat.coprime_one_right c
      · obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
        obtain ⟨q, hq, rfl⟩ := mem_image.mp hd
        exact hco p hp q hq fun e' => hcd (by rw [e'])

/-- Removing the full power of `p` from `y` removes just `p` from its prime factors. -/
theorem primeFactors_quotient (y p : ℕ) :
    (y / p ^ y.factorization p).primeFactors = y.primeFactors.erase p := by
  rw [← Nat.support_factorization, Nat.factorization_ordCompl, Finsupp.support_erase,
    Nat.support_factorization]

theorem card_quotient {y p : ℕ} (hp : p ∈ y.primeFactors) :
    (y / p ^ y.factorization p).primeFactors.card + 1 = y.primeFactors.card := by
  rw [primeFactors_quotient, card_erase_of_mem hp]
  have : 0 < y.primeFactors.card := card_pos.mpr ⟨p, hp⟩
  omega

end FirstChange856
end
