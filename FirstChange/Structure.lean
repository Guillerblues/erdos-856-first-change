module

public import FirstChange.Critical
public import FirstChange.Swap

@[expose] public section

/-!
# The two candidate sets and the shape of an optimal set

`baseSet k N` contains the integers up to `N` whose number of distinct prime factors is not
`k - 1`. `swapSet k N x` replaces `x` by its multiples `x * p`, with `p ≤ N / x` a prime not
dividing `x`. In an optimal set each member with `k - 1` distinct prime factors has the form
`x * p ^ a` for some omitted `x`, and `a` is determined by `x` and `p`.
-/

namespace FirstChange856
open Finset

/-- The integers up to `N` whose number of distinct prime factors is not `k - 1`. -/
def baseSet (k N : ℕ) : Finset ℕ := (Icc 1 N).filter fun n => n.primeFactors.card + 1 ≠ k

/-- The set `baseSet k N` with `x` replaced by its multiples `x * p`, where `p ≤ N / x` runs
through the primes not dividing `x`. -/
def swapSet (k N x : ℕ) : Finset ℕ :=
  (baseSet k N).erase x ∪ (freshPrimes x (N / x)).image (x * ·)

variable {k N x : ℕ} {A Z : Finset ℕ}

theorem mem_baseSet {n : ℕ} :
    n ∈ baseSet k N ↔ n ∈ Icc 1 N ∧ n.primeFactors.card + 1 ≠ k := mem_filter

theorem baseSet_subset : baseSet k N ⊆ Icc 1 N := filter_subset _ _

theorem card_mul_prime_pow {p a : ℕ} (hx : 0 < x) (hp : p.Prime) (h : ¬ p ∣ x) (ha : a ≠ 0) :
    (x * p ^ a).primeFactors.card = x.primeFactors.card + 1 := by
  rw [Nat.primeFactors_mul hx.ne' (pow_ne_zero a hp.ne_zero), Nat.primeFactors_prime_pow ha hp,
    union_comm, ← insert_eq, card_insert_of_notMem fun h1 => h (Nat.dvd_of_mem_primeFactors h1)]

theorem card_mul_prime {p : ℕ} (hx : 0 < x) (hp : p.Prime) (h : ¬ p ∣ x) :
    (x * p).primeFactors.card = x.primeFactors.card + 1 := by
  have h1 := card_mul_prime_pow hx hp h one_ne_zero
  rwa [pow_one] at h1

theorem mem_swapSet {n : ℕ} : n ∈ swapSet k N x ↔
    (n ≠ x ∧ n ∈ baseSet k N) ∨ ∃ p ∈ freshPrimes x (N / x), x * p = n := by
  rw [swapSet, mem_union, mem_erase, mem_image]

theorem swapSet_subset (hx : 0 < x) : swapSet k N x ⊆ Icc 1 N := by
  intro n hn
  rcases mem_swapSet.mp hn with h | ⟨p, hp, rfl⟩
  · exact baseSet_subset h.2
  · obtain ⟨h1, h2, -⟩ := mem_freshPrimes.mp hp
    exact mem_Icc.mpr ⟨Nat.mul_pos hx h1.pos,
      (Nat.mul_le_mul_left x h2).trans (Nat.mul_div_le N x)⟩

theorem baseSet_free (hN : SmallRange k N) (hk : 3 ≤ k) :
    ¬ HasEqualLcmTuple k (baseSet k N) :=
  free_of_no_middle hN hk baseSet_subset fun _ hy => (mem_baseSet.mp hy).2

theorem swapSet_free (hN : SmallRange k N) (hk : 3 ≤ k) {q : ℕ} (hx : Squarefree x)
    (hxN : N ≤ x * q) (hq : k ≤ 4 → q ≤ 5) :
    ¬ HasEqualLcmTuple k (swapSet k N x) := by
  have hx0 : 0 < x := Nat.pos_of_ne_zero hx.ne_zero
  refine free_of_middle_multiples hN hk (swapSet_subset hx0) hx hxN hq ?_ ?_
  · intro h
    rcases mem_swapSet.mp h with h1 | ⟨p, hp, h1⟩
    · exact h1.1 rfl
    · obtain ⟨h2, -, h3⟩ := mem_freshPrimes.mp hp
      have h4 := card_mul_prime hx0 h2 h3
      rw [h1] at h4
      omega
  · intro y hy hyr
    rcases mem_swapSet.mp hy with h1 | ⟨p, hp, h1⟩
    · exact ((mem_baseSet.mp h1.2).2 hyr).elim
    · obtain ⟨h2, -, h3⟩ := mem_freshPrimes.mp hp
      exact ⟨p, h2, h3, h1.symm⟩

/-- Passing from `baseSet` to `swapSet` changes the reciprocal sum by
`(primeSum x (N / x) - 1) / x`. -/
theorem weight_swapSet (hx : 0 < x) (hxN : x ≤ N) (hr : x.primeFactors.card + 2 = k) :
    weight (swapSet k N x) = weight (baseSet k N) + (primeSum x (N / x) - 1) / x := by
  have hd : Disjoint ((baseSet k N).erase x) ((freshPrimes x (N / x)).image (x * ·)) := by
    rw [disjoint_left]
    intro n h1 h2
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h2
    obtain ⟨h3, -, h4⟩ := mem_freshPrimes.mp hp
    have h5 := (mem_baseSet.mp (mem_of_mem_erase h1)).2
    rw [card_mul_prime hx h3 h4] at h5
    omega
  have h1 : weight ((freshPrimes x (N / x)).image (x * ·)) =
      (x : ℚ)⁻¹ * primeSum x (N / x) := by
    unfold weight primeSum
    rw [sum_image fun a _ b _ e => Nat.eq_of_mul_eq_mul_left hx e, mul_sum]
    apply sum_congr rfl
    intro p _
    push_cast
    rw [mul_inv]
  have hxb : x ∈ baseSet k N := mem_baseSet.mpr ⟨mem_Icc.mpr ⟨hx, hxN⟩, by omega⟩
  have h2 : (x : ℚ)⁻¹ + weight ((baseSet k N).erase x) = weight (baseSet k N) :=
    add_sum_erase (baseSet k N) (fun n : ℕ => (n : ℚ)⁻¹) hxb
  have h3 : weight (swapSet k N x) = weight ((baseSet k N).erase x) +
      weight ((freshPrimes x (N / x)).image (x * ·)) := sum_union hd
  rw [h3, h1, ← h2]
  ring

/-- An admissible set of largest reciprocal sum exists. -/
theorem exists_optimal (hk : 1 ≤ k) (N : ℕ) : ∃ A, Optimal k N A := by
  classical
  have h1 : ((Icc 1 N).powerset.filter fun A => ¬ HasEqualLcmTuple k A).Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨empty_mem_powerset _, ?_⟩⟩
    rintro ⟨S, hS, hc, -⟩
    rw [subset_empty.mp hS, card_empty] at hc
    omega
  obtain ⟨A, hA, hmax⟩ := exists_max_image _ weight h1
  obtain ⟨h2, h3⟩ := mem_filter.mp hA
  exact ⟨A, mem_powerset.mp h2, h3, fun B hB hB' =>
    hmax B (mem_filter.mpr ⟨mem_powerset.mpr hB, hB'⟩)⟩

/-- A subset with at least the same reciprocal sum is the whole set. -/
theorem eq_of_subset_of_weight (h : A ⊆ Z) (hZ : ∀ z ∈ Z, 0 < z) (hw : weight Z ≤ weight A) :
    A = Z := by
  by_contra hne
  obtain ⟨z, hz, hzA⟩ := exists_of_ssubset (h.ssubset_of_ne hne)
  have h1 : weight (insert z A) ≤ weight Z :=
    sum_le_sum_of_subset_of_nonneg (insert_subset hz h) fun i _ _ => by positivity
  have h2 : weight (insert z A) = (z : ℚ)⁻¹ + weight A := sum_insert hzA
  have h3 : (0 : ℚ) < (z : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast hZ z hz)
  linarith

/-- If `ψ` maps `A` injectively into `Z`, does not increase any member, and `Z` has no larger
reciprocal sum than `A`, then `A = Z`. -/
theorem eq_of_shrink (ψ : ℕ → ℕ) (h1 : ∀ n ∈ A, ψ n ∈ Z)
    (h2 : ∀ m ∈ A, ∀ n ∈ A, ψ m = ψ n → m = n) (h3 : ∀ n ∈ A, ψ n ≤ n)
    (hZ : ∀ z ∈ Z, 0 < z) (hw : weight Z ≤ weight A) : A = Z := by
  have hle : ∀ n ∈ A, (n : ℚ)⁻¹ ≤ (ψ n : ℚ)⁻¹ := fun n hn =>
    inv_anti₀ (by exact_mod_cast hZ _ (h1 n hn)) (by exact_mod_cast h3 n hn)
  have hsub : A.image ψ ⊆ Z := image_subset_iff.mpr h1
  have hs : weight (A.image ψ) = ∑ n ∈ A, (ψ n : ℚ)⁻¹ := sum_image h2
  have h4 : weight A ≤ weight (A.image ψ) := by rw [hs]; exact sum_le_sum hle
  have h5 := eq_of_subset_of_weight hsub hZ (hw.trans h4)
  have h6 : ∑ n ∈ A, (n : ℚ)⁻¹ = ∑ n ∈ A, (ψ n : ℚ)⁻¹ := by
    apply le_antisymm (sum_le_sum hle)
    rw [← hs, h5]
    exact hw
  have h7 : ∀ n ∈ A, ψ n = n := by
    intro n hn
    have h8 := (sum_eq_sum_iff_of_le hle).mp h6 n hn
    exact_mod_cast (inv_injective h8).symm
  rw [← h5]
  ext n
  rw [mem_image]
  constructor
  · exact fun hn => ⟨n, hn, h7 n hn⟩
  · rintro ⟨m, hm, rfl⟩
    rwa [h7 m hm]

/-- A member with `k - 1` distinct prime factors comes from an omitted number with `k - 2`. -/
theorem Optimal.exists_source (h : Optimal k N A) {y : ℕ} (hy : y ∈ A)
    (hr : y.primeFactors.card + 1 = k) :
    ∃ x p a, x ∈ Icc 1 N ∧ x.primeFactors.card + 2 = k ∧ x ∉ A ∧ p.Prime ∧ ¬ p ∣ x ∧
      1 ≤ a ∧ y = x * p ^ a := by
  by_contra hno
  have hy0 := h.pos hy
  apply h.free
  apply quotient_tuple hy0 hr hy
  intro p hp
  obtain ⟨hp1, hp2, -⟩ := Nat.mem_primeFactors.mp hp
  have h1 : 1 ≤ y.factorization p := hp1.factorization_pos_of_dvd hy0.ne' hp2
  refine ⟨_, h1, Nat.ordProj_dvd y p, ?_⟩
  by_contra h2
  apply hno
  have h3 := card_quotient hp
  exact ⟨_, p, _, mem_Icc.mpr ⟨Nat.ordCompl_pos p hy0.ne',
    (Nat.div_le_self _ _).trans (mem_Icc.mp (h.sub hy)).2⟩, by omega, h2, hp1,
    Nat.not_dvd_ordCompl hp1 hy0.ne', h1, (Nat.div_mul_cancel (Nat.ordProj_dvd y p)).symm⟩

/-- An optimal set contains at most one number `x * p ^ a` with `a ≥ 1`, for given `x` and `p`,
when all omitted numbers with `k - 2` distinct prime factors are squarefree. -/
theorem Optimal.exponent_unique (h : Optimal k N A)
    (hsq : ∀ x ∈ Icc 1 N, x.primeFactors.card + 2 = k → x ∉ A → Squarefree x)
    {p a b : ℕ} (hp : p.Prime) (hpx : ¬ p ∣ x) (hx0 : 0 < x)
    (hr : x.primeFactors.card + 2 = k) (ha : 1 ≤ a) (hab : a < b) (h1 : x * p ^ a ∈ A)
    (h2 : x * p ^ b ∈ A) : False := by
  have hy0 := h.pos h2
  have hr2 := card_mul_prime_pow hx0 hp hpx (a := b) (by omega)
  apply h.free
  apply quotient_tuple hy0 (by omega) h2
  intro r hrm
  by_cases hrp : r = p
  · rw [hrp]
    have h3 : p ^ b = p ^ a * p ^ (b - a) := by rw [← pow_add]; congr 1; omega
    refine ⟨b - a, by omega, ⟨x * p ^ a, by rw [h3]; ring⟩, ?_⟩
    rwa [h3, ← mul_assoc, Nat.mul_div_cancel _ (Nat.pow_pos hp.pos)]
  · obtain ⟨hr1, hr2', -⟩ := Nat.mem_primeFactors.mp hrm
    refine ⟨_, hr1.factorization_pos_of_dvd hy0.ne' hr2', Nat.ordProj_dvd _ r, ?_⟩
    by_contra h4
    have h5 := card_quotient hrm
    have h6 := hsq _ (mem_Icc.mpr ⟨Nat.ordCompl_pos r hy0.ne',
      (Nat.div_le_self _ _).trans (mem_Icc.mp (h.sub h2)).2⟩) (by omega) h4
    have h7 : p * p ∣ x * p ^ b := by
      rw [← pow_two]
      exact (pow_dvd_pow p (by omega)).mul_left x
    have h8 : Nat.Coprime p (r ^ (x * p ^ b).factorization r) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hr1).mpr (Ne.symm hrp))
    have h9 := (h8.mul_left h8).dvd_of_dvd_mul_left
      (show p * p ∣ r ^ (x * p ^ b).factorization r *
        (x * p ^ b / r ^ (x * p ^ b).factorization r) by
        rw [Nat.mul_div_cancel' (Nat.ordProj_dvd _ r)]; exact h7)
    exact hp.one_lt.ne' (Nat.isUnit_iff.mp (h6 p h9))

end FirstChange856
end
