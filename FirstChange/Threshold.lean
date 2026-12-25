module

public import FirstChange.Loss

@[expose] public section

/-!
# Optimal sets up to the threshold

Below the threshold the optimal set is `baseSet k N`. At the threshold it is
`swapSet k T x`, where `x` is the critical number with the smallest loss.
-/

namespace FirstChange856
open Finset

variable {k N T x : ℕ} {A : Finset ℕ}

/-- If no number is critical, then `baseSet k N` is the only optimal set. -/
theorem Optimal.eq_baseSet (h : Optimal k N A) (hN : SmallRange k N) (hk : 3 ≤ k)
    (hno : ∀ x, ¬ IsCritical k N x) : A = baseSet k N := by
  have hsub : A ⊆ baseSet k N := by
    intro y hy
    refine mem_baseSet.mpr ⟨h.sub hy, fun hr => ?_⟩
    obtain ⟨x, p, a, hx, hxr, hxA, -⟩ := h.exists_source hy hr
    exact hno x (h.exchange hk hx hxr hxA)
  exact eq_of_subset_of_weight hsub (fun z hz => (mem_Icc.mp (baseSet_subset hz)).1)
    (h.max _ baseSet_subset (baseSet_free hN hk))

/-- Compares a sum over `Y` with a double sum, through an injective choice of pairs. -/
theorem weight_le_double_sum {M Y : Finset ℕ} (X P : ℕ → ℕ) (t : ℕ → ℕ)
    (hX : ∀ y ∈ Y, X y ∈ M) (hP : ∀ y ∈ Y, P y ∈ freshPrimes (X y) (t (X y)))
    (hpos : ∀ y ∈ Y, 0 < X y * P y) (hle : ∀ y ∈ Y, X y * P y ≤ y)
    (hinj : ∀ y ∈ Y, ∀ z ∈ Y, X y = X z → P y = P z → y = z) :
    weight Y ≤ ∑ x ∈ M, (x : ℚ)⁻¹ * primeSum x (t x) := by
  let φ : ℕ → (_ : ℕ) × ℕ := fun y => ⟨X y, P y⟩
  calc weight Y = ∑ y ∈ Y, (y : ℚ)⁻¹ := rfl
    _ ≤ ∑ y ∈ Y, ((φ y).1 : ℚ)⁻¹ * ((φ y).2 : ℚ)⁻¹ := by
        apply sum_le_sum
        intro y hy
        rw [← mul_inv]
        exact inv_anti₀ (by exact_mod_cast hpos y hy) (by exact_mod_cast hle y hy)
    _ = ∑ z ∈ Y.image φ, (z.1 : ℚ)⁻¹ * (z.2 : ℚ)⁻¹ := by
        rw [sum_image]
        intro y hy z hz hyz
        exact hinj y hy z hz (congrArg (fun w : (_ : ℕ) × ℕ => w.1) hyz)
          (congrArg (fun w : (_ : ℕ) × ℕ => w.2) hyz)
    _ ≤ ∑ z ∈ M.sigma fun x => freshPrimes x (t x), (z.1 : ℚ)⁻¹ * (z.2 : ℚ)⁻¹ := by
        apply sum_le_sum_of_subset_of_nonneg
        · exact image_subset_iff.mpr fun y hy => mem_sigma.mpr ⟨hX y hy, hP y hy⟩
        · intro z _ _
          positivity
    _ = ∑ x ∈ M, (x : ℚ)⁻¹ * primeSum x (t x) := by
        rw [sum_sigma]
        simp only [primeSum, mul_sum]

/-- At the threshold, an optimal set that omits the critical numbers in `M` gains at most
`1 / T` minus the sum of their losses. -/
theorem Optimal.weight_le (h : Optimal k T A) (hT : IsThreshold k T) (hk : 3 ≤ k)
    {M : Finset ℕ}
    (hM : ∀ x, x ∈ M ↔ x ∈ Icc 1 T ∧ x.primeFactors.card + 2 = k ∧ x ∉ A) :
    weight A ≤ weight (baseSet k T) + (T : ℚ)⁻¹ - ∑ x ∈ M, loss T x := by
  have hsq : ∀ x ∈ Icc 1 T, x.primeFactors.card + 2 = k → x ∉ A → Squarefree x := by
    intro x h1 h2 h3
    obtain ⟨q, -, -, -, -, h4⟩ := hT.critical hk (h.exchange hk h1 h2 h3)
    exact h4
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = A.filter fun y => y.primeFactors.card + 1 = k := ⟨_, rfl⟩
  have hYA : ∀ y ∈ Y.erase T, y ∈ A ∧ y.primeFactors.card + 1 = k := by
    intro y hy
    have h1 := mem_of_mem_erase hy
    rw [hYdef] at h1
    exact mem_filter.mp h1
  have hsrc : ∀ y ∈ Y.erase T, ∃ x p a, x ∈ Icc 1 T ∧ x.primeFactors.card + 2 = k ∧ x ∉ A ∧
      p.Prime ∧ ¬ p ∣ x ∧ 1 ≤ a ∧ y = x * p ^ a := fun y hy =>
    h.exists_source (hYA y hy).1 (hYA y hy).2
  choose! X P E hX using hsrc
  have hYle : weight (Y.erase T) ≤ ∑ x ∈ M, (x : ℚ)⁻¹ * primeSum x (T / x - 1) := by
    apply weight_le_double_sum X P fun x => T / x - 1
    · intro y hy
      obtain ⟨h1, h2, h3, -⟩ := hX y hy
      exact (hM _).mpr ⟨h1, h2, h3⟩
    · intro y hy
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hX y hy
      obtain ⟨q, -, -, hTq, -, -⟩ := hT.critical hk (h.exchange hk h1 h2 h3)
      have h8 : y < T := lt_of_le_of_ne (mem_Icc.mp (h.sub (hYA y hy).1)).2 (ne_of_mem_erase hy)
      have h9 : X y * P y ^ E y < X y * q := by rw [← h7, ← hTq]; exact h8
      have h10 := Nat.lt_of_mul_lt_mul_left h9
      have h11 : P y ≤ P y ^ E y := Nat.le_self_pow (by omega) _
      refine mem_freshPrimes.mpr ⟨h4, ?_, h5⟩
      rw [Nat.div_eq_of_eq_mul_right (mem_Icc.mp h1).1 hTq]
      omega
    · intro y hy
      obtain ⟨h1, -, -, h4, -⟩ := hX y hy
      exact Nat.mul_pos (mem_Icc.mp h1).1 h4.pos
    · intro y hy
      obtain ⟨-, -, -, -, -, h6, h7⟩ := hX y hy
      calc X y * P y ≤ X y * P y ^ E y := Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
        _ = y := h7.symm
    · intro y hy z hz e1 e2
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hX y hy
      obtain ⟨-, -, -, -, -, h6', h7'⟩ := hX z hz
      rw [← e1, ← e2] at h7'
      have hyA : X y * P y ^ E y ∈ A := by rw [← h7]; exact (hYA y hy).1
      have hzA : X y * P y ^ E z ∈ A := by rw [← h7']; exact (hYA z hz).1
      have hx0 := (mem_Icc.mp h1).1
      rcases lt_trichotomy (E y) (E z) with h8 | h8 | h8
      · exact (h.exponent_unique hsq h4 h5 hx0 h2 h6 h8 hyA hzA).elim
      · rw [h7, h7', h8]
      · exact (h.exponent_unique hsq h4 h5 hx0 h2 h6' h8 hzA hyA).elim
  have h1 : weight A = weight Y + weight (A.filter fun y => ¬ y.primeFactors.card + 1 = k) := by
    rw [hYdef]
    exact (sum_filter_add_sum_filter_not A _ _).symm
  have h2 : weight (A.filter fun y => ¬ y.primeFactors.card + 1 = k) ≤
      weight (baseSet k T \ M) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨h3, h4⟩ := mem_filter.mp hn
      exact mem_sdiff.mpr ⟨mem_baseSet.mpr ⟨h.sub h3, h4⟩, fun h5 => ((hM n).mp h5).2.2 h3⟩
    · intro i _ _
      positivity
  have h3 : weight (baseSet k T \ M) + weight M = weight (baseSet k T) := by
    apply sum_sdiff
    intro x hx
    obtain ⟨h4, h5, -⟩ := (hM x).mp hx
    exact mem_baseSet.mpr ⟨h4, by omega⟩
  have h4 : weight Y ≤ (T : ℚ)⁻¹ + weight (Y.erase T) := by
    by_cases h5 : T ∈ Y
    · exact (add_sum_erase Y (fun n : ℕ => (n : ℚ)⁻¹) h5).ge
    · rw [erase_eq_of_notMem h5]
      exact le_add_of_nonneg_left (by positivity)
  have h5 : ∑ x ∈ M, loss T x =
      weight M - ∑ x ∈ M, (x : ℚ)⁻¹ * primeSum x (T / x - 1) := by
    unfold weight
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x _
    rw [loss]
    ring
  linarith

/-- An optimal set at the threshold is `swapSet k T x` for a critical `x` of smallest loss. -/
theorem Optimal.eq_swapSet (h : Optimal k T A) (hT : IsThreshold k T) (hk : 3 ≤ k) :
    ∃ x, IsCritical k T x ∧ (∀ y, IsCritical k T y → loss T x ≤ loss T y) ∧
      A = swapSet k T x := by
  have hfree : ∀ y, IsCritical k T y → weight (swapSet k T y) ≤ weight A := by
    intro y hy
    obtain ⟨q, hq, -, hTq, -, hsq⟩ := hT.critical hk hy
    exact h.max _ (swapSet_subset (hy.pos hk)) (swapSet_free hT.smallRange hk hsq hTq.le
      fun hk4 => hT.le_five hk hy hTq hq hk4)
  have hswap : ∀ y, IsCritical k T y →
      weight (baseSet k T) + (T : ℚ)⁻¹ - loss T y ≤ weight A := by
    intro y hy
    have h1 := hfree y hy
    rw [weight_swapSet (hy.pos hk) hy.le hy.1, hT.gain_eq hk hy] at h1
    linarith
  obtain ⟨M, hM⟩ : ∃ M : Finset ℕ,
      ∀ x, x ∈ M ↔ x ∈ Icc 1 T ∧ x.primeFactors.card + 2 = k ∧ x ∉ A :=
    ⟨(Icc 1 T).filter fun x => x.primeFactors.card + 2 = k ∧ x ∉ A, fun x => mem_filter⟩
  have hcrit : ∀ x ∈ M, IsCritical k T x := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := (hM x).mp hx
    exact h.exchange hk h1 h2 h3
  have hle := h.weight_le hT hk hM
  obtain ⟨x, hx⟩ : M.Nonempty := by
    by_contra hno
    have hno' := not_nonempty_iff_eq_empty.mp hno
    have hsub : A ⊆ baseSet k T := by
      intro y hy
      refine mem_baseSet.mpr ⟨h.sub hy, fun hr => ?_⟩
      obtain ⟨z, p, a, h1, h2, h3, -⟩ := h.exists_source hy hr
      have h4 := (hM z).mpr ⟨h1, h2, h3⟩
      rw [hno'] at h4
      exact notMem_empty z h4
    have h1 : weight A ≤ weight (baseSet k T) :=
      sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => by positivity
    obtain ⟨y, hy⟩ := hT.1
    have h2 := hswap y hy
    have h3 := hT.gain_eq hk hy
    have h4 : 0 < (primeSum y (T / y) - 1) / y :=
      div_pos (by linarith [hy.2]) (by exact_mod_cast hy.pos hk)
    linarith
  have hxc := hcrit x hx
  have hxA := ((hM x).mp hx).2.2
  have hone : ∀ y ∈ M, y = x := by
    intro y hy
    by_contra hyx
    have h1 := hswap x hxc
    have h2 : loss T x + loss T y ≤ ∑ z ∈ M, loss T z := by
      rw [← sum_pair (f := loss T) (Ne.symm hyx)]
      exact sum_le_sum_of_subset_of_nonneg
        (insert_subset hx (singleton_subset_iff.mpr hy))
        fun i hi _ => (hT.loss_pos hk (hcrit i hi)).le
    have h3 := hT.loss_pos hk (hcrit y hy)
    linarith
  have hsum : ∑ z ∈ M, loss T z = loss T x := by
    rw [eq_singleton_iff_unique_mem.mpr ⟨hx, hone⟩, sum_singleton]
  rw [hsum] at hle
  refine ⟨x, hxc, fun y hy => by have := hswap y hy; linarith, ?_⟩
  have hx0 := hxc.pos hk
  have hsq : ∀ x ∈ Icc 1 T, x.primeFactors.card + 2 = k → x ∉ A → Squarefree x := by
    intro x h1 h2 h3
    obtain ⟨q, -, -, -, -, h4⟩ := hT.critical hk (h.exchange hk h1 h2 h3)
    exact h4
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → ℕ, ∀ y, ψ y =
      if y.primeFactors.card + 1 = k then x * (y / x).minFac else y := ⟨_, fun _ => rfl⟩
  have hmid : ∀ y ∈ A, y.primeFactors.card + 1 = k →
      ∃ p a, p.Prime ∧ ¬ p ∣ x ∧ 1 ≤ a ∧ y = x * p ^ a ∧ ψ y = x * p := by
    intro y hy hr
    obtain ⟨z, p, a, h1, h2, h3, h4, h5, h6, h7⟩ := h.exists_source hy hr
    rw [hone z ((hM z).mpr ⟨h1, h2, h3⟩)] at h5 h7
    refine ⟨p, a, h4, h5, h6, h7, ?_⟩
    rw [hψ, ite_eq_left hr, h7, Nat.mul_div_cancel_left _ hx0, h4.pow_minFac (by omega)]
  have hother : ∀ y, ¬ y.primeFactors.card + 1 = k → ψ y = y := fun y hy => by
    rw [hψ, ite_eq_right hy]
  apply eq_of_shrink ψ
  · intro y hy
    by_cases hr : y.primeFactors.card + 1 = k
    · obtain ⟨p, a, h1, h2, h3, h4, h5⟩ := hmid y hy hr
      refine mem_swapSet.mpr (Or.inr ⟨p, mem_freshPrimes.mpr ⟨h1, ?_, h2⟩, h5.symm⟩)
      rw [Nat.le_div_iff_mul_le hx0, mul_comm]
      calc x * p ≤ x * p ^ a := Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
        _ ≤ T := by rw [← h4]; exact (mem_Icc.mp (h.sub hy)).2
    · rw [hother y hr]
      refine mem_swapSet.mpr (Or.inl ⟨?_, mem_baseSet.mpr ⟨h.sub hy, hr⟩⟩)
      rintro rfl
      exact hxA hy
  · intro m hm n hn hmn
    by_cases hr : m.primeFactors.card + 1 = k <;> by_cases hs : n.primeFactors.card + 1 = k
    · obtain ⟨p, a, h1, h2, h3, h4, h5⟩ := hmid m hm hr
      obtain ⟨p', b, -, -, h3', h4', h5'⟩ := hmid n hn hs
      have hpp : p = p' := by
        apply Nat.eq_of_mul_eq_mul_left hx0
        rw [← h5, ← h5', hmn]
      rw [← hpp] at h4'
      rcases lt_trichotomy a b with h8 | h8 | h8
      · exact (h.exponent_unique hsq h1 h2 hx0 hxc.1 h3 h8 (h4 ▸ hm) (h4' ▸ hn)).elim
      · rw [h4, h4', h8]
      · exact (h.exponent_unique hsq h1 h2 hx0 hxc.1 h3' h8 (h4' ▸ hn) (h4 ▸ hm)).elim
    · obtain ⟨p, a, h1, h2, h3, h4, h5⟩ := hmid m hm hr
      rw [h5, hother n hs] at hmn
      rw [← hmn, card_mul_prime hx0 h1 h2] at hs
      have := hxc.1
      omega
    · obtain ⟨p, a, h1, h2, h3, h4, h5⟩ := hmid n hn hs
      rw [h5, hother m hr] at hmn
      rw [hmn, card_mul_prime hx0 h1 h2] at hr
      have := hxc.1
      omega
    · rwa [hother m hr, hother n hs] at hmn
  · intro y hy
    by_cases hr : y.primeFactors.card + 1 = k
    · obtain ⟨p, a, h1, h2, h3, h4, h5⟩ := hmid y hy hr
      calc ψ y = x * p := h5
        _ ≤ x * p ^ a := Nat.mul_le_mul_left _ (Nat.le_self_pow (by omega) _)
        _ = y := h4.symm
    · exact (hother y hr).le
  · exact fun z hz => (mem_Icc.mp (swapSet_subset hx0 hz)).1
  · exact hfree x hxc

/-- At the threshold there is exactly one optimal set. -/
theorem IsThreshold.optimal_iff (hT : IsThreshold k T) (hk : 3 ≤ k) :
    ∃ x, IsCritical k T x ∧ (∀ y, IsCritical k T y → y ≠ x → loss T x < loss T y) ∧
      ∀ A, Optimal k T A ↔ A = swapSet k T x := by
  obtain ⟨A, hA⟩ := exists_optimal (k := k) (by omega) T
  obtain ⟨x, hx, hmin, hAx⟩ := hA.eq_swapSet hT hk
  refine ⟨x, hx, fun y hy hne => lt_of_le_of_ne (hmin y hy) fun e =>
    hne (hT.loss_injective hk hx hy e).symm, fun B => ⟨fun hB => ?_, fun e => ?_⟩⟩
  · obtain ⟨y, hy, hmin', hBy⟩ := hB.eq_swapSet hT hk
    rw [hBy, hT.loss_injective hk hy hx (le_antisymm (hmin' x hx) (hmin y hy))]
  · rw [e, ← hAx]
    exact hA

end FirstChange856
end
