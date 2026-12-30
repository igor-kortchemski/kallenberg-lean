/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.Definitions
public import Kallenberg.Markov.PathSpaceDefinitions
public import Mathlib.Probability.Moments.Variance

/-! # Auxiliary results ([kallenberg2021], 11.12, 11.13)

Lemmas for the proofs of the statements of `Kallenberg.Markov.StrongMarkov`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Markov

/-! ### A maximal inequality for sums of independent variables -/

section Maximal

variable {Ω E : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [AddCommMonoid E] [MeasurableSpace E]
  [MeasurableAdd₂ E]

/-- Ottaviani's inequality in terms of sets: let `S k` be the sums of independent variables `ζ i`.
If `x + y ∈ C` for `x ∈ A` and `y ∈ B`, and `S n - S k` is in `B` with probability at least `q` for
each `k ≤ n`, then `q` times the probability that some `S k`, `k ≤ n`, is in `A` is at most the
probability that `S n` is in `C`. -/
theorem mul_measure_exists_sum_mem_le {ζ : ℕ → Ω → E} (hindep : iIndepFun ζ P)
    (hζ : ∀ i, AEMeasurable (ζ i) P) {A B C : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hABC : ∀ x ∈ A, ∀ y ∈ B, x + y ∈ C) {q : ℝ≥0∞} {n : ℕ}
    (hq : ∀ k ≤ n, q ≤ P {ω | ∑ i ∈ Finset.Ico k n, ζ i ω ∈ B}) :
    q * P {ω | ∃ k ≤ n, ∑ i ∈ Finset.range k, ζ i ω ∈ A} ≤
      P {ω | ∑ i ∈ Finset.range n, ζ i ω ∈ C} := by
  classical
  let D (k : ℕ) : Set Ω := {ω | ∑ i ∈ Finset.range k, ζ i ω ∈ A ∧
    ∀ j < k, ∑ i ∈ Finset.range j, ζ i ω ∉ A}
  let R (k : ℕ) : Set Ω := {ω | ∑ i ∈ Finset.Ico k n, ζ i ω ∈ B}
  have hsum (s : Finset ℕ) : AEMeasurable (fun ω ↦ ∑ i ∈ s, ζ i ω) P :=
    Finset.aemeasurable_fun_sum s fun i _ ↦ hζ i
  have hD (k : ℕ) : NullMeasurableSet (D k) P := by
    have h : D k = {ω | ∑ i ∈ Finset.range k, ζ i ω ∈ A} ∩
        ⋂ j, ⋂ (_ : j < k), {ω | ∑ i ∈ Finset.range j, ζ i ω ∈ A}ᶜ := by
      ext ω
      simp [D]
    rw [h]
    exact ((hsum _).nullMeasurableSet_preimage hA).inter
      (.iInter fun j ↦ .iInter fun _ ↦ ((hsum _).nullMeasurableSet_preimage hA).compl)
  have hR (k : ℕ) : NullMeasurableSet (R k) P := (hsum _).nullMeasurableSet_preimage hB
  have hmul (k : ℕ) : P (D k ∩ R k) = P (D k) * P (R k) := by
    let g (x : Finset.range k → E) (i : ℕ) : E := if h : i ∈ Finset.range k then x ⟨i, h⟩ else 0
    have hg (i : ℕ) : Measurable fun x ↦ g x i := by
      by_cases h : i ∈ Finset.range k
      · simpa only [g, h, dite_true] using measurable_pi_apply _
      · simpa only [g, h, dite_false] using measurable_const
    have hgs (j : ℕ) : Measurable fun x ↦ ∑ i ∈ Finset.range j, g x i :=
      Finset.measurable_fun_sum _ fun i _ ↦ hg i
    let U : Set (Finset.range k → E) := {x | ∑ i ∈ Finset.range k, g x i ∈ A} ∩
        ⋂ j, ⋂ (_ : j < k), {x | ∑ i ∈ Finset.range j, g x i ∈ A}ᶜ
    let V : Set (Finset.Ico k n → E) := {y | ∑ i, y i ∈ B}
    have hU : MeasurableSet U :=
      (hgs _ hA).inter (.iInter fun j ↦ .iInter fun _ ↦ (hgs _ hA).compl)
    have hV : MeasurableSet V :=
      (Finset.measurable_fun_sum _ fun i _ ↦ measurable_pi_apply i) hB
    have hdisj : Disjoint (Finset.range k) (Finset.Ico k n) := by
      rw [Finset.disjoint_left]
      intro i hi hi'
      simp only [Finset.mem_range, Finset.mem_Ico] at hi hi'
      omega
    have key (ω : Ω) (j : ℕ) (hj : j ≤ k) :
        ∑ i ∈ Finset.range j, g (fun i ↦ ζ i ω) i = ∑ i ∈ Finset.range j, ζ i ω := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have : i ∈ Finset.range k := Finset.mem_range.2 ((Finset.mem_range.1 hi).trans_le hj)
      simp only [g, this, dite_true]
    have hDU : D k = (fun ω (i : Finset.range k) ↦ ζ i ω) ⁻¹' U := by
      ext ω
      simp only [D, U, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, key ω k le_rfl]
      refine and_congr_right fun _ ↦ forall₂_congr fun j hj ↦ ?_
      rw [key ω j hj.le]
    have hRV : R k = (fun ω (i : Finset.Ico k n) ↦ ζ i ω) ⁻¹' V := by
      ext ω
      simp only [R, V, Set.mem_ofPred_eq, Set.mem_preimage]
      rw [Finset.sum_coe_sort (Finset.Ico k n) fun i ↦ ζ i ω]
    rw [hDU, hRV]
    exact (hindep.indepFun_finset₀ _ _ hdisj hζ).measure_inter_preimage_eq_mul _ _ hU hV
  have hdisj : Pairwise (Function.onFun Disjoint D) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, h2⟩ ⟨h3, h4⟩
    rcases lt_or_gt_of_ne hjk with h | h
    · exact h4 _ h h1
    · exact h2 _ h h3
  have hcover : {ω | ∃ k ≤ n, ∑ i ∈ Finset.range k, ζ i ω ∈ A} ⊆
      ⋃ k ∈ Finset.range (n + 1), D k := by
    rintro ω ⟨k, hk, hkA⟩
    have hex : ∃ k, ∑ i ∈ Finset.range k, ζ i ω ∈ A := ⟨k, hkA⟩
    refine Set.mem_iUnion₂.2 ⟨Nat.find hex, ?_, Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩
    exact Finset.mem_range.2 (Nat.lt_succ_of_le ((Nat.find_min' hex hkA).trans hk))
  calc q * P {ω | ∃ k ≤ n, ∑ i ∈ Finset.range k, ζ i ω ∈ A}
      ≤ q * ∑ k ∈ Finset.range (n + 1), P (D k) := by
        gcongr
        exact (measure_mono hcover).trans (measure_biUnion_finset_le _ _)
    _ = ∑ k ∈ Finset.range (n + 1), P (D k) * q := by rw [mul_comm, Finset.sum_mul]
    _ ≤ ∑ k ∈ Finset.range (n + 1), P (D k ∩ R k) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [hmul k]
        gcongr
        exact hq k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    _ = P (⋃ k ∈ Finset.range (n + 1), D k ∩ R k) :=
        (measure_biUnion_finset₀ (fun j _ k _ hjk ↦ ((hdisj hjk).mono Set.inter_subset_left
          Set.inter_subset_left).aedisjoint) fun k _ ↦ (hD k).inter (hR k)).symm
    _ ≤ P {ω | ∑ i ∈ Finset.range n, ζ i ω ∈ C} := by
        refine measure_mono (Set.iUnion₂_subset fun k hk ω hω ↦ ?_)
        have h := hABC _ hω.1.1 _ hω.2
        rwa [Finset.sum_range_add_sum_Ico _ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))] at h

end Maximal

/-! ### 11.12 -/

/-- [kallenberg2021], Proposition 11.12 (Ottaviani). -/
theorem ottaviani_maximal_inequality {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hmean : ∫ ω, ξ 0 ω ∂P = 0)
    (hvar : ∫ ω, ξ 0 ω ^ 2 ∂P = 1) {r : ℝ} (hr : 1 < r) (n : ℕ) :
    P.real {ω | 2 * r * √n ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ |∑ i ∈ Finset.range k, ξ i ω|} ≤
      P.real {ω | r * √n ≤ |∑ i ∈ Finset.range n, ξ i ω|} / (1 - (r ^ 2)⁻¹) := by
  have hr2 : (r ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hr two_ne_zero)
  have hr0 : 0 ≤ (r ^ 2)⁻¹ := by positivity
  have hq : 0 < 1 - (r ^ 2)⁻¹ := sub_pos.2 hr2
  rw [le_div_iff₀ hq]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : {ω : Ω | r * √((0 : ℕ) : ℝ) ≤ |∑ i ∈ Finset.range 0, ξ i ω|} = Set.univ := by
      ext ω
      simp
    rw [h, probReal_univ]
    exact (mul_le_of_le_one_left hq.le measureReal_le_one).trans (by linarith)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hc : 0 < r * √n := mul_pos (by linarith) (Real.sqrt_pos.2 hn')
  have hae (i : ℕ) : AEMeasurable (ξ i) P := (hident i).aemeasurable_fst
  have hL0 : MemLp (ξ 0) 2 P := by
    rw [memLp_two_iff_integrable_sq (hae 0).aestronglyMeasurable]
    by_contra h
    rw [integral_undef h] at hvar
    exact zero_ne_one hvar
  have hL (i : ℕ) : MemLp (ξ i) 2 P := (hident i).memLp_iff.2 hL0
  have hm (i : ℕ) : ∫ ω, ξ i ω ∂P = 0 := (hident i).integral_eq.trans hmean
  have hv (i : ℕ) : variance (ξ i) P = 1 := by
    rw [(hident i).variance_eq, variance_of_integral_eq_zero (hae 0) hmean, hvar]
  have hcheb (k : ℕ) (hk : k ≤ n) : ENNReal.ofReal (1 - (r ^ 2)⁻¹) ≤
      P {ω | ∑ i ∈ Finset.Ico k n, ξ i ω ∈ {y : ℝ | |y| < r * √n}} := by
    have hLs : MemLp (∑ i ∈ Finset.Ico k n, ξ i) 2 P := memLp_finsetSum' _ fun i _ ↦ hL i
    have hms : P[∑ i ∈ Finset.Ico k n, ξ i] = 0 := by
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ fun i _ ↦ (hL i).integrable one_le_two]
      simp [hm]
    have hvs : variance (∑ i ∈ Finset.Ico k n, ξ i) P ≤ n := by
      rw [IndepFun.variance_sum (fun i _ ↦ hL i) fun i _ j _ hij ↦ hindep.indepFun hij]
      simp only [hv, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      exact_mod_cast Nat.sub_le n k
    have h := meas_ge_le_variance_div_sq hLs hc
    rw [hms] at h
    simp only [sub_zero, Finset.sum_apply] at h
    have hle : variance (∑ i ∈ Finset.Ico k n, ξ i) P / (r * √n) ^ 2 ≤ (r ^ 2)⁻¹ := by
      rw [mul_pow, Real.sq_sqrt hn'.le, div_le_iff₀ (by positivity)]
      have : (r ^ 2)⁻¹ * (r ^ 2 * n) = n := by
        have : r ≠ 0 := by linarith
        field_simp
      rwa [this]
    have h2 := h.trans (ENNReal.ofReal_le_ofReal hle)
    have hnull : NullMeasurableSet {ω | r * √n ≤ |∑ i ∈ Finset.Ico k n, ξ i ω|} P :=
      nullMeasurableSet_le aemeasurable_const
        (continuous_abs.measurable.comp_aemeasurable
          (Finset.aemeasurable_fun_sum _ fun i _ ↦ hae i))
    have hcompl : {ω | ∑ i ∈ Finset.Ico k n, ξ i ω ∈ {y : ℝ | |y| < r * √n}} =
        {ω | r * √n ≤ |∑ i ∈ Finset.Ico k n, ξ i ω|}ᶜ := by
      ext ω
      simp
    rw [hcompl, prob_compl_eq_one_sub₀ hnull, ENNReal.ofReal_sub _ hr0, ENNReal.ofReal_one]
    exact tsub_le_tsub_left h2 _
  have key := mul_measure_exists_sum_mem_le hindep hae
    (A := {x : ℝ | 2 * r * √n ≤ |x|}) (B := {y : ℝ | |y| < r * √n}) (C := {z : ℝ | r * √n ≤ |z|})
    (measurableSet_le measurable_const continuous_abs.measurable)
    (measurableSet_lt continuous_abs.measurable measurable_const)
    (fun x hx y hy ↦ by
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      have := abs_sub_abs_le_abs_sub x (-y)
      rw [abs_neg, sub_neg_eq_add] at this
      linarith) hcheb
  have hset : {ω | 2 * r * √n ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ |∑ i ∈ Finset.range k, ξ i ω|} =
      {ω | ∃ k ≤ n, ∑ i ∈ Finset.range k, ξ i ω ∈ {x : ℝ | 2 * r * √n ≤ |x|}} := by
    ext ω
    simp [Finset.le_sup'_iff]
  rw [hset]
  have h := ENNReal.toReal_mono (measure_ne_top _ _) key
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hq.le, mul_comm] at h

/-! ### 11.13: almost sure Cauchy property -/

section Cauchy

variable {Ω F κ : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [AddCommGroup F] [MeasurableSpace F] [MeasurableAdd₂ F] [MeasurableSub₂ F] [LinearOrder κ]

/-- The maximal inequality along a finite set of indices, for a process with independent increments
and a measurable subadditive function `N`. -/
private theorem measure_exists_mem_finset_le {N : F → ℝ≥0∞} (hN : Measurable N)
    (hadd : ∀ x y, N (x + y) ≤ N x + N y) (hneg : ∀ x, N (-x) = N x) {Z : κ → Ω → F}
    (hZ : ∀ r, Measurable (Z r)) (hindep : HasIndepIncrements Z P) {δ η : ℝ≥0∞} {a : κ}
    (h : ∀ r s, a ≤ r → a ≤ s → P {ω | δ < N (Z r ω - Z s ω)} ≤ η) (hη : η ≤ 2⁻¹) (G : Finset κ) :
    P {ω | ∃ r ∈ G, a ≤ r ∧ 2 * δ < N (Z r ω - Z a ω)} ≤ 2 * η := by
  classical
  let s : Finset κ := insert a (G.filter (a ≤ ·))
  have hs : 0 < s.card := Finset.card_pos.2 ⟨a, Finset.mem_insert_self _ _⟩
  have hsa (r : κ) (hr : r ∈ s) : a ≤ r := by
    rcases Finset.mem_insert.1 hr with rfl | hr
    · exact le_rfl
    · exact (Finset.mem_filter.1 hr).2
  let t (i : ℕ) : κ := s.orderEmbOfFin rfl ⟨min i (s.card - 1), by omega⟩
  have htmono : Monotone t := fun i j hij ↦
    (s.orderEmbOfFin rfl).monotone (by simp only [Fin.mk_le_mk]; omega)
  have hta (i : ℕ) : a ≤ t i := hsa _ (Finset.orderEmbOfFin_mem s rfl _)
  have hrange (r : κ) (hr : r ∈ s) : ∃ k ≤ s.card - 1, t k = r := by
    have : r ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hr
    obtain ⟨i, hi⟩ := this
    have hi2 := i.2
    refine ⟨i, by omega, ?_⟩
    rw [← hi]
    simp only [t]
    congr 1
    ext
    simp only
    omega
  have ht0 : t 0 = a := by
    obtain ⟨k, -, hk⟩ := hrange a (Finset.mem_insert_self _ _)
    exact le_antisymm (hk ▸ htmono (Nat.zero_le k)) (hta 0)
  have hζ (i : ℕ) : AEMeasurable (fun ω ↦ Z (t (i + 1)) ω - Z (t i) ω) P :=
    ((hZ _).sub (hZ _)).aemeasurable
  have hq (k : ℕ) (hk : k ≤ s.card - 1) : (2⁻¹ : ℝ≥0∞) ≤ P {ω |
      ∑ i ∈ Finset.Ico k (s.card - 1), (Z (t (i + 1)) ω - Z (t i) ω) ∈ {y | N y ≤ δ}} := by
    have hset : {ω | ∑ i ∈ Finset.Ico k (s.card - 1), (Z (t (i + 1)) ω - Z (t i) ω) ∈ {y | N y ≤ δ}} =
        {ω | δ < N (Z (t (s.card - 1)) ω - Z (t k) ω)}ᶜ := by
      ext ω
      rw [Set.mem_ofPred_eq, Finset.sum_Ico_sub (fun i ↦ Z (t i) ω) hk]
      simp
    have hmeas : MeasurableSet {ω | δ < N (Z (t (s.card - 1)) ω - Z (t k) ω)} :=
      measurableSet_lt measurable_const (hN.comp ((hZ _).sub (hZ _)))
    rw [hset, prob_compl_eq_one_sub hmeas]
    calc (2⁻¹ : ℝ≥0∞) = 1 - 2⁻¹ := ENNReal.one_sub_inv_two.symm
      _ ≤ _ := tsub_le_tsub_left ((h _ _ (hta _) (hta _)).trans hη) _
  have key := mul_measure_exists_sum_mem_le (hindep.nat htmono) hζ
    (A := {x | 2 * δ < N x}) (B := {y | N y ≤ δ}) (C := {z | δ < N z})
    (measurableSet_lt measurable_const hN) (measurableSet_le hN measurable_const)
    (fun x hx y hy ↦ by
      simp only [Set.mem_ofPred_eq] at hx hy ⊢
      by_contra! hc
      refine hx.not_ge ?_
      calc N x = N (x + y + -y) := by rw [add_neg_cancel_right]
        _ ≤ N (x + y) + N (-y) := hadd _ _
        _ ≤ δ + δ := add_le_add hc ((hneg y).trans_le hy)
        _ = 2 * δ := (two_mul δ).symm) hq
  have hsum (k : ℕ) (ω : Ω) :
      ∑ i ∈ Finset.range k, (Z (t (i + 1)) ω - Z (t i) ω) = Z (t k) ω - Z a ω := by
    rw [Finset.sum_range_sub (fun i ↦ Z (t i) ω), ht0]
  simp only [Set.mem_ofPred_eq, hsum] at key
  have key2 := key.trans (h _ _ (hta _) le_rfl)
  rw [ENNReal.inv_mul_le_iff two_ne_zero ENNReal.ofNat_ne_top] at key2
  refine (measure_mono ?_).trans key2
  rintro ω ⟨r, hrG, har, hr⟩
  obtain ⟨k, hk, rfl⟩ := hrange r (Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hrG, har⟩))
  exact ⟨k, hk, hr⟩

/-- The maximal inequality over all the indices from `a` on. -/
private theorem measure_exists_ge_le [Countable κ] {N : F → ℝ≥0∞} (hN : Measurable N)
    (hadd : ∀ x y, N (x + y) ≤ N x + N y) (hneg : ∀ x, N (-x) = N x) {Z : κ → Ω → F}
    (hZ : ∀ r, Measurable (Z r)) (hindep : HasIndepIncrements Z P) {δ η : ℝ≥0∞} {a : κ}
    (h : ∀ r s, a ≤ r → a ≤ s → P {ω | δ < N (Z r ω - Z s ω)} ≤ η) (hη : η ≤ 2⁻¹) :
    P {ω | ∃ r, a ≤ r ∧ 2 * δ < N (Z r ω - Z a ω)} ≤ 2 * η := by
  classical
  have hU : {ω | ∃ r, a ≤ r ∧ 2 * δ < N (Z r ω - Z a ω)} =
      ⋃ G : Finset κ, {ω | ∃ r ∈ G, a ≤ r ∧ 2 * δ < N (Z r ω - Z a ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨{r}, r, Finset.mem_singleton_self r, hr⟩, fun ⟨_, r, _, hr⟩ ↦ ⟨r, hr⟩⟩
  have hmono : Monotone fun G : Finset κ ↦
      {ω | ∃ r ∈ G, a ≤ r ∧ 2 * δ < N (Z r ω - Z a ω)} :=
    fun _ _ hG _ ⟨r, hr, hr'⟩ ↦ ⟨r, hG hr, hr'⟩
  rw [hU, hmono.directed_le.measure_iUnion]
  exact iSup_le (measure_exists_mem_finset_le hN hadd hneg hZ hindep h hη)

/-- A process with independent increments which is Cauchy in probability for `N` is almost surely
Cauchy for `N`. -/
private theorem ae_exists_forall_ge_le [Countable κ] [Nonempty κ] {N : F → ℝ≥0∞} (hN : Measurable N)
    (hadd : ∀ x y, N (x + y) ≤ N x + N y) (hneg : ∀ x, N (-x) = N x) {Z : κ → Ω → F}
    (hZ : ∀ r, Measurable (Z r)) (hindep : HasIndepIncrements Z P) {δ : ℝ≥0∞}
    (h : Tendsto (fun p : κ × κ ↦ P {ω | δ < N (Z p.1 ω - Z p.2 ω)}) (atTop ×ˢ atTop) (𝓝 0)) :
    ∀ᵐ ω ∂P, ∃ a, ∀ r, a ≤ r → N (Z r ω - Z a ω) ≤ 2 * δ := by
  rw [ae_iff, ← nonpos_iff_eq_zero]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hη : (0 : ℝ≥0∞) < min (2⁻¹ * (ε : ℝ≥0∞)) 2⁻¹ :=
    lt_min (ENNReal.mul_pos (by simp) (by simpa using hε.ne')) (by simp)
  have hev := h.eventually (ge_mem_nhds hη)
  rw [prod_atTop_atTop_eq, eventually_atTop_prod_self] at hev
  obtain ⟨a, ha⟩ := hev
  rw [zero_add]
  calc P {ω | ¬ ∃ a, ∀ r, a ≤ r → N (Z r ω - Z a ω) ≤ 2 * δ}
      ≤ P {ω | ∃ r, a ≤ r ∧ 2 * δ < N (Z r ω - Z a ω)} := by
        refine measure_mono fun ω hω ↦ ?_
        simp only [Set.mem_ofPred_eq] at hω ⊢
        push Not at hω
        exact hω a
    _ ≤ 2 * min (2⁻¹ * (ε : ℝ≥0∞)) 2⁻¹ :=
        measure_exists_ge_le hN hadd hneg hZ hindep ha (min_le_right _ _)
    _ ≤ 2 * (2⁻¹ * ε) := by gcongr; exact min_le_left _ _
    _ = ε := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

end Cauchy

/-! ### 11.13: paths -/

section Paths

variable {E : Type*} [NormedAddCommGroup E]

/-- A countable supremum of `‖x u‖`, `u ≤ T`, equal to the supremum over `[0, T]` for
right-continuous `x`. -/
private noncomputable def supNorm (T : ℝ≥0) (x : ℝ≥0 → E) : ℝ≥0∞ :=
  ⨆ n, ‖x (min (TopologicalSpace.denseSeq ℝ≥0 n) T)‖ₑ

private theorem measurable_supNorm [MeasurableSpace E] [BorelSpace E] (T : ℝ≥0) :
    Measurable (supNorm (E := E) T) :=
  .iSup fun _ ↦ (measurable_pi_apply _).enorm

private theorem supNorm_add_le (T : ℝ≥0) (x y : ℝ≥0 → E) :
    supNorm T (x + y) ≤ supNorm T x + supNorm T y :=
  iSup_le fun n ↦ (enorm_add_le _ _).trans (add_le_add
    (le_iSup (fun n ↦ ‖x (min (TopologicalSpace.denseSeq ℝ≥0 n) T)‖ₑ) n)
    (le_iSup (fun n ↦ ‖y (min (TopologicalSpace.denseSeq ℝ≥0 n) T)‖ₑ) n))

private theorem supNorm_neg (T : ℝ≥0) (x : ℝ≥0 → E) : supNorm T (-x) = supNorm T x := by
  simp [supNorm]

private theorem supNorm_le (T : ℝ≥0) (x : ℝ≥0 → E) : supNorm T x ≤ ⨆ u ≤ T, ‖x u‖ₑ :=
  iSup_le fun _ ↦ le_iSup₂ (f := fun u (_ : u ≤ T) ↦ ‖x u‖ₑ) _ (min_le_right _ _)

private theorem enorm_le_supNorm {T : ℝ≥0} {x : ℝ≥0 → E} (hx : IsRightContinuous x) {u : ℝ≥0}
    (hu : u ≤ T) : ‖x u‖ₑ ≤ supNorm T x := by
  have hdense := TopologicalSpace.denseRange_denseSeq ℝ≥0
  have hle (n : ℕ) : ‖x (min (TopologicalSpace.denseSeq ℝ≥0 n) T)‖ₑ ≤ supNorm T x :=
    le_iSup (fun n ↦ ‖x (min (TopologicalSpace.denseSeq ℝ≥0 n) T)‖ₑ) n
  rcases hu.eq_or_lt with rfl | hu
  · obtain ⟨_, ⟨n, rfl⟩, hn, -⟩ := hdense.exists_between (lt_add_one u)
    simpa only [min_eq_right hn.le] using hle n
  · refine le_of_tendsto_of_frequently (hx u).enorm ?_
    rw [Filter.Frequently, (nhdsGT_basis u).eventually_iff]
    rintro ⟨c, hc, hcs⟩
    obtain ⟨_, ⟨n, rfl⟩, h1, h2⟩ := hdense.exists_between (lt_min hc hu)
    refine hcs ⟨h1, h2.trans_le (min_le_left _ _)⟩ ?_
    simpa only [min_eq_left (h2.trans_le (min_le_right _ _)).le] using hle n

/-- A locally uniform limit of right-continuous functions with left limits is of the same kind. -/
private theorem isCadlag_of_forall_exists_dist_le [CompleteSpace E] {y : ℝ≥0 → E}
    (h : ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ x : ℝ≥0 → E, IsCadlag x ∧ ∀ u ≤ T, dist (x u) (y u) ≤ ε) :
    IsCadlag y where
  isRightContinuous a := by
    rw [ContinuousWithinAt, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨x, hx, hxy⟩ := h (a + 1) (ε / 4) (by positivity)
    filter_upwards [Metric.tendsto_nhds.1 (hx.isRightContinuous a) (ε / 4) (by positivity),
      Ioo_mem_nhdsGT (lt_add_one a)] with u hu hu'
    have h1 := hxy u hu'.2.le
    have h2 := hxy a (lt_add_one a).le
    have h3 := dist_triangle4 (y u) (x u) (x a) (y a)
    rw [dist_comm (y u) (x u)] at h3
    linarith
  tendsto_nhdsLT a := by
    rcases eq_or_ne (𝓝[<] a) ⊥ with hbot | hbot
    · exact ⟨0, by simp [hbot]⟩
    have : NeBot (𝓝[<] a) := ⟨hbot⟩
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
    obtain ⟨x, hx, hxy⟩ := h a (ε / 8) (by positivity)
    obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT a
    have hev : ∀ᶠ u in 𝓝[<] a, dist (y u) l < ε / 2 := by
      filter_upwards [Metric.tendsto_nhds.1 hl (ε / 8) (by positivity), self_mem_nhdsWithin]
        with u hu hu'
      have h1 := hxy u (le_of_lt hu')
      have h3 := dist_triangle (y u) (x u) l
      rw [dist_comm (y u) (x u)] at h3
      linarith
    refine ⟨{z | dist z l < ε / 2}, hev, fun v hv w hw ↦ ?_⟩
    have := dist_triangle_right v w l
    simp only [Set.mem_ofPred_eq] at hv hw
    linarith

variable {κ : Type*} [LinearOrder κ] [Nonempty κ]

/-- A family of regular paths, uniformly Cauchy on each `[0, T]`, has a limit, which is regular, and
the convergence is uniform on each `[0, T]`. -/
private theorem exists_limit_of_cauchy [CompleteSpace E] {x : κ → ℝ≥0 → E}
    (hx : ∀ r, IsCadlag (x r)) (h : ∀ n k : ℕ, ∃ a, ∀ r, a ≤ r →
      supNorm ((n : ℝ≥0) + 1) (x r - x a) ≤ 2 * ((k : ℝ≥0∞) + 1)⁻¹) :
    ∃ y : ℝ≥0 → E, (∀ u, Tendsto (fun r ↦ x r u) atTop (𝓝 (y u))) ∧ IsCadlag y ∧
      ∀ T : ℝ≥0, Tendsto (fun r ↦ ⨆ u ≤ T, ‖x r u - y u‖ₑ) atTop (𝓝 0) := by
  have h1 (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
      ∃ a, ∀ r, a ≤ r → ∀ u ≤ T, dist (x r u) (x a u) ≤ ε := by
    obtain ⟨n, hn⟩ := exists_nat_ge T
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨a, ha⟩ := h n k
    refine ⟨a, fun r hr u hu ↦ ?_⟩
    have h2 := (enorm_le_supNorm (T := (n : ℝ≥0) + 1) (x := x r - x a)
      ((hx r).sub (hx a)).isRightContinuous
      (hu.trans (hn.trans (le_add_of_nonneg_right zero_le_one)))).trans (ha r hr)
    have h3 : 2 * ((k : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal (2 * (1 / ((k : ℝ) + 1))) := by
      rw [ENNReal.ofReal_mul zero_le_two, one_div, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_add (by positivity) zero_le_one]
      simp
    rw [h3, Pi.sub_apply, ← ofReal_norm, ← dist_eq_norm,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    linarith
  have hlim (u : ℝ≥0) : ∃ l, Tendsto (fun r ↦ x r u) atTop (𝓝 l) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_)
    obtain ⟨a, ha⟩ := h1 u (ε / 2) (by positivity)
    exact ⟨a, fun r hr ↦ (ha r hr u le_rfl).trans_lt (half_lt_self hε)⟩
  choose y hy using hlim
  have h2 (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) :
      ∃ a, ∀ r, a ≤ r → ∀ u ≤ T, dist (x r u) (y u) ≤ ε := by
    obtain ⟨a, ha⟩ := h1 T (ε / 2) (by positivity)
    refine ⟨a, fun r hr u hu ↦ ?_⟩
    have h3 : dist (y u) (x a u) ≤ ε / 2 :=
      le_of_tendsto ((hy u).dist tendsto_const_nhds)
        ((eventually_ge_atTop a).mono fun s hs ↦ ha s hs u hu)
    have h4 := ha r hr u hu
    have h5 := dist_triangle_right (x r u) (y u) (x a u)
    linarith
  refine ⟨y, hy, isCadlag_of_forall_exists_dist_le fun T ε hε ↦ ?_, fun T ↦ ?_⟩
  · obtain ⟨a, ha⟩ := h2 T ε hε
    exact ⟨x a, hx a, ha a le_rfl⟩
  · rw [ENNReal.tendsto_nhds_zero]
    intro ε hε
    obtain ⟨c, hc, hcε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
    obtain ⟨a, ha⟩ := h2 T c (by exact_mod_cast hc)
    filter_upwards [eventually_ge_atTop a] with r hr
    refine (iSup₂_le fun u hu ↦ ?_).trans hcε.le
    rw [← edist_eq_enorm_sub, edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (ha r hr u hu)

/-- Under the hypotheses of [kallenberg2021], Corollary 11.13, almost surely the paths are uniformly
Cauchy up to time `T` within `2 * δ`. -/
private theorem ae_exists_supNorm_le [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [Countable κ] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : κ → ℝ≥0 → Ω → E} (hX : ∀ r t, Measurable (X r t))
    (hindep : HasIndepIncrements (fun (r : κ) (ω : Ω) (t : ℝ≥0) ↦ X r t ω) P) {T : ℝ≥0} {δ : ℝ≥0∞}
    (h : Tendsto (fun p : κ × κ ↦ P {ω | δ < ⨆ u ≤ T, ‖X p.1 u ω - X p.2 u ω‖ₑ})
      (atTop ×ˢ atTop) (𝓝 0)) :
    ∀ᵐ ω ∂P, ∃ a, ∀ r, a ≤ r → supNorm T ((fun t ↦ X r t ω) - fun t ↦ X a t ω) ≤ 2 * δ := by
  refine ae_exists_forall_ge_le (F := ℝ≥0 → E) (N := supNorm T) (Z := fun r ω t ↦ X r t ω)
    (measurable_supNorm T) (supNorm_add_le T) (supNorm_neg T)
    (fun r ↦ Measurable.of_eval (hX r)) hindep ?_
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
    fun p ↦ measure_mono fun ω hω ↦ lt_of_lt_of_le hω (supNorm_le T _)

end Paths

/-! ### 11.13 -/

section UniformConvergence

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- [kallenberg2021], Corollary 11.13. -/
theorem exists_isCadlag_tendsto_iSup_of_indep_increments {κ : Type*} [LinearOrder κ] [Countable κ]
    [Nonempty κ] {X : κ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ r t, Measurable (X r t))
    (hcadlag : ∀ r, ∀ᵐ ω ∂P, IsCadlag fun t ↦ X r t ω)
    (hindep : HasIndepIncrements (fun (r : κ) (ω : Ω) (t : ℝ≥0) ↦ X r t ω) P)
    (hcauchy : ∀ t : ℝ≥0, 0 < t → ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun p : κ × κ ↦ P {ω | ε < ⨆ u ≤ t, ‖X p.1 u ω - X p.2 u ω‖ₑ})
        (atTop ×ˢ atTop) (𝓝 0)) :
    ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), (∀ t, Measurable (Y t)) ∧
      (∀ ω, IsCadlag fun t ↦ Y t ω) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Tendsto (fun r ↦ ⨆ u ≤ t, ‖X r u ω - Y u ω‖ₑ) atTop (𝓝 0) := by
  classical
  have hae : ∀ᵐ ω ∂P, (∀ r, IsCadlag fun t ↦ X r t ω) ∧ ∀ n k : ℕ, ∃ a, ∀ r, a ≤ r →
      supNorm ((n : ℝ≥0) + 1) ((fun t ↦ X r t ω) - fun t ↦ X a t ω) ≤
        2 * ((k : ℝ≥0∞) + 1)⁻¹ := by
    refine (ae_all_iff.2 hcadlag).and (ae_all_iff.2 fun n ↦ ae_all_iff.2 fun k ↦ ?_)
    exact ae_exists_supNorm_le hX hindep
      (hcauchy ((n : ℝ≥0) + 1) (by positivity) ((k : ℝ≥0∞) + 1)⁻¹ (by simp))
  obtain ⟨M, hMsub, hM, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 hae)
  have hgood (ω : Ω) (hω : ω ∉ M) := by
    have h := not_not.1 fun h ↦ hω (hMsub h)
    exact exists_limit_of_cauchy h.1 h.2
  let Y (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
    if hω : ω ∈ M then 0 else (hgood ω hω).choose t
  have hYin (ω : Ω) (hω : ω ∈ M) (t : ℝ≥0) : Y t ω = 0 := dite_eq_left hω
  have hYout (ω : Ω) (hω : ω ∉ M) (t : ℝ≥0) : Y t ω = (hgood ω hω).choose t := dite_eq_right hω
  refine ⟨Y, fun t ↦ ?_, fun ω ↦ ?_, ?_⟩
  · refine measurable_of_tendsto_metrizable' (atTop : Filter κ)
      (f := fun r ↦ Mᶜ.indicator (X r t)) (fun r ↦ (hX r t).indicator hM.compl)
      (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases hω : ω ∈ M
    · simp [hYin ω hω, hω]
    · simpa [hYout ω hω, hω] using (hgood ω hω).choose_spec.1 t
  · by_cases hω : ω ∈ M
    · simp [hYin ω hω]
    · simpa only [hYout ω hω] using (hgood ω hω).choose_spec.2.1
  · have hMae : ∀ᵐ ω ∂P, ω ∉ M := measure_eq_zero_iff_ae_notMem.1 hM0
    filter_upwards [hMae] with ω hω t
    simpa only [hYout ω hω] using (hgood ω hω).choose_spec.2.2 t

end UniformConvergence

end Kallenberg.Internal.Markov
