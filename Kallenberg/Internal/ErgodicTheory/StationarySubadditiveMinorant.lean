/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Mathlib.Analysis.Subadditive
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Auxiliary results

[kallenberg2021], 25.19, and the stationary minorant of a sub-additive array.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SubadditiveProcesses`.

* `tendsto_div_iInf_of_subadditive`: Fekete's lemma, with values in `[-∞, ∞)`.
* `exists_stationary_minorant`: the coupling of the first row of a sub-additive array with a
  stationary sequence whose partial sums are below it. It is a weak limit of averages of laws over a
  shifted starting point. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Fekete's lemma -/

/-- [kallenberg2021], Lemma 25.19: if `c_{m+n} ≤ c_m + c_n` for all `m, n ≥ 1`, then `c_n / n`
converges to `inf_{n ≥ 1} c_n / n`, in `[-∞, ∞)`. The value `c 0` plays no role. Mathlib's
`Subadditive.tendsto_lim` assumes that the infimum is finite. -/
theorem tendsto_div_iInf_of_subadditive {c : ℕ → ℝ} (hc : ∀ m n, 1 ≤ m → 1 ≤ n → c (m + n) ≤ c m + c n) :
    Tendsto (fun n : ℕ ↦ ((c n / n : ℝ) : EReal)) atTop (𝓝 (⨅ (n : ℕ) (_ : 1 ≤ n), ((c n / n : ℝ) : EReal))) ∧
      (⨅ (n : ℕ) (_ : 1 ≤ n), ((c n / n : ℝ) : EReal)) < ⊤ := by
  have hle : ∀ n : ℕ, 1 ≤ n → (⨅ (n : ℕ) (_ : 1 ≤ n), ((c n / n : ℝ) : EReal)) ≤ ((c n / n : ℝ) : EReal) :=
    fun n hn ↦ iInf₂_le n hn
  refine ⟨tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩, (hle 1 le_rfl).trans_lt (EReal.coe_lt_top _)⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn using ha.trans_le (hle n hn)
  · obtain ⟨n, hn⟩ := iInf_lt_iff.1 ha
    obtain ⟨hn1, hna⟩ := iInf_lt_iff.1 hn
    obtain ⟨L, hL, hLa⟩ := EReal.lt_iff_exists_real_btwn.1 hna
    let u : ℕ → ℝ := fun n ↦ if n = 0 then 0 else c n
    have hu0 : u 0 = 0 := ite_eq_left rfl
    have hu1 : ∀ n, 1 ≤ n → u n = c n := fun n hn ↦ ite_eq_right (by omega)
    have hu : Subadditive u := by
      intro m n
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [hu0]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hu0]
      rw [hu1 _ (by omega), hu1 m hm, hu1 n hn]
      exact hc m n hm hn
    have hexp : ∀ p, 1 ≤ p → (u p).exp ^ (p : ℝ)⁻¹ = (c p / p).exp := fun p hp ↦ by
      rw [← Real.exp_mul, ← div_eq_mul_inv, hu1 p hp]
    have key := hu.submultiplicative_exp.eventually_rpow_lt_of_rpow_lt (fun k ↦ (Real.exp_pos _).le)
      (L := Real.exp L) (n := n) (by omega) (by
        rw [hexp n hn1]
        exact Real.exp_lt_exp.2 (EReal.coe_lt_coe_iff.1 hL))
    filter_upwards [key, eventually_ge_atTop 1] with p hp hp1
    rw [hexp p hp1, Real.exp_lt_exp] at hp
    exact (EReal.coe_lt_coe_iff.2 hp).trans hLa

/-! ### Tightness and weak limits -/

/-- A set of measures on real sequences is tight if, for every coordinate, the mass of its large
values is uniformly small. -/
private theorem isTightMeasureSet_of_forall_eval {S : Set (Measure (ℕ → ℝ))}
    (h : ∀ k, ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ μ ∈ S, μ {x | R < |x k|} ≤ ε) : IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  choose R hR using fun k ↦ h k (δ k) (hδ k)
  refine ⟨Set.univ.pi fun k ↦ Set.Icc (-R k) (R k), isCompact_univ_pi fun k ↦ isCompact_Icc, fun μ hμ ↦ ?_⟩
  have hsub : (Set.univ.pi fun k ↦ Set.Icc (-R k) (R k))ᶜ ⊆ ⋃ k, {x : ℕ → ℝ | R k < |x k|} := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_pi, Set.mem_univ, true_implies, not_forall, Set.mem_Icc, ← abs_le, not_le] at hx
    simpa using hx
  calc μ _ ≤ _ := measure_mono hsub
    _ ≤ ∑' k, μ {x | R k < |x k|} := measure_iUnion_le _
    _ ≤ ∑' k, δ k := ENNReal.tsum_le_tsum fun k ↦ hR k μ hμ
    _ ≤ ε := hsum.le

/-- Fatou's lemma along a weak limit: a bound on the means of a continuous function `f ≥ 0` passes
to the limit. -/
private theorem integrable_and_integral_le_of_tendsto {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    [HasOuterApproxClosed E] {μ : ℕ → ProbabilityMeasure E} {Q : ProbabilityMeasure E} (hμ : Tendsto μ atTop (𝓝 Q))
    {f : E → ℝ} (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) (hint : ∀ n, Integrable f (μ n : Measure E))
    {a : ℕ → ℝ} {b : ℝ} (ha : Tendsto a atTop (𝓝 b)) (hle : ∀ n, ∫ x, f x ∂(μ n : Measure E) ≤ a n) :
    Integrable f (Q : Measure E) ∧ ∫ x, f x ∂(Q : Measure E) ≤ b := by
  have hb : 0 ≤ b := ge_of_tendsto' ha fun n ↦ (integral_nonneg hf0).trans (hle n)
  have h1 : ∫⁻ x, ENNReal.ofReal (f x) ∂(Q : Measure E) ≤ ENNReal.ofReal b := by
    refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hf hf0
      fun G hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG).trans ?_
    have h2 : Tendsto (fun n ↦ ENNReal.ofReal (a n)) atTop (𝓝 (ENNReal.ofReal b)) := ENNReal.tendsto_ofReal ha
    rw [← h2.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (ae_of_all _ hf0)]
    exact ENNReal.ofReal_le_ofReal (hle n)
  have hi : Integrable f (Q : Measure E) := ⟨hf.measurable.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hf0)]
    exact h1.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf0)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hb).1 h1

/-! ### Averages of laws -/

section Average

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {E : Type*} [MeasurableSpace E]

/-- The average of the laws of `Φ 0, …, Φ n`. -/
private noncomputable def averageLaw (P : Measure Ω) (Φ : ℕ → Ω → E) (n : ℕ) : Measure E :=
  ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (n + 1), P.map (Φ i)

private theorem isProbabilityMeasure_averageLaw [IsProbabilityMeasure P] {Φ : ℕ → Ω → E} (hΦ : ∀ i, AEMeasurable (Φ i) P) (n : ℕ) :
    IsProbabilityMeasure (averageLaw P Φ n) := by
  constructor
  have h : ∀ i ∈ Finset.range (n + 1), (P.map (Φ i)) Set.univ = 1 := fun i _ ↦ by
    rw [Measure.map_apply_of_aemeasurable (hΦ i) .univ, Set.preimage_univ, measure_univ]
  rw [averageLaw, Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range,
    nsmul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)

private theorem integrable_averageLaw {Φ : ℕ → Ω → E} (hΦ : ∀ i, AEMeasurable (Φ i) P) (n : ℕ) {f : E → ℝ} (hf : Measurable f)
    (hi : ∀ i, Integrable (fun ω ↦ f (Φ i ω)) P) : Integrable f (averageLaw P Φ n) := by
  refine Integrable.smul_measure (integrable_finsetSum_measure.2 fun i _ ↦ ?_) (by simp)
  exact (integrable_map_measure hf.aestronglyMeasurable (hΦ i)).2 (hi i)

private theorem integral_averageLaw {Φ : ℕ → Ω → E} (hΦ : ∀ i, AEMeasurable (Φ i) P) (n : ℕ) {f : E → ℝ} (hf : Measurable f)
    (hi : ∀ i, Integrable (fun ω ↦ f (Φ i ω)) P) :
    ∫ z, f z ∂(averageLaw P Φ n) = ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1), ∫ ω, f (Φ i ω) ∂P := by
  rw [averageLaw, integral_smul_measure, integral_finsetSum_measure
    fun i _ ↦ (integrable_map_measure hf.aestronglyMeasurable (hΦ i)).2 (hi i), ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ integral_map (hΦ i) hf.aestronglyMeasurable

private theorem averageLaw_eq_zero {Φ : ℕ → Ω → E} (hΦ : ∀ i, AEMeasurable (Φ i) P) (n : ℕ) {s : Set E} (hs : MeasurableSet s)
    (h : ∀ i, ∀ᵐ ω ∂P, Φ i ω ∉ s) : averageLaw P Φ n s = 0 := by
  rw [averageLaw, Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_eq_zero, smul_zero]
  intro i _
  rw [Measure.map_apply_of_aemeasurable (hΦ i) hs]
  exact measure_eq_zero_iff_ae_notMem.2 (h i)

end Average

/-! ### The stationary minorant -/

section Minorant

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- The first marginal of an average of laws whose first marginals are all the same. -/
private theorem map_fst_averageLaw {ζ : ℕ → Ω → ℕ → ℝ} {ζ₀ : Ω → ℕ → ℝ} {η : ℕ → Ω → ℕ → ℝ} (hζ : ∀ i, IdentDistrib (ζ i) ζ₀ P P)
    (hη : ∀ i, AEMeasurable (η i) P) (n : ℕ) :
    (averageLaw P (fun i ω ↦ (ζ i ω, η i ω)) n).map Prod.fst = P.map ζ₀ := by
  ext s hs
  have h : ∀ i ∈ Finset.range (n + 1), (P.map (fun ω ↦ (ζ i ω, η i ω))) (Prod.fst ⁻¹' s) = P.map ζ₀ s := fun i _ ↦ by
    rw [← Measure.map_apply measurable_fst hs, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable
      ((hζ i).aemeasurable_fst.prodMk (hη i)), ← (hζ i).map_eq]
    rfl
  rw [Measure.map_apply measurable_fst hs, averageLaw, Measure.smul_apply, Measure.finsetSum_apply, Finset.sum_congr rfl h,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _),
    one_mul]

/-- The truncated means `E (X - K)⁺` tend to `0`. -/
private theorem tendsto_integral_max_sub {X : Ω → ℝ} (hX : Integrable X P) :
    Tendsto (fun K : ℕ ↦ ∫ ω, max (X ω - K) 0 ∂P) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := P) (F := fun (K : ℕ) ω ↦ max (X ω - K) 0) (f := fun _ ↦ (0 : ℝ))
    (fun ω ↦ |X ω|) (fun K ↦ ((hX.sub (integrable_const _)).pos_part).aestronglyMeasurable) hX.abs
    (fun K ↦ ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_self _ K.cast_nonneg).trans (le_abs_self _)) (abs_nonneg _))
    (ae_of_all _ fun ω ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge (X ω)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with K hK
      have : (N : ℝ) ≤ K := Nat.cast_le.2 hK
      exact (max_eq_right (by linarith)).symm)
  simpa using h

/-- The stationary minorant, for a sequence `D` whose shifted partial sums are below variables `ζ i`
with the law of `ζ₀`. -/
private theorem exists_minorant_of_bounds {ζ : ℕ → Ω → ℕ → ℝ} {ζ₀ : Ω → ℕ → ℝ} {D : ℕ → Ω → ℝ} {X : Ω → ℝ} {c : ℝ}
    {b : ℕ → ℝ} (hζ : ∀ i, IdentDistrib (ζ i) ζ₀ P P) (hD : ∀ j, Integrable (D j) P) (hX : Integrable X P)
    (hpos : ∀ j (K : ℝ), ∫ ω, max (D j ω - K) 0 ∂P ≤ ∫ ω, max (X ω - K) 0 ∂P)
    (hmean : ∀ n k : ℕ, c * (n + 1) - b k ≤ ∑ i ∈ Finset.range (n + 1), ∫ ω, D (i + k) ω ∂P)
    (hsum : ∀ i, ∀ᵐ ω ∂P, ∀ k, ∑ j ∈ Finset.range (k + 1), D (i + j) ω ≤ ζ i ω k) :
    ∃ Q : Measure ((ℕ → ℝ) × (ℕ → ℝ)), IsProbabilityMeasure Q ∧ Q.map Prod.fst = P.map ζ₀ ∧
      MeasurePreserving (shiftPath 1) (Q.map Prod.snd) (Q.map Prod.snd) ∧ Integrable (fun z ↦ z.2 0) Q ∧ c ≤ ∫ z, z.2 0 ∂Q ∧
      ∀ᵐ z ∂Q, ∀ k, ∑ j ∈ Finset.range (k + 1), z.2 j ≤ z.1 k := by
  have hη : ∀ i, AEMeasurable (fun ω k ↦ D (i + k) ω) P := fun i ↦ AEMeasurable.of_eval fun k ↦ (hD _).aemeasurable
  let Φ : ℕ → Ω → (ℕ → ℝ) × (ℕ → ℝ) := fun i ω ↦ (ζ i ω, fun k ↦ D (i + k) ω)
  have hΦ : ∀ i, AEMeasurable (Φ i) P := fun i ↦ (hζ i).aemeasurable_fst.prodMk (hη i)
  let μ : ℕ → ProbabilityMeasure ((ℕ → ℝ) × (ℕ → ℝ)) := fun n ↦ ⟨averageLaw P Φ n, isProbabilityMeasure_averageLaw hΦ n⟩
  have hfst : ∀ n, (averageLaw P Φ n).map Prod.fst = P.map ζ₀ := map_fst_averageLaw hζ hη
  have hζ₀ : IsProbabilityMeasure (P.map ζ₀) := inferInstance
  -- the means under the averages
  let r : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ)⁻¹
  have hr0 : ∀ n, 0 ≤ r n := fun n ↦ by positivity
  have hr1 : ∀ n, r n ≤ 1 := fun n ↦ inv_le_one_of_one_le₀ (by push_cast; linarith [n.cast_nonneg (α := ℝ)])
  have hrn : ∀ n, r n * (n + 1) = 1 := fun n ↦ by
    simp only [r, Nat.cast_add, Nat.cast_one]
    exact inv_mul_cancel₀ (by positivity)
  have hrt : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have havg : ∀ (k n : ℕ) (A : ℝ) (F : ℕ → ℝ), (∀ i, F i ≤ A - ∫ ω, D (i + k) ω ∂P) →
      r n * ∑ i ∈ Finset.range (n + 1), F i ≤ A - c + r n * b k := by
    intro k n A F hF
    have h1 : ∑ i ∈ Finset.range (n + 1), F i ≤ (n + 1) * A - (c * (n + 1) - b k) := by
      refine (Finset.sum_le_sum fun i _ ↦ hF i).trans ?_
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      linarith [hmean n k]
    calc r n * ∑ i ∈ Finset.range (n + 1), F i ≤ r n * ((n + 1) * A - (c * (n + 1) - b k)) := mul_le_mul_of_nonneg_left h1 (hr0 n)
      _ = (r n * (n + 1)) * A - c * (r n * (n + 1)) + r n * b k := by ring
      _ = A - c + r n * b k := by rw [hrn]; ring
  -- absolute values of the second coordinates
  let M : ℝ := ∫ ω, max (X ω - 0) 0 ∂P
  have habsD : ∀ j, ∫ ω, |D j ω| ∂P ≤ 2 * M - ∫ ω, D j ω ∂P := by
    intro j
    have h1 : ∀ ω, |D j ω| = 2 * max (D j ω - 0) 0 - D j ω := fun ω ↦ by
      rcases le_total (D j ω) 0 with h | h
      · rw [abs_of_nonpos h, sub_zero, max_eq_right h]; ring
      · rw [abs_of_nonneg h, sub_zero, max_eq_left h]; ring
    have h2 : Integrable (fun ω ↦ max (D j ω - 0) 0) P := ((hD j).sub (integrable_const _)).pos_part
    simp_rw [h1]
    rw [integral_sub (h2.const_mul 2) (hD j), integral_const_mul]
    linarith [hpos j 0]
  have hm2 : ∀ k, Continuous fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦ z.2 k := fun k ↦ (continuous_apply k).comp continuous_snd
  have habsi : ∀ k n, Integrable (fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦ |z.2 k|) (averageLaw P Φ n) := fun k n ↦
    integrable_averageLaw hΦ n (hm2 k).abs.measurable fun i ↦ (hD (i + k)).abs
  have habs : ∀ k n, ∫ z, |z.2 k| ∂(averageLaw P Φ n) ≤ 2 * M - c + |b k| := by
    intro k n
    rw [integral_averageLaw hΦ n (hm2 k).abs.measurable fun i ↦ (hD (i + k)).abs]
    refine (havg k n (2 * M) _ fun i ↦ habsD (i + k)).trans ?_
    have : r n * b k ≤ 1 * |b k| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (hr0 n)).trans (mul_le_mul_of_nonneg_right (hr1 n) (abs_nonneg _))
    linarith
  -- tightness
  have htight : IsTightMeasureSet (Set.range fun n ↦ (μ n : Measure ((ℕ → ℝ) × (ℕ → ℝ)))) := by
    refine IsTightMeasureSet.prodMk ((isTightMeasureSet_singleton (μ := P.map ζ₀)).subset ?_) (isTightMeasureSet_of_forall_eval ?_)
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact hfst n
    · intro k ε hε
      have h1 : Tendsto (fun R : ℝ ↦ ENNReal.ofReal (2 * M - c + |b k|) / ENNReal.ofReal R) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_div ENNReal.tendsto_ofReal_atTop (Or.inr ENNReal.ofReal_ne_top)
      obtain ⟨R, hR, hR0⟩ := ((h1.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists
      refine ⟨R, ?_⟩
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      have hmk : Continuous fun x : ℕ → ℝ ↦ |x k| := (continuous_apply k).abs
      have hms : MeasurableSet {x : ℕ → ℝ | R < |x k|} := measurableSet_lt measurable_const hmk.measurable
      rw [Measure.snd_apply hms]
      calc averageLaw P Φ n (Prod.snd ⁻¹' {x : ℕ → ℝ | R < |x k|})
          ≤ averageLaw P Φ n {z | ENNReal.ofReal R ≤ ENNReal.ofReal |z.2 k|} :=
            measure_mono fun z (hz : R < |z.2 k|) ↦ ENNReal.ofReal_le_ofReal hz.le
        _ ≤ (∫⁻ z, ENNReal.ofReal |z.2 k| ∂(averageLaw P Φ n)) / ENNReal.ofReal R :=
            meas_ge_le_lintegral_div (hm2 k).abs.measurable.ennreal_ofReal.aemeasurable (by simpa using hR0) ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (2 * M - c + |b k|) / ENNReal.ofReal R := by
            rw [← ofReal_integral_eq_lintegral_ofReal (habsi k n) (ae_of_all _ fun _ ↦ abs_nonneg _)]
            exact ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal (habs k n)) _
        _ ≤ ε := hR.le
  -- a weak limit
  obtain ⟨Q, φ, hφ, hlim⟩ : ∃ (Q : ProbabilityMeasure ((ℕ → ℝ) × (ℕ → ℝ))) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 Q) := by
    have hcompact : IsCompact (closure (Set.range μ)) := isCompact_closure_of_isTightMeasureSet (by
      refine htight.subset ?_
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩)
    obtain ⟨Q, _, φ, hφ, hlim⟩ := hcompact.tendsto_subseq fun n ↦ subset_closure (Set.mem_range_self n)
    exact ⟨Q, φ, hφ, hlim⟩
  have hint := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim
  have hrφ : Tendsto (fun n ↦ r (φ n)) atTop (𝓝 0) := hrt.comp hφ.tendsto_atTop
  have hshift : Continuous (shiftPath 1 : (ℕ → ℝ) → ℕ → ℝ) := continuous_pi fun s ↦ continuous_apply (s + 1)
  -- integrability of the first increment
  have hiabs : Integrable (fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦ |z.2 0|) (Q : Measure ((ℕ → ℝ) × (ℕ → ℝ))) :=
    (integrable_and_integral_le_of_tendsto hlim (hm2 0).abs (fun _ ↦ abs_nonneg _) (fun n ↦ habsi 0 (φ n))
      tendsto_const_nhds fun n ↦ habs 0 (φ n)).1
  have hi : Integrable (fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦ z.2 0) (Q : Measure ((ℕ → ℝ) × (ℕ → ℝ))) :=
    (integrable_norm_iff (hm2 0).measurable.aestronglyMeasurable).1 hiabs
  refine ⟨Q, inferInstance, ?_, ⟨hshift.measurable, ?_⟩, hi, ?_, ?_⟩
  · -- the first marginal
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
    rw [integral_map measurable_fst.aemeasurable g.continuous.measurable.aestronglyMeasurable]
    refine tendsto_nhds_unique (hint (g.compContinuous ⟨Prod.fst, continuous_fst⟩)) (tendsto_const_nhds.congr fun n ↦ ?_)
    rw [← hfst (φ n), integral_map measurable_fst.aemeasurable g.continuous.measurable.aestronglyMeasurable]
    rfl
  · -- stationarity of the second marginal
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
    have hg := g.continuous.measurable
    have hgs : Measurable fun x : ℕ → ℝ ↦ g (shiftPath 1 x) := hg.comp hshift.measurable
    rw [integral_map hshift.measurable.aemeasurable hg.aestronglyMeasurable, integral_map measurable_snd.aemeasurable
      hgs.aestronglyMeasurable, integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable]
    let G : ℕ → ℝ := fun i ↦ ∫ ω, g (fun k ↦ D (i + k) ω) ∂P
    have hG : ∀ i, |G i| ≤ ‖g‖ := fun i ↦ by
      simpa using norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ fun ω ↦ g.norm_coe_le_norm (fun k ↦ D (i + k) ω))
    have hGi : ∀ i, Integrable (fun ω ↦ g (fun k ↦ D (i + k) ω)) P := fun i ↦
      Integrable.of_bound (hg.comp_aemeasurable (hη i)).aestronglyMeasurable ‖g‖ (ae_of_all _ fun ω ↦ g.norm_coe_le_norm _)
    have hsh : ∀ i ω, shiftPath 1 (fun k ↦ D (i + k) ω) = fun k ↦ D (i + 1 + k) ω := fun i ω ↦ by
      funext k
      simp only [shiftPath]
      congr 1
      omega
    have e1 : ∀ n, ∫ z, g z.2 ∂(averageLaw P Φ n) = r n * ∑ i ∈ Finset.range (n + 1), G i := fun n ↦
      integral_averageLaw hΦ n (hg.comp measurable_snd) hGi
    have e2 : ∀ n, ∫ z, g (shiftPath 1 z.2) ∂(averageLaw P Φ n) = r n * ∑ i ∈ Finset.range (n + 1), G (i + 1) := fun n ↦ by
      have h : ∀ i ω, g (shiftPath 1 (Φ i ω).2) = g (fun k ↦ D (i + 1 + k) ω) := fun i ω ↦ congrArg g (hsh i ω)
      rw [integral_averageLaw hΦ n (f := fun z ↦ g (shiftPath 1 z.2)) (hg.comp (hshift.measurable.comp measurable_snd))
        fun i ↦ by simpa only [h] using hGi (i + 1)]
      simp only [h, G, r]
    have t1 := hint (g.compContinuous ⟨Prod.snd, continuous_snd⟩)
    have t2 := hint (g.compContinuous ⟨fun z ↦ shiftPath 1 z.2, hshift.comp continuous_snd⟩)
    refine sub_eq_zero.1 (tendsto_nhds_unique (t2.sub t1) ?_)
    refine squeeze_zero_norm (a := fun n ↦ r (φ n) * (2 * ‖g‖)) (fun n ↦ ?_) (by simpa using hrφ.mul_const (2 * ‖g‖))
    have e3 : (∫ z, g (shiftPath 1 z.2) ∂(averageLaw P Φ (φ n))) - ∫ z, g z.2 ∂(averageLaw P Φ (φ n)) =
        r (φ n) * (G (φ n + 1) - G 0) := by
      rw [e1, e2, ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_range_sub]
    change ‖(∫ z, g (shiftPath 1 z.2) ∂(averageLaw P Φ (φ n))) - ∫ z, g z.2 ∂(averageLaw P Φ (φ n))‖ ≤ _
    rw [e3, norm_mul, Real.norm_of_nonneg (hr0 _)]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (hr0 _)
    have h3 := hG (φ n + 1)
    have h4 := hG 0
    rw [← Real.norm_eq_abs] at h3 h4
    linarith
  · -- the mean
    have hK : ∀ K : ℕ, c - ∫ ω, max (X ω - K) 0 ∂P ≤ ∫ z, z.2 0 ∂(Q : Measure ((ℕ → ℝ) × (ℕ → ℝ))) := by
      intro K
      have hcont : Continuous fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦ max (K - z.2 0) 0 := (continuous_const.sub (hm2 0)).max continuous_const
      have hDi : ∀ i, Integrable (fun ω ↦ max (K - D i ω) 0) P := fun i ↦ ((integrable_const _).sub (hD i)).pos_part
      have hDm : ∀ i, ∫ ω, max (K - D i ω) 0 ∂P ≤ (K + ∫ ω, max (X ω - K) 0 ∂P) - ∫ ω, D i ω ∂P := by
        intro i
        have h1 : ∀ ω, max (K - D i ω) 0 = K - D i ω + max (D i ω - K) 0 := fun ω ↦ by
          rcases le_total (D i ω) K with h | h
          · rw [max_eq_left (by linarith), max_eq_right (by linarith), add_zero]
          · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
        have h2 : Integrable (fun ω ↦ max (D i ω - K) 0) P := ((hD i).sub (integrable_const _)).pos_part
        have h3 : Integrable (fun ω ↦ K - D i ω) P := (integrable_const _).sub (hD i)
        simp_rw [h1]
        rw [integral_add h3 h2,
          integral_sub (integrable_const _) (hD i), integral_const, probReal_univ, one_smul]
        linarith [hpos i K]
      have h2 := integrable_and_integral_le_of_tendsto hlim hcont (fun _ ↦ le_max_right _ _)
        (fun n ↦ integrable_averageLaw hΦ (φ n) hcont.measurable hDi)
        (a := fun n ↦ (K + ∫ ω, max (X ω - K) 0 ∂P) - c + r (φ n) * b 0) (b := (K + ∫ ω, max (X ω - K) 0 ∂P) - c)
        (by simpa using (hrφ.mul_const (b 0)).const_add ((K + ∫ ω, max (X ω - K) 0 ∂P) - c)) fun n ↦ by
          refine (integral_averageLaw hΦ (φ n) hcont.measurable hDi).trans_le ?_
          exact havg 0 (φ n) _ _ hDm
      have h3 : K - ∫ z, z.2 0 ∂(Q : Measure ((ℕ → ℝ) × (ℕ → ℝ))) ≤
          ∫ z, max (K - z.2 0) 0 ∂(Q : Measure ((ℕ → ℝ) × (ℕ → ℝ))) := by
        have h4 := integral_mono ((integrable_const (K : ℝ)).sub hi) h2.1 fun z ↦ le_max_left _ _
        rwa [integral_sub' (integrable_const _) hi, integral_const, probReal_univ, one_smul] at h4
      linarith [h2.2]
    have hlimK : Tendsto (fun K : ℕ ↦ c - ∫ ω, max (X ω - K) 0 ∂P) atTop (𝓝 c) := by
      simpa using (tendsto_integral_max_sub hX).const_sub c
    exact le_of_tendsto' hlimK hK
  · -- the partial sums
    refine ae_all_iff.2 fun k ↦ ?_
    have ho : IsOpen {z : (ℕ → ℝ) × (ℕ → ℝ) | z.1 k < ∑ j ∈ Finset.range (k + 1), z.2 j} :=
      isOpen_lt ((continuous_apply k).comp continuous_fst) (continuous_finsetSum _ fun j _ ↦ hm2 j)
    have h0 : ∀ n, averageLaw P Φ n {z | z.1 k < ∑ j ∈ Finset.range (k + 1), z.2 j} = 0 := fun n ↦
      averageLaw_eq_zero hΦ n ho.measurableSet fun i ↦ (hsum i).mono fun ω hω ↦ not_lt.2 (hω k)
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim ho
    have h2 : (Q : Measure ((ℕ → ℝ) × (ℕ → ℝ))) {z | z.1 k < ∑ j ∈ Finset.range (k + 1), z.2 j} = 0 := by
      refine le_antisymm (h1.trans_eq ?_) zero_le
      refine Eq.trans (liminf_congr (Eventually.of_forall fun n ↦ h0 (φ n))) (liminf_const 0)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with z hz using not_lt.1 hz

/-- Step for [kallenberg2021], Theorem 25.20: the stationary minorant of a sub-additive array. If
the first row of the array `ξ` is integrable, with `E ξ_{0,n} ≥ c n` for `n ≥ 1`, there is a
coupling `Q` of the first row (the first coordinate, whose term of index `k` is `ξ 0 (k + 1)`) with
a stationary sequence (the second coordinate), integrable with mean at least `c`, such that almost
surely all the partial sums of the stationary sequence are at most the terms of the row. -/
theorem exists_stationary_minorant {ξ : ℕ → ℕ → Ω → ℝ} (hξ : IsStationarySubadditiveArray ξ P)
    (hint : ∀ n, 1 ≤ n → Integrable (ξ 0 n) P) {c : ℝ} (hc : ∀ n : ℕ, 1 ≤ n → c * n ≤ ∫ ω, ξ 0 n ω ∂P) :
    ∃ Q : Measure ((ℕ → ℝ) × (ℕ → ℝ)), IsProbabilityMeasure Q ∧ Q.map Prod.fst = P.map (fun ω (n : ℕ) ↦ ξ 0 (n + 1) ω) ∧
      MeasurePreserving (shiftPath 1) (Q.map Prod.snd) (Q.map Prod.snd) ∧ Integrable (fun z ↦ z.2 0) Q ∧ c ≤ ∫ z, z.2 0 ∂Q ∧
      ∀ᵐ z ∂Q, ∀ k, ∑ j ∈ Finset.range (k + 1), z.2 j ≤ z.1 k := by
  refine exists_minorant_of_bounds (ζ := fun i ω k ↦ ξ (i + 1) (i + 1 + (k + 1)) ω) (D := fun j ω ↦ ξ 0 (j + 2) ω - ξ 0 (j + 1) ω)
    (X := ξ 0 1) (b := fun k ↦ (∫ ω, ξ 0 (k + 1) ω ∂P) - c * (k + 1)) (fun i ↦ hξ.identDistrib_row (i + 1) (by omega))
    (fun j ↦ (hint _ (by omega)).sub (hint _ (by omega))) (hint 1 le_rfl) ?_ ?_ ?_
  · intro j K
    have hrow : IdentDistrib (ξ (j + 1) (j + 2)) (ξ 0 1) P P :=
      (hξ.identDistrib_row (j + 1) (by omega)).comp (measurable_pi_apply 0)
    have hi : Integrable (ξ (j + 1) (j + 2)) P := hrow.integrable_iff.2 (hint 1 le_rfl)
    have hf : Measurable fun x : ℝ ↦ max (x - K) 0 := (measurable_id.sub_const K).max measurable_const
    refine le_of_le_of_eq (integral_mono_ae ?_ (hi.sub (integrable_const K)).pos_part ?_) (hrow.comp hf).integral_eq
    · exact (((hint _ (by omega)).sub (hint _ (by omega))).sub (integrable_const K)).pos_part
    · filter_upwards [hξ.ae_le_add (j + 1) (j + 2) (by omega) (by omega)] with ω hω
      exact max_le_max (by simp only [Pi.sub_apply]; linarith) le_rfl
  · intro n k
    have h1 : ∀ i, ∫ ω, ξ 0 (i + k + 2) ω - ξ 0 (i + k + 1) ω ∂P = (∫ ω, ξ 0 (i + 1 + k + 1) ω ∂P) - ∫ ω, ξ 0 (i + k + 1) ω ∂P := by
      intro i
      rw [integral_sub (hint _ (by omega)) (hint _ (by omega)), show i + 1 + k + 1 = i + k + 2 by omega]
    simp_rw [h1]
    rw [Finset.sum_range_sub (fun i ↦ ∫ ω, ξ 0 (i + k + 1) ω ∂P)]
    have h2 := hc (n + 1 + k + 1) (by omega)
    push_cast at h2
    rw [zero_add]
    linarith
  · intro i
    refine ae_all_iff.2 fun k ↦ ?_
    filter_upwards [hξ.ae_le_add (i + 1) (i + 1 + (k + 1)) (by omega) (by omega)] with ω hω
    have h1 := Finset.sum_range_sub (fun j ↦ ξ 0 (i + j + 1) ω) (k + 1)
    have h2 : ∑ j ∈ Finset.range (k + 1), (ξ 0 (i + j + 2) ω - ξ 0 (i + j + 1) ω) = ξ 0 (i + 1 + (k + 1)) ω - ξ 0 (i + 1) ω := by
      rw [show i + 1 + (k + 1) = i + (k + 1) + 1 by omega]
      exact h1
    rw [h2]
    linarith

end Minorant

end Kallenberg.Internal.ErgodicTheory
