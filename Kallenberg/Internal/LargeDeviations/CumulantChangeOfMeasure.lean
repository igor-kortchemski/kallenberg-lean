/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.StrongLaw

/-! # Auxiliary results: Cumulant functions, and the lower bound by change of measure

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.LargeDeviationChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg.Internal.LargeDeviations

/-! ### Cumulant functions -/

section Cumulant

private lemma cumulantFunction_map_eq_log_lintegral {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : Ω → ℝ}
    (hξ : AEMeasurable ξ P) (u : ℝ) :
    cumulantFunction (P.map ξ) u = ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (u * ξ ω)) ∂P) := by
  have h : ∀ x : ℝ, ⟪u, x⟫ = u * x := fun x ↦ by simp [mul_comm]
  simp only [cumulantFunction, cumulantFunctional, h]
  rw [lintegral_map' (by fun_prop) hξ]

/-- Check of `cumulantFunction`: where the exponential moment is finite, it is Mathlib's `cgf`. -/
theorem cumulantFunction_map_eq_cgf {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ : AEMeasurable ξ P) {u : ℝ} (hu : Integrable (fun ω ↦ Real.exp (u * ξ ω)) P) :
    cumulantFunction (P.map ξ) u = (cgf ξ P u : EReal) := by
  rw [cumulantFunction_map_eq_log_lintegral hξ,
    ← ofReal_integral_eq_lintegral_ofReal hu (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le),
    ENNReal.log_ofReal_of_pos (integral_exp_pos hu)]
  rfl

/-- Check of `cumulantFunction`: where the exponential moment is infinite, its value is `∞`. -/
theorem cumulantFunction_map_eq_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : Ω → ℝ} (hξ : AEMeasurable ξ P) {u : ℝ}
    (hu : ¬ Integrable (fun ω ↦ Real.exp (u * ξ ω)) P) : cumulantFunction (P.map ξ) u = ⊤ := by
  rw [cumulantFunction_map_eq_log_lintegral hξ, ENNReal.log_eq_top_iff]
  by_contra h
  exact hu ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)).1 h)

/-- Check of `cumulantTransform`: for a probability measure it is nonnegative. So nothing is lost
when it is viewed as a rate with values in `[0, ∞]`, by `EReal.toENNReal`. -/
theorem cumulantTransform_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] (x : E) : 0 ≤ cumulantTransform μ x := by
  refine le_iSup_of_le (0 : E) ?_
  simp [cumulantFunction, cumulantFunctional]

end Cumulant

/-! ### Sample means -/

section SampleMean

/-- Check of `sampleMean`: for real variables, it is the sum of the first `n` variables divided by
`n`. -/
theorem sampleMean_eq_sum_div {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : sampleMean ξ n ω = (∑ k ∈ Finset.range n, ξ k ω) / n := by
  rw [sampleMean, smul_eq_mul, div_eq_inv_mul]

/-- The sample mean of the first `n` variables, as a function of the vector `(ξ 0, …, ξ (n - 1))`
indexed by `Fin n`. -/
theorem sampleMean_eq_smul_sum_fin {Ω E : Type*} [AddCommGroup E] [Module ℝ E] (ξ : ℕ → Ω → E) (n : ℕ) (ω : Ω) :
    sampleMean ξ n ω = (n : ℝ)⁻¹ • ∑ i : Fin n, ξ i ω := by
  rw [sampleMean, Finset.sum_range]

/-- For `n ≥ 1`, the sample mean is at least `x` iff the sum of the first `n` variables is at least
`n x`. -/
theorem le_sampleMean_iff {Ω : Type*} (ξ : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) (ω : Ω) :
    x ≤ sampleMean ξ n ω ↔ n * x ≤ ∑ k ∈ Finset.range n, ξ k ω := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sampleMean_eq_sum_div, le_div_iff₀ hn', mul_comm]

/-- For `n ≥ 1`, the event that the sample mean is at least `x`, in terms of the sum of the first
`n` variables. -/
theorem setOf_le_sampleMean_eq {Ω : Type*} (ξ : ℕ → Ω → ℝ) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    {ω | x ≤ sampleMean ξ n ω} = {ω | n * x ≤ ∑ k ∈ Finset.range n, ξ k ω} :=
  Set.ext fun ω ↦ le_sampleMean_iff ξ hn x ω

/-- The sample mean of almost everywhere measurable variables is almost everywhere measurable. -/
theorem aemeasurable_sampleMean {Ω E : Type*} [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] [MeasurableAdd₂ E]
    [MeasurableConstSMul ℝ E] {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → E} (hξ : ∀ n, AEMeasurable (ξ n) P) (n : ℕ) :
    AEMeasurable (sampleMean ξ n) P := by
  have h : AEMeasurable (fun ω ↦ ∑ k ∈ Finset.range n, ξ k ω) P := Finset.aemeasurable_fun_sum _ fun k _ ↦ hξ k
  exact h.const_smul ((n : ℝ)⁻¹)

end SampleMean

/-! ### Product laws and change of measure -/

section ChangeOfMeasure

variable {S : Type*} [MeasurableSpace S] {μ ν : Measure S} {g : S → ℝ≥0}

/-- If `ν = g · μ` for probability measures `μ` and `ν`, then the `n`-fold product of `ν` has the
density `∏ i, g (x i)` with respect to the `n`-fold product of `μ`. -/
theorem pi_eq_withDensity_prod [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hg : Measurable g)
    (hν : ν = μ.withDensity fun s ↦ (g s : ℝ≥0∞)) (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ ν) = (Measure.pi fun _ : Fin n ↦ μ).withDensity fun x ↦ ∏ i, (g (x i) : ℝ≥0∞) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have hmeas : ∀ i, Measurable ((s i).indicator fun t ↦ (g t : ℝ≥0∞)) := fun i ↦ hg.coe_nnreal_ennreal.indicator (hs i)
  have hind : (Set.univ.pi s).indicator (fun x : Fin n → S ↦ ∏ i, (g (x i) : ℝ≥0∞)) =
      fun x ↦ ∏ i, (s i).indicator (fun t ↦ (g t : ℝ≥0∞)) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hx i (Set.mem_univ i)) fun t ↦ (g t : ℝ≥0∞)).symm
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [Set.mem_pi] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs), hind,
    lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
      (fun i (x : Fin n → S) ↦ (s i).indicator (fun t ↦ (g t : ℝ≥0∞)) (x i))
      (iIndepFun_pi fun i ↦ (hmeas i).aemeasurable) fun i ↦ (hmeas i).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [(measurePreserving_eval (fun _ : Fin n ↦ μ) i).lintegral_comp (hmeas i), lintegral_indicator (hs i), hν,
    withDensity_apply _ (hs i)]

/-- The law of a term of an independent sequence is a probability measure. -/
theorem isProbabilityMeasure_law_of_iIndepFun {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → S} (hξ : iIndepFun ξ P)
    {n : ℕ} (hμ : HasLaw (ξ n) μ P) : IsProbabilityMeasure μ :=
  hμ.isProbabilityMeasure_iff.1 hξ.isProbabilityMeasure

/-- The first `n` terms of an independent sequence with law `μ` have the `n`-fold product of `μ` as
joint law. -/
theorem hasLaw_fin_pi {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → S} (hξ : iIndepFun ξ P)
    (hμ : ∀ n, HasLaw (ξ n) μ P) (n : ℕ) :
    HasLaw (fun ω (i : Fin n) ↦ ξ i ω) (Measure.pi fun _ : Fin n ↦ μ) P where
  aemeasurable := AEMeasurable.of_eval fun i ↦ (hμ i).aemeasurable
  map_eq := by
    have : IsProbabilityMeasure P := hξ.isProbabilityMeasure
    have h := (iIndepFun_iff_map_fun_eq_pi_map (f := fun i : Fin n ↦ ξ i) fun i ↦ (hμ i).aemeasurable).1
      (hξ.precomp Fin.val_injective)
    simpa only [(hμ _).map_eq] using h

private lemma ae_eventually_prod_le [IsProbabilityMeasure ν] (hg : Measurable g)
    (hν : ν = μ.withDensity fun s ↦ (g s : ℝ≥0∞)) (hlog : Integrable (fun s ↦ Real.log (g s)) ν) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ ν), ∀ᶠ n : ℕ in atTop,
      ∏ i : Fin n, (g (x i) : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (n * (∫ s, Real.log (g s) ∂ν + δ))) := by
  have hmp := fun i : ℕ ↦ measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i
  have hlogm : Measurable fun s ↦ Real.log (g s) := by fun_prop
  have hpos : ∀ᵐ s ∂ν, g s ≠ 0 := by
    rw [hν, ae_withDensity_iff hg.coe_nnreal_ennreal]
    exact Eventually.of_forall fun s hs ↦ by simpa using hs
  have hpos' : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ ν), ∀ i, g (x i) ≠ 0 :=
    ae_all_iff.2 fun i ↦ (hmp i).quasiMeasurePreserving.ae hpos
  have hident : ∀ i : ℕ, IdentDistrib (fun x : ℕ → S ↦ Real.log (g (x i))) (fun x : ℕ → S ↦ Real.log (g (x 0)))
      (Measure.infinitePi fun _ : ℕ ↦ ν) (Measure.infinitePi fun _ : ℕ ↦ ν) := fun i ↦
    IdentDistrib.comp (u := fun s ↦ Real.log (g s))
      ⟨(hmp i).measurable.aemeasurable, (hmp 0).measurable.aemeasurable, (hmp i).map_eq.trans (hmp 0).map_eq.symm⟩ hlogm
  have hint : ∫ x, Real.log (g (x 0)) ∂Measure.infinitePi (fun _ : ℕ ↦ ν) = ∫ s, Real.log (g s) ∂ν := by
    have h := integral_map (μ := Measure.infinitePi fun _ : ℕ ↦ ν) (hmp 0).measurable.aemeasurable
      (f := fun s ↦ Real.log (g s)) hlogm.aestronglyMeasurable
    rw [(hmp 0).map_eq] at h
    exact h.symm
  have hslln := strong_law_ae_real (μ := Measure.infinitePi fun _ : ℕ ↦ ν) (fun i (x : ℕ → S) ↦ Real.log (g (x i)))
    ((hmp 0).integrable_comp_of_integrable hlog)
    (fun i j hij ↦ (iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ s ↦ Real.log (g s)) fun _ ↦ hlogm).indepFun hij) hident
  rw [hint] at hslln
  filter_upwards [hslln, hpos'] with x hx hx0
  filter_upwards [hx.eventually_lt_const (lt_add_of_pos_right _ hδ), eventually_ge_atTop 1] with n hn hn1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [div_lt_iff₀ hn', mul_comm, Finset.sum_range] at hn
  have hprod : ∏ i : Fin n, (g (x i) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (∑ i : Fin n, Real.log (g (x i)))) := by
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Real.exp_log (by exact_mod_cast pos_iff_ne_zero.2 (hx0 i)), ENNReal.ofReal_coe_nnreal]
  rw [hprod]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hn.le)

private lemma eventually_le_pi_measure [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hg : Measurable g)
    (hν : ν = μ.withDensity fun s ↦ (g s : ℝ≥0∞)) (hlog : Integrable (fun s ↦ Real.log (g s)) ν)
    {A : ∀ n : ℕ, Set (Fin n → S)} (hA : ∀ n, MeasurableSet (A n))
    (hAν : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ ν), ∀ᶠ n : ℕ in atTop, (fun i : Fin n ↦ x i) ∈ A n) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (Real.exp (-(n * (∫ s, Real.log (g s) ∂ν + δ))) * 2⁻¹) ≤
      Measure.pi (fun _ : Fin n ↦ μ) (A n) := by
  set c : ℕ → ℝ := fun n ↦ n * (∫ s, Real.log (g s) ∂ν + δ) with hc
  set B : ∀ n : ℕ, Set (Fin n → S) := fun n ↦
    A n ∩ {x | ∏ i, (g (x i) : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (c n))} with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n ↦ (hA n).inter (measurableSet_le (by fun_prop) measurable_const)
  have hres : ∀ n : ℕ, Measurable fun (x : ℕ → S) (i : Fin n) ↦ x i := fun n ↦ by fun_prop
  have hlaw : ∀ n : ℕ, Measure.infinitePi (fun _ : ℕ ↦ ν) ((fun (x : ℕ → S) (i : Fin n) ↦ x i) ⁻¹' B n) =
      Measure.pi (fun _ : Fin n ↦ ν) (B n) := fun n ↦ by
    rw [← Measure.map_apply (hres n) (hBm n), Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ ν) Fin.val_injective,
      Measure.infinitePi_eq_pi]
  have hlim : Tendsto (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ ν) (B n)) atTop (𝓝 1) := by
    have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (μ := Measure.infinitePi fun _ : ℕ ↦ ν) atTop
      MeasurableSet.univ (As := fun n : ℕ ↦ (fun (x : ℕ → S) (i : Fin n) ↦ x i) ⁻¹' B n) (fun n ↦ hres n (hBm n)) (by
        filter_upwards [hAν, ae_eventually_prod_le hg hν hlog hδ] with x h1 h2
        filter_upwards [h1, h2] with n h3 h4
        exact iff_of_true ⟨h3, h4⟩ (Set.mem_univ x))
    simpa only [hlaw, measure_univ] using h
  filter_upwards [hlim.eventually_const_lt (show (2⁻¹ : ℝ≥0∞) < 1 by simp)] with n hn
  have hle : Measure.pi (fun _ : Fin n ↦ ν) (B n) ≤ ENNReal.ofReal (Real.exp (c n)) * Measure.pi (fun _ : Fin n ↦ μ) (A n) := by
    rw [pi_eq_withDensity_prod hg hν n, withDensity_apply _ (hBm n)]
    calc ∫⁻ x in B n, ∏ i, (g (x i) : ℝ≥0∞) ∂Measure.pi (fun _ : Fin n ↦ μ)
        ≤ ∫⁻ _ in B n, ENNReal.ofReal (Real.exp (c n)) ∂Measure.pi (fun _ : Fin n ↦ μ) := setLIntegral_mono' (hBm n) fun x hx ↦ hx.2
      _ = ENNReal.ofReal (Real.exp (c n)) * Measure.pi (fun _ : Fin n ↦ μ) (B n) := setLIntegral_const _ _
      _ ≤ _ := by gcongr; exact Set.inter_subset_left
  calc ENNReal.ofReal (Real.exp (-c n) * 2⁻¹) = ENNReal.ofReal (Real.exp (-c n)) * 2⁻¹ := by
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    _ ≤ ENNReal.ofReal (Real.exp (-c n)) * (ENNReal.ofReal (Real.exp (c n)) * Measure.pi (fun _ : Fin n ↦ μ) (A n)) := by
        gcongr
        exact hn.le.trans hle
    _ = Measure.pi (fun _ : Fin n ↦ μ) (A n) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one,
          one_mul]

/-- The lower bound by change of measure, used for [kallenberg2021], Theorems 24.3, 24.5 and 24.15.
Let `ξ` be an independent sequence with law `μ`, and let `ν = g · μ` be a probability measure such
that `log g` is `ν`-integrable. If almost every sequence of independent variables with law `ν` has
its first `n` terms in `A n` for all large `n`, then
`-∫ log g dν ≤ liminf n⁻¹ log P {(ξ 0, …, ξ (n - 1)) ∈ A n}`. -/
theorem neg_integral_log_le_liminf_log_measure {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → S}
    (hξ : iIndepFun ξ P) (hμ : ∀ n, HasLaw (ξ n) μ P) [IsProbabilityMeasure ν] (hg : Measurable g)
    (hν : ν = μ.withDensity fun s ↦ (g s : ℝ≥0∞)) (hlog : Integrable (fun s ↦ Real.log (g s)) ν)
    {A : ∀ n : ℕ, Set (Fin n → S)} (hA : ∀ n, MeasurableSet (A n))
    (hAν : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ ν), ∀ᶠ n : ℕ in atTop, (fun i : Fin n ↦ x i) ∈ A n) :
    ((-∫ s, Real.log (g s) ∂ν : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | (fun i : Fin n ↦ ξ i ω) ∈ A n})) atTop := by
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hμ' : IsProbabilityMeasure μ := isProbabilityMeasure_law_of_iIndepFun hξ (hμ 0)
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz ↦ ?_
  have hz' : z < -∫ s, Real.log (g s) ∂ν := by exact_mod_cast hz
  set H : ℝ := ∫ s, Real.log (g s) ∂ν with hH
  obtain ⟨δ, hδ, hzδ⟩ : ∃ δ : ℝ, 0 < δ ∧ z + δ = -(H + δ) := ⟨(-H - z) / 2, by linarith, by ring⟩
  refine le_liminf_of_le (by isBoundedDefault) ?_
  have hsmall : ∀ᶠ n : ℕ in atTop, (n : ℝ)⁻¹ * Real.log 2 < δ := by
    have h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * Real.log 2) atTop (𝓝 (0 * Real.log 2)) :=
      tendsto_inv_atTop_nhds_zero_nat.mul_const _
    rw [zero_mul] at h
    exact h.eventually_lt_const hδ
  filter_upwards [eventually_le_pi_measure hg hν hlog hA hAν hδ, hsmall, eventually_ge_atTop 1] with n h1 h2 h3
  have hn : (0 : ℝ) < n := by exact_mod_cast h3
  have hPn : P {ω | (fun i : Fin n ↦ ξ i ω) ∈ A n} = Measure.pi (fun _ : Fin n ↦ μ) (A n) :=
    (hasLaw_fin_pi hξ hμ n).measure_eq (p := fun x ↦ x ∈ A n) (hA n)
  rw [hPn]
  calc (z : EReal) ≤ (((n : ℝ)⁻¹ * (-(n * (H + δ)) - Real.log 2) : ℝ) : EReal) := by
        have h4 : (n : ℝ)⁻¹ * (-(n * (H + δ)) - Real.log 2) = -(H + δ) - (n : ℝ)⁻¹ * Real.log 2 := by field_simp
        rw [h4]
        exact_mod_cast (by linarith : z ≤ -(H + δ) - (n : ℝ)⁻¹ * Real.log 2)
    _ = (((n : ℝ)⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (-(n * (H + δ))) * 2⁻¹)) := by
        rw [ENNReal.log_ofReal_of_pos (by positivity), Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp, Real.log_inv,
          ← sub_eq_add_neg, EReal.coe_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.log_le_log h1) (by exact_mod_cast (inv_pos.2 hn).le)

/-- The lower bound by change of measure, `neg_integral_log_le_liminf_log_measure`, for `n + 1`
variables and the speed `1 / (n + 1)`. -/
theorem neg_integral_log_le_liminf_log_measure_succ {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : ℕ → Ω → S}
    (hξ : iIndepFun ξ P) (hμ : ∀ n, HasLaw (ξ n) μ P) [IsProbabilityMeasure ν] (hg : Measurable g)
    (hν : ν = μ.withDensity fun s ↦ (g s : ℝ≥0∞)) (hlog : Integrable (fun s ↦ Real.log (g s)) ν)
    {A : ∀ n : ℕ, Set (Fin (n + 1) → S)} (hA : ∀ n, MeasurableSet (A n))
    (hAν : ∀ᵐ x ∂Measure.infinitePi (fun _ : ℕ ↦ ν), ∀ᶠ n : ℕ in atTop, (fun i : Fin (n + 1) ↦ x i) ∈ A n) :
    ((-∫ s, Real.log (g s) ∂ν : ℝ) : EReal) ≤
      liminf (fun n : ℕ ↦ ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) * ENNReal.log (P {ω | (fun i : Fin (n + 1) ↦ ξ i ω) ∈ A n})) atTop := by
  let A' : ∀ n : ℕ, Set (Fin n → S) := fun n ↦ match n with
    | 0 => Set.univ
    | n + 1 => A n
  have h := neg_integral_log_le_liminf_log_measure hξ hμ hg hν hlog (A := A')
    (fun n ↦ match n with
      | 0 => MeasurableSet.univ
      | n + 1 => hA n)
    (hAν.mono fun x hx ↦ (eventually_atTop.2 (by
      obtain ⟨N, hN⟩ := eventually_atTop.1 hx
      refine ⟨N + 1, fun n hn ↦ ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by lia⟩
      exact hN k (by lia))))
  rw [← liminf_nat_add _ 1] at h
  simpa only [Nat.cast_add, Nat.cast_one] using h

end ChangeOfMeasure

end Kallenberg.Internal.LargeDeviations
