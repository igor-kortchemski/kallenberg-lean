/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.LocalTimeMixtureFunctionals
public import Kallenberg.Internal.LocalTime.BrownianOccupationDensity
public import Kallenberg.Internal.LocalTime.RevuzMeasureIntegral
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Auxiliary results: The Revuz measure of a mixture

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.LocalTimeMixtures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- For a path with a continuous occupation density, the occupation density at a fixed time is
integrable against every locally finite measure on `ℝ`. -/
private lemma integrable_occDensity (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {ω : ContinuousPath ℝ} (hω : IsOccGood ω) (t : ℝ≥0) :
    Integrable (fun y : ℝ ↦ occDensity y t ω) ν :=
  (continuous_occDensity_spatial hω t).integrable_of_hasCompactSupport
    (hasCompactSupport_occDensity hω t)

/-- For a path with a continuous occupation density, the mixture functional is nondecreasing in
time. -/
private lemma mixFunctional_mono (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {ω : ContinuousPath ℝ} (hω : IsOccGood ω) {s t : ℝ≥0} (hst : s ≤ t) :
    mixFunctional ν s ω ≤ mixFunctional ν t ω := by
  unfold mixFunctional
  exact integral_mono (integrable_occDensity ν hω s) (integrable_occDensity ν hω t)
    (fun y ↦ occDensity_mono hω y hst)

/-- For a path with a continuous occupation density, the mixture functional is continuous in
time. -/
private lemma mixFunctional_continuous (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {ω : ContinuousPath ℝ} (hω : IsOccGood ω) :
    Continuous fun t : ℝ≥0 ↦ mixFunctional ν t ω := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hF_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun y : ℝ ↦ occDensity y t ω) ν :=
    Filter.Eventually.of_forall fun t ↦
      (continuous_occDensity_spatial hω t).aestronglyMeasurable
  have h_bound : ∀ᶠ t in 𝓝 t₀,
      ∀ᵐ y ∂ν, ‖occDensity y t ω‖ ≤ occDensity y (t₀ + 1) ω := by
    filter_upwards [Iic_mem_nhds (show t₀ < t₀ + 1 by simp)] with t ht
    refine Filter.Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_of_nonneg (occDensity_nonneg y t ω)]
    exact occDensity_mono hω y ht
  have hbound_int : Integrable (fun y : ℝ ↦ occDensity y (t₀ + 1) ω) ν :=
    integrable_occDensity ν hω (t₀ + 1)
  have h_cont : ∀ᵐ y ∂ν, ContinuousAt (fun t : ℝ≥0 ↦ occDensity y t ω) t₀ :=
    Filter.Eventually.of_forall fun y ↦ (continuous_occDensity_time hω y).continuousAt
  simpa [mixFunctional] using continuousAt_of_dominated hF_meas h_bound hbound_int h_cont

/-- The canonical occupation density of a path is an occupation density field of Brownian motion. -/
private lemma isOccupationDensityField_occDensity {Q : Kernel ℝ (ContinuousPath ℝ)}
    (hQ : IsRealBrownianFamily Q) : IsOccupationDensityField Q occDensity where
  ae_nonneg := fun x ↦ (ae_isOccGood hQ x).mono fun ω _ y t ↦ occDensity_nonneg y t ω
  ae_continuous := fun x ↦ (ae_isOccGood hQ x).mono fun ω hω ↦ continuous_occDensity_uncurry (ω := ω) hω
  ae_map_eq_withDensity := fun x ↦ (ae_isOccGood hQ x).mono fun ω hω t ↦
    ((isOccGood_iff ω).1 hω).2.2 t

/-- The Revuz measure of the mixture of Brownian local times against a locally finite measure `ν`
is `ν`. -/
theorem revuzMeasure_mixFunctional {Q : Kernel ℝ (ContinuousPath ℝ)} (hQ : IsRealBrownianFamily Q)
    (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] :
    revuzMeasure volume Q (fun t ω ↦ ω.1 t) (mixFunctional ν) = ν := by
  classical
  apply Measure.ext
  intro D hD
  let g : ℝ → ℝ≥0∞ := D.indicator (fun _ ↦ 1)
  have hg : Measurable g := measurable_const.indicator hD
  have hg_ne_top (y : ℝ) : g y ≠ ⊤ := by
    by_cases hy : y ∈ D
    · simp [g, Set.indicator_of_mem hy]
    · simp [g, Set.indicator_of_notMem hy]
  have hT : IsTranslationFamily Q := isTranslationFamily_of_isRealBrownianFamily hQ
  have hM : IsContinuousPathAdditiveFunctional Q (mixFunctional ν) :=
    (isPerfectAdditiveFunctional_mixFunctional hQ ν).toIsContinuousAdditiveFunctional
  have hstep2 : revuzMeasure volume Q (fun t ω ↦ ω.1 t) (mixFunctional ν) D =
      ∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, g (ω.1 t)
        ∂pathMeasure (fun t ↦ mixFunctional ν t ω) ∂Q x ∂volume := by
    rw [← lintegral_indicator_one hD]
    exact lintegral_revuzMeasure_of_isTranslationFamily hT hM hg
  have hstep3 : (∫⁻ x, ∫⁻ ω, ∫⁻ t in Set.Iic 1, g (ω.1 t)
        ∂pathMeasure (fun t ↦ mixFunctional ν t ω) ∂Q x ∂volume) =
      ∫⁻ x, ∫⁻ ω, ∫⁻ y, g y * ENNReal.ofReal (occDensity y 1 ω) ∂ν ∂Q x ∂volume := by
    refine lintegral_congr fun x ↦ ?_
    refine lintegral_congr_ae ?_
    filter_upwards [ae_isOccGood hQ x] with ω hω
    have hmono : Monotone fun t : ℝ≥0 ↦ mixFunctional ν t ω :=
      fun s t hst ↦ mixFunctional_mono ν hω hst
    have hcont : Continuous fun t : ℝ≥0 ↦ mixFunctional ν t ω :=
      mixFunctional_continuous ν hω
    have hpath_zero : pathMeasure (fun t ↦ mixFunctional ν t ω) {0} = 0 :=
      Kallenberg.Internal.StochasticCalculus.pathMeasure_singleton_zero hmono hcont.isRightContinuous
    have hIic_to_Ioc :
        ∫⁻ t in Set.Iic (1 : ℝ≥0), g (ω.1 t)
          ∂pathMeasure (fun t ↦ mixFunctional ν t ω) =
        ∫⁻ t in Set.Ioc (0 : ℝ≥0) 1, g (ω.1 t)
          ∂pathMeasure (fun t ↦ mixFunctional ν t ω) := by
      have hIic_eq : Set.Iic (1 : ℝ≥0) = Set.Ioc 0 1 ∪ {0} := by
        ext t
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc, Set.mem_singleton_iff]
        constructor
        · intro ht
          by_cases h : t = 0
          · exact Or.inr h
          · exact Or.inl ⟨lt_of_le_of_ne zero_le (Ne.symm h), ht⟩
        · rintro (⟨_, ht⟩ | rfl)
          · exact ht
          · simp
      have hnot : (0 : ℝ≥0) ∉ Set.Ioc 0 1 := by
        rintro ⟨h, _⟩
        exact (lt_irrefl (0 : ℝ≥0)) h
      rw [hIic_eq, lintegral_union (measurableSet_singleton (0 : ℝ≥0))
        (Set.disjoint_singleton_right.mpr hnot)]
      rw [lintegral_singleton, hpath_zero, mul_zero, add_zero]
    rw [hIic_to_Ioc, lintegral_pathMeasure_mixFunctional_Ioc ν hω hg 1]
  -- measurability of `(y, ω) ↦ ofReal (occDensity y 1 ω)` for the product σ-field
  have hF_meas : Measurable fun p : ContinuousPath ℝ × ℝ ↦
      g p.2 * ENNReal.ofReal (occDensity p.2 1 p.1) := by
    let mR : MeasurableSpace ℝ := inferInstance
    let mC : MeasurableSpace (ContinuousPath ℝ) := inferInstance
    let mCR : MeasurableSpace (ContinuousPath ℝ × ℝ) := mC.prod mR
    have hocc : @Measurable (ℝ × ContinuousPath ℝ) ℝ (mR.prod mC) mR
        (fun q : ℝ × ContinuousPath ℝ ↦ occDensity q.1 1 q.2) :=
      measurable_occDensity_prod_univ 1
    have hm : @Measurable (ContinuousPath ℝ × ℝ) (ℝ × ContinuousPath ℝ) mCR (mR.prod mC)
        (fun p : ContinuousPath ℝ × ℝ ↦ (p.2, p.1)) := by
      fun_prop
    have hbase : @Measurable (ContinuousPath ℝ × ℝ) ℝ mCR mR
        (fun p : ContinuousPath ℝ × ℝ ↦ occDensity p.2 1 p.1) :=
      @Measurable.comp (ContinuousPath ℝ × ℝ) (ℝ × ContinuousPath ℝ) ℝ mCR (mR.prod mC) mR
        (fun q : ℝ × ContinuousPath ℝ ↦ occDensity q.1 1 q.2)
        (fun p : ContinuousPath ℝ × ℝ ↦ (p.2, p.1)) hocc hm
    have hof : @Measurable ℝ ℝ≥0∞ mR inferInstance (fun x : ℝ ↦ ENNReal.ofReal x) :=
      ENNReal.continuous_ofReal.measurable
    have hreal : @Measurable (ContinuousPath ℝ × ℝ) ℝ≥0∞ mCR inferInstance
        (fun p : ContinuousPath ℝ × ℝ ↦ ENNReal.ofReal (occDensity p.2 1 p.1)) :=
      @Measurable.comp (ContinuousPath ℝ × ℝ) ℝ ℝ≥0∞ mCR mR inferInstance
        (fun x : ℝ ↦ ENNReal.ofReal x)
        (fun p : ContinuousPath ℝ × ℝ ↦ occDensity p.2 1 p.1) hof hbase
    have hgcomp : @Measurable (ContinuousPath ℝ × ℝ) ℝ≥0∞ mCR inferInstance
        (fun p : ContinuousPath ℝ × ℝ ↦ g p.2) :=
      @Measurable.comp (ContinuousPath ℝ × ℝ) ℝ ℝ≥0∞ mCR mR inferInstance
        g (fun p : ContinuousPath ℝ × ℝ ↦ p.2) hg (by fun_prop)
    exact hgcomp.mul hreal
  -- measurability of `(x, y) ↦ ∫⁻ ω, ofReal (occDensity y 1 ω) ∂Q x`
  have hH_meas : Measurable fun p : ℝ × ℝ ↦
      ∫⁻ ω : ContinuousPath ℝ, ENNReal.ofReal (occDensity p.2 1 ω) ∂Q p.1 := by
    let mR : MeasurableSpace ℝ := inferInstance
    let mC : MeasurableSpace (ContinuousPath ℝ) := inferInstance
    let mRR : MeasurableSpace (ℝ × ℝ) := mR.prod mR
    let mC' : MeasurableSpace (ContinuousPath ℝ × (ℝ × ℝ)) := mC.prod mRR
    have hocc : @Measurable (ℝ × ContinuousPath ℝ) ℝ (mR.prod mC) mR
        (fun p : ℝ × ContinuousPath ℝ ↦ occDensity p.1 1 p.2) :=
      measurable_occDensity_prod_univ 1
    have hm : @Measurable (ContinuousPath ℝ × (ℝ × ℝ)) (ℝ × ContinuousPath ℝ) mC' (mR.prod mC)
        (fun q : ContinuousPath ℝ × (ℝ × ℝ) ↦ (q.2.1, q.1)) := by
      fun_prop
    have hbase : @Measurable (ContinuousPath ℝ × (ℝ × ℝ)) ℝ mC' mR
        (fun q : ContinuousPath ℝ × (ℝ × ℝ) ↦ occDensity q.2.1 1 q.1) :=
      @Measurable.comp (ContinuousPath ℝ × (ℝ × ℝ)) (ℝ × ContinuousPath ℝ) ℝ mC' (mR.prod mC) mR
        (fun p : ℝ × ContinuousPath ℝ ↦ occDensity p.1 1 p.2)
        (fun q : ContinuousPath ℝ × (ℝ × ℝ) ↦ (q.2.1, q.1)) hocc hm
    have hof : @Measurable ℝ ℝ≥0∞ mR inferInstance (fun x : ℝ ↦ ENNReal.ofReal x) :=
      ENNReal.continuous_ofReal.measurable
    have hF : @Measurable (ContinuousPath ℝ × (ℝ × ℝ)) ℝ≥0∞ mC' inferInstance
        (fun q : ContinuousPath ℝ × (ℝ × ℝ) ↦ ENNReal.ofReal (occDensity q.2.1 1 q.1)) :=
      @Measurable.comp (ContinuousPath ℝ × (ℝ × ℝ)) ℝ ℝ≥0∞ mC' mR inferInstance
        (fun x : ℝ ↦ ENNReal.ofReal x)
        (fun q : ContinuousPath ℝ × (ℝ × ℝ) ↦ occDensity q.2.1 1 q.1) hof hbase
    let κ : Kernel (ℝ × ℝ) (ContinuousPath ℝ) := Kernel.prodMkLeft ℝ Q
    have hsf : IsSFiniteKernel κ := by
      have hMK : IsMarkovKernel Q := hT.isMarkovKernel
      have hFinQ : IsFiniteKernel Q := hMK.IsZeroOrMarkovKernel.isFiniteKernel
      have hSFinQ : IsSFiniteKernel Q :=
        @ProbabilityTheory.Kernel.IsFiniteKernel.isSFiniteKernel (ℝ) (ContinuousPath ℝ) _ _ Q hFinQ
      exact @ProbabilityTheory.Kernel.IsSFiniteKernel.prodMkLeft (ℝ) (ContinuousPath ℝ) (ℝ) _ _ _ Q hSFinQ
    have hkernel : @Measurable (ℝ × ℝ) ℝ≥0∞ mRR inferInstance
        (fun p : ℝ × ℝ ↦ ∫⁻ ω : ContinuousPath ℝ,
          ENNReal.ofReal (occDensity p.1 1 ω) ∂κ p) :=
      @Measurable.lintegral_kernel_prod_left' (ℝ × ℝ) (ContinuousPath ℝ) mRR mC κ hsf
        (f := fun q : ContinuousPath ℝ × (ℝ × ℝ) ↦ ENNReal.ofReal (occDensity q.2.1 1 q.1)) hF
    have hswap : @Measurable (ℝ × ℝ) ℝ≥0∞ mRR inferInstance
        (fun p : ℝ × ℝ ↦ (fun q : ℝ × ℝ ↦ ∫⁻ ω : ContinuousPath ℝ,
          ENNReal.ofReal (occDensity q.1 1 ω) ∂κ q) p.swap) :=
      @Measurable.comp (ℝ × ℝ) (ℝ × ℝ) ℝ≥0∞ mRR mRR inferInstance
        (fun q : ℝ × ℝ ↦ ∫⁻ ω : ContinuousPath ℝ,
          ENNReal.ofReal (occDensity q.1 1 ω) ∂κ q)
        (fun p : ℝ × ℝ ↦ p.swap) hkernel (by fun_prop)
    convert hswap using 1
    ext p
    simp [κ, Kernel.prodMkLeft_apply]
  have hG_meas : Measurable fun p : ℝ × ℝ ↦
      ∫⁻ ω : ContinuousPath ℝ, g p.2 * ENNReal.ofReal (occDensity p.2 1 ω) ∂Q p.1 := by
    have heq : (fun p : ℝ × ℝ ↦
        ∫⁻ ω : ContinuousPath ℝ, g p.2 * ENNReal.ofReal (occDensity p.2 1 ω) ∂Q p.1) =
        fun p : ℝ × ℝ ↦
          g p.2 * ∫⁻ ω : ContinuousPath ℝ, ENNReal.ofReal (occDensity p.2 1 ω) ∂Q p.1 := by
      funext p
      exact lintegral_const_mul' (g p.2) _ (hg_ne_top p.2)
    rw [heq]
    exact (hg.comp measurable_snd).mul hH_meas
  have hstep4 :
      (∫⁻ x, ∫⁻ ω, ∫⁻ y, g y * ENNReal.ofReal (occDensity y 1 ω) ∂ν ∂Q x ∂volume) =
      ∫⁻ y, ∫⁻ x, ∫⁻ ω, g y * ENNReal.ofReal (occDensity y 1 ω) ∂Q x ∂volume ∂ν := by
    calc
      (∫⁻ x, ∫⁻ ω, ∫⁻ y, g y * ENNReal.ofReal (occDensity y 1 ω) ∂ν ∂Q x ∂volume)
          = ∫⁻ x, ∫⁻ y, ∫⁻ ω, g y * ENNReal.ofReal (occDensity y 1 ω) ∂Q x ∂ν ∂volume := by
            refine lintegral_congr fun x ↦ ?_
            have hprob : IsProbabilityMeasure (Q x) :=
              hT.isMarkovKernel.isProbabilityMeasure x
            have hfin : IsFiniteMeasure (Q x) :=
              ⟨by rw [hprob.measure_univ]; exact ENNReal.one_lt_top⟩
            have hsigma : SigmaFinite (Q x) :=
              @IsFiniteMeasure.toSigmaFinite (ContinuousPath ℝ) _ (Q x) hfin
            have hSFin : SFinite (Q x) :=
              @instSFiniteOfSigmaFinite (ContinuousPath ℝ) _ (Q x) hsigma
            exact @lintegral_lintegral_swap (ContinuousPath ℝ) ℝ _ _ (Q x) ν
              (inferInstance : SFinite ν) hSFin
              (fun ω y ↦ g y * ENNReal.ofReal (occDensity y 1 ω)) hF_meas.aemeasurable
      _ = ∫⁻ y, ∫⁻ x, ∫⁻ ω, g y * ENNReal.ofReal (occDensity y 1 ω) ∂Q x ∂volume ∂ν :=
            lintegral_lintegral_swap (μ := volume) (ν := ν) hG_meas.aemeasurable
  have hstep5 :
      (∫⁻ y, ∫⁻ x, ∫⁻ ω, g y * ENNReal.ofReal (occDensity y 1 ω) ∂Q x ∂volume ∂ν) =
      ∫⁻ y, g y ∂ν := by
    refine lintegral_congr fun y ↦ ?_
    have hfy : Measurable fun x : ℝ ↦
        ∫⁻ ω : ContinuousPath ℝ, ENNReal.ofReal (occDensity y 1 ω) ∂Q x := by
      have hmap : Measurable fun x : ℝ ↦ (x, y) := by fun_prop
      exact hH_meas.comp hmap
    calc
      ∫⁻ x, ∫⁻ ω, g y * ENNReal.ofReal (occDensity y 1 ω) ∂Q x ∂volume
          = ∫⁻ x, g y * ∫⁻ ω, ENNReal.ofReal (occDensity y 1 ω) ∂Q x ∂volume := by
            refine lintegral_congr fun x ↦ ?_
            exact lintegral_const_mul' (g y) _ (hg_ne_top y)
      _ = g y * ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (occDensity y 1 ω) ∂Q x ∂volume :=
            lintegral_const_mul (g y) hfy
      _ = g y * 1 := by rw [lintegral_lintegral_occDensity hQ y]
      _ = g y := mul_one _
  rw [hstep2, hstep3, hstep4, hstep5]
  exact lintegral_indicator_one (μ := ν) hD

/-- [kallenberg2021], Theorem 29.25, second part: the locally finite measure `ν` in the
representation `A_t = ∫ L_t^y ν(dy)` is the Revuz measure of `A`. -/
theorem eq_revuzMeasure_of_eq_integral_localTime {Q : Kernel ℝ (ContinuousPath ℝ)}
    {L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ}
    (hQ : IsRealBrownianFamily Q) (hL : IsOccupationDensityField Q L)
    {A : ℝ≥0 → ContinuousPath ℝ → ℝ} {ν : Measure ℝ} [IsLocallyFiniteMeasure ν]
    (hA : ∀ x, ∀ᵐ ω ∂Q x, ∀ t, A t ω = ∫ y, L y t ω ∂ν) :
    ν = revuzMeasure volume Q (fun t ω ↦ ω.1 t) A := by
  have hLocc : IsOccupationDensityField Q occDensity := isOccupationDensityField_occDensity hQ
  have hindist : ∀ x, Indistinguishable (Q x) A (mixFunctional ν) := by
    intro x
    filter_upwards [hA x,
      (exists_isOccupationDensityField_and_unique hQ).2 L occDensity hL hLocc x] with ω hAω hLω
    intro t
    have hint : ∫ y, L y t ω ∂ν = ∫ y, occDensity y t ω ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall fun y ↦ hLω y t)
    exact (hAω t).trans hint
  rw [revuzMeasure_congr hindist, revuzMeasure_mixFunctional hQ ν]

end Kallenberg.Internal.LocalTime
