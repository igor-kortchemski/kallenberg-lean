/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.ContinuousOccupationDensity
public import Kallenberg.Internal.LocalTime.BrownianOccupationDensity
public import Kallenberg.Internal.LocalTime.PathMeasureCalculus
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Auxiliary results: Mixtures of local times are perfect additive functionals

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.LocalTimeMixtures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.LocalTime

/-- For a path with a continuous occupation density, the occupation density at a fixed time is
integrable against every locally finite measure on `ℝ`. -/
private lemma integrable_occDensity (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {ω : ContinuousPath ℝ} (hω : IsOccGood ω) (t : ℝ≥0) :
    Integrable (fun y : ℝ ↦ occDensity y t ω) ν :=
  (continuous_occDensity_spatial hω t).integrable_of_hasCompactSupport
    (hasCompactSupport_occDensity hω t)

/-- The mixture functional vanishes at time `0`. -/
private lemma mixFunctional_zero (ν : Measure ℝ) (ω : ContinuousPath ℝ) :
    mixFunctional ν 0 ω = 0 := by
  simp [mixFunctional, occDensity_zero_time]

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

/-- For a path with a continuous occupation density, the mixture functional is additive under
time shifts. -/
private lemma mixFunctional_add (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {ω : ContinuousPath ℝ} (hω : IsOccGood ω) (s t : ℝ≥0) :
    mixFunctional ν (s + t) ω = mixFunctional ν s ω + mixFunctional ν t (ω.shift s) := by
  unfold mixFunctional
  have hshift : IsOccGood (ω.shift s) := isOccGood_shift hω s
  have hfun : (fun y : ℝ ↦ occDensity y (s + t) ω) =
      fun y : ℝ ↦ occDensity y s ω + occDensity y t (ω.shift s) := by
    funext y
    exact occDensity_add hω y s t
  rw [hfun, integral_add (integrable_occDensity ν hω s) (integrable_occDensity ν hshift t)]

/-- The mixture functional is adapted to the continuous-path filtration. -/
private lemma adapted_mixFunctional (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] :
    Adapted (Filtration.pathRightCont (S := ℝ) Continuous)
      (fun (t : ℝ≥0) (ω : ContinuousPath ℝ) ↦ mixFunctional ν t ω) := by
  intro t
  let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath ℝ)) :=
    Filtration.pathRightCont (S := ℝ) Continuous
  let : MeasurableSpace (ContinuousPath ℝ) := 𝓕 t
  have hmeas : @Measurable (ℝ × ContinuousPath ℝ) ℝ
      ((inferInstance : MeasurableSpace ℝ).prod (𝓕 t)) (inferInstance : MeasurableSpace ℝ)
      (fun p : ℝ × ContinuousPath ℝ ↦ occDensity p.1 t p.2) :=
    measurable_occDensity_prod t
  have hsm : StronglyMeasurable (fun p : ℝ × ContinuousPath ℝ ↦ occDensity p.1 t p.2) :=
    hmeas.stronglyMeasurable
  have hint : StronglyMeasurable (fun ω : ContinuousPath ℝ ↦ ∫ y, occDensity y t ω ∂ν) :=
    hsm.integral_prod_left'
  exact hint.measurable

/-- [kallenberg2021], Theorem 29.25: the mixture functional is a perfect continuous additive
functional of Brownian motion. -/
theorem isPerfectAdditiveFunctional_mixFunctional {Q : Kernel ℝ (ContinuousPath ℝ)}
    (hQ : IsRealBrownianFamily Q) (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] :
    IsPerfectAdditiveFunctional Q (Filtration.pathRightCont Continuous) ContinuousPath.shift
      (fun _ ↦ ⊤) (mixFunctional ν) :=
  { adapted := adapted_mixFunctional ν
    ae_zero := fun x ↦ (ae_isOccGood hQ x).mono fun ω _ ↦ mixFunctional_zero ν ω
    ae_monotone := fun x ↦ (ae_isOccGood hQ x).mono fun ω hω s t hst ↦
      mixFunctional_mono (ω := ω) (s := s) (t := t) ν hω hst
    ae_continuous := fun x ↦ (ae_isOccGood hQ x).mono fun ω hω ↦
      mixFunctional_continuous (ω := ω) ν hω
    ae_eq_of_lifetime_le := fun _ ↦ Filter.Eventually.of_forall fun _ s _ h _ ↦
      (WithTop.not_top_le_coe s h).elim
    ae_add := fun x s ↦ (ae_isOccGood hQ x).mono fun ω hω t _ ↦
      mixFunctional_add (ω := ω) ν hω s t
    ae_forall_add := fun x ↦ (ae_isOccGood hQ x).mono fun ω hω s t _ ↦
      mixFunctional_add (ω := ω) ν hω s t }

/-- [kallenberg2021], Theorem 29.25: the mixture functional is a continuous additive functional
of Brownian motion. -/
theorem isContinuousPathAdditiveFunctional_mixFunctional {Q : Kernel ℝ (ContinuousPath ℝ)}
    (hQ : IsRealBrownianFamily Q) (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] :
    IsContinuousPathAdditiveFunctional Q (mixFunctional ν) :=
  (isPerfectAdditiveFunctional_mixFunctional hQ ν).toIsContinuousAdditiveFunctional

/-- The canonical occupation density of a path is an occupation density field of Brownian
motion. -/
private lemma isOccupationDensityField_occDensity {Q : Kernel ℝ (ContinuousPath ℝ)}
    (hQ : IsRealBrownianFamily Q) : IsOccupationDensityField Q occDensity where
  ae_nonneg := fun x ↦ (ae_isOccGood hQ x).mono fun ω _ y t ↦ occDensity_nonneg y t ω
  ae_continuous := fun x ↦ (ae_isOccGood hQ x).mono fun ω hω ↦
    continuous_occDensity_uncurry (ω := ω) hω
  ae_map_eq_withDensity := fun x ↦ (ae_isOccGood hQ x).mono fun ω hω t ↦
    ((isOccGood_iff ω).1 hω).2.2 t

/-- For a path with a continuous occupation density, the map sending a level `y` to the path
measure of the occupation density at `y` is measurable in the Giry σ-field on measures. -/
private lemma measurable_pathMeasure_occDensity {ω : ContinuousPath ℝ} (hω : IsOccGood ω) :
    Measurable fun y : ℝ ↦ pathMeasure (fun t : ℝ≥0 ↦ occDensity y t ω) := by
  let μ : ℝ → Measure ℝ≥0 := fun y ↦ pathMeasure (fun t : ℝ≥0 ↦ occDensity y t ω)
  have hmono (y : ℝ) : Monotone (fun t : ℝ≥0 ↦ occDensity y t ω) :=
    fun s t hst ↦ occDensity_mono hω y hst
  have hcont (y : ℝ) : Continuous (fun t : ℝ≥0 ↦ occDensity y t ω) :=
    continuous_occDensity_time hω y
  have hmeas_occ (t : ℝ≥0) : Measurable fun y : ℝ ↦ ENNReal.ofReal (occDensity y t ω) :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_occDensity_spatial hω t).measurable
  have hIic_val (T : ℝ≥0) (y : ℝ) :
      (μ y) (Set.Iic T) = ENNReal.ofReal (occDensity y T ω) := by
    have hμ0 : μ y {0} = 0 :=
      Kallenberg.Internal.StochasticCalculus.pathMeasure_singleton_zero (hmono y) (hcont y).isRightContinuous
    have hIic : Set.Iic T = ({0} : Set ℝ≥0) ∪ Set.Ioc 0 T := by
      ext x
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
      constructor
      · intro hx
        by_cases hx0 : x = 0
        · exact Or.inl hx0
        · exact Or.inr ⟨pos_iff_ne_zero.mpr hx0, hx⟩
      · rintro (rfl | ⟨_, hT⟩)
        · exact zero_le
        · exact hT
    have hdisj : Disjoint ({0} : Set ℝ≥0) (Set.Ioc 0 T) := by simp
    rw [hIic, measure_union hdisj measurableSet_Ioc, hμ0, zero_add]
    rw [(Kallenberg.Internal.Compensator.pathMeasure_spec (hmono y) (hcont y).isRightContinuous).1 0 T,
      occDensity_zero_time y ω, sub_zero]
  have hrestrict_meas (T : ℝ≥0) : Measurable fun y : ℝ ↦ (μ y).restrict (Set.Iic T) := by
    have : ∀ y : ℝ, IsFiniteMeasure ((μ y).restrict (Set.Iic T)) := fun y ↦ by
      constructor
      rw [Measure.restrict_apply_univ, hIic_val T y]
      exact ENNReal.ofReal_lt_top
    have hgen : (inferInstance : MeasurableSpace ℝ≥0) =
        MeasurableSpace.generateFrom {S : Set ℝ≥0 | ∃ l u : ℝ≥0, l < u ∧ Set.Ioc l u = S} := by
      have h : (inferInstance : MeasurableSpace ℝ≥0) = borel ℝ≥0 := BorelSpace.measurable_eq
      rw [h, borel_eq_generateFrom_Ioc]
    have hpi : IsPiSystem {S : Set ℝ≥0 | ∃ l u : ℝ≥0, l < u ∧ Set.Ioc l u = S} := by
      simpa only [Set.mem_univ, true_and, exists_prop] using
        isPiSystem_Ioc_mem (Set.univ : Set ℝ≥0) Set.univ
    refine Measurable.measure_of_isPiSystem hgen hpi ?_ ?_
    · rintro S ⟨l, u, hlu, rfl⟩
      have hval : ∀ y : ℝ, ((μ y).restrict (Set.Iic T)) (Set.Ioc l u) =
          ENNReal.ofReal (occDensity y (min u T) ω - occDensity y l ω) := by
        intro y
        rw [Measure.restrict_apply measurableSet_Ioc]
        have hset : Set.Ioc l u ∩ Set.Iic T = Set.Ioc l (min u T) := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
          constructor
          · rintro ⟨⟨hl, hu⟩, hT⟩
            exact ⟨hl, le_min hu hT⟩
          · rintro ⟨hl, hmin⟩
            exact ⟨⟨hl, hmin.trans (min_le_left _ _)⟩, hmin.trans (min_le_right _ _)⟩
        rw [hset, (Kallenberg.Internal.Compensator.pathMeasure_spec (hmono y)
          (hcont y).isRightContinuous).1 l (min u T)]
      simp_rw [hval]
      have hsub : Measurable fun y : ℝ ↦ occDensity y (min u T) ω - occDensity y l ω :=
        (continuous_occDensity_spatial hω (min u T)).measurable.sub
          (continuous_occDensity_spatial hω l).measurable
      exact ENNReal.continuous_ofReal.measurable.comp hsub
    · have hval : ∀ y : ℝ, ((μ y).restrict (Set.Iic T)) Set.univ =
          ENNReal.ofReal (occDensity y T ω) := by
        intro y
        rw [Measure.restrict_apply_univ, hIic_val T y]
      simp_rw [hval]
      exact hmeas_occ T
  refine Measure.measurable_of_measurable_coe μ fun s hs ↦ ?_
  have hloc (y : ℝ) : μ y s = ⨆ n : ℕ, (μ y).restrict (Set.Iic (n : ℝ≥0)) s := by
    have hseq : Monotone fun n : ℕ ↦ s ∩ Set.Iic (n : ℝ≥0) := by
      intro m n hmn
      exact Set.inter_subset_inter_right s (Set.Iic_subset_Iic.mpr (by exact_mod_cast hmn))
    have hunion : (⋃ n : ℕ, s ∩ Set.Iic (n : ℝ≥0)) = s := by
      rw [← Set.inter_iUnion]
      have hU : (⋃ n : ℕ, Set.Iic (n : ℝ≥0)) = Set.univ := by
        ext x
        simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
        obtain ⟨n, hn⟩ := exists_nat_ge x
        exact ⟨n, hn⟩
      rw [hU, Set.inter_univ]
    calc
      μ y s = μ y (⋃ n : ℕ, s ∩ Set.Iic (n : ℝ≥0)) := by rw [hunion]
      _ = ⨆ n : ℕ, μ y (s ∩ Set.Iic (n : ℝ≥0)) := hseq.measure_iUnion
      _ = ⨆ n : ℕ, (μ y).restrict (Set.Iic (n : ℝ≥0)) s := by
        exact iSup_congr fun n ↦
          (Measure.restrict_apply (μ := μ y) (s := Set.Iic (n : ℝ≥0)) (t := s) hs).symm
  simp_rw [hloc]
  exact Measurable.iSup fun n ↦ (Measure.measurable_coe hs).comp (hrestrict_meas (n : ℝ≥0))

/-- For a path with a continuous occupation density, the path measure of the mixture functional
tested against a measurable nonnegative function is the `ν`-mixture of the path measures of the
occupation densities. -/
theorem pathMeasure_mixFunctional (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {ω : ContinuousPath ℝ} (hω : IsOccGood ω) {φ : ℝ≥0 → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ t, φ t ∂pathMeasure (fun t ↦ mixFunctional ν t ω) =
      ∫⁻ y, ∫⁻ t, φ t ∂pathMeasure (fun t ↦ occDensity y t ω) ∂ν := by
  let μ : ℝ → Measure ℝ≥0 := fun y ↦ pathMeasure (fun t : ℝ≥0 ↦ occDensity y t ω)
  let ρ : Measure ℝ≥0 := μ ∘ₘ ν
  have hμ : Measurable μ := measurable_pathMeasure_occDensity hω
  have hμ_ae : AEMeasurable μ ν := hμ.aemeasurable
  have hmono : Monotone (fun t : ℝ≥0 ↦ mixFunctional ν t ω) :=
    fun s t hst ↦ mixFunctional_mono ν hω hst
  have hcont : Continuous (fun t : ℝ≥0 ↦ mixFunctional ν t ω) :=
    mixFunctional_continuous ν hω
  have h0 : mixFunctional ν 0 ω = 0 := mixFunctional_zero ν ω
  have hρ0 : ρ {0} = 0 := by
    rw [Measure.bind_apply (measurableSet_singleton 0) hμ_ae]
    have hzero : ∀ y : ℝ, μ y {0} = 0 := fun y ↦
      Kallenberg.Internal.StochasticCalculus.pathMeasure_singleton_zero
        (fun s t hst ↦ occDensity_mono hω y hst)
        (continuous_occDensity_time hω y).isRightContinuous
    simp [hzero]
  have hρIoc : ∀ t : ℝ≥0, ρ (Set.Ioc 0 t) =
      ENNReal.ofReal (mixFunctional ν t ω - mixFunctional ν 0 ω) := by
    intro t
    rw [Measure.bind_apply measurableSet_Ioc hμ_ae]
    have hinner : ∀ y : ℝ, μ y (Set.Ioc 0 t) = ENNReal.ofReal (occDensity y t ω) := by
      intro y
      rw [(Kallenberg.Internal.Compensator.pathMeasure_spec
        (fun s t hst ↦ occDensity_mono hω y hst)
        (continuous_occDensity_time hω y).isRightContinuous).1 0 t,
        occDensity_zero_time y ω, sub_zero]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_occDensity ν hω t)
      (Filter.Eventually.of_forall fun y ↦ occDensity_nonneg y t ω)]
    rw [h0, sub_zero]
    rfl
  have hpath_eq : pathMeasure (fun t : ℝ≥0 ↦ mixFunctional ν t ω) = ρ :=
    pathMeasure_eq_of_Ioc hmono hcont hρ0 hρIoc
  calc ∫⁻ t, φ t ∂pathMeasure (fun t ↦ mixFunctional ν t ω)
      = ∫⁻ t, φ t ∂ρ := by rw [hpath_eq]
    _ = ∫⁻ y, ∫⁻ t, φ t ∂μ y ∂ν :=
      Measure.lintegral_bind hμ_ae hφ.aemeasurable
    _ = ∫⁻ y, ∫⁻ t, φ t ∂pathMeasure (fun t ↦ occDensity y t ω) ∂ν := rfl

/-- For a path with a continuous occupation density and a measurable nonnegative function `g` on
`ℝ`, the integral of `g (ω s)` over `(0, t]` against the path measure of the mixture functional is
the integral of `g` against `ν` weighted by the occupation density at time `t`. -/
theorem lintegral_pathMeasure_mixFunctional_Ioc (ν : Measure ℝ) [IsLocallyFiniteMeasure ν]
    {ω : ContinuousPath ℝ} (hω : IsOccGood ω) {g : ℝ → ℝ≥0∞} (hg : Measurable g) (t : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 t, g (ω.1 s) ∂pathMeasure (fun s ↦ mixFunctional ν s ω) =
      ∫⁻ y, g y * ENNReal.ofReal (occDensity y t ω) ∂ν := by
  let φ : ℝ≥0 → ℝ≥0∞ := (Set.Ioc 0 t).indicator fun s ↦ g (ω.1 s)
  have hφ : Measurable φ := (hg.comp ω.2.measurable).indicator measurableSet_Ioc
  have h1 : ∫⁻ s in Set.Ioc 0 t, g (ω.1 s) ∂pathMeasure (fun s ↦ mixFunctional ν s ω) =
      ∫⁻ s, φ s ∂pathMeasure (fun s ↦ mixFunctional ν s ω) := by
    rw [lintegral_indicator measurableSet_Ioc]
  rw [h1, pathMeasure_mixFunctional ν hω hφ]
  refine lintegral_congr fun y ↦ ?_
  let μy : Measure ℝ≥0 := pathMeasure (fun s : ℝ≥0 ↦ occDensity y s ω)
  have hμy_supp : μy {s : ℝ≥0 | ω.1 s = y}ᶜ = 0 :=
    pathMeasure_occDensity_compl_eq_zero_of_isOccGood hω y
  have hae : ∀ᵐ s ∂μy, g (ω.1 s) = g y := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hμy_supp] with s hs
    have hsy : ω.1 s = y := by
      by_contra hneq
      exact hs hneq
    rw [hsy]
  have h2 : ∫⁻ s, φ s ∂μy = ∫⁻ s in Set.Ioc 0 t, g (ω.1 s) ∂μy := by
    rw [lintegral_indicator measurableSet_Ioc]
  calc
    ∫⁻ s, φ s ∂pathMeasure (fun s ↦ occDensity y s ω)
        = ∫⁻ s, φ s ∂μy := rfl
    _ = ∫⁻ s in Set.Ioc 0 t, g (ω.1 s) ∂μy := h2
    _ = ∫⁻ s in Set.Ioc 0 t, g y ∂μy :=
        setLIntegral_congr_fun_ae measurableSet_Ioc (hae.mono fun s hs _ ↦ hs)
    _ = g y * μy (Set.Ioc 0 t) := setLIntegral_const _ _
    _ = g y * ENNReal.ofReal (occDensity y t ω) := by
        congr 1
        rw [(Kallenberg.Internal.Compensator.pathMeasure_spec
          (fun s t hst ↦ occDensity_mono hω y hst)
          (continuous_occDensity_time hω y).isRightContinuous).1 0 t,
          occDensity_zero_time y ω, sub_zero]

/-- [kallenberg2021], Theorem 29.25: for every locally finite measure `ν` on `ℝ`, there is a
perfect continuous additive functional of Brownian motion whose value at time `t` is the integral of
the local time at time `t` against `ν`, almost surely under every starting point. -/
theorem exists_isPerfectAdditiveFunctional_eq_integral_localTime {Q : Kernel ℝ (ContinuousPath ℝ)}
    {L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ} (hQ : IsRealBrownianFamily Q)
    (hL : IsOccupationDensityField Q L) (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] :
    ∃ A : ℝ≥0 → ContinuousPath ℝ → ℝ,
      IsPerfectAdditiveFunctional Q (Filtration.pathRightCont Continuous) ContinuousPath.shift (fun _ ↦ ⊤) A ∧
        ∀ x, ∀ᵐ ω ∂Q x, ∀ t, A t ω = ∫ y, L y t ω ∂ν := by
  refine ⟨mixFunctional ν, isPerfectAdditiveFunctional_mixFunctional hQ ν, ?_⟩
  intro x
  filter_upwards [exists_isOccupationDensityField_and_unique hQ |>.2 L occDensity hL
    (isOccupationDensityField_occDensity hQ) x] with ω hω
  intro t
  have hint : ∫ y, occDensity y t ω ∂ν = ∫ y, L y t ω ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ (hω y t).symm)
  exact hint

end Kallenberg.Internal.LocalTime
