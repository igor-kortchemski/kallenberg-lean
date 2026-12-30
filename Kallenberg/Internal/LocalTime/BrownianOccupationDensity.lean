/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.ContinuousOccupationDensity
public import Kallenberg.Internal.LocalTime.LevelRegularLocalTimes
public import Kallenberg.Internal.LocalTime.LocalTimeLevelJumps
public import Kallenberg.Internal.LocalTime.UniformLocalTimeLevels
public import Kallenberg.Internal.LocalTime.OccupationDensityFormula
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Brownian.StrongMarkov
public import Kallenberg.Internal.BrownianCalculus.Completion
public import Kallenberg.Internal.BrownianCalculus.IndependentBrownianExtension
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.BrownianCalculus.Covariation
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Mathlib.MeasureTheory.Measure.Support

/-! # Auxiliary results: The occupation density field of real Brownian motion

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.LocalTimeMixtures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- The restrictions of Lebesgue measure on `ℝ≥0` to `(0, t]` and `[0, t]` agree. -/
private lemma restrict_Ioc_zero_eq_restrict_Iic (t : ℝ≥0) :
    lebesgueNNReal.restrict (Set.Ioc 0 t) = lebesgueNNReal.restrict (Set.Iic t) := by
  apply Measure.restrict_congr_set
  have hDnull : lebesgueNNReal (Set.Iic t \ Set.Ioc 0 t) = 0 := by
    refine measure_mono_null (t := ({0} : Set ℝ≥0)) ?_ (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)
    intro a ha
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc, Set.mem_singleton_iff] at ha ⊢
    by_contra ha0
    exact ha.2 ⟨pos_iff_ne_zero.2 ha0, ha.1⟩
  rw [Filter.EventuallyEqSet]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hDnull] with a ha
  refine propext ⟨fun h ↦ h.2, fun hia ↦ ?_⟩
  by_contra hnot
  exact ha ⟨hia, hnot⟩

/-- Brownian motion in `ℝ` has, almost surely under every starting point, a continuous occupation
density. -/
theorem ae_isOccGood {Q : Kernel ℝ (ContinuousPath ℝ)} (hQ : IsRealBrownianFamily Q) (x : ℝ) :
    ∀ᵐ ω ∂Q x, IsOccGood ω := by
  classical
  let ν : Measure (ContinuousPath ℝ) := Q x
  have : IsProbabilityMeasure ν :=
    (hQ x).isGaussianProcess.isProbabilityMeasure
  let B : ℝ≥0 → ContinuousPath ℝ → ℝ := fun t ω ↦ ω.1 t - x
  have hBm : ∀ t : ℝ≥0, Measurable (B t) := fun t ↦
    ((measurable_pi_apply t).comp measurable_subtype_coe).sub measurable_const
  have hB_indep : HasIndepFutureIncrements B (Filtration.induced B hBm) ν :=
    Kallenberg.hasIndepFutureIncrements_induced_real hBm (hQ x)
  let 𝓖 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace (ContinuousPath ℝ) ν)) :=
    (Filtration.induced B hBm).augmentation ν
  have : IsProbabilityMeasure ν.completion :=
    ⟨by change ν Set.univ = 1; exact measure_univ⟩
  have : 𝓖.IsRightContinuous :=
    (Kallenberg.Internal.Martingale.augmentation_isLeast (Filtration.induced B hBm) ν).1.1
  have h𝓖_complete : 𝓖.IsCompleteFor ν.completion :=
    (Kallenberg.Internal.Martingale.augmentation_isLeast (Filtration.induced B hBm) ν).1.2.1
  have hB_aug : HasIndepFutureIncrements B 𝓖 ν.completion :=
    Kallenberg.Internal.BrownianCalculus.hasIndepFutureIncrements_augmentation (hQ x).cont hB_indep
  have hQx : IsBrownianReal B ν.completion := Kallenberg.Internal.BrownianCalculus.isBrownianReal_completion (hQ x)
  have hB_cov := Kallenberg.isCovariation_brownian (P := ν.completion) (𝓕 := 𝓖) (B := B) hQx hB_aug
  have hBdec : IsContinuousSemimartingaleDecomposition 𝓖 ν.completion B B (fun _ _ ↦ (0 : ℝ)) :=
    Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hB_cov.1
  have hB_covSM : IsSemimartingaleCovariation 𝓖 ν.completion B B (fun t _ ↦ (t : ℝ)) :=
    ⟨B, fun _ _ ↦ (0 : ℝ), B, fun _ _ ↦ (0 : ℝ), hBdec, hBdec, hB_cov.2⟩
  have hBsm : IsContinuousSemimartingale 𝓖 ν.completion B := ⟨B, fun _ _ ↦ (0 : ℝ), hBdec⟩
  obtain ⟨Λ, hΛ⟩ := exists_isSemimartingaleLocalTimeField h𝓖_complete hBsm
  have hcont : ∀ᵐ ω ∂ν.completion, Continuous fun p : ℝ × ℝ≥0 ↦ Λ p.1 p.2 ω :=
    ae_continuous_uncurry_of_isSemimartingaleLocalTimeField h𝓖_complete hB_cov.1 hΛ
  have hlevel : ∀ᵐ ω ∂ν.completion,
      (∀ a : ℝ, Λ a 0 ω = 0 ∧ Monotone (fun t ↦ Λ a t ω) ∧
        Continuous (fun t ↦ Λ a t ω) ∧ pathMeasure (fun t ↦ Λ a t ω) {t | B t ω = a}ᶜ = 0) ∧
        ∀ t : ℝ≥0, HasCompactSupport fun a ↦ Λ a t ω :=
    ae_monotone_continuous_hasCompactSupport_of_isSemimartingaleLocalTimeField h𝓖_complete hΛ
  have hocc : ∀ᵐ ω ∂ν.completion, ∀ t : ℝ≥0,
      clockOccupationMeasure B (fun t _ ↦ (t : ℝ)) t ω ≪ volume ∧
        clockOccupationMeasure B (fun t _ ↦ (t : ℝ)) t ω =
          volume.withDensity fun y ↦ ENNReal.ofReal (Λ y t ω) :=
    ae_clockOccupationMeasure_eq_withDensity_of_isSemimartingaleLocalTimeField h𝓖_complete hΛ hB_covSM
  filter_upwards [hcont, hlevel, hocc] with ω hω_cont hω_level hω_occ
  have hnonneg : ∀ y t, 0 ≤ Λ y t ω := by
    intro y t
    have hy := hω_level.1 y
    simpa [hy.1] using hy.2.1 (zero_le : (0 : ℝ≥0) ≤ t)
  have hocc_eq : ∀ t : ℝ≥0, occ (translatePath (-x) ω) t =
      volume.withDensity fun y ↦ ENNReal.ofReal (Λ y t ω) := by
    intro t
    have hmaps : (fun s : ℝ≥0 ↦ B s ω) = (translatePath (-x) ω).1 := by
      funext s
      dsimp only [B, translatePath]
      ring
    have hclock : clockOccupationMeasure B (fun s _ ↦ (s : ℝ)) t ω =
        occ (translatePath (-x) ω) t := by
      unfold clockOccupationMeasure occ
      rw [Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal, hmaps,
        restrict_Ioc_zero_eq_restrict_Iic]
    rw [← hclock]
    exact (hω_occ t).2
  have hgood : IsOccGood (translatePath (-x) ω) :=
    ⟨fun y t ↦ Λ y t ω, hω_cont, hnonneg, hocc_eq⟩
  exact (isOccGood_translatePath_iff (-x) ω).1 hgood

/-- Translation and reflection invariance of Lebesgue measure on `ℝ`, in the form
`∫⁻ x, f (y - x) dx = ∫⁻ z, f z dz`. -/
private lemma lintegral_sub_left_volume (y : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, f (y - x) ∂volume = ∫⁻ z : ℝ, f z ∂volume := by
  calc
    ∫⁻ x : ℝ, f (y - x) ∂volume = ∫⁻ x : ℝ, f (y + (-x)) ∂volume := by
      simp only [sub_eq_add_neg]
    _ = ∫⁻ x : ℝ, (fun z : ℝ ↦ f (y + z)) (-x) ∂volume := rfl
    _ = ∫⁻ x : ℝ, (fun z : ℝ ↦ f (y + z)) x ∂volume :=
      lintegral_neg_eq_self (μ := volume) (f := fun z : ℝ ↦ f (y + z))
    _ = ∫⁻ z : ℝ, f z ∂volume := by
      simpa only using lintegral_add_left_eq_self (μ := volume) (f := f) y

/-- The occupation density of Brownian motion in `ℝ` integrates to `1` against Lebesgue measure
in the starting point. -/
theorem lintegral_lintegral_occDensity {Q : Kernel ℝ (ContinuousPath ℝ)} (hQ : IsRealBrownianFamily Q)
    (y : ℝ) : ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (occDensity y 1 ω) ∂Q x = 1 := by
  classical
  let hT := isTranslationFamily_of_isRealBrownianFamily hQ
  have : IsProbabilityMeasure (Q 0) := (hQ 0).isGaussianProcess.isProbabilityMeasure
  have hinner (x : ℝ) : ∫⁻ ω, ENNReal.ofReal (occDensity y 1 ω) ∂Q x =
      ∫⁻ ω, ENNReal.ofReal (occDensity (y - x) 1 ω) ∂Q 0 := by
    have hξ : Measurable fun ω : ContinuousPath ℝ ↦ ENNReal.ofReal (occDensity y 1 ω) := by
      let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath ℝ)) :=
        Filtration.pathRightCont (S := ℝ) Continuous
      have h0 : Measurable fun ω : ContinuousPath ℝ ↦ occDensity y 1 ω :=
        Measurable.mono (adapted_occDensity y 1) (𝓕.le 1) le_rfl
      exact ENNReal.continuous_ofReal.measurable.comp h0
    calc
      ∫⁻ ω, ENNReal.ofReal (occDensity y 1 ω) ∂Q x
          = ∫⁻ ω, ENNReal.ofReal (occDensity y 1 (translatePath x ω)) ∂Q 0 :=
            hT.lintegral_eq x hξ
      _ = ∫⁻ ω, ENNReal.ofReal (occDensity (y - x) 1 ω) ∂Q 0 := by
            refine lintegral_congr fun ω ↦ ?_
            rw [occDensity_translatePath]
  rw [lintegral_congr hinner]
  have hmeas : Measurable fun p : ℝ × ContinuousPath ℝ ↦ ENNReal.ofReal (occDensity (y - p.1) 1 p.2) := by
    let mR : MeasurableSpace ℝ := inferInstance
    let mC : MeasurableSpace (ContinuousPath ℝ) := inferInstance
    let mP : MeasurableSpace (ℝ × ContinuousPath ℝ) := mR.prod mC
    have hfst : @Measurable (ℝ × ContinuousPath ℝ) ℝ mP mR Prod.fst :=
      @measurable_fst ℝ (ContinuousPath ℝ) mR mC
    have hconst : @Measurable (ℝ × ContinuousPath ℝ) ℝ mP mR (fun _ => y) := measurable_const
    have h1 : @Measurable (ℝ × ContinuousPath ℝ) ℝ mP mR (fun p => y - p.1) :=
      Measurable.sub hconst hfst
    have h2 : @Measurable (ℝ × ContinuousPath ℝ) (ContinuousPath ℝ) mP mC
        (fun p : ℝ × ContinuousPath ℝ => p.2) :=
      @measurable_snd ℝ (ContinuousPath ℝ) mR mC
    have hmap : @Measurable (ℝ × ContinuousPath ℝ) (ℝ × ContinuousPath ℝ) mP mP
        (fun p : ℝ × ContinuousPath ℝ ↦ (y - p.1, p.2)) :=
      @Measurable.prodMk (ℝ × ContinuousPath ℝ) mP ℝ (ContinuousPath ℝ) mR mC
        (fun p => y - p.1) (fun p => p.2) h1 h2
    have hbase : @Measurable (ℝ × ContinuousPath ℝ) ℝ mP mR
        (fun p : ℝ × ContinuousPath ℝ ↦ occDensity (y - p.1) 1 p.2) :=
      @Measurable.comp (ℝ × ContinuousPath ℝ) (ℝ × ContinuousPath ℝ) ℝ mP mP mR
        (fun q : ℝ × ContinuousPath ℝ ↦ occDensity q.1 1 q.2)
        (fun p : ℝ × ContinuousPath ℝ ↦ (y - p.1, p.2))
        (measurable_occDensity_prod_univ 1) hmap
    have hof : @Measurable ℝ ℝ≥0∞ mR inferInstance (fun x : ℝ ↦ ENNReal.ofReal x) :=
      ENNReal.continuous_ofReal.measurable
    have hfin : @Measurable (ℝ × ContinuousPath ℝ) ℝ≥0∞ mP inferInstance
        (fun p : ℝ × ContinuousPath ℝ ↦ ENNReal.ofReal (occDensity (y - p.1) 1 p.2)) :=
      @Measurable.comp (ℝ × ContinuousPath ℝ) ℝ ℝ≥0∞ mP mR inferInstance
        (fun x : ℝ ↦ ENNReal.ofReal x)
        (fun p : ℝ × ContinuousPath ℝ ↦ occDensity (y - p.1) 1 p.2) hof hbase
    exact hfin
  rw [lintegral_lintegral_swap (μ := volume) (ν := Q 0)
    (f := fun x ω ↦ ENNReal.ofReal (occDensity (y - x) 1 ω)) hmeas.aemeasurable]
  rw [lintegral_congr fun ω ↦ lintegral_sub_left_volume y (fun z ↦ ENNReal.ofReal (occDensity z 1 ω))]
  have hinner_occ : ∀ᵐ ω ∂Q 0, ∫⁻ z, ENNReal.ofReal (occDensity z 1 ω) ∂volume = 1 := by
    filter_upwards [ae_isOccGood hQ 0] with ω hω
    have hocc1 : occ ω 1 = volume.withDensity (fun z ↦ ENNReal.ofReal (occDensity z 1 ω)) :=
      ((isOccGood_iff ω).1 hω).2.2 1
    calc
      ∫⁻ z, ENNReal.ofReal (occDensity z 1 ω) ∂volume
          = (volume.withDensity fun z ↦ ENNReal.ofReal (occDensity z 1 ω)) Set.univ := by
              rw [withDensity_apply _ MeasurableSet.univ]
              simp
      _ = occ ω 1 Set.univ := by rw [← hocc1]
      _ = 1 := by
              rw [occ, Measure.map_apply ω.2.measurable MeasurableSet.univ, Set.preimage_univ,
                Measure.restrict_apply_univ, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic 1]
              norm_num
  calc
    ∫⁻ ω, (∫⁻ z, ENNReal.ofReal (occDensity z 1 ω) ∂volume) ∂Q 0
        = ∫⁻ ω, (1 : ℝ≥0∞) ∂Q 0 := lintegral_congr_ae hinner_occ
    _ = 1 := by simp

/-- The canonical occupation density of a path is an occupation density field of Brownian motion. -/
private lemma isOccupationDensityField_occDensity {Q : Kernel ℝ (ContinuousPath ℝ)}
    (hQ : IsRealBrownianFamily Q) : IsOccupationDensityField Q occDensity where
  ae_nonneg := fun x ↦ (ae_isOccGood hQ x).mono fun ω _ y t ↦ occDensity_nonneg y t ω
  ae_continuous := fun x ↦ (ae_isOccGood hQ x).mono fun ω hω ↦ continuous_occDensity_uncurry (ω := ω) hω
  ae_map_eq_withDensity := fun x ↦ (ae_isOccGood hQ x).mono fun ω hω t ↦
    ((isOccGood_iff ω).1 hω).2.2 t

/-- For every level, the canonical occupation density of Brownian motion is a local time at that
level in the sense of additive functionals. -/
private lemma isAdditiveLocalTime_occDensity {Q : Kernel ℝ (ContinuousPath ℝ)}
    (hQ : IsRealBrownianFamily Q) (y : ℝ) :
    IsAdditiveLocalTime Q (Filtration.pathRightCont Continuous) ContinuousPath.shift (fun _ ↦ ⊤)
      (fun t ω ↦ ω.1 t) y (fun t ω ↦ occDensity y t ω) := by
  refine ⟨?_, ?_, ?_⟩
  · refine
      { adapted := adapted_occDensity y
        ae_zero := fun _ ↦ Filter.Eventually.of_forall fun ω ↦ occDensity_zero_time y ω
        ae_monotone := fun x ↦ (ae_isOccGood hQ x).mono fun ω hω s t hst ↦ occDensity_mono hω y hst
        ae_continuous := fun x ↦ (ae_isOccGood hQ x).mono fun ω hω ↦ continuous_occDensity_time hω y
        ae_eq_of_lifetime_le := fun _ ↦ Filter.Eventually.of_forall fun _ s _ h _ ↦
          (WithTop.not_top_le_coe s h).elim
        ae_add := fun x s ↦ (ae_isOccGood hQ x).mono fun ω hω t _ ↦ occDensity_add hω y s t
        ae_forall_add := fun x ↦ (ae_isOccGood hQ x).mono fun ω hω s t _ ↦ occDensity_add hω y s t }
  · intro x
    filter_upwards [ae_isOccGood hQ x] with ω hω
    have hclosed : IsClosed {t : ℝ≥0 | ω.1 t = y} := isClosed_eq ω.2 continuous_const
    have hcomp := pathMeasure_occDensity_compl_eq_zero_of_isOccGood hω y
    exact (Measure.support_subset_of_isClosed hclosed hcomp).trans subset_closure
  · intro hzero
    have h := lintegral_lintegral_occDensity hQ y
    have hzero' : ∫⁻ x, ∫⁻ ω, ENNReal.ofReal (occDensity y 1 ω) ∂Q x = 0 := by
      have hinner : ∀ x, ∫⁻ ω, ENNReal.ofReal (occDensity y 1 ω) ∂Q x = 0 := by
        intro x
        have hx : (fun ω : ContinuousPath ℝ ↦ ENNReal.ofReal (occDensity y 1 ω)) =ᵐ[Q x] 0 := by
          filter_upwards [hzero x] with ω hω
          rw [hω 1]
          simp
        rw [lintegral_congr_ae hx]
        simp
      simp [hinner]
    rw [hzero'] at h
    exact zero_ne_one h

/-- Two occupation density fields of Brownian motion are almost surely equal, for all levels and
times together. -/
private lemma ae_forall_eq_of_isOccupationDensityField {Q : Kernel ℝ (ContinuousPath ℝ)}
    {L L' : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ}
    (hL : IsOccupationDensityField Q L) (hL' : IsOccupationDensityField Q L') (x : ℝ) :
    ∀ᵐ ω ∂Q x, ∀ y t, L y t ω = L' y t ω := by
  filter_upwards [hL.ae_nonneg x, hL.ae_continuous x, hL.ae_map_eq_withDensity x,
    hL'.ae_nonneg x, hL'.ae_continuous x, hL'.ae_map_eq_withDensity x]
    with ω hLn hLc hLm hL'n hL'c hL'm
  have heq : (fun y t ↦ L y t ω) = fun y t ↦ L' y t ω :=
    eq_of_isOccGood hLc hLn hLm hL'c hL'n hL'm
  intro y t
  exact congrFun (congrFun heq y) t

/-- Brownian motion in `ℝ` has an occupation density field whose local times at every level are
additive local times; two occupation density fields are almost surely equal for all levels and
times together. -/
theorem exists_isOccupationDensityField_and_unique {Q : Kernel ℝ (ContinuousPath ℝ)}
    (hQ : IsRealBrownianFamily Q) :
    (∃ L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ, IsOccupationDensityField Q L ∧
      ∀ y, IsAdditiveLocalTime Q (Filtration.pathRightCont Continuous) ContinuousPath.shift (fun _ ↦ ⊤) (fun t ω ↦ ω.1 t) y (L y)) ∧
      ∀ L L' : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ, IsOccupationDensityField Q L → IsOccupationDensityField Q L' →
        ∀ x, ∀ᵐ ω ∂Q x, ∀ y t, L y t ω = L' y t ω := by
  refine ⟨⟨occDensity, isOccupationDensityField_occDensity hQ,
    fun y ↦ isAdditiveLocalTime_occDensity hQ y⟩, ?_⟩
  intro L L' hL hL' x
  exact ae_forall_eq_of_isOccupationDensityField hL hL' x

end Kallenberg.Internal.LocalTime
