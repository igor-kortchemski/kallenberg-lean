/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Kallenberg.Internal.LocalTime.ContinuousOccupationDensity
public import Kallenberg.Internal.LocalTime.BrownianOccupationDensity
public import Kallenberg.Internal.LocalTime.LocalTimeMixtureFunctionals
public import Kallenberg.Internal.LocalTime.MixtureRevuzMeasure
public import Kallenberg.Internal.LocalTime.WeightedAdditiveFunctional
public import Kallenberg.Internal.LocalTime.RevuzMeasureUniqueness
public import Kallenberg.Internal.LocalTime.PotentialRevuzDuality
public import Kallenberg.Internal.LocalTime.RevuzMeasureSigmaFiniteness
public import Kallenberg.Internal.LocalTime.ProgressiveAdditiveVersions
public import Kallenberg.Compensator.PredictableTimes

/-! # Auxiliary results

[kallenberg2021], 29.25: continuous additive functionals are mixtures of local times.

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.LocalTimeMixtures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

/-- The canonical occupation density is an occupation density field of Brownian motion in `ℝ`. -/
private lemma isOccupationDensityField_occDensity {Q : Kernel ℝ (ContinuousPath ℝ)}
    (hQ : IsRealBrownianFamily Q) : IsOccupationDensityField Q occDensity where
  ae_nonneg := fun x ↦ (ae_isOccGood hQ x).mono fun ω _ y t ↦ occDensity_nonneg y t ω
  ae_continuous := fun x ↦ (ae_isOccGood hQ x).mono fun ω hω ↦ continuous_occDensity_uncurry (ω := ω) hω
  ae_map_eq_withDensity := fun x ↦ (ae_isOccGood hQ x).mono fun ω hω t ↦
    ((isOccGood_iff ω).1 hω).2.2 t

/-- For an occupation density field `L` and a locally finite measure `ν`, the mixture functional is
almost surely, under every starting point, the integral of `L` against `ν` for all times. -/
private lemma ae_forall_eq_mixFunctional_of_isOccupationDensityField
    {Q : Kernel ℝ (ContinuousPath ℝ)} {L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ}
    (hQ : IsRealBrownianFamily Q) (hL : IsOccupationDensityField Q L)
    (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] (x : ℝ) :
    ∀ᵐ ω ∂Q x, ∀ t, mixFunctional ν t ω = ∫ y, L y t ω ∂ν := by
  have hLocc : IsOccupationDensityField Q occDensity := isOccupationDensityField_occDensity hQ
  filter_upwards [(exists_isOccupationDensityField_and_unique hQ).2 L occDensity hL hLocc x] with ω hω
  intro t
  exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ (hω y t).symm)

/-- If a process is almost surely equal to the integral of an occupation density field against a
locally finite measure, then it is indistinguishable from the corresponding mixture functional. -/
private lemma ae_forall_indistinguishable_mixFunctional_of_eq_integral_localTime
    {Q : Kernel ℝ (ContinuousPath ℝ)} {L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ}
    (hQ : IsRealBrownianFamily Q) (hL : IsOccupationDensityField Q L)
    (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] {A : ℝ≥0 → ContinuousPath ℝ → ℝ}
    (hA : ∀ x, ∀ᵐ ω ∂Q x, ∀ t, A t ω = ∫ y, L y t ω ∂ν) :
    ∀ x, Indistinguishable (Q x) A (mixFunctional ν) := by
  intro x
  filter_upwards [hA x, ae_forall_eq_mixFunctional_of_isOccupationDensityField hQ hL ν x] with ω hAω hmix
  intro t
  rw [hAω t, hmix t]

set_option linter.style.haveILetI false in
/-- A continuous additive functional of Brownian motion in `ℝ` is almost surely equal, for all
times together, to the mixture functional of a locally finite measure on `ℝ`. -/
theorem exists_locallyFinite_ae_eq_mixFunctional_of_isContinuousPathAdditiveFunctional
    {Q : Kernel ℝ (ContinuousPath ℝ)} (hQ : IsRealBrownianFamily Q)
    {A : ℝ≥0 → ContinuousPath ℝ → ℝ} (hA : IsContinuousPathAdditiveFunctional Q A) :
    ∃ ν : Measure ℝ, IsLocallyFiniteMeasure ν ∧ ∀ x, ∀ᵐ ω ∂Q x, ∀ t, A t ω = mixFunctional ν t ω := by
  classical
  let hT : IsTranslationFamily Q := isTranslationFamily_of_isRealBrownianFamily hQ
  let ν₀ : Measure ℝ := revuzMeasure volume Q (fun t ω ↦ ω.1 t) A
  have hν₀sigma : SigmaFinite ν₀ := sigmaFinite_revuzMeasure_real hQ hA
  obtain ⟨g₀, hg₀pos, hg₀meas, hg₀int⟩ := exists_pos_lintegral_lt_of_sigmaFinite ν₀ one_ne_zero
  let g : ℝ → ℝ≥0 := fun y ↦ min (g₀ y) 1
  have hgpos : ∀ y, 0 < g y := fun y ↦ lt_min (hg₀pos y) one_pos
  have hgle : ∀ y, g y ≤ 1 := fun y ↦ min_le_right _ _
  have hgmeas : Measurable g := hg₀meas.min measurable_const
  have hgint : ∫⁻ y, (g y : ℝ≥0∞) ∂ν₀ < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun y ↦ ?_) (lt_trans hg₀int ENNReal.one_lt_top)
    exact ENNReal.coe_le_coe.2 (min_le_left _ _)
  let ν : Measure ℝ := ν₀.withDensity fun y ↦ (g y : ℝ≥0∞)
  have hνfin : IsFiniteMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hgint⟩
  letI nodeIsFiniteMeasureν : IsFiniteMeasure ν := hνfin
  letI nodeIsLocallyFiniteMeasureν : IsLocallyFiniteMeasure ν := hνfin.toIsLocallyFiniteMeasure
  obtain ⟨B, hBcaf, hBpath, hBrev⟩ := exists_weighted hT hA hgmeas ⟨1, hgle⟩
  let M : ℝ≥0 → ContinuousPath ℝ → ℝ := mixFunctional ν
  have hMcaf : IsContinuousPathAdditiveFunctional Q M :=
    isContinuousPathAdditiveFunctional_mixFunctional hQ ν
  have hBrevν : revuzMeasure volume Q (fun t ω ↦ ω.1 t) B = ν := by
    rw [hBrev volume]
  have hMrevν : revuzMeasure volume Q (fun t ω ↦ ω.1 t) M = ν :=
    revuzMeasure_mixFunctional hQ ν
  have hBM : ∀ x, Indistinguishable (Q x) B M := by
    refine (forall_indistinguishable_iff_revuzMeasure_eq_of_isTranslationFamily
      (μ := volume) hT (map_neg_eval_eq_of_isRealBrownianFamily hQ)
      (fun x _ hh ↦ map_eval_absolutelyContinuous_volume_real hQ x hh) hBcaf hMcaf).2 ?_
    rw [hBrevν, hMrevν]
  have hlin_ae : ∀ x, ∀ᵐ ω ∂Q x,
      IsOccGood ω ∧ ∀ t, ENNReal.ofReal (A t ω) =
        ∫⁻ y, ENNReal.ofReal (occDensity y t ω) ∂ν₀ := by
    intro x
    filter_upwards [ae_isOccGood hQ x, hBM x, hBpath x,
      hA.ae_zero x, hA.ae_monotone x, hA.ae_continuous x] with ω hgood hBMω hpathω hA0 hAmono hAcont
    have hk_meas : Measurable fun s : ℝ≥0 ↦ (g (ω.1 s) : ℝ≥0∞) :=
      (hgmeas.comp ω.2.measurable).coe_nnreal_ennreal
    have hk_ne_zero : ∀ᵐ s ∂(pathMeasure fun t ↦ A t ω), (fun s : ℝ≥0 ↦ (g (ω.1 s) : ℝ≥0∞)) s ≠ 0 :=
      Filter.Eventually.of_forall fun s ↦ ENNReal.coe_ne_zero.2 (hgpos (ω.1 s)).ne'
    have hk_ne_top : ∀ᵐ s ∂(pathMeasure fun t ↦ A t ω), (fun s : ℝ≥0 ↦ (g (ω.1 s) : ℝ≥0∞)) s ≠ ∞ :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.coe_ne_top
    have hpathA_eq : pathMeasure (fun t ↦ A t ω) =
        (pathMeasure fun t ↦ M t ω).withDensity fun s ↦ ((g (ω.1 s) : ℝ≥0∞)⁻¹) := by
      calc
        pathMeasure (fun t ↦ A t ω)
            = ((pathMeasure fun t ↦ A t ω).withDensity fun s ↦ (g (ω.1 s) : ℝ≥0∞)).withDensity
                fun s ↦ ((g (ω.1 s) : ℝ≥0∞)⁻¹) :=
              (withDensity_inv_same hk_meas hk_ne_zero hk_ne_top).symm
        _ = (pathMeasure fun t ↦ B t ω).withDensity fun s ↦ ((g (ω.1 s) : ℝ≥0∞)⁻¹) := by
              rw [hpathω]
        _ = (pathMeasure fun t ↦ M t ω).withDensity fun s ↦ ((g (ω.1 s) : ℝ≥0∞)⁻¹) := by
              rw [show (fun t ↦ B t ω) = fun t ↦ M t ω from funext hBMω]
    have hgi_meas : Measurable fun y : ℝ ↦ ((g y : ℝ≥0∞)⁻¹) :=
      (hgmeas.coe_nnreal_ennreal).fun_inv
    have hgood_meas : ∀ t : ℝ≥0, Measurable fun y : ℝ ↦ ENNReal.ofReal (occDensity y t ω) := fun t ↦
      ENNReal.continuous_ofReal.measurable.comp (continuous_occDensity_spatial hgood t).measurable
    refine ⟨hgood, fun t ↦ ?_⟩
    calc
      ENNReal.ofReal (A t ω)
          = pathMeasure (fun t ↦ A t ω) (Set.Ioc 0 t) := by
              rw [(Kallenberg.Internal.Compensator.pathMeasure_spec hAmono hAcont.isRightContinuous).1 0 t,
                hA0, sub_zero]
      _ = ∫⁻ s in Set.Ioc 0 t, (fun s : ℝ≥0 ↦ ((g (ω.1 s) : ℝ≥0∞)⁻¹)) s ∂
            (pathMeasure fun t ↦ M t ω) := by
              rw [hpathA_eq, withDensity_apply _ measurableSet_Ioc]
      _ = ∫⁻ y, ((g y : ℝ≥0∞)⁻¹) * ENNReal.ofReal (occDensity y t ω) ∂ν :=
            lintegral_pathMeasure_mixFunctional_Ioc ν hgood hgi_meas t
      _ = ∫⁻ y, (g y : ℝ≥0∞) * (((g y : ℝ≥0∞)⁻¹) * ENNReal.ofReal (occDensity y t ω)) ∂ν₀ := by
            exact lintegral_withDensity_eq_lintegral_mul ν₀ hgmeas.coe_nnreal_ennreal
              (hgi_meas.mul (hgood_meas t))
      _ = ∫⁻ y, ENNReal.ofReal (occDensity y t ω) ∂ν₀ := by
            refine lintegral_congr fun y ↦ ?_
            rw [← mul_assoc, ENNReal.mul_inv_cancel
              (ENNReal.coe_ne_zero.2 (hgpos y).ne') ENNReal.coe_ne_top, one_mul]
  have hA_mix_ae : ∀ x, ∀ᵐ ω ∂Q x, ∀ t, A t ω = mixFunctional ν₀ t ω := by
    intro x
    filter_upwards [hlin_ae x, hA.ae_zero x, hA.ae_monotone x] with ω hω hA0 hAmono
    intro t
    have hnonneg : 0 ≤ A t ω := by
      have hle : A 0 ω ≤ A t ω := hAmono (zero_le : (0 : ℝ≥0) ≤ t)
      simpa [hA0] using hle
    have hreal : A t ω = (∫⁻ y, ENNReal.ofReal (occDensity y t ω) ∂ν₀).toReal := by
      calc
        A t ω = (ENNReal.ofReal (A t ω)).toReal := (ENNReal.toReal_ofReal hnonneg).symm
        _ = (∫⁻ y, ENNReal.ofReal (occDensity y t ω) ∂ν₀).toReal := by rw [hω.2 t]
    rw [hreal]
    change (∫⁻ y, ENNReal.ofReal (occDensity y t ω) ∂ν₀).toReal =
      ∫ y, occDensity y t ω ∂ν₀
    exact (integral_eq_lintegral_of_nonneg_ae (μ := ν₀)
      (Filter.Eventually.of_forall fun y ↦ occDensity_nonneg y t ω)
      (continuous_occDensity_spatial hω.1 t).aestronglyMeasurable).symm
  have hloc : IsLocallyFiniteMeasure ν₀ := by
    refine ⟨fun a ↦ ?_⟩
    have hla := lintegral_lintegral_occDensity hQ a
    have hex : ∃ x : ℝ, 0 < ∫⁻ ω, ENNReal.ofReal (occDensity a 1 ω) ∂Q x := by
      by_contra hnot
      have hzero : ∀ x : ℝ, ∫⁻ ω, ENNReal.ofReal (occDensity a 1 ω) ∂Q x = 0 := by
        intro x
        exact le_antisymm (le_of_not_gt fun hx ↦ hnot ⟨x, hx⟩) zero_le
      have : (∫⁻ x : ℝ, ∫⁻ ω, ENNReal.ofReal (occDensity a 1 ω) ∂Q x) = 0 := by
        simp [hzero]
      rw [this] at hla
      exact zero_ne_one hla
    obtain ⟨x, hxpos⟩ := hex
    have hfmeas : Measurable fun ω : ContinuousPath ℝ ↦ ENNReal.ofReal (occDensity a 1 ω) := by
      let 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ContinuousPath ℝ)) :=
        Filtration.pathRightCont (S := ℝ) Continuous
      have h0 : Measurable fun ω : ContinuousPath ℝ ↦ occDensity a 1 ω :=
        Measurable.mono (adapted_occDensity a 1) (𝓕.le 1) le_rfl
      exact ENNReal.continuous_ofReal.measurable.comp h0
    have hsupport : Function.support (fun ω : ContinuousPath ℝ ↦ ENNReal.ofReal (occDensity a 1 ω)) =
        {ω | 0 < occDensity a 1 ω} := by
      ext ω
      simp [Function.mem_support]
    have hsetpos : 0 < Q x {ω : ContinuousPath ℝ | 0 < occDensity a 1 ω} := by
      rw [← hsupport]
      exact (lintegral_pos_iff_support hfmeas).1 hxpos
    let Good : ContinuousPath ℝ → Prop := fun ω ↦ IsOccGood ω ∧
      ENNReal.ofReal (A 1 ω) = ∫⁻ y, ENNReal.ofReal (occDensity y 1 ω) ∂ν₀
    have hgood_ae : ∀ᵐ ω ∂Q x, Good ω := by
      filter_upwards [ae_isOccGood hQ x, (hlin_ae x).mono fun ω hω ↦ hω.2 1] with ω h1 h2
      exact ⟨h1, h2⟩
    have hPzero : Q x {ω : ContinuousPath ℝ | ¬ Good ω} = 0 := ae_iff.1 hgood_ae
    have hPconull : Q x ({ω : ContinuousPath ℝ | Good ω})ᶜ = 0 := hPzero
    have hpos_inter : 0 < Q x ({ω : ContinuousPath ℝ | 0 < occDensity a 1 ω} ∩
        {ω : ContinuousPath ℝ | Good ω}) := by
      rw [measure_inter_conull (μ := Q x) hPconull]
      exact hsetpos
    obtain ⟨ω, hωin⟩ := nonempty_of_measure_ne_zero hpos_inter.ne'
    have hoccpos : 0 < occDensity a 1 ω := hωin.1
    have hgood : IsOccGood ω := hωin.2.1
    have hlin1ω : ENNReal.ofReal (A 1 ω) =
        ∫⁻ y, ENNReal.ofReal (occDensity y 1 ω) ∂ν₀ := hωin.2.2
    let V : Set ℝ := {y : ℝ | occDensity a 1 ω / 2 < occDensity y 1 ω}
    have hcont_spatial : Continuous fun y : ℝ ↦ occDensity y 1 ω := continuous_occDensity_spatial hgood 1
    have hVopen : IsOpen V := isOpen_lt continuous_const hcont_spatial
    have haV : a ∈ V := by
      change occDensity a 1 ω / 2 < occDensity a 1 ω
      linarith [hoccpos]
    have hVmeas : MeasurableSet V := hVopen.measurableSet
    have hmono : ∫⁻ y in V, ENNReal.ofReal (occDensity a 1 ω / 2) ∂ν₀ ≤
        ∫⁻ y in V, ENNReal.ofReal (occDensity y 1 ω) ∂ν₀ := by
      refine setLIntegral_mono' hVmeas ?_
      intro y hy
      exact ENNReal.ofReal_le_ofReal (le_of_lt hy)
    have hle : ENNReal.ofReal (occDensity a 1 ω / 2) * ν₀ V ≤ ENNReal.ofReal (A 1 ω) := by
      calc
        ENNReal.ofReal (occDensity a 1 ω / 2) * ν₀ V
            = ∫⁻ y in V, ENNReal.ofReal (occDensity a 1 ω / 2) ∂ν₀ := by
                rw [setLIntegral_const]
        _ ≤ ∫⁻ y in V, ENNReal.ofReal (occDensity y 1 ω) ∂ν₀ := hmono
        _ ≤ ∫⁻ y, ENNReal.ofReal (occDensity y 1 ω) ∂ν₀ := setLIntegral_le_lintegral V _
        _ = ENNReal.ofReal (A 1 ω) := hlin1ω.symm
    have hεpos : 0 < ENNReal.ofReal (occDensity a 1 ω / 2) :=
      ENNReal.ofReal_pos.2 (by linarith [hoccpos])
    have hVfin : ν₀ V < ∞ := by
      have hlt : ENNReal.ofReal (occDensity a 1 ω / 2) * ν₀ V < ∞ :=
        lt_of_le_of_lt hle ENNReal.ofReal_lt_top
      rcases ENNReal.mul_lt_top_iff.1 hlt with h | h | h
      · exact h.2
      · exact (hεpos.ne' h).elim
      · rw [h]
        exact ENNReal.zero_lt_top
    exact ⟨V, hVopen.mem_nhds haV, hVfin⟩
  exact ⟨ν₀, hloc, hA_mix_ae⟩

set_option linter.style.haveILetI false in
/-- [kallenberg2021], Theorem 29.25, formula (16), for the process `A` itself, under progressive
measurability. -/
theorem isContinuousPathAdditiveFunctional_iff_exists_eq_integral_localTime
    {Q : Kernel ℝ (ContinuousPath ℝ)} {L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ}
    (hQ : IsRealBrownianFamily Q) (hL : IsOccupationDensityField Q L)
    {A : ℝ≥0 → ContinuousPath ℝ → ℝ} (hA : IsProgressive (Filtration.pathRightCont Continuous) A) :
    IsContinuousPathAdditiveFunctional Q A ↔
      ∃ ν : Measure ℝ, IsLocallyFiniteMeasure ν ∧ ∀ x, ∀ᵐ ω ∂Q x, ∀ t, A t ω = ∫ y, L y t ω ∂ν := by
  constructor
  · intro hAca
    have hmain := exists_locallyFinite_ae_eq_mixFunctional_of_isContinuousPathAdditiveFunctional hQ hAca
    obtain ⟨ν, hνloc, hAmix⟩ := hmain
    refine ⟨ν, hνloc, fun x ↦ ?_⟩
    filter_upwards [hAmix x,
      ae_forall_eq_mixFunctional_of_isOccupationDensityField hQ hL ν x] with ω h1 h2
    intro t
    rw [h1 t, h2 t]
  · rintro ⟨ν, hνloc, hAint⟩
    letI nodeIsLocallyFiniteMeasureν : IsLocallyFiniteMeasure ν := hνloc
    have hT : IsTranslationFamily Q := isTranslationFamily_of_isRealBrownianFamily hQ
    have hP : IsMarkovFamily (fun (t : ℝ≥0) (ω : ContinuousPath ℝ) ↦ ω.1 t)
        (Filtration.pathRightCont Continuous) ContinuousPath.shift Q := hT.isMarkovFamily
    have hMcaf : IsContinuousPathAdditiveFunctional Q (mixFunctional ν) :=
      isContinuousPathAdditiveFunctional_mixFunctional hQ ν
    have hAM : ∀ x, Indistinguishable (Q x) A (mixFunctional ν) :=
      ae_forall_indistinguishable_mixFunctional_of_eq_integral_localTime hQ hL ν hAint
    have hMweak :
        Adapted (Filtration.pathRightCont Continuous) (mixFunctional ν) ∧
          (∀ x, ∀ᵐ ω ∂Q x, (mixFunctional ν) 0 ω = 0 ∧
            Monotone (fun t : ℝ≥0 ↦ (mixFunctional ν) t ω) ∧
            Continuous (fun t : ℝ≥0 ↦ (mixFunctional ν) t ω) ∧
            ∀ s t : ℝ≥0, (fun _ : ContinuousPath ℝ ↦ (⊤ : WithTop ℝ≥0)) ω ≤ s → s ≤ t →
              (mixFunctional ν) t ω = (mixFunctional ν) s ω) ∧
          ∀ x (s t : ℝ≥0), ∀ᵐ ω ∂Q x,
            (s : WithTop ℝ≥0) < (fun _ : ContinuousPath ℝ ↦ (⊤ : WithTop ℝ≥0)) ω →
              (mixFunctional ν) (s + t) ω = (mixFunctional ν) s ω +
                (mixFunctional ν) t (ContinuousPath.shift s ω) := by
      refine ⟨hMcaf.adapted, fun x ↦ ?_, fun x s t ↦ ?_⟩
      · filter_upwards [hMcaf.ae_zero x, hMcaf.ae_monotone x, hMcaf.ae_continuous x,
          hMcaf.ae_eq_of_lifetime_le x] with ω h0 hm hc hl
        exact ⟨h0, hm, hc, fun s t hs hst ↦ hl s t hs hst⟩
      · filter_upwards [hMcaf.ae_add x s] with ω h
        intro ht
        exact h t ht
    have hprog := (exists_isProgressive_indistinguishable_iff_ae_add_fixedTimes
      (X := fun (t : ℝ≥0) (ω : ContinuousPath ℝ) ↦ ω.1 t)
      (𝓕 := Filtration.pathRightCont Continuous) (θ := ContinuousPath.shift)
      (ζ := fun _ : ContinuousPath ℝ ↦ (⊤ : WithTop ℝ≥0)) (A := mixFunctional ν) hP).1 hMweak
    obtain ⟨_, C, hCcaf, hCprog, hMC⟩ := hprog
    have hAC : ∀ x, Indistinguishable (Q x) A C := fun x ↦ (hAM x).trans (hMC x)
    exact isContinuousAdditiveFunctional_of_indistinguishable (P := Q)
      (X := fun (t : ℝ≥0) (ω : ContinuousPath ℝ) ↦ ω.1 t)
      (𝓕 := Filtration.pathRightCont Continuous) (θ := ContinuousPath.shift)
      (ζ := fun _ : ContinuousPath ℝ ↦ (⊤ : WithTop ℝ≥0)) hP hCcaf hCprog hA hAC

set_option linter.style.haveILetI false in
/-- [kallenberg2021], Theorem 29.25, formula (16), up to almost sure equality. -/
theorem exists_indistinguishable_isContinuousPathAdditiveFunctional_iff
    {Q : Kernel ℝ (ContinuousPath ℝ)} {L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ}
    (hQ : IsRealBrownianFamily Q) (hL : IsOccupationDensityField Q L)
    {A : ℝ≥0 → ContinuousPath ℝ → ℝ} :
    (∃ C : ℝ≥0 → ContinuousPath ℝ → ℝ, IsContinuousPathAdditiveFunctional Q C ∧
        ∀ x, Indistinguishable (Q x) A C) ↔
      ∃ ν : Measure ℝ, IsLocallyFiniteMeasure ν ∧ ∀ x, ∀ᵐ ω ∂Q x, ∀ t, A t ω = ∫ y, L y t ω ∂ν := by
  constructor
  · rintro ⟨C, hCcaf, hAC⟩
    have hmain := exists_locallyFinite_ae_eq_mixFunctional_of_isContinuousPathAdditiveFunctional hQ hCcaf
    obtain ⟨ν, hνloc, hCmix⟩ := hmain
    letI nodeIsLocallyFiniteMeasureν : IsLocallyFiniteMeasure ν := hνloc
    refine ⟨ν, hνloc, fun x ↦ ?_⟩
    filter_upwards [hAC x, hCmix x,
      ae_forall_eq_mixFunctional_of_isOccupationDensityField hQ hL ν x] with ω hACω hCmixω hmixω
    intro t
    rw [hACω t, hCmixω t, hmixω t]
  · rintro ⟨ν, hνloc, hAint⟩
    letI nodeIsLocallyFiniteMeasureν : IsLocallyFiniteMeasure ν := hνloc
    refine ⟨mixFunctional ν, isContinuousPathAdditiveFunctional_mixFunctional hQ ν, ?_⟩
    exact ae_forall_indistinguishable_mixFunctional_of_eq_integral_localTime hQ hL ν hAint

end Kallenberg.Internal.LocalTime
