/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.SupportingMeasureDensities
public import Kallenberg.Markov.ProcessLaws
public import Kallenberg.Markov.StrongMarkov
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure

/-! # Auxiliary results

Harris recurrence and the choice of the supporting measure; translation on the line.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SupportingMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ : Measure S}

/-- Check of `IsHarrisRecurrent`: the property does not depend on the choice of the supporting
measure. -/
theorem isHarrisRecurrent_of_hasContinuousPositiveDensity {ρ' : Measure S} (h : IsHarrisRecurrent κ P ρ)
    (hρ' : HasContinuousPositiveDensity κ ρ') : IsHarrisRecurrent κ P ρ' := by
  obtain ⟨_, hac⟩ := absolutelyContinuous_of_hasContinuousPositiveDensity h.hasContinuousPositiveDensity hρ'
  refine ⟨h.isConservativeFellerFamily, hρ', fun x B hB hρ'B ↦ ?_⟩
  exact h.ae_lintegral_eq_top x hB (fun h0 ↦ hρ'B (hac h0))

section Translation

/-- A conservative Feller family on `ℝ` gives probability measures `P x`. -/
private lemma isProbabilityMeasure_of_isConservativeFellerFamily
    {κ : ℝ≥0 → Kernel ℝ ℝ} {P : Kernel ℝ (CadlagPath ℝ)} (hP : IsConservativeFellerFamily κ P) (x : ℝ) :
    IsProbabilityMeasure (P x) :=
  (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).1
    (hP.isPathLaw x).isProbabilityMeasure

/-- Under `P x`, the law at time `t` of the translation process is `dirac (x + t)`. -/
private lemma translation_eval_map {κ : ℝ≥0 → Kernel ℝ ℝ} {P : Kernel ℝ (CadlagPath ℝ)}
    (hP : IsConservativeFellerFamily κ P) (hκ : ∀ t x, κ t x = Measure.dirac (x + t))
    (x : ℝ) (t : ℝ≥0) :
    (P x).map (fun ω : CadlagPath ℝ ↦ ω.1 t) = Measure.dirac (x + (t : ℝ)) := by
  have hpath := hP.isPathLaw x
  have hprobQ : IsProbabilityMeasure ((P x).map Subtype.val) := hpath.isProbabilityMeasure
  have hmap := map_eq_bind_initial (μ := κ) hpath.hasTransitionKernels t
  have hzero : ((P x).map Subtype.val).map (fun y : ℝ≥0 → ℝ ↦ y (0 : ℝ≥0)) = Measure.dirac x := by
    simpa using hpath.map_bot
  calc
    (P x).map (fun ω : CadlagPath ℝ ↦ ω.1 t)
        = ((P x).map Subtype.val).map (fun y : ℝ≥0 → ℝ ↦ y t) := by
          rw [Measure.map_map (measurable_pi_apply t) measurable_subtype_coe]
          rfl
    _ = (((P x).map Subtype.val).map (fun y : ℝ≥0 → ℝ ↦ y (0 : ℝ≥0))).bind (κ t) := hmap
    _ = (Measure.dirac x).bind (κ t) := by rw [hzero]
    _ = κ t x := Measure.dirac_bind (κ t).measurable x
    _ = Measure.dirac (x + t) := hκ t x

/-- Under `P x`, the process is at `x + t` at time `t` almost surely. -/
private lemma translation_eval_ae {κ : ℝ≥0 → Kernel ℝ ℝ} {P : Kernel ℝ (CadlagPath ℝ)}
    (hP : IsConservativeFellerFamily κ P) (hκ : ∀ t x, κ t x = Measure.dirac (x + t))
    (x : ℝ) (t : ℝ≥0) : ∀ᵐ ω ∂P x, ω.1 t = x + (t : ℝ) := by
  have hmap := translation_eval_map hP hκ x t
  have hmeas : Measurable (fun ω : CadlagPath ℝ ↦ ω.1 t) :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  have h1 : ∀ᵐ y ∂(P x).map (fun ω : CadlagPath ℝ ↦ ω.1 t), y = x + (t : ℝ) := by
    rw [hmap]
    exact (ae_dirac_iff (p := fun y : ℝ ↦ y = x + (t : ℝ)) (measurableSet_singleton (x + (t : ℝ)))).2 rfl
  exact ae_of_ae_map hmeas.aemeasurable h1

/-- The expected time spent in a measurable set `K` by the translation process started at `x` is at
most `volume K`. -/
private lemma lintegral_occupation_le_volume {κ : ℝ≥0 → Kernel ℝ ℝ} {P : Kernel ℝ (CadlagPath ℝ)}
    (hP : IsConservativeFellerFamily κ P) (hκ : ∀ t x, κ t x = Measure.dirac (x + t))
    {K : Set ℝ} (hK : MeasurableSet K) (x : ℝ) :
    ∫⁻ ω, ∫⁻ t, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal ∂P x ≤ volume K := by
  let F : CadlagPath ℝ → ℝ≥0 → ℝ≥0∞ :=
    fun ω t ↦ K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t)
  have hprob : IsProbabilityMeasure (P x) := isProbabilityMeasure_of_isConservativeFellerFamily hP x
  have heval : Measurable fun p : ℝ≥0 × CadlagPath ℝ ↦ p.2.1 p.1 := by
    have hY : ∀ t : ℝ≥0, Measurable fun p : ℝ≥0 × CadlagPath ℝ ↦ p.2.1 t :=
      fun t ↦ ((measurable_pi_apply t).comp measurable_subtype_coe).comp measurable_snd
    have hrc : ∀ p : ℝ≥0 × CadlagPath ℝ, IsRightContinuous fun t : ℝ≥0 ↦ p.2.1 t :=
      fun p ↦ p.2.2.isRightContinuous
    exact Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous
      (Y := fun (t : ℝ≥0) (p : ℝ≥0 × CadlagPath ℝ) ↦ p.2.1 t) hY hrc measurable_fst
  have hFmeas : AEMeasurable (Function.uncurry F) ((P x).prod lebesgueNNReal) := by
    apply Measurable.aemeasurable
    have hind : Measurable (K.indicator (fun _ ↦ (1 : ℝ≥0∞))) :=
      measurable_const.indicator hK
    have hcomp : Measurable fun q : CadlagPath ℝ × ℝ≥0 ↦ q.1.1 q.2 :=
      heval.comp (measurable_swap (α := CadlagPath ℝ) (β := ℝ≥0))
    exact hind.comp hcomp
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hswap := lintegral_lintegral_swap (μ := P x) (ν := lebesgueNNReal) (f := F) hFmeas
  rw [hswap]
  have hinner : ∀ t : ℝ≥0, ∫⁻ ω, F ω t ∂P x = K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + (t : ℝ)) := by
    intro t
    have hae := translation_eval_ae hP hκ x t
    have hEq : (fun ω : CadlagPath ℝ ↦ F ω t) =ᵐ[P x]
        fun _ ↦ K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + (t : ℝ)) := by
      filter_upwards [hae] with ω hω
      simp [F, hω]
    rw [lintegral_congr_ae hEq, lintegral_const, measure_univ, mul_one]
  simp_rw [hinner]
  calc
    ∫⁻ t : ℝ≥0, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + (t : ℝ)) ∂lebesgueNNReal
        = ∫⁻ r in Set.Ici (0 : ℝ), K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + r) ∂volume := by
          exact Kallenberg.Internal.BrownianCalculus.lintegral_lebesgueNNReal_eq_setIntegral
            (F := fun r : ℝ ↦ K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + r))
    _ ≤ ∫⁻ r : ℝ, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x + r) ∂volume :=
          setLIntegral_le_lintegral _ _
    _ = ∫⁻ r : ℝ, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) r ∂volume := by
          exact lintegral_add_left_eq_self (K.indicator (fun _ ↦ (1 : ℝ≥0∞))) x
    _ = volume K := lintegral_indicator_one (μ := volume) hK

/-- Check of `IsUniformlyTransient`: the process `X_t = X_0 + t` in `ℝ` is uniformly transient,
since the time spent in `K` is at most the Lebesgue measure of `K`. It has no supporting measure, so
that it is not regular in the sense of the book. -/
theorem isUniformlyTransient_translation {κ : ℝ≥0 → Kernel ℝ ℝ} {P : Kernel ℝ (CadlagPath ℝ)}
    (hP : IsConservativeFellerFamily κ P) (hκ : ∀ t x, κ t x = Measure.dirac (x + t)) :
    IsUniformlyTransient P ∧ ∀ ρ : Measure ℝ, ¬ HasContinuousPositiveDensity κ ρ := by
  constructor
  · intro K hK
    have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
    calc
      ⨆ x, ∫⁻ ω, ∫⁻ t, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal ∂P x
          ≤ volume K := iSup_le fun x ↦ lintegral_occupation_le_volume hP hκ hKmeas x
      _ < ∞ := hK.measure_lt_top
  · intro ρ hρ
    have h0 := kernel_ac_and_ac hρ zero_lt_one (0 : ℝ)
    have h1 := kernel_ac_and_ac hρ zero_lt_one (1 : ℝ)
    have hd0 : κ 1 0 = Measure.dirac (1 : ℝ) := by
      rw [hκ 1 0]
      norm_num
    have hd1 : κ 1 1 = Measure.dirac (2 : ℝ) := by
      rw [hκ 1 1]
      norm_num
    have hρ_one_ne : ρ {1} ≠ 0 := by
      intro hzero
      have hdirac : (Measure.dirac (1 : ℝ)) {1} = 0 := by
        rw [← hd0]
        exact h0.1 hzero
      simp at hdirac
    have hρ_one_zero : ρ {1} = 0 := by
      apply h1.2
      rw [hd1]
      simp
    exact hρ_one_ne hρ_one_zero

end Translation

end Kallenberg.Internal.ErgodicTheory
