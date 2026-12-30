/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.BrownianLevels
public import Kallenberg.Internal.LocalTime.BrownianOccupationDensity
-- `import all` for the private `firstHitTime_le`
import all Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
-- `import all` for the private `isOccupationDensityField_occDensity`
import all Kallenberg.Internal.LocalTime.BrownianOccupationDensity
import Kallenberg.Internal.LocalTime.BrownianLocalTimeMean
import Kallenberg.Internal.LocalTime.LeftSignOccupationMeasure
import Kallenberg.LocalTime.LevelRegularity
import Kallenberg.LocalTime.LocalTimeComparison
import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
import Kallenberg.Internal.StochasticCalculus.Stopped

/-! # Auxiliary results: Tanaka at bounded spatial exit

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.ClockLaws`: for a
Brownian motion started in a bounded interval, the probability to leave it at the upper endpoint,
and the mean of the occupation density at the exit time, which is the Green function. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions
namespace FiniteGreen

open Kallenberg.Internal.LocalTime Kallenberg.Internal.StochasticCalculus

section Stopped

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- A continuous local martingale started at `0`, with quadratic variation `t`, has mean `0` at
every optional time capped by a constant. -/
private lemma mean_stopped (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0)
    (hcov : IsCovariation 𝓕 P M M fun s _ ↦ (s : ℝ)) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (n : ℝ≥0) :
    Integrable (stoppedProcess M τ n) P ∧ ∫ ω, stoppedProcess M τ n ω ∂P = 0 := by
  let σ : Ω → WithTop ℝ≥0 := fun ω ↦ min (n : WithTop ℝ≥0) (τ ω)
  have hσ : IsStoppingTime 𝓕 σ := (isStoppingTime_const 𝓕 n).min hτ
  have hend : stoppedProcess M σ n = stoppedProcess M τ n := by
    funext ω
    simp only [stoppedProcess, σ, ← min_assoc, min_self]
  have hstart (N : ℝ≥0 → Ω → ℝ) (ω : Ω) : stoppedProcess N σ 0 ω = N 0 ω :=
    stoppedProcess_eq_of_le (u := N) (τ := σ) (i := 0) bot_le
  have hM0' : ∀ᵐ ω ∂P, stoppedProcess M σ 0 ω = 0 := hM0.mono fun ω h ↦ (hstart M ω).trans h
  have hle (ω : Ω) : terminalValue (stoppedProcess (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) σ) ω ≤ ENNReal.ofReal n := by
    refine iSup_le fun s ↦ ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.2 ?_)
    refine WithTop.untopA_le ?_
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hint : ∫⁻ ω, terminalValue (stoppedProcess (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) σ) ω ∂P < ∞ := by
    refine (lintegral_mono hle).trans_lt ?_
    simp
  have hmart := (isL2BoundedContinuousMartingale_of_lintegral_covariation h𝓕 (isContinuousLocalMartingale_stoppedProcess h𝓕 hM hσ) hM0'
    (Kallenberg.isCovariation_stoppedProcess h𝓕 hM hM hcov hσ).2 hint).martingale
  rw [← hend]
  refine ⟨hmart.integrable n, ?_⟩
  calc ∫ ω, stoppedProcess M σ n ω ∂P = ∫ ω, P[stoppedProcess M σ n | 𝓕 0] ω ∂P := (integral_condExp (𝓕.le 0)).symm
    _ = ∫ ω, stoppedProcess M σ 0 ω ∂P := integral_congr_ae (hmart.condExp_ae_eq zero_le)
    _ = 0 := by rw [integral_congr_ae hM0', integral_zero]

/-- The integral of the sign of `B - c` with respect to a Brownian motion `B` is a continuous local
martingale with quadratic variation `t`. -/
private lemma sign_integral (h𝓕 : 𝓕.IsCompleteFor P) {B I : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) {c : ℝ}
    (hI : IsSemimartingaleIntegral 𝓕 P B (fun s ω ↦ Real.leftSign (B s ω - c)) I) :
    IsContinuousLocalMartingale 𝓕 P I ∧ (∀ᵐ ω ∂P, I 0 ω = 0) ∧ IsCovariation 𝓕 P I I fun s _ ↦ (s : ℝ) := by
  obtain ⟨hM, hcov⟩ := Kallenberg.isCovariation_brownian hB hB𝓕
  obtain ⟨B', hBa, hBc, hBi⟩ := exists_continuous_indistinguishable h𝓕 (fun s ↦ (hB𝓕.adapted s).stronglyMeasurable) hB.cont
  have hM' : IsContinuousLocalMartingale 𝓕 P B' := IsContinuousLocalMartingale.congr h𝓕 hM hBi
  have hcov' : IsCovariation 𝓕 P B' B' fun s _ ↦ (s : ℝ) := IsCovariation.congr h𝓕 hcov hBi hBi (Indistinguishable.refl P _)
  let V : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.leftSign (B' s ω - c)
  have hV : IsStronglyProgressive 𝓕 V :=
    isStronglyProgressive_comp_of_continuous (h := fun z ↦ Real.leftSign (z - c)) hBa hBc (measurable_real_leftSign.comp (measurable_id.sub_const c))
  have hVi : IsMartingaleIntegrand 𝓕 P B' V := isMartingaleIntegrand_of_bounded h𝓕 hM' hV
    (Eventually.of_forall fun ω s ↦ ⟨1, fun r _ ↦ (abs_real_leftSign _).le⟩)
  obtain ⟨J, hJ, hJ0⟩ := exists_isStochasticIntegral h𝓕 hM' hVi
  have hI' : IsSemimartingaleIntegral 𝓕 P B' V I := by
    refine IsSemimartingaleIntegral.congr_integrand_ae_all (IsSemimartingaleIntegral.congr h𝓕 hI hBi (Indistinguishable.refl P I)) ?_
    filter_upwards [hBi] with ω hω s
    rw [hω s]
  have hA : IsVariationIntegrand 𝓕 P (fun _ _ ↦ (0 : ℝ)) V := by
    refine ⟨hV, Eventually.of_forall fun ω s ↦ ?_⟩
    rw [pathVariationMeasure_const 0]
    simp
  have hIJ : Indistinguishable P J I := by
    filter_upwards [(isSemimartingaleIntegral_iff_of_decomposition h𝓕 (Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hM')
      hJ hA (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (Y := I) (I' := J)).mp hI'] with ω hω s
    rw [hω s, finiteVariationIntegral_zero_right, add_zero]
  have hJcov : IsCovariation 𝓕 P J J fun s _ ↦ (s : ℝ) := by
    refine IsCovariation.congr h𝓕 (Kallenberg.isCovariation_isStochasticIntegral h𝓕 hJ hJ hcov') (Indistinguishable.refl P J)
      (Indistinguishable.refl P J) (Eventually.of_forall fun ω s ↦ ?_)
    have h1 : (fun (s : ℝ≥0) (ω : Ω) ↦ V s ω * V s ω) = fun _ _ ↦ (1 : ℝ) := by
      funext r z
      exact (pow_two _).symm.trans (real_leftSign_sq _)
    rw [h1]
    exact (Kallenberg.Internal.Semimartingales.pathIntegral_one (locallyBoundedVariationOn_of_monotone NNReal.coe_mono)
      NNReal.continuous_coe.isRightContinuous s).trans (by simp)
  refine ⟨IsContinuousLocalMartingale.congr h𝓕 hJ.isContinuousLocalMartingale hIJ, ?_,
    IsCovariation.congr h𝓕 hJcov hIJ hIJ (Indistinguishable.refl P _)⟩
  filter_upwards [hIJ] with ω hω
  rw [← hω 0, (hJ0 ω).2]

/-- Tanaka's formula in the mean, for a Brownian motion at an optional time capped by a constant. -/
private lemma tanaka_stopped (h𝓕 : 𝓕.IsCompleteFor P) {B L : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) {c : ℝ}
    (hL : IsSemimartingaleLocalTime 𝓕 P B c L) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (n : ℝ≥0) :
    (Integrable (stoppedProcess B τ n) P ∧ ∫ ω, stoppedProcess B τ n ω ∂P = 0) ∧ Integrable (stoppedProcess L τ n) P ∧
      ∫ ω, stoppedProcess L τ n ω ∂P = ∫ ω, |stoppedProcess B τ n ω - c| ∂P - |c| := by
  obtain ⟨hM, hcov⟩ := Kallenberg.isCovariation_brownian hB hB𝓕
  obtain ⟨hBi, hBm⟩ := mean_stopped h𝓕 hM hB.eval_zero_ae_eq_zero hcov hτ n
  obtain ⟨I, hI, hLI⟩ := hL
  obtain ⟨h1, h2, h3⟩ := sign_integral h𝓕 hB hB𝓕 hI
  obtain ⟨hIi, hIm⟩ := mean_stopped h𝓕 h1 h2 h3 hτ n
  have heq : stoppedProcess L τ n =ᵐ[P] fun ω ↦ |stoppedProcess B τ n ω - c| - |c| - stoppedProcess I τ n ω := by
    filter_upwards [hLI, hB.eval_zero_ae_eq_zero] with ω hω h0
    simp only [stoppedProcess]
    rw [hω, h0, zero_sub, abs_neg]
  have ha : Integrable (fun ω ↦ |stoppedProcess B τ n ω - c|) P := (hBi.sub (integrable_const c)).abs
  have hb : Integrable (fun ω ↦ |stoppedProcess B τ n ω - c| - |c|) P := ha.sub (integrable_const _)
  refine ⟨⟨hBi, hBm⟩, (hb.sub hIi).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_sub hb hIi, integral_sub ha (integrable_const _), hIm]
  simp

end Stopped

/-- Functions measurable for the completed law are almost everywhere measurable for the law. -/
private lemma aemeasurable_of_completion {Ω : Type*} {m : MeasurableSpace Ω} {ν : Measure Ω} {f : Ω → ℝ}
    (hf : @AEMeasurable (NullMeasurableSpace Ω ν) ℝ _ NullMeasurableSpace.instMeasurableSpace f ν.completion) : AEMeasurable f ν := by
  have h : @Measurable (NullMeasurableSpace Ω ν) ℝ _ _ f := (aemeasurable_iff_measurable (μ := ν.completion)).mp hf
  have h' : NullMeasurable f ν := h
  exact h'.aemeasurable

/-- The integral in `[0, ∞]` for the completed law is that for the law. -/
private lemma lintegral_completion {Ω : Type*} {m : MeasurableSpace Ω} {ν : Measure Ω} {f : Ω → ℝ≥0∞} (hf : AEMeasurable f ν) :
    (∫⁻ w : NullMeasurableSpace Ω ν, f w ∂ν.completion) = ∫⁻ w, f w ∂ν := by
  have h : ∀ᵐ w ∂ν, f w = hf.mk f w := hf.ae_eq_mk
  rw [lintegral_congr_ae h, ← Kallenberg.Internal.BrownianCalculus.lintegral_completion_eq_of_measurable hf.measurable_mk]
  exact lintegral_congr_ae (Kallenberg.Internal.BrownianCalculus.ae_completion_iff.2 h)

/-- A measurable function that differs by a constant from a function of mean `0` for the completed
law has this constant as mean. -/
private lemma integral_of_completion {Ω : Type*} {m : MeasurableSpace Ω} {ν : Measure Ω} [IsProbabilityMeasure ν] {f g : Ω → ℝ} {c : ℝ}
    (hg : Measurable g) (h : ∀ w, g w = f w + c) (hf : Integrable (α := NullMeasurableSpace Ω ν) f ν.completion)
    (h0 : (∫ w : NullMeasurableSpace Ω ν, f w ∂ν.completion) = 0) : ∫ w, g w ∂ν = c := by
  have hprob : IsProbabilityMeasure ν.completion := ⟨by change ν Set.univ = 1; exact measure_univ⟩
  have hc : (∫ _ : NullMeasurableSpace Ω ν, c ∂ν.completion) = c := by simp
  exact (Kallenberg.Internal.BrownianCalculus.integral_completion_eq_of_measurable ν hg).symm.trans ((integral_congr_ae (Eventually.of_forall h)).trans
    ((integral_add hf (integrable_const c)).trans ((congrArg₂ (· + ·) h0 hc).trans (zero_add c))))

/-- The integral of a nonnegative function which is integrable for the completed law. -/
private lemma lintegral_of_completion {Ω : Type*} {m : MeasurableSpace Ω} {ν : Measure Ω} {f : Ω → ℝ} (h0 : ∀ w, 0 ≤ f w)
    (hf : Integrable (α := NullMeasurableSpace Ω ν) f ν.completion) :
    AEMeasurable f ν ∧ ∫⁻ w, ENNReal.ofReal (f w) ∂ν = ENNReal.ofReal (∫ w : NullMeasurableSpace Ω ν, f w ∂ν.completion) := by
  have hm : AEMeasurable f ν := aemeasurable_of_completion hf.aestronglyMeasurable.aemeasurable
  exact ⟨hm, (lintegral_completion hm.ennreal_ofReal).symm.trans (ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall h0)).symm⟩

variable {W : Kernel ℝ (ContinuousPath ℝ)} {L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ}

/-- The path stopped at an optional time and at a constant is measurable. -/
private lemma measurable_stopped {τ : ContinuousPath ℝ → WithTop ℝ≥0} (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) (n : ℝ≥0) :
    Measurable (stoppedProcess (fun t (w : ContinuousPath ℝ) ↦ w.1 t) τ n) :=
  measurable_continuousPath_eval_time ((measurable_const.min hτ.measurable').untopA)

/-- For Brownian motion started at `x`, at an optional time capped by a constant: the mean of the
path is `x`, and the mean of the occupation density at the level `y` is given by Tanaka's formula.
-/
private lemma mean_capped (hW : IsRealBrownianFamily W) (x y : ℝ) {τ : ContinuousPath ℝ → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) (n : ℝ≥0) :
    ∫ w, stoppedProcess (fun t (w : ContinuousPath ℝ) ↦ w.1 t) τ n w ∂W x = x ∧ AEMeasurable (stoppedProcess (occDensity y) τ n) (W x) ∧
      ∫⁻ w, ENNReal.ofReal (stoppedProcess (occDensity y) τ n w) ∂W x =
        ENNReal.ofReal (∫ w, |stoppedProcess (fun t (w : ContinuousPath ℝ) ↦ w.1 t) τ n w - y| ∂W x - |x - y|) := by
  have hT := isTranslationFamily_of_isRealBrownianFamily hW
  have hker := hT.isMarkovKernel
  let ν : Measure (ContinuousPath ℝ) := W x
  let X : ContinuousPath ℝ → ContinuousPath ℝ := translatePath (-x)
  let B : ℝ≥0 → ContinuousPath ℝ → ℝ := fun t w ↦ (X w).1 t
  have hBx : B = fun t w ↦ w.1 t - x := by
    funext t w
    exact neg_add_eq_sub x (w.1 t)
  have hB : IsBrownianReal B ν := hBx ▸ hW x
  have hBm (t : ℝ≥0) : Measurable (B t) := (measurable_continuousPath_eval t).comp (measurable_translatePath (-x))
  have hind : HasIndepFutureIncrements B (Filtration.induced B hBm) ν := Kallenberg.hasIndepFutureIncrements_induced_real hBm hB
  let 𝓖 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace (ContinuousPath ℝ) ν)) :=
    (Filtration.induced B hBm).augmentation ν
  have hprob : IsProbabilityMeasure ν.completion := ⟨by change ν Set.univ = 1; exact measure_univ⟩
  have hright : 𝓖.IsRightContinuous := (Kallenberg.Internal.Martingale.augmentation_isLeast (Filtration.induced B hBm) ν).1.1
  have hcomplete : 𝓖.IsCompleteFor ν.completion := (Kallenberg.Internal.Martingale.augmentation_isLeast (Filtration.induced B hBm) ν).1.2.1
  have hBc : IsBrownianReal B ν.completion := Kallenberg.Internal.BrownianCalculus.isBrownianReal_completion hB
  have hindc : HasIndepFutureIncrements B 𝓖 ν.completion :=
    Kallenberg.Internal.BrownianCalculus.hasIndepFutureIncrements_augmentation hB.cont hind
  have hcov := Kallenberg.isCovariation_brownian (P := ν.completion) (𝓕 := 𝓖) (B := B) hBc hindc
  have hsm : IsContinuousSemimartingale 𝓖 ν.completion B :=
    ⟨B, fun _ _ ↦ (0 : ℝ), Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hcov.1⟩
  obtain ⟨Λ, hΛ⟩ := Kallenberg.exists_isSemimartingaleLocalTimeField hcomplete hsm
  have hlaw : @HasLaw (NullMeasurableSpace (ContinuousPath ℝ) ν) (ContinuousPath ℝ) NullMeasurableSpace.instMeasurableSpace _ X (W 0)
      ν.completion := by
    refine ⟨Kallenberg.Internal.BrownianCalculus.aemeasurable_completion (measurable_translatePath (-x)).aemeasurable, ?_⟩
    rw [Kallenberg.Internal.BrownianCalculus.map_completion_eq ν (measurable_translatePath (-x)).aemeasurable]
    have h := hT.eq_map_translatePath x 0
    rw [zero_sub] at h
    exact h.symm
  have heq := Kallenberg.ae_forall_eq_of_isSemimartingaleLocalTimeField_of_isOccupationDensityField hW
    (isOccupationDensityField_occDensity hW) hcomplete hlaw hΛ
  have hfil : Filtration.induced (fun (t : ℝ≥0) (w : ContinuousPath ℝ) ↦ w.1 t) measurable_continuousPath_eval = Filtration.induced B hBm := by
    refine Filtration.ext (funext fun i ↦ ?_)
    change (⨆ j ≤ i, MeasurableSpace.comap (fun w : ContinuousPath ℝ ↦ w.1 j) _) = ⨆ j ≤ i, MeasurableSpace.comap (B j) _
    refine iSup_congr fun j ↦ iSup_congr fun _ ↦ ?_
    rw [show B j = (fun z ↦ -x + z) ∘ fun w : ContinuousPath ℝ ↦ w.1 j from rfl, ← MeasurableSpace.comap_comp]
    exact congrArg _ (MeasurableEquiv.addLeft (-x)).measurableEmbedding.comap_eq.symm
  have hτ' : IsStoppingTime 𝓖 τ := fun t ↦ by
    have h : MeasurableSet[(Filtration.induced B hBm).rightCont t] {w | τ w ≤ t} := by
      rw [← hfil]
      exact hτ t
    exact Measure.le_completionWithin _ ((Filtration.induced B hBm).rightCont.le t) ν _ h
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := tanaka_stopped hcomplete hBc hindc (hΛ.isSemimartingaleLocalTime (y - x)) hτ' n
  have hSm := measurable_stopped hτ n
  have hBS (w : ContinuousPath ℝ) : stoppedProcess B τ n w = stoppedProcess (fun t (w : ContinuousPath ℝ) ↦ w.1 t) τ n w - x :=
    congrFun (congrFun hBx _) w
  have hocc : stoppedProcess (Λ (y - x)) τ n =ᵐ[ν.completion] stoppedProcess (occDensity y) τ n := by
    have hz (t : ℝ≥0) (w : ContinuousPath ℝ) : occDensity (y - x) t (X w) = occDensity y t w := by
      rw [occDensity_translatePath, sub_neg_eq_add, sub_add_cancel]
    filter_upwards [heq] with w hw using (hw _ _).trans (hz _ w)
  have hint := h2.congr hocc
  obtain ⟨hm, hl⟩ := lintegral_of_completion (fun w ↦ occDensity_nonneg y _ w) hint
  refine ⟨integral_of_completion hSm (fun w ↦ eq_add_of_sub_eq (hBS w).symm) h0 h1, hm, hl.trans (congrArg ENNReal.ofReal ?_)⟩
  refine (integral_congr_ae hocc).symm.trans (h3.trans ?_)
  rw [abs_sub_comm y x]
  refine congrArg (· - |x - y|) ?_
  have habs (w : ContinuousPath ℝ) : |stoppedProcess B τ n w - (y - x)| = |stoppedProcess (fun t (w : ContinuousPath ℝ) ↦ w.1 t) τ n w - y| := by
    rw [hBS, sub_sub_sub_cancel_right]
  exact (integral_congr_ae (Eventually.of_forall habs)).trans
    (Kallenberg.Internal.BrownianCalculus.integral_completion_eq_of_measurable ν (continuous_abs.measurable.comp (hSm.sub_const y)))

/-- The first hitting time of two levels by a continuous real path is optional. -/
private lemma stop_pair (a b : ℝ) :
    IsStoppingTime (Filtration.pathRightCont Continuous) (fun w : ContinuousPath ℝ ↦ firstHitTimePair a b w.1) :=
  (HitEvents.stop (isClosed_singleton (x := a))).min (HitEvents.stop (isClosed_singleton (x := b)))

/-- A continuous path started in `[a, b]` stays there until it hits `a` or `b`. -/
private lemma mem_Icc (w : ContinuousPath ℝ) {a b : ℝ} (h0 : w.1 0 ∈ Set.Icc a b) {s : ℝ≥0} (hs : (s : WithTop ℝ≥0) ≤ firstHitTimePair a b w.1) :
    w.1 s ∈ Set.Icc a b := by
  have key {y : ℝ} (hy : y ∈ Set.uIcc (w.1 0) (w.1 s)) (hne : w.1 s ≠ y) (hle : firstHitTimePair a b w.1 ≤ firstHitTime y w.1) : False := by
    obtain ⟨r, hr, hry⟩ := intermediate_value_uIcc (w.2.continuousOn (s := Set.uIcc 0 s)) hy
    rw [Set.uIcc_of_le (zero_le : (0 : ℝ≥0) ≤ s)] at hr
    have h1 : s ≤ r := WithTop.coe_le_coe.1 (hs.trans (hle.trans (HitEvents.firstHitTime_le hry)))
    exact hne (le_antisymm h1 hr.2 ▸ hry)
  constructor
  · by_contra! h
    exact key (Set.mem_uIcc.2 (Or.inr ⟨h.le, h0.1⟩)) h.ne (min_le_left _ _)
  · by_contra! h
    exact key (Set.mem_uIcc.2 (Or.inl ⟨h0.2, h.le⟩)) h.ne' (min_le_right _ _)

/-- The time `τ ∧ n` is at most `τ`. -/
private lemma cap_le (n : ℝ≥0) (t : WithTop ℝ≥0) : ((min (n : WithTop ℝ≥0) t).untopA : WithTop ℝ≥0) ≤ t :=
  (coe_untopA_min n t).trans_le (min_le_right _ _)

/-- The means of a continuous function of the path at the exit time of `(a, b)` capped by `n`
converge to its mean at the exit time, where the path is at `b` or at `a`. -/
private lemma tendsto_exit (hW : IsRealBrownianFamily W) {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun n : ℕ ↦ ∫ w, g (stoppedProcess (fun t (w : ContinuousPath ℝ) ↦ w.1 t) (fun w ↦ firstHitTimePair a b w.1) (n : ℝ≥0) w) ∂W x) atTop
      (𝓝 ((W x).real {w | firstHitTime b w.1 < firstHitTime a w.1} * (g b - g a) + g a)) := by
  have hT := isTranslationFamily_of_isRealBrownianFamily hW
  have hker := hT.isMarkovKernel
  let S : Set (ContinuousPath ℝ) := {w | firstHitTime b w.1 < firstHitTime a w.1}
  have hS : MeasurableSet S := measurableSet_lt (HitEvents.stop (isClosed_singleton (x := b))).measurable'
    (HitEvents.stop (isClosed_singleton (x := a))).measurable'
  have hlim : ∫ w, (S.indicator (fun _ ↦ g b - g a) w + g a) ∂W x = (W x).real S * (g b - g a) + g a := by
    rw [integral_add ((integrable_const _).indicator hS) (integrable_const _), integral_indicator_const _ hS]
    simp
  rw [← hlim]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Set.Icc a b))
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun n ↦ ?_) (integrable_const C) (fun n ↦ ?_) ?_
  · exact (hg.measurable.comp (measurable_stopped (stop_pair a b) n)).aestronglyMeasurable
  · filter_upwards [hT.ae_eval_zero x] with w h0
    exact hC _ (mem_Icc w (h0 ▸ ⟨ha, hb⟩) (cap_le _ _))
  · filter_upwards [BrownianLevels.start hW x] with w hw
    obtain ⟨u, hu⟩ := hw.2.2 a
    have hfin : firstHitTimePair a b w.1 ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top ((min_le_left _ _).trans (HitEvents.firstHitTime_le hu))
    obtain ⟨T, hT'⟩ := WithTop.ne_top_iff_exists.1 hfin
    have hval : S.indicator (fun _ ↦ g b - g a) w + g a = g (w.1 T) := by
      by_cases hwS : w ∈ S
      · have h1 : firstHitTime b w.1 = T := (min_eq_right (le_of_lt hwS)).symm.trans hT'.symm
        rw [Set.indicator_of_mem hwS, sub_add_cancel, ((firstHitTime_eq_coe_iff w.2 b T).1 h1).1]
      · have h1 : firstHitTime a w.1 = T := (min_eq_left (not_lt.1 hwS)).symm.trans hT'.symm
        rw [Set.indicator_of_notMem hwS, zero_add, ((firstHitTime_eq_coe_iff w.2 a T).1 h1).1]
    rw [hval]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge T
    filter_upwards [eventually_ge_atTop N] with n hn
    have h2 : min ((n : ℝ≥0) : WithTop ℝ≥0) (firstHitTimePair a b w.1) = T := by
      rw [← hT']
      exact min_eq_right (WithTop.coe_le_coe.2 (hN.trans (Nat.cast_le.2 hn)))
    simp only [stoppedProcess]
    rw [h2]
    rfl

/-- Brownian motion started at `x` in the interval `[a, b]` hits `b` before `a` with probability
`(x - a) / (b - a)`. -/
theorem upper (hW : IsRealBrownianFamily W) {a b x : ℝ} (hab : a < b) (ha : a ≤ x) (hb : x ≤ b) :
    (W x).real {w | firstHitTime b w.1 < firstHitTime a w.1} = (x - a) / (b - a) := by
  have h := tendsto_exit hW ha hb continuous_id
  simp only [id, (mean_capped hW x 0 (stop_pair a b) _).1] at h
  have h1 := tendsto_nhds_unique h tendsto_const_nhds
  rw [eq_div_iff (sub_pos.2 hab).ne']
  linarith

/-- The mean of `|B - y|` at the exit time, minus `|x - y|`, is the Green function. -/
private lemma green_eq {a b x : ℝ} (hab : a < b) (ha : a ≤ x) (hb : x ≤ b) (y : ℝ) :
    ENNReal.ofReal ((x - a) / (b - a) * (|b - y| - |a - y|) + |a - y| - |x - y|) = intervalGreenFunction a b x y := by
  have hd : 0 < b - a := sub_pos.2 hab
  rw [intervalGreenFunction, ite_eq_right (EReal.coe_ne_bot a), ite_eq_right (EReal.coe_ne_top b), EReal.toReal_coe, EReal.toReal_coe]
  rcases lt_or_ge y a with h | h
  · rw [min_eq_right (h.le.trans ha), max_eq_left (h.le.trans ha), abs_of_nonneg (by linarith : 0 ≤ b - y), abs_of_nonneg (by linarith : 0 ≤ a - y),
      abs_of_nonneg (by linarith : 0 ≤ x - y), ENNReal.ofReal_of_nonpos, ENNReal.ofReal_of_nonpos]
    · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) hd.le
    · refine le_of_eq ?_
      field_simp
      ring
  rcases lt_or_ge b y with h' | h'
  · rw [min_eq_left (hb.trans h'.le), max_eq_right (hb.trans h'.le), abs_of_nonpos (by linarith : b - y ≤ 0), abs_of_nonpos (by linarith : a - y ≤ 0),
      abs_of_nonpos (by linarith : x - y ≤ 0), ENNReal.ofReal_of_nonpos, ENNReal.ofReal_of_nonpos]
    · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) hd.le
    · refine le_of_eq ?_
      field_simp
      ring
  · congr 1
    rw [abs_of_nonneg (by linarith : 0 ≤ b - y), abs_of_nonpos (by linarith : a - y ≤ 0)]
    rcases le_total x y with hxy | hxy
    · rw [min_eq_left hxy, max_eq_right hxy, abs_of_nonpos (by linarith : x - y ≤ 0)]
      field_simp
      ring
    · rw [min_eq_right hxy, max_eq_left hxy, abs_of_nonneg (by linarith : 0 ≤ x - y)]
      field_simp
      ring

/-- For Brownian motion started at `x` in the bounded interval `[a, b]`, the mean of the occupation
density at the level `y` at the exit time is the Green function of the interval. -/
theorem finite (hW : IsRealBrownianFamily W) (hL : IsOccupationDensityField W L) {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) (y : ℝ) :
    (∫⁻ w, ⨆ (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) ≤ firstHitTimePair a b w.1), ENNReal.ofReal (L y s w) ∂W x) = intervalGreenFunction a b x y := by
  let τ : ContinuousPath ℝ → WithTop ℝ≥0 := fun w ↦ firstHitTimePair a b w.1
  let f : ℕ → ContinuousPath ℝ → ℝ≥0∞ := fun n w ↦ ENNReal.ofReal (stoppedProcess (occDensity y) τ (n : ℝ≥0) w)
  have hcap (n : ℕ) := mean_capped hW x y (stop_pair a b) n
  have hmono : ∀ᵐ w ∂W x, Monotone fun n ↦ f n w := by
    filter_upwards [ae_isOccGood hW x] with w hw n k hnk
    refine ENNReal.ofReal_le_ofReal (occDensity_mono hw y (WithTop.coe_le_coe.1 ?_))
    rw [coe_untopA_min, coe_untopA_min]
    exact min_le_min_right _ (WithTop.coe_le_coe.2 (Nat.cast_le.2 hnk))
  have hsup : ∀ᵐ w ∂W x, (⨆ (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) ≤ firstHitTimePair a b w.1), ENNReal.ofReal (L y s w)) = ⨆ n, f n w := by
    filter_upwards [ae_isOccGood hW x, (exists_isOccupationDensityField_and_unique hW).2 L occDensity hL (isOccupationDensityField_occDensity hW) x]
      with w hw hLw
    simp only [hLw]
    refine le_antisymm (iSup₂_le fun s hs ↦ ?_) (iSup_le fun n ↦ le_iSup₂_of_le (min ((n : ℝ≥0) : WithTop ℝ≥0) (τ w)).untopA (cap_le _ _) le_rfl)
    obtain ⟨n, hn⟩ := exists_nat_ge s
    refine le_iSup_of_le n (ENNReal.ofReal_le_ofReal (occDensity_mono hw y (WithTop.coe_le_coe.1 ?_)))
    rw [coe_untopA_min]
    exact le_min (WithTop.coe_le_coe.2 hn) hs
  rw [lintegral_congr_ae hsup, lintegral_iSup' (fun n ↦ (hcap n).2.1.ennreal_ofReal) hmono]
  have hmono' : Monotone fun n ↦ ∫⁻ w, f n w ∂W x := fun n k hnk ↦ lintegral_mono_ae (hmono.mono fun w h ↦ h hnk)
  have hlim := ENNReal.tendsto_ofReal ((tendsto_exit hW ha hb (g := fun z ↦ |z - y|) (by fun_prop)).sub_const |x - y|)
  have heq := tendsto_nhds_unique (tendsto_atTop_iSup hmono') (hlim.congr fun n ↦ ((hcap n).2.2).symm)
  rw [heq]
  rcases (ha.trans hb).lt_or_eq with hab | hab
  · rw [upper hW hab ha hb]
    exact green_eq hab ha hb y
  · obtain rfl : x = a := le_antisymm (hb.trans hab.ge) ha
    subst hab
    rw [intervalGreenFunction, ite_eq_right (EReal.coe_ne_bot x), ite_eq_right (EReal.coe_ne_top x)]
    simp

end FiniteGreen
end Internal.OneDimensionalDiffusions
end Kallenberg
