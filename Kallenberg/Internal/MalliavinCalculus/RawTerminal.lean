/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.MalliavinCalculus.TerminalDuality
public import Kallenberg.Internal.BrownianCalculus.ZeroTerminalIntegral
import all Kallenberg.Internal.MalliavinCalculus.TerminalDuality -- private terminal-duality helpers
import all Kallenberg.Internal.BrownianCalculus.ZeroTerminalIntegral -- private filtration-completeness helper
import Kallenberg.Internal.MalliavinCalculus.StepDensity
import Kallenberg.Internal.MalliavinCalculus.ItoEstimate
import Kallenberg.BrownianCalculus.DefinitionChecks
import Kallenberg.Internal.BrownianCalculus.Completion
import Kallenberg.Internal.BrownianCalculus.GirsanovIntegrals
import Kallenberg.Internal.BrownianCalculus.GeneralGirsanovSemimartingales
import Kallenberg.Internal.BrownianCalculus.CompletedFiltration
import Kallenberg.Internal.BrownianCalculus.IdentityPath
import Kallenberg.StochasticCalculus.CovariationChecks
import Kallenberg.Internal.StochasticCalculus.Stopped
import Kallenberg.Internal.StochasticCalculus.SamplingTruncation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! # Auxiliary results: Completion and raw elementary convergence

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.BrownianIntegration`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

open Kallenberg.Internal.StochasticCalculus

noncomputable section

private lemma measurePreserving_completion_identity {Ω : Type u} {m : MeasurableSpace Ω}
    (P : Measure Ω) :
    MeasurePreserving (α := NullMeasurableSpace Ω P) (β := Ω) (fun x ↦ x) P.completion P := by
  have hmeas : Measurable (α := NullMeasurableSpace Ω P) (β := Ω) (fun x ↦ x) :=
    fun A hA => MeasurableSet.nullMeasurableSet hA
  refine ⟨hmeas, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hmeas hs]
  exact Measure.completion_apply P s

private lemma eLpNorm_completion_eq_of_measurable {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) :
    @eLpNorm (NullMeasurableSpace Ω P) ℝ _ _ _
      (fun ω : NullMeasurableSpace Ω P ↦ f ω) 2 P.completion = eLpNorm f 2 P := by
  let f' : NullMeasurableSpace Ω P → ℝ := fun ω ↦ f ω
  have h := MeasureTheory.eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞)) (μ := P.completion) (ν := P)
    (f := fun x : NullMeasurableSpace Ω P ↦ x) (g := f) hf.aestronglyMeasurable
    (measurePreserving_completion_identity P)
  change @eLpNorm (NullMeasurableSpace Ω P) ℝ _ _ _
      (f ∘ fun x : NullMeasurableSpace Ω P ↦ x) 2 P.completion = eLpNorm f 2 P
  exact h

set_option linter.style.haveILetI false in
private lemma eLpNorm_prod_completion_eq_of_measurable {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ≥0 × Ω → ℝ} (hf : Measurable f) :
    @eLpNorm (ℝ≥0 × NullMeasurableSpace Ω P) ℝ _ _ _
      (fun p : ℝ≥0 × NullMeasurableSpace Ω P ↦ f (p.1, p.2)) 2
        (lebesgueNNReal.prod P.completion) = eLpNorm f 2 (lebesgueNNReal.prod P) := by
  letI probabilityCompletion : IsProbabilityMeasure P.completion :=
    Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion P
  let f' : ℝ≥0 × NullMeasurableSpace Ω P → ℝ := fun p ↦ f (p.1, p.2)
  let hQ : ℝ≥0 × NullMeasurableSpace Ω P → ℝ≥0∞ := fun p ↦ ‖f' p‖ₑ ^ (2 : ℝ)
  let hP : ℝ≥0 × Ω → ℝ≥0∞ := fun p ↦ ‖f p‖ₑ ^ (2 : ℝ)
  have hleΩ : m ≤ (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) :=
    le_eventuallyMeasurableSpace
  have hleprod : (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) ≤
      (inferInstance : MeasurableSpace (ℝ≥0 × NullMeasurableSpace Ω P)) := by
    change MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0) m ≤
      MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0)
        (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P))
    rw [MeasurableSpace.prod, MeasurableSpace.prod]
    exact sup_le_sup_left (MeasurableSpace.comap_mono hleΩ) _
  have hf' : Measurable f' := hf.mono hleprod le_rfl
  have hQm : Measurable hQ := by
    dsimp [hQ]
    fun_prop
  have hPm : Measurable hP := by
    dsimp [hP]
    fun_prop
  change @eLpNorm (ℝ≥0 × NullMeasurableSpace Ω P) ℝ _ _ _ f' 2
      (lebesgueNNReal.prod P.completion) = eLpNorm f 2 (lebesgueNNReal.prod P)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (by norm_num) (by simp)
      hf'.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (p := (2 : ℝ≥0∞)) (by norm_num) (by simp)
      hf.aestronglyMeasurable]
  change (∫⁻ p, hQ p ∂(lebesgueNNReal.prod P.completion)) ^ (1 / (2 : ℝ≥0∞).toReal) =
    (∫⁻ p, hP p ∂(lebesgueNNReal.prod P)) ^ (1 / (2 : ℝ≥0∞).toReal)
  congr 1
  rw [lintegral_prod hQ hQm.aemeasurable, lintegral_prod hP hPm.aemeasurable]
  congr 1
  funext t
  have hsec : Measurable (fun ω : Ω ↦ hP (t, ω)) :=
    hPm.comp (measurable_const.prodMk measurable_id)
  have hcomp := Kallenberg.Internal.BrownianCalculus.lintegral_completion_eq_of_measurable
    (P := P) hsec
  simpa [hQ, hP, f'] using hcomp

private lemma memLp_prod_completion_of_measurable {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : ℝ≥0 × Ω → ℝ} (hf : Measurable f)
    (hfin : MemLp f 2 (lebesgueNNReal.prod P)) :
    @MemLp (ℝ≥0 × NullMeasurableSpace Ω P) ℝ _ _ _
      (fun p : ℝ≥0 × NullMeasurableSpace Ω P ↦ f (p.1, p.2)) 2
        (lebesgueNNReal.prod P.completion) := by
  rw [memLp_iff, eLpNorm_prod_completion_eq_of_measurable hf]
  exact memLp_iff.mp hfin

private lemma measurable_dyadicSampledStep_integral {Ω : Type u} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    {Z : ℝ≥0 → Ω → ℝ} (hZ : Adapted 𝓕 Z) (k : ℕ) (r : ℝ≥0) :
    Measurable (fun ω ↦ (dyadicSampledStep Z hZ k).integral B r ω) := by
  classical
  have hfun : (fun ω ↦ (dyadicSampledStep Z hZ k).integral B r ω) =
      fun ω ↦ ∑ j : Fin (k * 2 ^ k),
        Z (dyadicGridTime k j) ω *
          (B (min (dyadicGridTime k (j + 1)) r) ω - B (min (dyadicGridTime k j) r) ω) := by
    funext ω
    simp only [StepProcess.integral, dyadicSampledStep, stoppedProcess, untopA_min_coe]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [min_comm, Fin.val_succ, Fin.val_castSucc]
  rw [hfun]
  exact Finset.measurable_sum _ fun j _ ↦
    ((hZ (dyadicGridTime k j)).mono (𝓕.le _) le_rfl).mul
      ((hBm _).sub (hBm _))

set_option linter.style.haveILetI false in
/-- [kallenberg2021], Theorem 21.28, for the filtration generated by the Brownian motion, with the
terminal integral taken for the completed filtration and measure. -/
theorem exists_hasDivergence_isTerminalIntegral_of_induced {Ω : Type u} {m : MeasurableSpace Ω}
    {ζ : Lp ℝ 2 lebesgueNNReal → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {B X : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h)) (hB : IsBrownianReal B P)
    (hBζ : ∀ t, B t =ᵐ[P] ζ (indicatorConstLp (s := Set.Ioc (0 : ℝ≥0) t) 2 measurableSet_Ioc
      (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp) (1 : ℝ)))
    (hBm : ∀ t, Measurable (B t)) (h𝓕 : 𝓕 = Filtration.induced B hBm)
    (hX : MemLp (Function.uncurry X) 2 (lebesgueNNReal.prod P)) (hXprog : IsStronglyProgressive 𝓕 X) :
    ∃ (Y : Ω → Lp ℝ 2 lebesgueNNReal) (γ : Ω → ℝ), IsLpProcessVersion ζ P X Y ∧ HasDivergence ζ P Y γ ∧
      IsTerminalIntegral (𝓕.completed P) P.completion (fun _ : Unit ↦ B) (fun _ ↦ X) γ ∧
      ∃ S : ℕ → StepProcess 𝓕, (∀ n, (S n).IsElementary) ∧
        Tendsto (fun n ↦ eLpNorm (Function.uncurry ((S n).toProcess - X)) 2 (lebesgueNNReal.prod P)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm ((S n).integral B (n : ℝ≥0) - γ) 2 P) atTop (𝓝 0) := by
  classical
  letI sigmaFiniteLebesgueNNReal : SigmaFinite lebesgueNNReal :=
    Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  letI probabilityCompletion : IsProbabilityMeasure P.completion :=
    Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion P
  let Fc := 𝓕.completed P
  have h𝓕ind : 𝓕 = Filtration.induced B hBm := h𝓕
  have hBQ : IsBrownianReal B P.completion :=
    Kallenberg.Internal.BrownianCalculus.isBrownianReal_completion (P := P) hB
  have hcompInd : IsCompleteInducedFiltration Fc P.completion B := by
    subst h𝓕ind
    exact Kallenberg.Internal.BrownianCalculus.isCompleteInducedFiltration_completed (P := P) hBm
  obtain ⟨hFcomp, hFrc, hBF⟩ :=
    Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianReal_of_isCompleteInducedFiltration (P := P.completion) hBQ hcompInd
  letI hFrc_rawterminal : Fc.IsRightContinuous := hFrc
  obtain ⟨hBclm, hBcov⟩ := isCovariation_brownian (P := P.completion) hBQ hBF.hasIndepFutureIncrements
  let Bc : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := B
  let Xc : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := X
  have hXprogFc : IsStronglyProgressive Fc Xc := by
    simpa only [Xc] using
      Kallenberg.Internal.BrownianCalculus.isStronglyProgressive_completed (𝓕 := 𝓕) (P := P) hXprog
  have hXmeas_raw : Measurable (Function.uncurry X) :=
    IsStronglyProgressive.measurable_uncurry hXprog
  have hXQ : MemLp (Function.uncurry Xc) 2 (lebesgueNNReal.prod P.completion) := by
    have h := memLp_prod_completion_of_measurable (P := P) hXmeas_raw hX
    change MemLp (fun p : ℝ≥0 × NullMeasurableSpace Ω P ↦ X p.1 p.2) 2
      (lebesgueNNReal.prod P.completion)
    simpa only [Function.uncurry] using h
  obtain ⟨k, Z, ha, hbound, hlimS⟩ := StepDensity.steps hX hXprog
  let S : ℕ → StepProcess 𝓕 := fun n ↦ dyadicSampledStep (Z n) (ha n) (k n)
  have hElem : ∀ n, (S n).IsElementary := fun n ↦ by
    obtain ⟨C, hC⟩ := hbound n
    exact sampledStep_isElementary (ha n) hC (k n)
  have hSprog : ∀ n, IsStronglyProgressive 𝓕 (S n).toProcess := fun n ↦
    (stepProcess_isStronglyPredictable_and_zero (S n)).1.isStronglyProgressive
  obtain ⟨J, γc, hJ, hγcmem, hγcae, hγcL2, hJbound, hStepQ⟩ :=
    ItoEstimate.integrate (P := P.completion) (F := Fc) (B := Bc) (X := Xc) hFcomp
      NNReal.continuous_coe NNReal.coe_mono
      (by rw [Kallenberg.Internal.BrownianCalculus.pathMeasure_coe_eq_lebesgueNNReal])
      hBclm hBcov hXprogFc hXQ
  have hγcmeas' : @Measurable Ω ℝ (P.completionWithin m le_rfl) _ γc := by
    have h : Measurable (α := NullMeasurableSpace Ω P) γc :=
      (aemeasurable_iff_measurable (μ := P.completion)).1 hγcmem.aestronglyMeasurable.aemeasurable
    exact h
  obtain ⟨γ, hγmeas, hγγcP⟩ :=
    (Measure.measurable_completionWithin_iff m le_rfl P γc).1 hγcmeas'
  let γQ : NullMeasurableSpace Ω P → ℝ := γ
  have hγγcQ : γc =ᵐ[P.completion] γQ := by
    apply Kallenberg.Internal.BrownianCalculus.ae_completion_iff.2
    filter_upwards [hγγcP] with ω hω
    change γc ω = γ ω
    exact hω
  let SQ : ℕ → StepProcess Fc := fun n ↦
    dyadicSampledStep (Z n) (Kallenberg.Internal.BrownianCalculus.adapted_completed (Q := P) (ha n)) (k n)
  let SQint : ℕ → NullMeasurableSpace Ω P → ℝ := fun n ω ↦
    (S n).integral B (n : ℝ≥0) ω
  have hSQ_eq_proc : ∀ n, (SQ n).toProcess = (S n).toProcess := fun _ ↦ rfl
  have hSQ_eq_int : ∀ n, (SQ n).integral B = (S n).integral B := fun _ ↦ rfl
  have htail := tendsto_eLpNorm_timeCut_sub (ν := P) hX
  have hcutBound : ∀ n : ℕ, eLpNorm (Function.uncurry (timeCut (n : ℝ≥0) (S n).toProcess - X)) 2
      (lebesgueNNReal.prod P) ≤
      eLpNorm (Function.uncurry ((S n).toProcess - X)) 2 (lebesgueNNReal.prod P) +
        eLpNorm (Function.uncurry (timeCut (n : ℝ≥0) X - X)) 2
          (lebesgueNNReal.prod P) := fun n ↦
    eLpNorm_timeCut_sub_le (S n).toProcess X (n : ℝ≥0)
  have hupper : Tendsto (fun n ↦
      eLpNorm (Function.uncurry ((S n).toProcess - X)) 2 (lebesgueNNReal.prod P) +
        eLpNorm (Function.uncurry (timeCut (n : ℝ≥0) X - X)) 2
          (lebesgueNNReal.prod P)) atTop (𝓝 0) := by
    have h := hlimS.add htail
    simpa only [S, add_zero] using h
  have hcutlim : Tendsto (fun n : ℕ ↦
      eLpNorm (Function.uncurry (timeCut (n : ℝ≥0) (S n).toProcess - X)) 2
        (lebesgueNNReal.prod P)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (.of_forall fun n ↦ zero_le) (.of_forall fun n ↦ hcutBound n)
  have hcutgrid : Tendsto (fun n : ℕ ↦ eLpNorm (Function.uncurry
      ((fun t ω ↦ if t ≤ (n : ℝ≥0) then (S n).toProcess t ω else 0) - X)) 2
        (lebesgueNNReal.prod P)) atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ ↦ eLpNorm (Function.uncurry
      (timeCut (n : ℝ≥0) (S n).toProcess - X)) 2 (lebesgueNNReal.prod P)) atTop (𝓝 0)
    exact hcutlim
  have hJnat : Tendsto (fun n : ℕ ↦ eLpNorm (J (n : ℝ≥0) - γc) 2 P.completion)
      atTop (𝓝 0) := hγcL2.comp tendsto_natCast_atTop_atTop
  have hQupperBound : ∀ n : ℕ,
      eLpNorm (SQint n - γQ) 2 P.completion ≤
        eLpNorm (Function.uncurry ((S n).toProcess - X)) 2 (lebesgueNNReal.prod P) +
          eLpNorm (J (n : ℝ≥0) - γc) 2 P.completion := by
    intro n
    have hγeq : eLpNorm (SQint n - γQ) 2 P.completion =
        eLpNorm (SQint n - γc) 2 P.completion := by
      apply eLpNorm_congr_ae
      filter_upwards [hγγcQ] with ω hω
      simp [hω]
    rw [hγeq]
    have hsplit : SQint n - γc =
        (SQint n - J (n : ℝ≥0)) + (J (n : ℝ≥0) - γc) := by
      funext ω
      simp only [SQint, Pi.sub_apply, Pi.add_apply]
      ring
    rw [hsplit]
    have htri := eLpNorm_add_le (μ := P.completion) (p := (2 : ℝ≥0∞))
      (f := SQint n - J (n : ℝ≥0))
      (g := J (n : ℝ≥0) - γc) (by norm_num)
    have hstep : eLpNorm (SQint n - J (n : ℝ≥0)) 2 P.completion ≤
        eLpNorm (Function.uncurry ((S n).toProcess - X)) 2 (lebesgueNNReal.prod P) := by
      have h1 := hStepQ (SQ n) (n : ℝ≥0)
      have h2 : eLpNorm (Function.uncurry ((SQ n).toProcess - Xc)) 2
          (lebesgueNNReal.prod P.completion) =
          eLpNorm (Function.uncurry ((S n).toProcess - X)) 2 (lebesgueNNReal.prod P) := by
        have hmeas : Measurable (fun p : ℝ≥0 × Ω ↦
            (S n).toProcess p.1 p.2 - X p.1 p.2) :=
          (IsStronglyProgressive.measurable_uncurry (hSprog n)).sub hXmeas_raw
        have hraw := eLpNorm_prod_completion_eq_of_measurable (P := P) hmeas
        change eLpNorm (fun p : ℝ≥0 × NullMeasurableSpace Ω P =>
          (S n).toProcess p.1 p.2 - X p.1 p.2) 2 (lebesgueNNReal.prod P.completion) =
          eLpNorm (fun p : ℝ≥0 × Ω ↦
            (S n).toProcess p.1 p.2 - X p.1 p.2) 2 (lebesgueNNReal.prod P)
        exact hraw
      change eLpNorm (SQint n - J (n : ℝ≥0)) 2 P.completion ≤
        eLpNorm (Function.uncurry ((SQ n).toProcess - Xc)) 2
          (lebesgueNNReal.prod P.completion) at h1
      rw [h2] at h1
      exact h1
    exact htri.trans (add_le_add hstep le_rfl)
  have hlimγQ : Tendsto (fun n : ℕ ↦ eLpNorm (SQint n - γQ) 2 P.completion)
      atTop (𝓝 0) := by
    have hupperQ := hlimS.add hJnat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (.of_forall fun n ↦ zero_le) (.of_forall fun n ↦ hQupperBound n)
    simpa only [S, add_zero] using hupperQ
  have hlimγP : Tendsto (fun n : ℕ ↦ eLpNorm ((S n).integral B (n : ℝ≥0) - γ) 2 P)
      atTop (𝓝 0) := by
    refine hlimγQ.congr' (.of_forall fun n ↦ ?_)
    have hraw := eLpNorm_completion_eq_of_measurable (P := P)
      ((measurable_dyadicSampledStep_integral hBm (ha n) (k n) (n : ℝ≥0)).sub hγmeas)
    change eLpNorm (fun ω : NullMeasurableSpace Ω P ↦
        ((S n).integral B (n : ℝ≥0) - γ) ω) 2 P.completion =
      eLpNorm ((S n).integral B (n : ℝ≥0) - γ) 2 P
    exact hraw
  have hBζ' : ∀ t, ∃ ht : lebesgueNNReal (Set.Ioc 0 t) ≠ ∞,
      B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)) := fun t ↦
    ⟨measure_Ioc_ne_top le_rfl 0 t, hBζ t⟩
  have hfilter : ∀ a, 𝓕 a ≤ P.completionWithin
      (⨆ (u : ℝ≥0) (_ : u ≤ a), MeasurableSpace.comap (B u) inferInstance)
      (rawPast_le hBm a) := by
    intro a
    change 𝓕 a ≤ P.completionWithin
      (⨆ (u : ℝ≥0) (_ : u ≤ a), MeasurableSpace.comap (B u) inferInstance)
      (iSup₂_le fun u _ ↦ (hBm u).comap_le)
    rw [h𝓕ind]
    change (⨆ (u : ℝ≥0) (_ : u ≤ a), MeasurableSpace.comap (B u) inferInstance) ≤ _
    exact P.le_completionWithin _ _
  obtain ⟨Y, hver, hdiv⟩ := TerminalDuality.gridLimit (μ := lebesgueNNReal) le_rfl hζ hζm hBm hBζ'
    hfilter ha hbound (fun n ↦ (n : ℝ≥0)) hX hcutgrid hlimγP
  have hterm : IsTerminalIntegral Fc P.completion (fun _ : Unit ↦ B) (fun _ ↦ X) γ := by
    refine ⟨fun _ ↦ J, fun _ ↦ ?_, ?_⟩
    · simpa only [Bc] using hJ
    · filter_upwards [hγcae, hγγcQ] with ω hω hωeq
      simp only [Finset.univ_unique, Finset.sum_singleton]
      change Tendsto (fun t ↦ J t ω) atTop (𝓝 (γQ ω))
      rw [← hωeq]
      exact hω
  refine ⟨Y, γ, hver, hdiv, hterm, S, hElem, ?_, ?_⟩
  · simpa only [S] using hlimS
  · exact hlimγP

namespace RawTerminal

set_option linter.style.haveILetI false in
/-- On the unit interval, a progressive square-integrable process vanishing after time one has a
divergence equal to its time-one stochastic integral; the stochastic integral is taken for the
completed filtration and measure, while the version and the integrand are measurable for the
original filtration. -/
theorem stopped {Ω : Type u} {m : MeasurableSpace Ω}
    {ζ : Lp ℝ 2 (lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0))) → Ω → ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] {B X : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    (hBζ : ∀ t, ∃ ht : (lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0))) (Set.Ioc 0 t) ≠ ∞,
      B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    (hBm : ∀ t, Measurable (B t)) (h𝓕 : 𝓕 = Filtration.induced B hBm)
    (hX : MemLp (Function.uncurry X) 2 (lebesgueNNReal.prod P))
    (hXprog : IsStronglyProgressive 𝓕 X)
    (hXzero : ∀ t : ℝ≥0, 1 < t → X t = 0)
    (hFrc : (𝓕.completed P).IsRightContinuous)
    (hFcomp : (𝓕.completed P).IsCompleteFor P.completion)
    (hBclm : IsContinuousLocalMartingale (𝓕.completed P) P.completion B)
    (hBcov : IsCovariation (𝓕.completed P) P.completion B B
      (fun t _ ↦ ((min t 1 : ℝ≥0) : ℝ))) :
    ∃ (Y : Ω → Lp ℝ 2 (lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0)))) (J : ℝ≥0 → Ω → ℝ),
      IsLpProcessVersion ζ P X Y ∧ HasDivergence ζ P Y (J 1) ∧
      IsStochasticIntegral (𝓕.completed P) P.completion B X J ∧
      Adapted 𝓕 J ∧
      eLpNorm (J 1) 2 P ≤ eLpNorm (Function.uncurry X) 2 (lebesgueNNReal.prod P) := by
  classical
  letI sigmaFiniteLebesgueNNReal : SigmaFinite lebesgueNNReal :=
    Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  letI probabilityCompletion : IsProbabilityMeasure P.completion :=
    Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion P
  let Fc := 𝓕.completed P
  letI hFrc_rawterminal : Fc.IsRightContinuous := hFrc
  let Bc : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := B
  let Xc : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := X
  have hXprogFc : IsStronglyProgressive Fc Xc := by
    simpa only [Xc] using
      Kallenberg.Internal.BrownianCalculus.isStronglyProgressive_completed (𝓕 := 𝓕) (P := P) hXprog
  have hXmeas_raw : Measurable (Function.uncurry X) :=
    IsStronglyProgressive.measurable_uncurry hXprog
  have hXQ : MemLp (Function.uncurry Xc) 2 (lebesgueNNReal.prod P.completion) := by
    have h := memLp_prod_completion_of_measurable (P := P) hXmeas_raw hX
    change MemLp (fun p : ℝ≥0 × NullMeasurableSpace Ω P ↦ X p.1 p.2) 2
      (lebesgueNNReal.prod P.completion)
    simpa only [Function.uncurry] using h
  let q : ℝ≥0 → ℝ := fun t ↦ ((min t 1 : ℝ≥0) : ℝ)
  have hqc : Continuous q := by
    dsimp [q]
    fun_prop
  have hqm : Monotone q := by
    intro a b hab
    exact NNReal.coe_mono (min_le_min_right 1 hab)
  have hqle : pathMeasure q ≤ lebesgueNNReal := by
    dsimp [q]
    rw [Kallenberg.Internal.BrownianCalculus.pathMeasure_min_one]
    exact Measure.restrict_le_self
  have hBclm_c : IsContinuousLocalMartingale Fc P.completion Bc := by
    simpa only [Bc] using hBclm
  have hBcov_c : IsCovariation Fc P.completion Bc Bc (fun t _ ↦ q t) := by
    simpa only [Bc, q] using hBcov
  obtain ⟨J, γc, hJ, -, -, -, hJbound, hStepQ⟩ :=
    ItoEstimate.integrate (P := P.completion) (F := Fc) (B := Bc) (X := Xc)
      hFcomp hqc hqm hqle hBclm_c hBcov_c hXprogFc hXQ
  let Jraw : ℝ≥0 → Ω → ℝ := J
  have hJad : Adapted Fc Jraw := by
    simpa only [Jraw] using hJ.isContinuousLocalMartingale.stronglyAdapted.adapted
  obtain ⟨J', G, hJ'prog, hGmeas, hGcont, hgood⟩ :=
    Kallenberg.Internal.BrownianCalculus.exists_progressive_version_of_adapted_completed
      (𝓕 := 𝓕) (P := P) (Y := Jraw) hJad
  have hJcontQ : ∀ᵐ ω ∂P.completion, Continuous fun t ↦ Jraw t ω :=
    hJ.isContinuousLocalMartingale.continuous
  have hJcontP : ∀ᵐ ω ∂P, Continuous fun t ↦ Jraw t ω :=
    Kallenberg.Internal.BrownianCalculus.ae_completion_iff.1 hJcontQ
  have hJindistP : Indistinguishable P J' Jraw := by
    filter_upwards [hJcontP, hgood] with ω hcont hgoodω
    intro t
    exact (hgoodω t hcont.continuousOn).2 t le_rfl
  have hJindistQraw : Indistinguishable P.completion Jraw J' := by
    apply Kallenberg.Internal.BrownianCalculus.ae_completion_iff.2
    filter_upwards [hJindistP] with ω hω
    intro t
    exact (hω t).symm
  have hJ'stoch : IsStochasticIntegral Fc P.completion Bc Xc J' :=
    isStochasticIntegral_congr hFcomp hJ (Indistinguishable.refl P.completion Bc)
      (by simpa only [Jraw] using hJindistQraw)
  have hJ'1meas : Measurable (J' 1) :=
    (hJ'prog.stronglyAdapted.adapted 1).mono (𝓕.le 1) le_rfl
  have hJ'1eqJQ : eLpNorm (fun ω : NullMeasurableSpace Ω P ↦ J' 1 ω) 2 P.completion =
      eLpNorm (J 1) 2 P.completion := by
    apply eLpNorm_congr_ae
    filter_upwards [hJindistQraw] with ω hω
    have h1 := hω (1 : ℝ≥0)
    simpa only [Jraw] using h1.symm
  have hJ'1norm_eq : eLpNorm (J' 1) 2 P = eLpNorm (J 1) 2 P.completion := by
    rw [← eLpNorm_completion_eq_of_measurable (P := P) hJ'1meas]
    exact hJ'1eqJQ
  have hXnorm_eq : eLpNorm (Function.uncurry Xc) 2 (lebesgueNNReal.prod P.completion) =
      eLpNorm (Function.uncurry X) 2 (lebesgueNNReal.prod P) := by
    have h := eLpNorm_prod_completion_eq_of_measurable (P := P) hXmeas_raw
    change eLpNorm (fun p : ℝ≥0 × NullMeasurableSpace Ω P ↦ X p.1 p.2) 2
      (lebesgueNNReal.prod P.completion) =
      eLpNorm (Function.uncurry X) 2 (lebesgueNNReal.prod P)
    simpa only [Function.uncurry] using h
  have hJ1boundP : eLpNorm (J' 1) 2 P ≤
      eLpNorm (Function.uncurry X) 2 (lebesgueNNReal.prod P) := by
    calc
      eLpNorm (J' 1) 2 P = eLpNorm (J 1) 2 P.completion := hJ'1norm_eq
      _ ≤ eLpNorm (Function.uncurry Xc) 2 (lebesgueNNReal.prod P.completion) := hJbound 1
      _ = eLpNorm (Function.uncurry X) 2 (lebesgueNNReal.prod P) := hXnorm_eq
  obtain ⟨k, Z, ha, hbound, hlimS⟩ := StepDensity.steps hX hXprog
  let S : ℕ → StepProcess 𝓕 := fun n ↦ dyadicSampledStep (Z n) (ha n) (k n)
  let SQ : ℕ → StepProcess Fc := fun n ↦
    dyadicSampledStep (Z n) (Kallenberg.Internal.BrownianCalculus.adapted_completed (Q := P) (ha n)) (k n)
  have hSQ_eq_proc : ∀ n, (SQ n).toProcess = (S n).toProcess := fun _ ↦ rfl
  have hSQ_eq_int : ∀ n, (SQ n).integral B = (S n).integral B := fun _ ↦ rfl
  have hSprog : ∀ n, IsStronglyProgressive 𝓕 (S n).toProcess := fun n ↦
    (stepProcess_isStronglyPredictable_and_zero (S n)).1.isStronglyProgressive
  have hstepQbound : ∀ n : ℕ,
      eLpNorm ((SQ n).integral Bc (1 : ℝ≥0) - J 1) 2 P.completion ≤
        eLpNorm (Function.uncurry ((S n).toProcess - X)) 2 (lebesgueNNReal.prod P) := by
    intro n
    have h1 := hStepQ (SQ n) (1 : ℝ≥0)
    have h2 : eLpNorm (Function.uncurry ((SQ n).toProcess - Xc)) 2
        (lebesgueNNReal.prod P.completion) =
        eLpNorm (Function.uncurry ((S n).toProcess - X)) 2 (lebesgueNNReal.prod P) := by
      have hmeas : Measurable (fun p : ℝ≥0 × Ω ↦
          (S n).toProcess p.1 p.2 - X p.1 p.2) :=
        (IsStronglyProgressive.measurable_uncurry (hSprog n)).sub hXmeas_raw
      have hraw := eLpNorm_prod_completion_eq_of_measurable (P := P) hmeas
      change eLpNorm (fun p : ℝ≥0 × NullMeasurableSpace Ω P ↦
        (S n).toProcess p.1 p.2 - X p.1 p.2) 2 (lebesgueNNReal.prod P.completion) =
        eLpNorm (fun p : ℝ≥0 × Ω ↦
          (S n).toProcess p.1 p.2 - X p.1 p.2) 2 (lebesgueNNReal.prod P)
      exact hraw
    rw [h2] at h1
    exact h1
  have hrawQeq : ∀ n : ℕ,
      eLpNorm (fun ω : NullMeasurableSpace Ω P ↦
          ((S n).integral B (1 : ℝ≥0) - J' 1) ω) 2 P.completion =
        eLpNorm ((SQ n).integral Bc (1 : ℝ≥0) - J 1) 2 P.completion := by
    intro n
    apply eLpNorm_congr_ae
    filter_upwards [hJindistQraw] with ω hω
    have hJeq : J 1 ω = J' 1 ω := hω (1 : ℝ≥0)
    have hS : (SQ n).integral Bc (1 : ℝ≥0) ω = (S n).integral B (1 : ℝ≥0) ω := by
      simpa only [Bc] using congrFun (congrFun (hSQ_eq_int n) (1 : ℝ≥0)) ω
    simp only [Pi.sub_apply]
    rw [hS, hJeq]
    rfl
  have hlimγP : Tendsto (fun n : ℕ ↦ eLpNorm
      ((S n).integral B (1 : ℝ≥0) - J' 1) 2 P) atTop (𝓝 0) := by
    have hboundγ : ∀ n : ℕ, eLpNorm ((S n).integral B (1 : ℝ≥0) - J' 1) 2 P ≤
        eLpNorm (Function.uncurry ((S n).toProcess - X)) 2 (lebesgueNNReal.prod P) := by
      intro n
      have hmeasE : Measurable ((S n).integral B (1 : ℝ≥0) - J' 1) :=
        (measurable_dyadicSampledStep_integral hBm (ha n) (k n) (1 : ℝ≥0)).sub
          hJ'1meas
      have htransfer : eLpNorm ((S n).integral B (1 : ℝ≥0) - J' 1) 2 P =
          eLpNorm (fun ω : NullMeasurableSpace Ω P ↦
            ((S n).integral B (1 : ℝ≥0) - J' 1) ω) 2 P.completion :=
        (eLpNorm_completion_eq_of_measurable (P := P) hmeasE).symm
      rw [htransfer, hrawQeq n]
      exact hstepQbound n
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [S] using hlimS) (.of_forall fun _ ↦ zero_le) (.of_forall fun n ↦ hboundγ n)
  let ν₁ : Measure ℝ≥0 := lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0))
  have hXν : MemLp (Function.uncurry X) 2 (ν₁.prod P) := by
    let s : Set (ℝ≥0 × Ω) := Set.Iic (1 : ℝ≥0) ×ˢ Set.univ
    have hs : MeasurableSet s := measurableSet_Iic.prod MeasurableSet.univ
    have hνeq : ν₁.prod P = (lebesgueNNReal.prod P).restrict s :=
      Measure.restrict_prod_eq_prod_univ (μ := lebesgueNNReal) (ν := P) (s := Set.Iic (1 : ℝ≥0))
    have hXzero' : ∀ᵐ p ∂(lebesgueNNReal.prod P).restrict (Set.Ioi (1 : ℝ≥0) ×ˢ Set.univ),
        X p.1 p.2 = 0 := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
      exact congrFun (hXzero p.1 hp.1) p.2
    have hind : s.indicator (Function.uncurry X) =ᵐ[lebesgueNNReal.prod P] Function.uncurry X := by
      apply ae_of_ae_restrict_of_ae_restrict_compl s
      · filter_upwards [ae_restrict_mem hs] with p hp
        simp only [Set.indicator_of_mem hp]
      · have hcompl : sᶜ = Set.Ioi (1 : ℝ≥0) ×ˢ (Set.univ : Set Ω) := by
          ext p
          simp [s]
        have hXzero'' : ∀ᵐ p ∂(lebesgueNNReal.prod P).restrict sᶜ, X p.1 p.2 = 0 := by
          rwa [hcompl]
        filter_upwards [ae_restrict_mem hs.compl, hXzero''] with p hp hpzero
        have hpnot : p ∉ s := hp
        simp only [Set.indicator_of_notMem hpnot]
        exact hpzero.symm
    rw [memLp_iff, hνeq,
      ← eLpNorm_indicator_eq_eLpNorm_restrict (μ := lebesgueNNReal.prod P) (p := (2 : ℝ≥0∞))
        hs.nullMeasurableSet]
    rw [eLpNorm_congr_ae hind]
    exact memLp_iff.mp hX
  have hcutgrid : Tendsto (fun n : ℕ ↦ eLpNorm (Function.uncurry
      ((fun t ω ↦ if t ≤ (1 : ℝ≥0) then (S n).toProcess t ω else 0) - X)) 2
        (ν₁.prod P)) atTop (𝓝 0) := by
    have hboundcut : ∀ n : ℕ, eLpNorm (Function.uncurry
        ((fun t ω ↦ if t ≤ (1 : ℝ≥0) then (S n).toProcess t ω else 0) - X)) 2
          (ν₁.prod P) ≤
        eLpNorm (Function.uncurry ((S n).toProcess - X)) 2 (lebesgueNNReal.prod P) := by
      intro n
      have hνeq : ν₁.prod P =
          (lebesgueNNReal.prod P).restrict (Set.Iic (1 : ℝ≥0) ×ˢ Set.univ) :=
        Measure.restrict_prod_eq_prod_univ (μ := lebesgueNNReal) (ν := P) (s := Set.Iic (1 : ℝ≥0))
      rw [hνeq]
      have hcongr : eLpNorm (Function.uncurry
          ((fun t ω ↦ if t ≤ (1 : ℝ≥0) then (S n).toProcess t ω else 0) - X)) 2
            ((lebesgueNNReal.prod P).restrict (Set.Iic (1 : ℝ≥0) ×ˢ Set.univ)) =
          eLpNorm (Function.uncurry ((S n).toProcess - X)) 2
            ((lebesgueNNReal.prod P).restrict (Set.Iic (1 : ℝ≥0) ×ˢ Set.univ)) := by
        apply eLpNorm_congr_ae
        filter_upwards [ae_restrict_mem (measurableSet_Iic.prod MeasurableSet.univ)] with p hp
        have ht : p.1 ≤ 1 := hp.1
        change (if p.1 ≤ 1 then (S n).toProcess p.1 p.2 else 0) - X p.1 p.2 =
          (S n).toProcess p.1 p.2 - X p.1 p.2
        rw [ite_eq_left ht]
      rw [hcongr]
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [S] using hlimS) (.of_forall fun _ ↦ zero_le) (.of_forall fun n ↦ hboundcut n)
  have hfilter : ∀ a, 𝓕 a ≤ P.completionWithin
      (⨆ (u : ℝ≥0) (_ : u ≤ a), MeasurableSpace.comap (B u) inferInstance)
      (rawPast_le hBm a) := by
    intro a
    change 𝓕 a ≤ P.completionWithin
      (⨆ (u : ℝ≥0) (_ : u ≤ a), MeasurableSpace.comap (B u) inferInstance)
      (iSup₂_le fun u _ ↦ (hBm u).comap_le)
    rw [h𝓕]
    change (⨆ (u : ℝ≥0) (_ : u ≤ a), MeasurableSpace.comap (B u) inferInstance) ≤ _
    exact P.le_completionWithin _ _
  obtain ⟨Y, hver, hdiv⟩ := TerminalDuality.gridLimit (μ := ν₁) Measure.restrict_le_self hζ hζm hBm
    (fun t ↦ hBζ t) hfilter ha hbound (fun _ ↦ 1) hXν
    (by simpa only [S] using hcutgrid) (by simpa only [S] using hlimγP)
  have hJ'stoch' : IsStochasticIntegral (𝓕.completed P) P.completion B X J' := by
    simpa only [Fc, Bc, Xc] using hJ'stoch
  have hJ'adapted : Adapted 𝓕 J' := hJ'prog.stronglyAdapted.adapted
  exact ⟨Y, J', hver, hdiv, hJ'stoch', hJ'adapted, hJ1boundP⟩

end RawTerminal

end

end Kallenberg.Internal.MalliavinCalculus
