/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.NovikovCondition
public import Kallenberg.Internal.BrownianCalculus.BrownianFiltration
public import Kallenberg.Internal.BrownianCalculus.IsotropicMartingales
public import Kallenberg.Internal.BrownianCalculus.Completion
public import Kallenberg.Internal.BrownianCalculus.EuclideanOne

/-! # Auxiliary results: Wald's identity for the exponential of a Brownian motion

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Novikov`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

section Auxiliary

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

end Auxiliary

section BrownianAugmentation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- A real Brownian motion for a filtration is a Brownian motion for its augmentation. -/
private lemma isFiltrationBrownianReal_augmentation {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFiltrationBrownianReal 𝓕 P B) :
    @IsFiltrationBrownianReal (NullMeasurableSpace Ω P) NullMeasurableSpace.instMeasurableSpace
      (𝓕.augmentation P) P.completion B := by
  let Bvec : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ realToEuclideanOne (B t ω)
  have hBvec : IsFiltrationBrownianVec 𝓕 P Bvec := by
    refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro i
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        simpa [Bvec, realToEuclideanOne_apply] using hB.isBrownianReal
      · exact iIndepFun.of_subsingleton
    · refine ⟨fun t ↦ ?_, fun s ↦ ?_⟩
      · exact realToEuclideanOne.measurable.comp (hB.hasIndepFutureIncrements.adapted t)
      · let WPath : Ω → (ℝ≥0 → ℝ) := fun ω t ↦ B (s + t) ω - B s ω
        let BPath : Ω → (ℝ≥0 → EuclideanSpace ℝ (Fin 1)) :=
          fun ω t ↦ Bvec (s + t) ω - Bvec s ω
        have hPathEq : BPath = realPathToEuclideanOne ∘ WPath := by
          funext ω t
          simp only [BPath, WPath, Function.comp_apply, realPathToEuclideanOne_apply, Bvec]
          exact (realToEuclideanOne_sub _ _).symm
        have hcomap : MeasurableSpace.comap BPath inferInstance =
            MeasurableSpace.comap WPath inferInstance := by
          rw [hPathEq, ← MeasurableSpace.comap_comp]
          rw [realPathToEuclideanOne.measurableEmbedding.comap_eq]
        have hcomap' : MeasurableSpace.comap
              (fun ω (t : ℝ≥0) => Bvec (s + t) ω - Bvec s ω) inferInstance =
            MeasurableSpace.comap WPath inferInstance := by
          simpa [BPath, WPath] using hcomap
        rw [hcomap']
        exact hB.hasIndepFutureIncrements.indep s
  have hBvecc : IsFiltrationBrownianVec (𝓕.augmentation P) P.completion Bvec :=
    isFiltrationBrownianVec_augmentation hBvec
  have hreal : @IsBrownianReal (NullMeasurableSpace Ω P)
      NullMeasurableSpace.instMeasurableSpace B P.completion := by
    have h0 := hBvecc.isBrownianVec.isBrownianReal 0
    change @IsBrownianReal (NullMeasurableSpace Ω P)
      NullMeasurableSpace.instMeasurableSpace (fun t ω => B t ω) P.completion at h0
    convert h0 using 2
  refine ⟨hreal, ⟨?_, ?_⟩⟩
  · intro t
    have hmeas : Measurable[𝓕.augmentation P t] (Bvec t) :=
      hBvecc.hasIndepFutureIncrements.adapted t
    have hproj : Measurable fun x : EuclideanSpace ℝ (Fin 1) => x 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
    have hfun : (B t : NullMeasurableSpace Ω P → ℝ) =
        (fun x : EuclideanSpace ℝ (Fin 1) => x 0) ∘ Bvec t := by
      funext ω
      simp [Bvec, realToEuclideanOne_apply]
    rw [hfun]
    exact hproj.comp hmeas
  · intro s
    let g : NullMeasurableSpace Ω P → (ℝ≥0 → EuclideanSpace ℝ (Fin 1)) :=
      fun ω t ↦ Bvec (s + t) ω - Bvec s ω
    let proj : (ℝ≥0 → EuclideanSpace ℝ (Fin 1)) → (ℝ≥0 → ℝ) := fun f t ↦ f t 0
    have hproj : Measurable proj := by
      refine Measurable.of_eval fun t => ?_
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).measurable.comp (measurable_pi_apply t)
    have hcomp : (fun (ω : NullMeasurableSpace Ω P) (t : ℝ≥0) =>
        B (s + t) ω - B s ω) = proj ∘ g := by
      funext ω t
      simp [proj, g, Bvec, realToEuclideanOne_apply]
    rw [hcomp]
    have hle : MeasurableSpace.comap proj (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) ≤
        (inferInstance : MeasurableSpace (ℝ≥0 → EuclideanSpace ℝ (Fin 1))) := hproj.comap_le
    have hle' : (MeasurableSpace.comap proj (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))).comap g ≤
        MeasurableSpace.comap g
          (inferInstance : MeasurableSpace (ℝ≥0 → EuclideanSpace ℝ (Fin 1))) :=
      MeasurableSpace.comap_mono hle
    rw [← MeasurableSpace.comap_comp (m := (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)))
      (f := proj) (g := g)]
    exact indep_of_indep_of_le_left (hBvecc.hasIndepFutureIncrements.indep s) hle'

/-- The terminal value of the stopped clock is the stopping time itself, in `[0, ∞]`. -/
private lemma terminalValue_stoppedProcess_time {τ : Ω → WithTop ℝ≥0} (ω : Ω) :
    terminalValue (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) τ) ω = (τ ω : ℝ≥0∞) := by
  cases hτ : τ ω with
  | top =>
      change terminalValue (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) τ) ω = ⊤
      refine le_antisymm le_top ?_
      rw [terminalValue]
      have hval (t : ℝ≥0) :
          (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) τ) t ω = (t : ℝ) := by
        rw [stoppedProcess]
        have hmin : min ((t : ℝ≥0) : WithTop ℝ≥0) (τ ω) = ((t : ℝ≥0) : WithTop ℝ≥0) := by
          rw [hτ, min_eq_left]
          exact le_top
        rw [hmin]
        rfl
      simp_rw [hval]
      have hsup : (⨆ t : ℝ≥0, ENNReal.ofReal (t : ℝ)) = ⊤ := by
        rw [iSup_eq_top]
        intro b hb
        have hbne : b ≠ ⊤ := hb.ne
        let r : ℝ≥0 := ⟨b.toReal + 1, by positivity⟩
        refine ⟨r, ?_⟩
        have hr : (r : ℝ) = b.toReal + 1 := rfl
        rw [hr]
        exact (ENNReal.lt_ofReal_iff_toReal_lt hbne).2 (by linarith)
      rw [hsup]
  | coe r =>
      change terminalValue (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) τ) ω = (r : ℝ≥0∞)
      rw [terminalValue]
      have hval (t : ℝ≥0) :
          (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) τ) t ω =
            ((min t r : ℝ≥0) : ℝ) := by
        rw [stoppedProcess]
        have hmin : min ((t : ℝ≥0) : WithTop ℝ≥0) (τ ω) =
            ((min t r : ℝ≥0) : WithTop ℝ≥0) := by
          rw [hτ, WithTop.coe_min]
        rw [hmin]
        rfl
      simp_rw [hval]
      have hR : (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := by simp
      rw [hR]
      apply le_antisymm
      · refine iSup_le fun t => ?_
        refine ENNReal.ofReal_le_ofReal ?_
        have hle : (min t r : ℝ≥0) ≤ r := min_le_right _ _
        exact_mod_cast hle
      · have h : ENNReal.ofReal (r : ℝ) ≤
            ⨆ t : ℝ≥0, ENNReal.ofReal ((min t r : ℝ≥0) : ℝ) := by
          refine le_iSup_of_le r ?_
          simp
        exact h

/-- At a finite stopping time, the terminal value does not depend on the value prescribed at
infinity. -/
private lemma stoppedValueWithTop_eq_of_lt_top {X : ℝ≥0 → Ω → ℝ} {ξ η : Ω → ℝ}
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} (hω : τ ω < ⊤) :
    stoppedValueWithTop X ξ τ ω = stoppedValueWithTop X η τ ω := by
  cases h : τ ω with
  | top => exact absurd h hω.ne
  | coe t =>
      unfold stoppedValueWithTop
      rw [h, WithTop.map_coe, WithTop.untopD_coe, WithTop.untopD_coe]

/-- At a finite stopping time, the stopped clock takes the finite value of that time. -/
private lemma stoppedProcess_time_apply_of_eq_coe {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    {r : ℝ≥0} (hτ : τ ω = (r : WithTop ℝ≥0)) (t : ℝ≥0) :
    stoppedProcess (fun (s : ℝ≥0) (_ : Ω) ↦ (s : ℝ)) τ t ω = ((min t r : ℝ≥0) : ℝ) := by
  rw [stoppedProcess]
  have hmin : min ((t : ℝ≥0) : WithTop ℝ≥0) (τ ω) =
      ((min t r : ℝ≥0) : WithTop ℝ≥0) := by
    rw [hτ, WithTop.coe_min]
  rw [hmin]
  rfl

/-- At a finite stopping time, the stopped Brownian motion is constant after that time. -/
private lemma stoppedProcess_brownian_apply_of_eq_coe
    (B : ℝ≥0 → Ω → ℝ) {τ : Ω → WithTop ℝ≥0} {ω : Ω}
    {r : ℝ≥0} (hτ : τ ω = (r : WithTop ℝ≥0)) (t : ℝ≥0) (ht : r ≤ t) :
    stoppedProcess B τ t ω = B r ω := by
  rw [stoppedProcess]
  have hmin : min ((t : ℝ≥0) : WithTop ℝ≥0) (τ ω) = ((r : ℝ≥0) : WithTop ℝ≥0) := by
    rw [hτ, min_eq_right (WithTop.coe_le_coe.2 ht)]
  rw [hmin]
  rfl

/-- Along natural times, the stopped real exponential converges at a finite stopping time. -/
private lemma tendsto_stopped_realExponential_nat
    (B : ℝ≥0 → Ω → ℝ) {τ : Ω → WithTop ℝ≥0} {ω : Ω} (hω : τ ω < ⊤) :
    Tendsto (fun n : ℕ =>
      realExponential (stoppedProcess B τ) (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) τ)
        (n : ℝ≥0) ω) atTop
      (𝓝 ((stoppedValueWithTop (realExponential B fun t _ ↦ (t : ℝ)) 0 τ) ω)) := by
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (lt_top_iff_ne_top.mp hω)
  have hr' : τ ω = (r : WithTop ℝ≥0) := hr.symm
  obtain ⟨N, hN⟩ := exists_nat_ge (r : ℝ)
  have hNr : r ≤ (N : ℝ≥0) := by exact_mod_cast hN
  have hL : (stoppedValueWithTop (realExponential B fun t _ ↦ (t : ℝ)) 0 τ) ω =
      Real.exp (B r ω - (r : ℝ) / 2) := by
    unfold stoppedValueWithTop realExponential
    rw [hr', WithTop.map_coe, WithTop.untopD_coe]
  have hFn (n : ℕ) (hn : r ≤ (n : ℝ≥0)) :
      realExponential (stoppedProcess B τ) (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) τ)
        (n : ℝ≥0) ω = Real.exp (B r ω - (r : ℝ) / 2) := by
    rw [realExponential, stoppedProcess_brownian_apply_of_eq_coe B hr' (n : ℝ≥0) hn,
      stoppedProcess_time_apply_of_eq_coe hr' (n : ℝ≥0)]
    have hminr : min (n : ℝ≥0) r = r := min_eq_right hn
    rw [hminr]
  rw [hL]
  refine Tendsto.congr' ?_ (tendsto_const_nhds (x := Real.exp (B r ω - (r : ℝ) / 2)))
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (hFn n (hNr.trans (by exact_mod_cast hn))).symm

end BrownianAugmentation

section MainTheorem

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

local instance waldProbabilityCompletion : IsProbabilityMeasure P.completion :=
  ⟨by change P Set.univ = 1; exact measure_univ⟩

local instance waldAugmentationRightContinuous : (𝓕.augmentation P).IsRightContinuous :=
  (Kallenberg.augmentation_isLeast 𝓕 P).1.1

/-- [kallenberg2021], Lemma 19.25 (Wald's identity): let `B` be a real `𝓕`-Brownian motion and `τ`
an optional time with `E exp (τ / 2) < ∞`, where `exp ∞ = ∞`. Then `τ < ∞` almost surely, and
`E exp (B_τ - τ / 2) = 1`. The variable `ξ` stands for the value at `τ = ∞`, which does not matter.
No condition on the filtration is needed. -/
theorem ae_lt_top_and_integral_stoppedValueWithTop_realExponential_eq_one {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFiltrationBrownianReal 𝓕 P B)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (hint : ∫⁻ ω, halfExp (τ ω) ∂P < ∞) :
    (∀ᵐ ω ∂P, τ ω < ⊤) ∧ ∀ ξ : Ω → ℝ,
      ∫ ω, stoppedValueWithTop (realExponential B fun t _ ↦ (t : ℝ)) ξ τ ω ∂P = 1 := by
  have hae : ∀ᵐ ω ∂P, τ ω < ⊤ := by
    have hτmeas : Measurable (fun ω : Ω ↦ (τ ω : ℝ≥0∞)) :=
      (IsStoppingTime.measurable hτ).mono (IsStoppingTime.measurableSpace_le hτ) le_rfl
    filter_upwards [ae_lt_top (measurable_halfExp.comp hτmeas) hint.ne] with ω hω
    by_contra hnot
    have htop : τ ω = ⊤ := top_le_iff.mp (le_of_not_gt hnot)
    have htopE : (fun ω : Ω ↦ (τ ω : ℝ≥0∞)) ω = (∞ : ℝ≥0∞) := htop
    have : halfExp ((fun ω : Ω ↦ (τ ω : ℝ≥0∞)) ω) = (∞ : ℝ≥0∞) := by
      rw [htopE, halfExp_top_and_halfExp_coe.1]
    exact (ne_of_lt hω) this
  have hB𝓖 : @IsFiltrationBrownianReal (NullMeasurableSpace Ω P)
      NullMeasurableSpace.instMeasurableSpace (𝓕.augmentation P) P.completion B :=
    isFiltrationBrownianReal_augmentation hB
  have h𝓖comp : (𝓕.augmentation P).IsCompleteFor P.completion :=
    (Kallenberg.augmentation_isLeast 𝓕 P).1.2.1
  have hτ𝓖 : IsStoppingTime (𝓕.augmentation P) τ := by
    intro t
    exact (Kallenberg.augmentation_isLeast 𝓕 P).1.2.2 t _ (hτ t)
  have hcovB := Kallenberg.isCovariation_brownian hB𝓖.isBrownianReal
    hB𝓖.hasIndepFutureIncrements
  let M : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := stoppedProcess B τ
  let R : ℝ≥0 → NullMeasurableSpace Ω P → ℝ :=
    stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) τ
  let F : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := realExponential M R
  have hMclm : IsContinuousLocalMartingale (𝓕.augmentation P) P.completion M := by
    change IsContinuousLocalMartingale (𝓕.augmentation P) P.completion (stoppedProcess B τ)
    exact Kallenberg.Internal.StochasticCalculus.isContinuousLocalMartingale_stoppedProcess
      h𝓖comp hcovB.1 hτ𝓖
  have hRcov : IsCovariation (𝓕.augmentation P) P.completion M M R := by
    change IsCovariation (𝓕.augmentation P) P.completion (stoppedProcess B τ) (stoppedProcess B τ)
      (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) τ)
    exact (Kallenberg.Internal.StochasticCalculus.isCovariation_stoppedProcess
      h𝓖comp hcovB.1 hcovB.1 hcovB.2 hτ𝓖).2
  have hM0 : ∀ᵐ ω ∂P.completion, M 0 ω = 0 := by
    have hB0 := hB𝓖.isBrownianReal.toIsPreBrownianReal.eval_zero_ae_eq_zero
    filter_upwards [hB0] with ω hω
    rw [show M 0 ω = B 0 ω by simp [M, stoppedProcess]]
    exact hω
  have hintc : ∫⁻ ω : NullMeasurableSpace Ω P,
      halfExp (terminalValue R ω) ∂P.completion < ∞ := by
    have hterm : (fun ω : NullMeasurableSpace Ω P ↦ halfExp (terminalValue R ω)) =
        fun ω : NullMeasurableSpace Ω P ↦ halfExp (τ ω) := by
      funext ω
      have hRval : terminalValue R ω = (τ ω : ℝ≥0∞) := by
        change terminalValue
          (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) τ) ω = (τ ω : ℝ≥0∞)
        exact terminalValue_stoppedProcess_time ω
      rw [hRval]
    rw [hterm]
    have hτmeas : Measurable (fun ω : Ω ↦ (τ ω : ℝ≥0∞)) :=
      (IsStoppingTime.measurable hτ).mono (IsStoppingTime.measurableSpace_le hτ) le_rfl
    have hmeas : Measurable (fun ω : Ω ↦ halfExp (τ ω)) :=
      measurable_halfExp.comp hτmeas
    rw [lintegral_completion_eq_of_measurable (P := P) hmeas]
    exact hint
  have hnov := martingale_and_uniformIntegrable_realExponential (P := P.completion)
    (𝓕 := 𝓕.augmentation P) h𝓖comp hMclm hM0 hRcov hintc
  let Fn : ℕ → NullMeasurableSpace Ω P → ℝ := fun n ↦ F (n : ℝ≥0)
  let Lc : NullMeasurableSpace Ω P → ℝ :=
    stoppedValueWithTop (realExponential B fun t _ ↦ (t : ℝ)) 0 τ
  have hUI_unif : UnifIntegrable Fn 1 P.completion := by
    rw [unifIntegrable_iff]
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := unifIntegrable_iff.1 hnov.2.1 ε hε
    exact ⟨δ, hδ, fun n s hs ↦ hbound (n : ℝ≥0) s hs⟩
  have hUI_nat : UniformIntegrable Fn 1 P.completion := by
    refine ⟨hUI_unif, ?_⟩
    obtain ⟨C, hC⟩ := hnov.2.2
    exact ⟨C, fun n ↦ hC (n : ℝ≥0)⟩
  have hconv : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion,
      Tendsto (fun n : ℕ ↦ Fn n ω) atTop (𝓝 (Lc ω)) := by
    filter_upwards [show ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, τ ω < ⊤ from hae] with ω hω
    exact tendsto_stopped_realExponential_nat B hω
  have hLmem : MemLp Lc 1 P.completion := hUI_nat.memLp_of_ae_tendsto hconv
  have hL1 : Tendsto (fun n : ℕ ↦ eLpNorm (Fn n - Lc) 1 P.completion) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae (p := 1) le_rfl ENNReal.one_ne_top
      (fun n ↦ hUI_nat.aestronglyMeasurable n) hLmem hUI_nat.1 hconv
  have hF0 : ∀ᵐ ω ∂P.completion, F 0 ω = 1 := by
    filter_upwards [hM0] with ω hω
    have hR0 : R 0 ω = 0 := by simp [R, stoppedProcess]
    simp [F, realExponential, hω, hR0]
  have hF0int : ∫ ω : NullMeasurableSpace Ω P, F 0 ω ∂P.completion = 1 := by
    rw [integral_congr_ae hF0]
    simp
  have hFnint (n : ℕ) : ∫ ω : NullMeasurableSpace Ω P, Fn n ω ∂P.completion = 1 := by
    rw [← hF0int]
    symm
    have h0n : (0 : ℝ≥0) ≤ (n : ℝ≥0) := zero_le
    simpa using hnov.1.setIntegral_eq (i := 0) (j := (n : ℝ≥0)) h0n MeasurableSet.univ
  have hFint_ae : ∀ᶠ n : ℕ in atTop, Integrable (Fn n) P.completion :=
    Eventually.of_forall fun n ↦ memLp_one_iff_integrable.mp (hnov.2.memLp (n : ℝ≥0))
  have hlimint : Tendsto (fun n : ℕ ↦ ∫ ω : NullMeasurableSpace Ω P, Fn n ω ∂P.completion)
      atTop (𝓝 (∫ ω : NullMeasurableSpace Ω P, Lc ω ∂P.completion)) :=
    tendsto_integral_of_L1' (μ := P.completion) (f := Lc) hFint_ae hL1
  have hLint : ∫ ω : NullMeasurableSpace Ω P, Lc ω ∂P.completion = 1 := by
    have hconst : Tendsto (fun n : ℕ ↦ ∫ ω : NullMeasurableSpace Ω P, Fn n ω ∂P.completion)
        atTop (𝓝 1) := by
      have hfun : (fun n : ℕ ↦ ∫ ω : NullMeasurableSpace Ω P, Fn n ω ∂P.completion) =
          fun _ ↦ (1 : ℝ) := by
        funext n
        exact hFnint n
      rw [hfun]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hlimint hconst
  refine ⟨hae, fun ξ ↦ ?_⟩
  let L : Ω → ℝ := fun ω ↦ Lc ω
  let f : Ω → ℝ := stoppedValueWithTop (realExponential B fun t _ ↦ (t : ℝ)) ξ τ
  have hf_eq_L : f =ᵐ[P] L := by
    filter_upwards [hae] with ω hω
    exact stoppedValueWithTop_eq_of_lt_top
      (X := realExponential B fun t _ ↦ (t : ℝ)) (ξ := ξ) (η := 0) hω
  have hL_aemeas : AEMeasurable L P := by
    have hLaemeas_c : AEMeasurable Lc P.completion :=
      hLmem.aestronglyMeasurable.aemeasurable
    have hLmeas_c : Measurable Lc := aemeasurable_iff_measurable.mp hLaemeas_c
    exact NullMeasurable.aemeasurable hLmeas_c
  change ∫ ω : Ω, f ω ∂P = 1
  rw [integral_congr_ae hf_eq_L, ← integral_completion_eq_of_aemeasurable (P := P) hL_aemeas]
  exact hLint

end MainTheorem

end Kallenberg.Internal.BrownianCalculus
