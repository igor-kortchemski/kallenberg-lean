/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.Internal.StochasticGeometry.ScalarFlows
-- `import all` for the private `mvfderiv_real_apply`
import all Kallenberg.Internal.StochasticGeometry.ScalarFlows
import Kallenberg.Internal.StochasticGeometry.RateProblem
import Kallenberg.Internal.StochasticGeometry.AdaptedTests
import Kallenberg.Internal.StochasticGeometry.IdentityHessian
import Kallenberg.Internal.BrownianCalculus.InfiniteClockTimeChange
import Kallenberg.Internal.Feller.CanonicalFellerProcess
import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals

/-! # Auxiliary results: A non-Feller deterministic flow

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.DeterministicDiffusions`.
-/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty
open Kallenberg.Internal.StochasticCalculus

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

local instance cubicEntranceIsFiniteMeasureOnCompacts : IsFiniteMeasureOnCompacts lebesgueNNReal :=
  Kallenberg.Internal.StochasticEquations.isFiniteMeasureOnCompacts_lebesgueNNReal

local instance cubicEntranceSigmaFiniteLebesgueNNReal : SigmaFinite lebesgueNNReal :=
  Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

set_option backward.isDefEq.respectTransparency false in
/-- The smooth vector field `x ↦ -x³` on the line, as a section of the tangent bundle. -/
private noncomputable def cubicField :
    Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯ := by
  refine ⟨fun x : ℝ => (-(x ^ 3) : ℝ), ?_⟩
  intro x
  rw [Bundle.contMDiffAt_section]
  have h : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => -(x ^ 3)) x :=
    ((contDiff_id.pow 3).neg).contMDiff.contMDiffAt
  convert h using 1
  funext y
  simp [trivializationAt_model_space_apply]

/-- The cubic integral curve is jointly continuous in the initial point and the time. -/
private lemma continuous_cub : Continuous fun p : ℝ × ℝ≥0 => ScalarFlows.cub p.1 p.2 := by
  unfold ScalarFlows.cub
  refine Continuous.div continuous_fst ?_ ?_
  · exact Real.continuous_sqrt.comp (by
      fun_prop : Continuous fun p : ℝ × ℝ≥0 => (1 : ℝ) + 2 * (p.2 : ℝ) * p.1 ^ 2)
  · intro p
    have h1 : (0 : ℝ) ≤ (p.2 : ℝ) := p.2.coe_nonneg
    have h2 : (0 : ℝ) ≤ p.1 ^ 2 := sq_nonneg p.1
    have hpos : (0 : ℝ) < 1 + 2 * (p.2 : ℝ) * p.1 ^ 2 := by nlinarith
    exact ne_of_gt (Real.sqrt_pos.mpr hpos)

/-- A continuous function on `ℝ` is measurable for the completion of any measure. -/
private lemma measurable_completion_of_continuous (μ : Measure ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Measurable[NullMeasurableSpace.instMeasurableSpace (α := ℝ) (μ := μ)]
      (fun x : NullMeasurableSpace ℝ μ => g x) := by
  have hle : (inferInstance : MeasurableSpace ℝ) ≤
      (inferInstance : MeasurableSpace (NullMeasurableSpace ℝ μ)) :=
    fun s hs => MeasurableSet.nullMeasurableSet hs
  exact (hg.measurable.mono hle le_rfl)

/-- A strongly measurable process is strongly progressive for the constant filtration. -/
private lemma isStronglyProgressive_constFiltration
    {Ω : Type*} {m : MeasurableSpace Ω}
    {u : ℝ≥0 → Ω → ℝ} (hu : StronglyMeasurable (Function.uncurry u)) :
    IsStronglyProgressive (Filtration.const ℝ≥0 m le_rfl) u := by
  intro i
  have hcomp : StronglyMeasurable (fun p : ℝ≥0 × Ω => u p.1 p.2) := hu
  have hmap : Measurable (fun p : Set.Iic i × Ω => ((p.1 : ℝ≥0), p.2)) := by
    refine Measurable.prodMk ?_ measurable_snd
    exact measurable_subtype_coe.comp measurable_fst
  exact hcomp.comp_measurable hmap

/-- The drift along the cubic integral curve is continuous in `(time, initial point)`. -/
private lemma continuous_drift (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) :
    Continuous fun p : ℝ≥0 × ℝ =>
      mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (ScalarFlows.cub p.2 p.1)
        (cubicField (ScalarFlows.cub p.2 p.1)) := by
  have hderiv : Continuous (deriv (f : ℝ → ℝ)) :=
    (contDiff_infty_iff_deriv.mp f.contMDiff.contDiff).2.continuous
  have h1 : Continuous fun p : ℝ≥0 × ℝ => ScalarFlows.cub p.2 p.1 :=
    continuous_cub.comp (continuous_snd.prodMk continuous_fst)
  have hfun : (fun p : ℝ≥0 × ℝ =>
      mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (ScalarFlows.cub p.2 p.1)
        (cubicField (ScalarFlows.cub p.2 p.1))) =
      fun p : ℝ≥0 × ℝ =>
        deriv (f : ℝ → ℝ) (ScalarFlows.cub p.2 p.1) * (-(ScalarFlows.cub p.2 p.1) ^ 3) := by
    funext p
    exact ScalarFlows.mvfderiv_real_apply (f : ℝ → ℝ) (ScalarFlows.cub p.2 p.1)
      (-(ScalarFlows.cub p.2 p.1) ^ 3)
  rw [hfun]
  exact (hderiv.comp h1).mul ((h1.pow 3).neg)

/-- The `L¹` norm of a continuous path is finite on compact intervals. -/
private lemma lintegral_drift_lt_top_of_continuous {v : ℝ≥0 → ℝ} (hv : Continuous v) (t : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 t, ‖v s‖ₑ ∂lebesgueNNReal < ⊤ := by
  have hint : IntegrableOn v (Set.Icc 0 t) lebesgueNNReal :=
    hv.continuousOn.integrableOn_compact isCompact_Icc
  have hint' : IntegrableOn v (Set.Ioc 0 t) lebesgueNNReal :=
    hint.mono_set Set.Ioc_subset_Icc_self
  simpa [hasFiniteIntegral_iff_enorm] using hint'.2

/-- The pushforward of a probability law by the cubic flow solves the rate problem. -/
private theorem cubic_isRateProblemLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsRateProblemLaw (flatConnection ℝ) cubicField (fun _ => 0)
      (μ.map fun x => ScalarFlows.cub x) := by
  classical
  let m : MeasurableSpace (NullMeasurableSpace ℝ μ) := NullMeasurableSpace.instMeasurableSpace
  let P : Measure (NullMeasurableSpace ℝ μ) := μ.completion
  let 𝓕 : Filtration ℝ≥0 m := Filtration.const ℝ≥0 m le_rfl
  let X : ℝ≥0 → NullMeasurableSpace ℝ μ → ℝ := fun t x => ScalarFlows.cub x t
  have hm : m = NullMeasurableSpace.instMeasurableSpace := rfl
  have hP : IsProbabilityMeasure P := ⟨by
    change μ Set.univ = 1
    exact measure_univ⟩
  have hrc : 𝓕.IsRightContinuous := ⟨fun t => by
    rw [Filtration.const_apply]
    exact Filtration.le _ t⟩
  have hcompl : 𝓕.IsCompleteFor P := by
    refine ⟨?_, ?_⟩
    · exact Measure.completion.isComplete μ
    · intro t A hA
      exact (Measure.completion.isComplete μ).out' A hA
  have hXcont (x : NullMeasurableSpace ℝ μ) : Continuous fun t => X t x :=
    (ScalarFlows.path x).1
  have hXmeas_eval (t : ℝ≥0) : Measurable fun x : NullMeasurableSpace ℝ μ => X t x :=
    measurable_completion_of_continuous μ (continuous_cub.comp (continuous_id.prodMk continuous_const))
  have hXmeas : Measurable (fun (x : NullMeasurableSpace ℝ μ) (t : ℝ≥0) => X t x) := by
    rw [measurable_pi_iff]
    intro t
    exact hXmeas_eval t
  -- Helper facts about the drift
  have hdrift_cont (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) :
      Continuous fun p : ℝ≥0 × ℝ =>
        mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (ScalarFlows.cub p.2 p.1)
          (cubicField (ScalarFlows.cub p.2 p.1)) := continuous_drift f
  have hdrift_meas (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (t : ℝ≥0) :
      Measurable fun x : NullMeasurableSpace ℝ μ =>
        mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (X t x) (cubicField (X t x)) := by
    refine measurable_completion_of_continuous μ ?_
    have hcont : Continuous fun x : ℝ =>
        mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (ScalarFlows.cub x t) (cubicField (ScalarFlows.cub x t)) :=
      (hdrift_cont f).comp (continuous_const.prodMk continuous_id)
    exact hcont
  have hdrift_cont_x (f : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯) (x : NullMeasurableSpace ℝ μ) :
      Continuous fun s : ℝ≥0 =>
        mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (X s x) (cubicField (X s x)) :=
    (hdrift_cont f).comp (continuous_id.prodMk continuous_const)
  have hsol : IsRateMartingaleProblemSolution (flatConnection ℝ) 𝓕 P X
      (fun t ω => cubicField (X t ω)) (fun _ _ => 0) := by
    refine
      { isManifoldSemimartingale := ?_
        symm := ?_
        isStronglyProgressive_drift := ?_
        isStronglyProgressive_diffusion := ?_
        lintegral_drift_lt_top := ?_
        lintegral_diffusion_lt_top := ?_
        isContinuousLocalMartingale := ?_ }
    · refine ⟨Eventually.of_forall hXcont, fun f => ?_⟩
      let A : ℝ≥0 → NullMeasurableSpace ℝ μ → ℝ := fun t x =>
        ∫ s in Set.Ioc 0 t, mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (X s x) (cubicField (X s x)) ∂lebesgueNNReal
      let M : ℝ≥0 → NullMeasurableSpace ℝ μ → ℝ := fun t x => f (X t x) - A t x
      have hM_eq : ∀ t x, M t x = (f : ℝ → ℝ) x := by
        intro t x
        have hp := (ScalarFlows.path x).2 f t
        simp only [M, A, X]
        -- rewrite a(cub) = -cub^3
        have hfun : (fun s : ℝ≥0 =>
            mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (ScalarFlows.cub x s)
              (cubicField (ScalarFlows.cub x s))) =
            fun s : ℝ≥0 => mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (ScalarFlows.cub x s) (-(ScalarFlows.cub x s) ^ 3) := by
          funext s
          rfl
        rw [hfun, hp]
        ring
      refine ⟨M, A, ?_⟩
      refine
        { adapted := ?_
          isContinuousLocalMartingale := ?_
          adapted_variation := ?_
          continuous_variation := ?_
          zero_variation := ?_
          hasLocallyFiniteVariation := ?_
          indistinguishable := ?_ }
      · intro t
        exact measurable_completion_of_continuous μ ((f.contMDiff.continuous).comp
          (continuous_cub.comp (continuous_id.prodMk continuous_const)))
      · have hξ : Measurable fun x : NullMeasurableSpace ℝ μ => (f : ℝ → ℝ) x :=
          measurable_completion_of_continuous μ f.contMDiff.continuous
        have hconst : IsContinuousLocalMartingale 𝓕 P (fun _ x => (f : ℝ → ℝ) x) :=
          (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun x => (f : ℝ → ℝ) x) hξ).1
        refine IsContinuousLocalMartingale.congr hcompl hconst ?_
        exact Eventually.of_forall fun x t => (hM_eq t x).symm
      · intro t
        have hjoint : StronglyMeasurable (Function.uncurry
            fun s x => mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (X s x) (cubicField (X s x))) :=
          stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
            (fun x => hdrift_cont_x f x) (fun t => (hdrift_meas f t).stronglyMeasurable)
        have hsm := hjoint.integral_prod_left' (μ := lebesgueNNReal.restrict (Set.Ioc 0 t))
        exact hsm.measurable
      · filter_upwards with x
        have hv : ∀ t : ℝ≥0, IntegrableOn (fun s : ℝ≥0 =>
            mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (X s x) (cubicField (X s x))) (Set.Ioc 0 t) lebesgueNNReal := by
          intro t
          have hint : IntegrableOn (fun s : ℝ≥0 =>
              mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (X s x) (cubicField (X s x))) (Set.Icc 0 t) lebesgueNNReal :=
            (hdrift_cont_x f x).continuousOn.integrableOn_compact isCompact_Icc
          exact hint.mono_set Set.Ioc_subset_Icc_self
        exact Kallenberg.Internal.StochasticEquations.continuous_integral_Ioc hv
      · filter_upwards with x
        simp [A]
      · filter_upwards with x
        have hv : ∀ t : ℝ≥0, IntegrableOn (fun s : ℝ≥0 =>
            mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (X s x) (cubicField (X s x))) (Set.Ioc 0 t) lebesgueNNReal := by
          intro t
          have hint : IntegrableOn (fun s : ℝ≥0 =>
              mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (X s x) (cubicField (X s x))) (Set.Icc 0 t) lebesgueNNReal :=
            (hdrift_cont_x f x).continuousOn.integrableOn_compact isCompact_Icc
          exact hint.mono_set Set.Ioc_subset_Icc_self
        exact Kallenberg.Internal.StochasticEquations.locallyBoundedVariationOn_integral_Ioc hv
      · exact Eventually.of_forall fun x t => by simp [M, A]
    · intro t x b b' h
      rfl
    · intro f
      have hjoint : StronglyMeasurable (Function.uncurry
          fun s x => mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (X s x) (cubicField (X s x))) :=
        stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
          (fun x => hdrift_cont_x f x) (fun t => (hdrift_meas f t).stronglyMeasurable)
      exact isStronglyProgressive_constFiltration hjoint
    · intro b
      have hzero : (fun t (x : NullMeasurableSpace ℝ μ) =>
          (fun _ _ => (0 : (TangentSpace 𝓘(ℝ, ℝ) (X t x) →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (X t x) →L[ℝ] ℝ) →L[ℝ] ℝ)) t x
            (b (X t x))) = fun _ _ => 0 := by
        funext t x
        rfl
      rw [hzero]
      exact isStronglyProgressive_const 𝓕 0
    · intro f
      filter_upwards with x t
      have hv : ∀ t : ℝ≥0, IntegrableOn (fun s : ℝ≥0 =>
          mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (X s x) (cubicField (X s x))) (Set.Ioc 0 t) lebesgueNNReal := by
        intro t
        have hint : IntegrableOn (fun s : ℝ≥0 =>
            mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (X s x) (cubicField (X s x))) (Set.Icc 0 t) lebesgueNNReal :=
          (hdrift_cont_x f x).continuousOn.integrableOn_compact isCompact_Icc
        exact hint.mono_set Set.Ioc_subset_Icc_self
      exact lintegral_drift_lt_top_of_continuous (hdrift_cont_x f x) t
    · intro b
      filter_upwards with x t
      simp
    · intro f
      have hξ : Measurable fun x : NullMeasurableSpace ℝ μ => (f : ℝ → ℝ) x :=
        measurable_completion_of_continuous μ f.contMDiff.continuous
      have hconst : IsContinuousLocalMartingale 𝓕 P (fun _ x => (f : ℝ → ℝ) x) :=
        (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun x => (f : ℝ → ℝ) x) hξ).1
      let A : ℝ≥0 → NullMeasurableSpace ℝ μ → ℝ := fun t x =>
        ∫ s in Set.Ioc 0 t, mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (X s x) (cubicField (X s x)) ∂lebesgueNNReal
      have hM_eq : ∀ t x, f (X t x) - A t x = (f : ℝ → ℝ) x := by
        intro t x
        have hp := (ScalarFlows.path x).2 f t
        simp only [A, X]
        have hfun : (fun s : ℝ≥0 =>
            mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (ScalarFlows.cub x s)
              (cubicField (ScalarFlows.cub x s))) =
            fun s : ℝ≥0 => mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (ScalarFlows.cub x s) (-(ScalarFlows.cub x s) ^ 3) := by
          funext s
          rfl
        rw [hfun, hp]
        ring
      have hcongr : IsContinuousLocalMartingale 𝓕 P (fun t x =>
          f (X t x) - ∫ s in Set.Ioc 0 t, (1 / 2 * 0 + mvfderiv 𝓘(ℝ, ℝ) (f : ℝ → ℝ) (X s x) (cubicField (X s x))) ∂lebesgueNNReal) := by
        refine IsContinuousLocalMartingale.congr hcompl hconst ?_
        refine Eventually.of_forall fun x t => ?_
        simp only [mul_zero, zero_add]
        exact (hM_eq t x).symm
      exact hcongr
  refine ⟨NullMeasurableSpace ℝ μ, m, P, 𝓕, X, hP, hrc, hcompl, hsol, hXmeas, ?_⟩
  -- show P.map X = μ.map cub
  have hmapμ : Measurable fun x : ℝ => ScalarFlows.cub x := by
    rw [measurable_pi_iff]
    intro t
    exact (continuous_cub.comp (continuous_id.prodMk continuous_const)).measurable
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hXmeas hs, Measure.map_apply hmapμ hs]
  rfl

/-- The differential of `x ↦ x²` on the line. -/
private lemma mvfderiv_sq_real (y u : ℝ) :
    mvfderiv 𝓘(ℝ, ℝ) (fun z : ℝ => z ^ 2) y u = 2 * y * u := by
  rw [mvfderiv_eq_fderiv]
  change fderiv ℝ (fun z : ℝ => z ^ 2) y u = 2 * y * u
  rw [fderiv_eq_smul_deriv]
  have h : HasDerivAt (fun z : ℝ => z ^ 2) (2 * y) y := by
    simpa using hasDerivAt_pow 2 y
  rw [h.deriv]
  simp
  ring

/-- For a smooth rate on the line and zero diffusion, every solution of the local martingale problem
is almost surely an integral curve of the rate. -/
theorem CubicEntrance.ode {a : Cₛ^∞⟮𝓘(ℝ,ℝ);ℝ,(TangentSpace 𝓘(ℝ,ℝ) : ℝ → Type)⟯} {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (h : IsRateMartingaleProblemSolution (flatConnection ℝ) 𝓕 P X (fun t ω ↦ a (X t ω)) (fun _ _ ↦ 0)) :
 ∀ᵐ ω ∂P, ∀ t, X t ω = X 0 ω + ∫ s in Set.Ioc 0 t, a (X s ω) ∂lebesgueNNReal := by
  classical
  let v : ℝ≥0 → Ω → ℝ := fun s ω => NormedSpace.fromTangentSpace (X s ω) (a (X s ω))
  let fId : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := ⟨id, contMDiff_id⟩
  let fSq : C^∞⟮𝓘(ℝ, ℝ), ℝ; ℝ⟯ := ⟨fun y : ℝ => y ^ 2, (contDiff_id.pow 2).contMDiff⟩
  have hfId : ∀ y : ℝ, (fId : ℝ → ℝ) y = y := fun _ => rfl
  have hfSq : ∀ y : ℝ, (fSq : ℝ → ℝ) y = y ^ 2 := fun _ => rfl
  have hmvfId : ∀ y : ℝ, ∀ u : TangentSpace 𝓘(ℝ, ℝ) y,
      mvfderiv 𝓘(ℝ, ℝ) (fId : ℝ → ℝ) y u = NormedSpace.fromTangentSpace y u := fun y u => by
    change mvfderiv 𝓘(ℝ, ℝ) (id : ℝ → ℝ) y u = NormedSpace.fromTangentSpace y u
    exact IdentityHessian.mvfderiv_id_apply y u
  have hmvfSq : ∀ y : ℝ, ∀ u : TangentSpace 𝓘(ℝ, ℝ) y,
      mvfderiv 𝓘(ℝ, ℝ) (fSq : ℝ → ℝ) y u =
        2 * y * NormedSpace.fromTangentSpace y u := fun y u => by
    have h1 : mvfderiv 𝓘(ℝ, ℝ) (fSq : ℝ → ℝ) y u =
        mvfderiv 𝓘(ℝ, ℝ) (fun z : ℝ => z ^ 2) y (NormedSpace.fromTangentSpace y u) := rfl
    rw [h1]
    exact mvfderiv_sq_real y (NormedSpace.fromTangentSpace y u)
  have hXadapt : Adapted 𝓕 X := IsManifoldSemimartingale_adapted h.isManifoldSemimartingale
  have hvprog : IsStronglyProgressive 𝓕 v := by
    have h0 := h.isStronglyProgressive_drift fId
    convert h0 using 1
    funext t ω
    exact (hmvfId (X t ω) (a (X t ω))).symm
  have hvlin : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖v s ω‖ₑ ∂lebesgueNNReal < ⊤ := by
    filter_upwards [h.lintegral_drift_lt_top fId] with ω hω t
    have h1 : (fun s : ℝ≥0 => ‖mvfderiv 𝓘(ℝ,ℝ) (fId : ℝ → ℝ) (X s ω) (a (X s ω))‖ₑ) =
        (fun s : ℝ≥0 => ‖v s ω‖ₑ) := by
      funext s
      rw [hmvfId]
    have hω' := hω t
    rwa [h1] at hω'
  have hvint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s => v s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [hvlin] with ω hω t
    exact integrableOn_of_lintegral_lt_top (measurable_section_of_isStronglyProgressive hvprog ω) (hω t)
  have hM : IsContinuousLocalMartingale 𝓕 P (fun t ω => X t ω - ∫ s in Set.Ioc 0 t, v s ω ∂lebesgueNNReal) := by
    have h0 := h.isContinuousLocalMartingale fId
    refine IsContinuousLocalMartingale.congr h𝓕 h0 ?_
    refine Eventually.of_forall fun ω t => ?_
    simp only [zero_apply, mul_zero, zero_add]
    apply congrArg (fun r => X t ω - r)
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
    rw [hmvfId]
  have hdec : IsContinuousSemimartingaleDecomposition 𝓕 P X
      (fun t ω => X t ω - ∫ s in Set.Ioc 0 t, v s ω ∂lebesgueNNReal)
      (fun t ω => ∫ s in Set.Ioc 0 t, v s ω ∂lebesgueNNReal) :=
    RateProblem.decomposition hXadapt hvprog hvint hM
  let w : ℝ≥0 → Ω → ℝ := fun s ω => 2 * X s ω * v s ω
  have hwprog : IsStronglyProgressive 𝓕 w := by
    have h0 := h.isStronglyProgressive_drift fSq
    convert h0 using 1
    funext t ω
    rw [hmvfSq]
  have hwlin : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖w s ω‖ₑ ∂lebesgueNNReal < ⊤ := by
    filter_upwards [h.lintegral_drift_lt_top fSq] with ω hω t
    have h1 : (fun s : ℝ≥0 => ‖mvfderiv 𝓘(ℝ,ℝ) (fSq : ℝ → ℝ) (X s ω) (a (X s ω))‖ₑ) =
        (fun s : ℝ≥0 => ‖w s ω‖ₑ) := by
      funext s
      rw [hmvfSq]
    have hω' := hω t
    rwa [h1] at hω'
  have hwint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s => w s ω) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards [hwlin] with ω hω t
    exact integrableOn_of_lintegral_lt_top (measurable_section_of_isStronglyProgressive hwprog ω) (hω t)
  have hM2 : IsContinuousLocalMartingale 𝓕 P (fun t ω => X t ω * X t ω - ∫ s in Set.Ioc 0 t, w s ω ∂lebesgueNNReal) := by
    have h0 := h.isContinuousLocalMartingale fSq
    refine IsContinuousLocalMartingale.congr h𝓕 h0 ?_
    refine Eventually.of_forall fun ω t => ?_
    simp only [zero_apply, mul_zero, zero_add]
    have hfsq : (fSq : ℝ → ℝ) (X t ω) = X t ω * X t ω := by
      rw [hfSq, sq]
    rw [hfsq]
    apply congrArg (fun r => X t ω * X t ω - r)
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
    rw [hmvfSq]
  have hXadapt2 : Adapted 𝓕 (fun t ω => X t ω * X t ω) := hXadapt.mul hXadapt
  have hdec2 : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω => X t ω * X t ω)
      (fun t ω => X t ω * X t ω - ∫ s in Set.Ioc 0 t, w s ω ∂lebesgueNNReal)
      (fun t ω => ∫ s in Set.Ioc 0 t, w s ω ∂lebesgueNNReal) :=
    RateProblem.decomposition hXadapt2 hwprog hwint hM2
  have hqint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s : ℝ≥0 => (0 : ℝ)) (Set.Ioc 0 t) lebesgueNNReal := by
    filter_upwards with ω t
    exact integrableOn_zero
  have hcov := RateProblem.covariation_self h𝓕 hdec hdec2 hvint hwint hqint (fun t ω => by
    simp only [w]; ring)
  have hcov0 : IsSemimartingaleCovariation 𝓕 P X X (fun _ _ => (0 : ℝ)) := by
    simpa using hcov
  have hcovM : IsCovariation 𝓕 P
      (fun t ω => X t ω - ∫ s in Set.Ioc 0 t, v s ω ∂lebesgueNNReal)
      (fun t ω => X t ω - ∫ s in Set.Ioc 0 t, v s ω ∂lebesgueNNReal)
      (fun _ _ => (0 : ℝ)) :=
    (Kallenberg.isSemimartingaleCovariation_iff h𝓕 hdec hdec (fun _ _ => (0 : ℝ))).1 hcov0
  have hflat := Kallenberg.Internal.BrownianCalculus.ae_flat_of_covariation_flat h𝓕 hdec.isContinuousLocalMartingale hcovM
  filter_upwards [hflat] with ω hω t
  have h0 : X 0 ω - ∫ s in Set.Ioc 0 (0 : ℝ≥0), v s ω ∂lebesgueNNReal = X 0 ω := by simp
  have h1 := hω 0 t (zero_le) rfl
  rw [h0] at h1
  calc X t ω = (X t ω - ∫ s in Set.Ioc 0 t, v s ω ∂lebesgueNNReal) + ∫ s in Set.Ioc 0 t, v s ω ∂lebesgueNNReal := by ring
    _ = X 0 ω + ∫ s in Set.Ioc 0 t, v s ω ∂lebesgueNNReal := by rw [← h1]
    _ = X 0 ω + ∫ s in Set.Ioc 0 t, a (X s ω) ∂lebesgueNNReal := rfl

/-- A rate problem law with a given initial law is the pushforward of the initial law by the cubic
flow. -/
private theorem cubic_law_unique (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {Q : Measure (ℝ≥0 → ℝ)} (hQ : IsRateProblemLaw (flatConnection ℝ) cubicField (fun _ => 0) Q)
    (hQ0 : Q.map (fun y : ℝ≥0 → ℝ => y 0) = μ) :
    Q = μ.map (fun x : ℝ => ScalarFlows.cub x) := by
  obtain ⟨Ω, m, P, 𝓕, X, hP, hrc, hcompl, hsol, hmeas, hmap⟩ := hQ
  have : IsProbabilityMeasure P := hP
  have : 𝓕.IsRightContinuous := hrc
  have hode := CubicEntrance.ode hcompl hsol
  have hcub : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = ScalarFlows.cub (X 0 ω) t := by
    filter_upwards [hode, hsol.isManifoldSemimartingale.continuous] with ω hω hcont
    have hfun : (fun t : ℝ≥0 => X t ω) = ScalarFlows.cub (X 0 ω) := by
      apply ScalarFlows.cubic (fun t => X t ω) hcont
      intro t
      have hinter : (∫ s : ℝ≥0 in Set.Ioc 0 t, cubicField (X s ω) ∂lebesgueNNReal) =
          ∫ s : ℝ≥0 in Set.Ioc 0 t, -(X s ω) ^ 3 ∂lebesgueNNReal := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
        rfl
      calc X t ω = X 0 ω + ∫ s : ℝ≥0 in Set.Ioc 0 t, cubicField (X s ω) ∂lebesgueNNReal := hω t
        _ = X 0 ω + ∫ s : ℝ≥0 in Set.Ioc 0 t, -(X s ω) ^ 3 ∂lebesgueNNReal := by rw [hinter]
    exact congrFun hfun
  have hpath_ae : (fun ω : Ω => (fun t : ℝ≥0 => X t ω)) =ᵐ[P]
      (fun ω : Ω => ScalarFlows.cub (X 0 ω)) := by
    filter_upwards [hcub] with ω hω
    funext t
    exact hω t
  have hmap1 : P.map (fun ω : Ω => (fun t : ℝ≥0 => X t ω)) =
      P.map (fun ω : Ω => ScalarFlows.cub (X 0 ω)) := Measure.map_congr hpath_ae
  have hmapμ : Measurable fun x : ℝ => ScalarFlows.cub x := by
    rw [measurable_pi_iff]
    intro t
    exact (continuous_cub.comp (continuous_id.prodMk continuous_const)).measurable
  have hX0meas : Measurable fun ω : Ω => X 0 ω :=
    (measurable_pi_apply (0 : ℝ≥0)).comp hmeas
  have hchain : P.map (fun ω : Ω => ScalarFlows.cub (X 0 ω)) =
      (P.map (fun ω : Ω => X 0 ω)).map (fun x : ℝ => ScalarFlows.cub x) := by
    rw [Measure.map_map hmapμ hX0meas]
    rfl
  have hinit : P.map (fun ω : Ω => X 0 ω) = Q.map (fun y : ℝ≥0 → ℝ => y 0) := by
    rw [← hmap, Measure.map_map (measurable_pi_apply (0 : ℝ≥0)) hmeas]
    rfl
  calc Q = P.map (fun ω t => X t ω) := hmap.symm
    _ = P.map (fun ω : Ω => ScalarFlows.cub (X 0 ω)) := hmap1
    _ = (P.map (fun ω : Ω => X 0 ω)).map (fun x : ℝ => ScalarFlows.cub x) := hchain
    _ = (Q.map (fun y : ℝ≥0 → ℝ => y 0)).map (fun x : ℝ => ScalarFlows.cub x) := by rw [hinit]
    _ = μ.map (fun x : ℝ => ScalarFlows.cub x) := by rw [hQ0]

/-- The rate problem with the cubic rate and zero diffusion is well-posed for every initial law. -/
private theorem cubic_isRateProblemWellPosed (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsRateProblemWellPosed (flatConnection ℝ) cubicField (fun _ => 0) μ := by
  have hmapμ : Measurable fun x : ℝ => ScalarFlows.cub x := by
    rw [measurable_pi_iff]
    intro t
    exact (continuous_cub.comp (continuous_id.prodMk continuous_const)).measurable
  refine ⟨μ.map (fun x : ℝ => ScalarFlows.cub x), ⟨cubic_isRateProblemLaw μ, ?_⟩, ?_⟩
  · rw [Measure.map_map (measurable_pi_apply (0 : ℝ≥0)) hmapμ]
    have hcomp : (fun y : ℝ≥0 → ℝ => y 0) ∘ (fun x : ℝ => ScalarFlows.cub x) = id := by
      funext x
      simp [ScalarFlows.cub]
    rw [hcomp, Measure.map_id]
  · intro Q hQ
    exact cubic_law_unique μ hQ.1 hQ.2

/-- The value of the cubic curve at time `1` lies in `[-1, 1]`. -/
private lemma abs_cub_one_le_one (x : ℝ) : |ScalarFlows.cub x 1| ≤ 1 := by
  unfold ScalarFlows.cub
  have hpos : (0 : ℝ) < Real.sqrt (1 + 2 * ((1 : ℝ≥0) : ℝ) * x ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    norm_num
    nlinarith [sq_nonneg x]
  rw [abs_div, abs_of_pos hpos, div_le_one hpos]
  have hsq : x ^ 2 ≤ 1 + 2 * ((1 : ℝ≥0) : ℝ) * x ^ 2 := by
    norm_num
    nlinarith [sq_nonneg x]
  have hle : |x| ≤ Real.sqrt (1 + 2 * ((1 : ℝ≥0) : ℝ) * x ^ 2) := by
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq_eq_abs] at h
  exact hle

/-- A counterexample for the reading of [kallenberg2021], Corollary 35.18 (ii), in which the
solution laws form a Feller family. On the line with rates `a(x) = -x³` and `c = 0`, the rate
problem is well-posed for every initial law, but no Feller family realizes the solution laws from
every starting point. -/
theorem exists_smooth_rates_not_isFellerFamily [MeasurableSpace (OnePoint ℝ)] [BorelSpace (OnePoint ℝ)] :
    ∃ a : Cₛ^∞⟮𝓘(ℝ, ℝ); ℝ, (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)⟯, (∀ x : ℝ, a x = -x ^ 3) ∧
      (∀ μ : Measure ℝ, IsProbabilityMeasure μ → IsRateProblemWellPosed (flatConnection ℝ) a (fun _ ↦ 0) μ) ∧
        ¬ ∃ (T : ℝ≥0 → C₀(ℝ, ℝ) →L[ℝ] C₀(ℝ, ℝ)) (κ : Kernel (OnePoint ℝ) (FellerPath ℝ)), IsFellerFamily T κ ∧
          ∀ (x : ℝ) (Q : Measure (ℝ≥0 → ℝ)), IsRateProblemLaw (flatConnection ℝ) a (fun _ ↦ 0) Q → Q.map (fun y ↦ y 0) = Measure.dirac x →
            (κ x).map Subtype.val = Q.map fun y t ↦ (y t : OnePoint ℝ) := by
  refine ⟨cubicField, fun x => rfl, ?_, ?_⟩
  · intro μ hμ
    exact @cubic_isRateProblemWellPosed μ hμ
  · rintro ⟨T, κ, hFeller, hmatch⟩
    let b : ContDiffBump (0 : ℝ) :=
      { rIn := 1, rOut := 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
    let plateau : C₀(ℝ, ℝ) :=
      { toContinuousMap := ⟨b, b.continuous⟩
        zero_at_infty' := b.hasCompactSupport.is_zero_at_infty }
    have hplateau_one : ∀ y : ℝ, |y| ≤ 1 → plateau y = 1 := by
      intro y hy
      have hmem : y ∈ Metric.closedBall (0 : ℝ) b.rIn := by
        rw [Metric.mem_closedBall, dist_zero_right]
        simpa [b] using hy
      exact b.one_of_mem_closedBall hmem
    have hmapμ : Measurable fun x : ℝ => ScalarFlows.cub x := by
      rw [measurable_pi_iff]
      intro t
      exact (continuous_cub.comp (continuous_id.prodMk continuous_const)).measurable
    let Qx : ℝ → Measure (ℝ≥0 → ℝ) := fun x => (Measure.dirac x).map (fun y : ℝ => ScalarFlows.cub y)
    have hQx_law (x : ℝ) : IsRateProblemLaw (flatConnection ℝ) cubicField (fun _ => 0) (Qx x) :=
      cubic_isRateProblemLaw (Measure.dirac x)
    have hQx_init (x : ℝ) : (Qx x).map (fun y : ℝ≥0 → ℝ => y 0) = Measure.dirac x := by
      dsimp only [Qx]
      rw [Measure.map_map (measurable_pi_apply (0 : ℝ≥0)) hmapμ]
      have hcomp : (fun y : ℝ≥0 → ℝ => y 0) ∘ (fun y : ℝ => ScalarFlows.cub y) = id := by
        funext y
        simp [ScalarFlows.cub]
      rw [hcomp, Measure.map_id]
    have hTx (x : ℝ) : T 1 plateau x = 1 := by
      obtain ⟨μF, hμF, -⟩ := hFeller.exists_kernels
      have hTκ : T 1 plateau x = ∫ y : FellerPath ℝ, plateau.toOnePoint (y.1 1) ∂κ x := by
        have h1 := hμF.apply_eq 1 plateau x
        have h2 : (κ x).map (fun y : FellerPath ℝ => y.1 1) = μF 1 x :=
          Kallenberg.Internal.Feller.map_eval_eq_kernel hFeller hμF x 1
        have h3 : ∫ z : OnePoint ℝ, plateau.toOnePoint z ∂(μF 1 x) =
            ∫ z : OnePoint ℝ, plateau.toOnePoint z ∂((κ x).map (fun y : FellerPath ℝ => y.1 1)) := by
          rw [h2]
        have h4 : ∫ z : OnePoint ℝ, plateau.toOnePoint z ∂((κ x).map (fun y : FellerPath ℝ => y.1 1)) =
            ∫ y : FellerPath ℝ, plateau.toOnePoint (y.1 1) ∂κ x := by
          rw [integral_map_of_stronglyMeasurable (Kallenberg.Internal.Feller.measurable_fellerPath_eval 1)
            plateau.toOnePoint.continuous.stronglyMeasurable]
        calc T 1 plateau x = ∫ z : OnePoint ℝ, plateau.toOnePoint z ∂(μF 1 x) := h1
          _ = ∫ z : OnePoint ℝ, plateau.toOnePoint z ∂((κ x).map (fun y : FellerPath ℝ => y.1 1)) := h3
          _ = ∫ y : FellerPath ℝ, plateau.toOnePoint (y.1 1) ∂κ x := h4
      rw [hTκ]
      have hκ_eq := hmatch x (Qx x) (hQx_law x) (hQx_init x)
      let F : (ℝ≥0 → OnePoint ℝ) → ℝ := fun ω => plateau.toOnePoint (ω 1)
      have hF_meas : Measurable F :=
        plateau.toOnePoint.continuous.measurable.comp (measurable_pi_apply (1 : ℝ≥0))
      have hF_strong : StronglyMeasurable F := hF_meas.stronglyMeasurable
      have hstep1 : ∫ y : FellerPath ℝ, plateau.toOnePoint (y.1 1) ∂κ x =
          ∫ ω : ℝ≥0 → OnePoint ℝ, F ω ∂((κ x).map Subtype.val) := by
        rw [integral_map_of_stronglyMeasurable measurable_subtype_coe hF_strong]
      rw [hstep1, hκ_eq]
      let G : (ℝ≥0 → ℝ) → (ℝ≥0 → OnePoint ℝ) := fun y t => (y t : OnePoint ℝ)
      have hG_meas : Measurable G := by
        rw [measurable_pi_iff]
        intro t
        exact OnePoint.continuous_coe.measurable.comp (measurable_pi_apply t)
      have hmapG : (Qx x).map G =
          Measure.map (G ∘ (fun y : ℝ => ScalarFlows.cub y)) (Measure.dirac x) := by
        dsimp only [Qx]
        rw [Measure.map_map hG_meas hmapμ]
      rw [hmapG]
      rw [integral_map_of_stronglyMeasurable (hG_meas.comp hmapμ) hF_strong]
      rw [MeasureTheory.integral_dirac]
      have hval : F (G (ScalarFlows.cub x)) = plateau (ScalarFlows.cub x 1) := by
        simp [F, G, ZeroAtInftyContinuousMap.toOnePoint_coe]
      change F (G (ScalarFlows.cub x)) = 1
      rw [hval]
      exact hplateau_one _ (abs_cub_one_le_one x)
    have hconst : (fun x : ℝ => (T 1 plateau : C₀(ℝ, ℝ)) x) = fun _ => (1 : ℝ) := by
      funext x
      exact hTx x
    have h0 : Tendsto (fun x : ℝ => (T 1 plateau : C₀(ℝ, ℝ)) x) (cocompact ℝ) (𝓝 (0 : ℝ)) :=
      zero_at_infty (T 1 plateau)
    have h1 : Tendsto (fun x : ℝ => (T 1 plateau : C₀(ℝ, ℝ)) x) (cocompact ℝ) (𝓝 (1 : ℝ)) := by
      rw [hconst]
      exact tendsto_const_nhds
    exact zero_ne_one (tendsto_nhds_unique h0 h1)

end Kallenberg.Internal.StochasticGeometry
