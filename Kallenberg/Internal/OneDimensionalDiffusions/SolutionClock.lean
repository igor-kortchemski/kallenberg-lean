/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.BrownianLift
import Kallenberg.Internal.BrownianCalculus.BrownianLinear
import Kallenberg.Internal.BrownianCalculus.Completion
import Kallenberg.Internal.BrownianCalculus.IsotropicMartingales
import Kallenberg.BrownianCalculus.TimeChange
import Kallenberg.Martingale.HittingTimes
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.StochasticEquations.ProgressiveFunctionals
import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration
import Kallenberg.Internal.StochasticEquations.WeakMartingaleSolutions
import Kallenberg.StochasticEquations.MartingaleProblems

/-! # Auxiliary results: Represent solutions on an extension

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.DriftlessEquations`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open Kallenberg.Internal.LocalTime Kallenberg.Internal.StochasticEquations
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

variable {σ : ℝ → ℝ} {W : Kernel ℝ (ContinuousPath ℝ)}

/-- If the scalar diffusion coefficient is a progressive functional, the function `σ` is measurable:
evaluate it on constant paths. -/
private lemma measurable_of_isProgressiveFunctional_scalarDiffusion (h : IsProgressiveFunctional (scalarDiffusion σ)) :
    Measurable σ := by
  have h1 : IsProgressiveFunctional fun t x ↦ scalarDiffusion σ t x 0 0 :=
    IsProgressiveFunctional.apply h (continuous_id.matrix_elem 0 0)
  have h2 : Measurable (Function.uncurry fun t x ↦ scalarDiffusion σ t x 0 0) := h1.stronglyMeasurable_uncurry.measurable
  have h3 : Continuous fun y : ℝ ↦ ContinuousMap.const ℝ≥0 (fun _ : Fin 1 ↦ y) :=
    ContinuousMap.continuous_const'.comp (continuous_pi fun _ ↦ continuous_id)
  exact h2.comp (measurable_const (a := (0 : ℝ≥0)) |>.prodMk h3.measurable)

/-- The clock `∫_0^t σ(x_s)² ds` is a measurable function of the path. -/
private lemma measurable_clock (hσ : Measurable σ) (t : ℝ≥0) :
    Measurable fun x : C(ℝ≥0, Fin 1 → ℝ) ↦ ∫⁻ s in Set.Ioc 0 t, ‖σ (x s 0)‖ₑ ^ 2 ∂lebesgueNNReal := by
  have := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have h1 : Measurable (Function.uncurry fun (s : ℝ≥0) (x : C(ℝ≥0, Fin 1 → ℝ)) ↦ x s) :=
    measurable_uncurry_of_continuous_of_measurable (fun x ↦ x.continuous) fun s ↦ ContinuousMap.measurable_eval s
  have h2 : Measurable fun p : C(ℝ≥0, Fin 1 → ℝ) × ℝ≥0 ↦ ‖σ (p.1 p.2 0)‖ₑ ^ 2 :=
    (hσ.comp ((measurable_pi_apply 0).comp (h1.comp measurable_swap))).enorm.pow_const 2
  exact h2.lintegral_prod_right'

/-- The rate `∫_0^t σ(x_s)² ds` as a real number, in the form given by the martingale problem. -/
private lemma rate_eq_toReal (hσ : Measurable σ) (t : ℝ≥0) (x : C(ℝ≥0, Fin 1 → ℝ)) :
    ∫ s in Set.Ioc 0 t, ((scalarDiffusion σ s x * (scalarDiffusion σ s x).transpose) 0 0 +
      (scalarDiffusion σ s x * (scalarDiffusion σ s x).transpose) 0 0) / 2 ∂lebesgueNNReal =
      (∫⁻ s in Set.Ioc 0 t, ‖σ (x s 0)‖ₑ ^ 2 ∂lebesgueNNReal).toReal := by
  have h1 (s : ℝ≥0) : ((scalarDiffusion σ s x * (scalarDiffusion σ s x).transpose) 0 0 +
      (scalarDiffusion σ s x * (scalarDiffusion σ s x).transpose) 0 0) / 2 = σ (x s 0) ^ 2 := by
    simp [scalarDiffusion, stateFunctional, Matrix.mul_apply, sq]
  have h2 : Measurable fun s ↦ σ (x s 0) ^ 2 :=
    (hσ.comp ((measurable_pi_apply 0).comp x.continuous.measurable)).pow_const 2
  simp only [h1]
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun s ↦ sq_nonneg _) h2.aestronglyMeasurable]
  congr 1
  refine lintegral_congr fun s ↦ ?_
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The clock of the local martingale problem is `∫_0^t σ(x_s)² ds`. -/
private lemma coefficientClock_eq (t : ℝ≥0) (x : C(ℝ≥0, Fin 1 → ℝ)) :
    coefficientClock (fun t x ↦ scalarDiffusion σ t x * (scalarDiffusion σ t x).transpose) (scalarDrift fun _ ↦ 0) t x =
      ∫⁻ s in Set.Ioc 0 t, ‖σ (x s 0)‖ₑ ^ 2 ∂lebesgueNNReal := by
  rw [coefficientClock]
  refine lintegral_congr fun s ↦ ?_
  simp [scalarDiffusion, scalarDrift, stateFunctional, Matrix.mul_apply, pow_two]

/-- At the level `0` of the inverse clock, the time-changed filtration contains the original σ-field
at time `0`, even if the clock stays at `0`. -/
private lemma le_inverseRateFiltration_zero {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {C : ℝ≥0 → Ω → ℝ}
    (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate C s)) : 𝓕 0 ≤ inverseRateFiltration 𝓕 C hτ 0 := by
  intro A hA
  exact ⟨𝓕.le 0 A hA, fun t ↦ MeasurableSet.inter (𝓕.mono zero_le A hA) (hτ 0 t)⟩

/-- A `𝓖`-Brownian motion `β`, plus a `𝓖 0`-measurable variable `ξ`, has a version with continuous
paths whose law is the mixture of the Brownian family `W` by the law of `ξ`. -/
private lemma exists_path_add {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓖 : Filtration ℝ≥0 m} {β : ℝ≥0 → Ω → ℝ}
    (hβ : IsFiltrationBrownianReal 𝓖 P β) {ξ : Ω → ℝ} (hξ : Measurable[𝓖 0] ξ) (hW : IsRealBrownianFamily W) :
    ∃ Z : Ω → ContinuousPath ℝ, Measurable Z ∧ (∀ᵐ ω ∂P, ∀ t, (Z ω).1 t = ξ ω + β t ω) ∧ P.map Z = (P.map ξ).bind W := by
  have h0 : ∀ᵐ ω ∂P, β 0 ω = 0 := hβ.isBrownianReal.eval_zero_ae_eq_zero
  have hB0 : Measurable[𝓖 0] fun ω ↦ ξ ω + β 0 ω := hξ.add (hβ.hasIndepFutureIncrements.adapted 0)
  have hincr : (fun t ω ↦ (ξ ω + β t ω) - (ξ ω + β 0 ω)) = fun t ω ↦ β t ω - β 0 ω := by
    funext t ω
    ring
  have hbr : IsBrownianReal (fun t ω ↦ (ξ ω + β t ω) - (ξ ω + β 0 ω)) P := by
    rw [hincr]
    refine ⟨hβ.isBrownianReal.toIsPreBrownianReal.congr fun t ↦ ?_, ?_⟩
    · filter_upwards [h0] with ω hω
      rw [hω, sub_zero]
    · filter_upwards [hβ.isBrownianReal.cont] with ω hω
      exact hω.sub continuous_const
  have hind : IndepFun (fun ω ↦ ξ ω + β 0 ω) (fun ω t ↦ (ξ ω + β t ω) - (ξ ω + β 0 ω)) P := by
    have h1 := hβ.hasIndepFutureIncrements.indep 0
    have h2 : (fun ω (t : ℝ≥0) ↦ (ξ ω + β t ω) - (ξ ω + β 0 ω)) = fun ω t ↦ β (0 + t) ω - β 0 ω := by
      funext ω t
      rw [zero_add]
      ring
    rw [IndepFun_iff_Indep, h2]
    exact (indep_of_indep_of_le_right h1 hB0.comap_le).symm
  obtain ⟨Z, hZ, hZeq, hZlaw⟩ := BrownianLift.lift (B := fun t ω ↦ ξ ω + β t ω) (hB0.mono (𝓖.le 0) le_rfl) hbr hind hW
  refine ⟨Z, hZ, hZeq, hZlaw.trans ?_⟩
  congr 1
  refine Measure.map_congr ?_
  filter_upwards [h0] with ω hω
  rw [hω, add_zero]

/-- A weak solution of the equation `dX = σ(X) dB` in dimension one can be realized, with a Brownian
motion `Y` of the same initial value, as the time change `X_t = Y_{c_t}`, where
`c_t = ∫_0^t σ(X_s)² ds` is finite. The pair `(X, Y)` has the law `R`: its first marginal is the law
`Q` of the solution, and its second marginal is the mixture of the Brownian family `W` by the
initial law. The function `σ` is measurable. -/
theorem SolutionClock.realize {Q : Measure C(ℝ≥0, Fin 1 → ℝ)}
    (h : IsWeakSolutionLaw (scalarDiffusion σ) (scalarDrift fun _ ↦ 0) Q) (hW : IsRealBrownianFamily W) :
    Measurable σ ∧ ∃ R : Measure (C(ℝ≥0, Fin 1 → ℝ) × ContinuousPath ℝ),
      R.map Prod.fst = Q ∧ R.map Prod.snd = (Q.map (fun x ↦ x 0 0)).bind W ∧
        ∀ᵐ p ∂R, ∀ t : ℝ≥0, let c := ∫⁻ s in Set.Ioc 0 t, ‖σ (p.1 s 0)‖ₑ ^ 2 ∂lebesgueNNReal
          c < ∞ ∧ p.1 t 0 = p.2.1 c.toNNReal := by
  obtain ⟨hσp, hbp⟩ : IsProgressiveFunctional (scalarDiffusion σ) ∧ IsProgressiveFunctional (scalarDrift fun _ ↦ 0) := by
    obtain ⟨Ω, m, P, 𝓕, B, X, hP, hX, -⟩ := h
    exact ⟨hX.isSDEImageBefore.isProgressiveFunctional_sigma, hX.isSDEImageBefore.isProgressiveFunctional_b⟩
  have hσ : Measurable σ := measurable_of_isProgressiveFunctional_scalarDiffusion hσp
  refine ⟨hσ, ?_⟩
  -- the canonical martingale problem, on the completed path space
  have hL := (Kallenberg.isWeakSolutionLaw_iff_isLocalMartingaleProblemLaw hσp hbp Q).1 h
  have hQ : IsProbabilityMeasure Q := hL.isProbabilityMeasure
  obtain ⟨hM, hC⟩ := isCovariation_canonical hL
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := Kallenberg.augmentation_isLeast (evalFiltration (Fin 1 → ℝ)) Q
  have hQ' : IsProbabilityMeasure Q.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion Q
  let c : ℝ≥0 → C(ℝ≥0, Fin 1 → ℝ) → ℝ≥0∞ := fun t x ↦ ∫⁻ s in Set.Ioc 0 t, ‖σ (x s 0)‖ₑ ^ 2 ∂lebesgueNNReal
  let C : ℝ≥0 → NullMeasurableSpace C(ℝ≥0, Fin 1 → ℝ) Q → ℝ := fun t x ↦
    ∫ s in Set.Ioc 0 t, ((scalarDiffusion σ s x * (scalarDiffusion σ s x).transpose) 0 0 +
      (scalarDiffusion σ s x * (scalarDiffusion σ s x).transpose) 0 0) / 2 ∂lebesgueNNReal
  have hCc (t : ℝ≥0) (x : C(ℝ≥0, Fin 1 → ℝ)) : C t x = (c t x).toReal := rate_eq_toReal hσ t x
  have hfin : ∀ᵐ x ∂Q, ∀ t, c t x < ∞ :=
    hL.isLocalMartingaleProblemSolution.lintegral_lt_top.mono fun x hx t ↦ (coefficientClock_eq (σ := σ) t x).symm.trans_lt (hx t)
  have hcont : ∀ᵐ x ∂Q, Continuous fun t ↦ (c t x).toReal := by
    have h4 : ∀ᵐ x ∂Q, Continuous fun t ↦ C t x := (hC 0 0).continuous
    exact h4.mono fun x hx ↦ hx.congr fun t ↦ hCc t x
  -- the centered coordinate, as an isotropic martingale in dimension one
  let M : ℝ≥0 → NullMeasurableSpace C(ℝ≥0, Fin 1 → ℝ) Q → EuclideanSpace ℝ (Fin 1) := fun t x ↦
    WithLp.toLp 2 fun i ↦ coordinateMartingale (scalarDrift fun _ ↦ 0) i t x
  have hMt (t : ℝ≥0) (x : C(ℝ≥0, Fin 1 → ℝ)) : M t x 0 = x t 0 - x 0 0 := by
    simp [M, coordinateMartingale, scalarDrift, stateFunctional]
  have hiso : IsIsotropicWithRate ((evalFiltration (Fin 1 → ℝ)).augmentation Q) Q.completion M C := by
    refine ⟨(Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_euclidean_iff (P := Q.completion) h2).2 fun i ↦ hM i,
      fun i ↦ ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    exact hC 0 0
  have hM0 : ∀ᵐ x ∂Q.completion, M 0 x = 0 := .of_forall fun x ↦ by
    ext i
    simp [M, coordinateMartingale]
  obtain ⟨hτ, Ω', m', P', 𝓖, π, B, hP', hext, hB, heq⟩ := Kallenberg.exists_brownian_timeChange (P := Q.completion) h2 hiso hM0
  have hβ := Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianReal_coord hB 0
  -- the initial value, pulled back to the extension
  let ι : NullMeasurableSpace C(ℝ≥0, Fin 1 → ℝ) Q → C(ℝ≥0, Fin 1 → ℝ) := fun x ↦ x
  have hξ0 : Measurable[(evalFiltration (Fin 1 → ℝ)).augmentation Q 0] fun x ↦ ι x 0 0 :=
    ((measurable_pi_apply 0).comp (measurable_eval_evalFiltration 0)).mono (h3 0) le_rfl
  have hξ : Measurable[𝓖 0] fun ω ↦ ι (π ω) 0 0 :=
    (hξ0.mono (le_inverseRateFiltration_zero hτ) le_rfl).comp (Measurable.of_comap_le (hext.isStandardExtension.le 0))
  obtain ⟨Z, hZ, hZeq, hZlaw⟩ := exists_path_add hβ hξ hW
  -- the projection on the path space, without completion
  let X : Ω' → C(ℝ≥0, Fin 1 → ℝ) := fun ω ↦ ι (π ω)
  have hid : Measurable ι := fun s hs ↦ MeasurableSet.nullMeasurableSet (μ := Q) hs
  have hX : Measurable X := hid.comp hext.measurePreserving.measurable
  have hXlaw : P'.map X = Q := by
    have h4 : P'.map X = Q.completion.map ι := by
      rw [← hext.measurePreserving.map_eq, Measure.map_map hid hext.measurePreserving.measurable]
      rfl
    exact h4.trans ((Kallenberg.Internal.BrownianCalculus.map_completion_eq Q aemeasurable_id).trans Measure.map_id)
  have hx0 : Measurable fun x : C(ℝ≥0, Fin 1 → ℝ) ↦ x 0 0 := (measurable_pi_apply 0).comp (ContinuousMap.measurable_eval 0)
  have hpair : Measurable fun ω ↦ (X ω, Z ω) := hX.prodMk hZ
  have hfst : (P'.map fun ω ↦ (X ω, Z ω)).map Prod.fst = Q := by
    rw [Measure.map_map measurable_fst hpair]
    exact hXlaw
  refine ⟨P'.map fun ω ↦ (X ω, Z ω), hfst, ?_, ?_⟩
  · rw [Measure.map_map measurable_snd hpair]
    refine hZlaw.trans ?_
    rw [← hXlaw, Measure.map_map hx0 hX]
    rfl
  -- the time change, first at a fixed time
  have hfix (t : ℝ≥0) : ∀ᵐ p ∂P'.map fun ω ↦ (X ω, Z ω), p.1 t 0 = p.2.1 (c t p.1).toNNReal := by
    have h4 : Measurable fun p : C(ℝ≥0, Fin 1 → ℝ) × ContinuousPath ℝ ↦ p.1 t 0 :=
      (measurable_pi_apply 0).comp ((ContinuousMap.measurable_eval t).comp measurable_fst)
    have h5 : Measurable (Function.uncurry fun (s : ℝ≥0) (w : ContinuousPath ℝ) ↦ w.1 s) :=
      measurable_uncurry_of_continuous_of_measurable (fun w ↦ w.2) measurable_continuousPath_eval
    have h6 : Measurable fun p : C(ℝ≥0, Fin 1 → ℝ) × ContinuousPath ℝ ↦ p.2.1 (c t p.1).toNNReal :=
      h5.comp ((((measurable_clock hσ t).comp measurable_fst).ennreal_toNNReal).prodMk measurable_snd)
    rw [ae_map_iff hpair.aemeasurable (measurableSet_eq_fun h4 h6)]
    filter_upwards [heq, hZeq] with ω hω hZω
    have h7 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hω.2 t)
    have h8 : (C t (π ω)).toNNReal = (c t (X ω)).toNNReal := by
      rw [hCc t (X ω)]
      exact Real.toNNReal_coe
    have h9 : X ω t 0 - X ω 0 0 = B (c t (X ω)).toNNReal ω 0 := by
      rw [← hMt t (X ω), ← h8]
      exact h7
    change X ω t 0 = (Z ω).1 (c t (X ω)).toNNReal
    rw [hZω, ← h9]
    change X ω t 0 = X ω 0 0 + (X ω t 0 - X ω 0 0)
    ring
  -- then at all times, by continuity
  have hmarg {p : C(ℝ≥0, Fin 1 → ℝ) → Prop} (hp : ∀ᵐ x ∂Q, p x) : ∀ᵐ q ∂P'.map fun ω ↦ (X ω, Z ω), p q.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ hp)
  have hdense := ae_all_iff.2 fun n ↦ hfix (TopologicalSpace.denseSeq ℝ≥0 n)
  filter_upwards [hmarg hfin, hmarg hcont, hdense] with p hp1 hp2 hp3 t
  refine ⟨hp1 t, ?_⟩
  have h4 : Continuous fun t ↦ p.1 t 0 := (continuous_apply 0).comp p.1.continuous
  have h5 : Continuous fun t ↦ p.2.1 (c t p.1).toNNReal := by
    refine p.2.2.comp ?_
    have h6 := continuous_real_toNNReal.comp hp2
    exact h6.congr fun t ↦ Real.toNNReal_coe
  exact congrFun ((TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer h4 h5 (funext hp3)) t

end Kallenberg.Internal.OneDimensionalDiffusions
