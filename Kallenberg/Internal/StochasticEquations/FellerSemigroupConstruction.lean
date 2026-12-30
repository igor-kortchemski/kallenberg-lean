/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.StochasticEquations.FellerSemigroupUniqueness
public import Kallenberg.Internal.StochasticEquations.InitialLawContinuity
public import Kallenberg.Internal.StochasticEquations.StrongMarkovProperty
public import Kallenberg.Internal.StochasticEquations.EllipticOperatorChecks
public import Kallenberg.Internal.StochasticEquations.ProgressiveFunctionals
public import Kallenberg.Feller.Generator
public import Kallenberg.Markov.StrongMarkov
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Kallenberg.Internal.StochasticEquations.SolutionMartingaleProblemBounds
public import Kallenberg.Internal.StochasticEquations.SolutionDiffusionMatrix

/-! # The Feller semigroup of a well-posed martingale problem

Used for the statements of `Kallenberg.StochasticEquations.WellPosedness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty MatrixOrder Matrix.Norms.L2Operator

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

namespace Kallenberg.Internal.StochasticEquations

/-! ### Continuity of the integral of a continuous function against the solution kernel -/

section TransitionContinuity

variable {d : ℕ} {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
  {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)}

/-- Integration against a bounded continuous function is continuous on the space of probability
measures with the weak topology. -/
private lemma continuous_integral_probabilityMeasure {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (g : BoundedContinuousFunction Ω ℝ) :
    Continuous fun μ : ProbabilityMeasure Ω ↦ ∫ ω, g ω ∂(μ : Measure Ω) := by
  rw [continuous_iff_continuousAt]
  intro μ₀
  change Tendsto (fun μ : ProbabilityMeasure Ω => ∫ ω, g ω ∂(μ : Measure Ω)) (𝓝 μ₀)
    (𝓝 (∫ ω, g ω ∂(μ₀ : Measure Ω)))
  have h := (FiniteMeasure.tendsto_iff_forall_integral_tendsto).1
    (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto μ₀) g
  simpa using h

/-- For fixed `t` and `f ∈ C₀(ℝ^d)`, the function `x ↦ ∫ f(w_t) ∂κ_x` is continuous. -/
private lemma continuous_integral_eval (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y))
    (f : C₀(Fin d → ℝ, ℝ)) (t : ℝ≥0) :
    Continuous fun x : Fin d → ℝ ↦ ∫ w, f (w t) ∂κ x := by
  let a' : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun y ↦ symmMatrix (a y)
  have ha' : Continuous a' := continuous_symmMatrix ha
  have hbprog : IsProgressiveFunctional (stateFunctional b) :=
    isProgressiveFunctional_stateFunctional hb.stronglyMeasurable
  have hκ' : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a') (stateFunctional b)
      (Measure.dirac y) (κ y) := fun y ↦
    (isUniqueLocalMartingaleProblemLaw_symmMatrix_iff ha hb hbdd (Measure.dirac y) (κ y)).2 (hκ y)
  let σ : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun t w ↦ sqrtMatrix a (w t)
  have hσprog : IsProgressiveFunctional σ :=
    isProgressiveFunctional_stateFunctional (continuous_sqrtMatrix ha hb hbdd hκ).stronglyMeasurable
  have hbddσ : IsBoundedCoefficients σ (stateFunctional b) :=
    isBoundedCoefficients_sqrtMatrix ha hb hbdd hκ
  have hσcont : ∀ s, Continuous (σ s) := fun s ↦
    (continuous_sqrtMatrix ha hb hbdd hκ).comp (continuous_eval_const s)
  have hbcont : ∀ s, Continuous (stateFunctional b s) := fun s ↦
    hb.comp (continuous_eval_const s)
  let Φ : ProbabilityMeasure (Fin d → ℝ) → ProbabilityMeasure C(ℝ≥0, Fin d → ℝ) := fun μ ↦
    ⟨(μ : Measure (Fin d → ℝ)).bind κ,
      MeasureTheory.isProbabilityMeasure_bind κ.measurable.aemeasurable
        (ae_of_all _ fun y ↦ (hκ y).isLocalMartingaleProblemLaw.isProbabilityMeasure)⟩
  have hΦ : ∀ μ : ProbabilityMeasure (Fin d → ℝ),
      IsUniqueLocalMartingaleProblemLaw (fun s x ↦ σ s x * (σ s x).transpose)
        (stateFunctional b) μ (Φ μ) := by
    intro μ
    have hcoef : (fun s (x : C(ℝ≥0, Fin d → ℝ)) ↦ σ s x * (σ s x).transpose) =
        stateFunctional a' := by
      funext s x
      exact sqrtMatrix_mul_transpose ha hb hbdd hκ (x s)
    rw [hcoef]
    exact isUniqueLocalMartingaleProblemLaw_bind_stateFunctional
      ha'.stronglyMeasurable.measurable hb.stronglyMeasurable.measurable hκ' μ
  have hcontΦ : Continuous Φ :=
    continuous_of_isUniqueLocalMartingaleProblemLaw hσprog hbprog hbddσ hσcont hbcont hΦ
  let evalt : C(C(ℝ≥0, Fin d → ℝ), Fin d → ℝ) := ⟨fun w ↦ w t, continuous_eval_const t⟩
  let g : BoundedContinuousFunction C(ℝ≥0, Fin d → ℝ) ℝ := f.toBCF.compContinuous evalt
  have hΦdirac : ∀ x : Fin d → ℝ, (Φ (diracProba x) : Measure C(ℝ≥0, Fin d → ℝ)) = κ x := by
    intro x
    change (Measure.dirac x).bind κ = κ x
    exact Measure.dirac_bind κ.measurable x
  have hcomp : Continuous fun x : Fin d → ℝ ↦
      ∫ w, g w ∂(Φ (diracProba x) : Measure C(ℝ≥0, Fin d → ℝ)) :=
    (continuous_integral_probabilityMeasure g).comp (hcontΦ.comp continuous_diracProba)
  convert hcomp using 1
  · funext x
    rw [hΦdirac x]
    rfl

end TransitionContinuity

/-! ### The martingale identity for the solution kernel -/

section MartingaleIdentity

variable {d : ℕ} {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
  {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)}

/-- For a smooth function with compact support, the martingale identity integrated over the unique
solution law `κ x` gives `E_x f(X_t) = f(x) + ∫_0^t E_x (A f)(X_s) ds`. -/
private lemma integral_eval_eq_add_integral_secondOrderOperator
    (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y))
    (f : smoothCompactSupport (Fin d → ℝ)) (x : Fin d → ℝ) (t : ℝ≥0) :
    ∫ w, f.1 (w t) ∂κ x = f.1 x +
      ∫ w, ∫ s in Set.Ioc 0 t, secondOrderOperator (a (w s)) (b (w s)) f.1 (w s)
        ∂lebesgueNNReal ∂κ x := by
  have ha_prog : IsProgressiveFunctional (stateFunctional a) :=
    isProgressiveFunctional_stateFunctional ha.stronglyMeasurable
  have hb_prog : IsProgressiveFunctional (stateFunctional b) :=
    isProgressiveFunctional_stateFunctional hb.stronglyMeasurable
  have hbdd_coeff : IsBoundedCoefficients (stateFunctional a) (stateFunctional b) :=
    isBoundedCoefficients_stateFunctional hbdd
  let Q : Measure C(ℝ≥0, Fin d → ℝ) := κ x
  have hQprob : IsProbabilityMeasure Q := (hκ x).isLocalMartingaleProblemLaw.isProbabilityMeasure
  have hQinit : Q.map (fun w : C(ℝ≥0, Fin d → ℝ) ↦ w 0) = Measure.dirac x := (hκ x).map_eval_zero
  have hQlaw : IsLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b) Q :=
    (hκ x).isLocalMartingaleProblemLaw
  have hf2 : ContDiff ℝ 2 f.1 := contDiff_two_of_mem_smoothCompactSupport f.2
  have hM : Martingale (martingaleProblemProcess (stateFunctional a) (stateFunctional b) f.1)
      (evalFiltration (Fin d → ℝ)) Q :=
    (isLocalMartingaleProblemLaw_iff_martingale ha_prog hb_prog hbdd_coeff).1 hQlaw f.1 f.2
  have hIntZero : ∫ w, martingaleProblemProcess (stateFunctional a) (stateFunctional b) f.1 t w ∂Q = 0 :=
    integral_martingaleProblemProcess_eq_zero hM t
  have hAcont : Continuous fun y : Fin d → ℝ ↦ secondOrderOperator (a y) (b y) f.1 y := by
    have hp : Continuous fun y : Fin d → ℝ ↦ (a y, (b y, y)) :=
      ha.prodMk (hb.prodMk continuous_id)
    exact (continuous_secondOrderOperator hf2).comp hp
  obtain ⟨Kb, hKb⟩ := hbdd
  let K0 : ℝ := max Kb 0
  have hK00 : 0 ≤ K0 := le_max_right _ _
  obtain ⟨B, hB0, hB⟩ := abs_secondOrderOperator_le_of_bound hf2 f.2.2 hK00
  have hAbound : ∀ y, |secondOrderOperator (a y) (b y) f.1 y| ≤ B := fun y ↦
    hB (a y) (b y) y (fun i j ↦ (hKb y).1 i j |>.trans (le_max_left _ _))
      (fun i ↦ (hKb y).2 i |>.trans (le_max_left _ _))
  have hfinIoc : lebesgueNNReal (Set.Ioc 0 t) < ∞ := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.coe_lt_top
  have hrealIoc : lebesgueNNReal.real (Set.Ioc 0 t) = (t : ℝ) := by
    rw [measureReal_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  have hIntBound : ∀ w : C(ℝ≥0, Fin d → ℝ),
      |∫ s in Set.Ioc 0 t, secondOrderOperator (a (w s)) (b (w s)) f.1 (w s) ∂lebesgueNNReal| ≤
        B * (t : ℝ) := by
    intro w
    have h := norm_setIntegral_le_of_norm_le_const (μ := lebesgueNNReal) (s := Set.Ioc 0 t)
      (f := fun s => secondOrderOperator (a (w s)) (b (w s)) f.1 (w s)) hfinIoc (C := B)
      (fun s _ ↦ by rw [Real.norm_eq_abs]; exact hAbound (w s))
    rw [hrealIoc] at h
    simpa [Real.norm_eq_abs, mul_comm] using h
  have hInt_t : Integrable (fun w : C(ℝ≥0, Fin d → ℝ) ↦ f.1 (w t)) Q :=
    Integrable.of_bound
      ((f.1.continuous.comp (continuous_eval_const t)).measurable.aestronglyMeasurable)
      ‖f.1‖ (ae_of_all _ fun w => f.1.toBCF.norm_coe_le_norm (w t))
  have hInt_0 : Integrable (fun w : C(ℝ≥0, Fin d → ℝ) ↦ f.1 (w 0)) Q :=
    Integrable.of_bound
      ((f.1.continuous.comp (continuous_eval_const 0)).measurable.aestronglyMeasurable)
      ‖f.1‖ (ae_of_all _ fun w => f.1.toBCF.norm_coe_le_norm (w 0))
  have hInt_avg : Integrable (fun w : C(ℝ≥0, Fin d → ℝ) ↦
      ∫ s in Set.Ioc 0 t, secondOrderOperator (a (w s)) (b (w s)) f.1 (w s)
        ∂lebesgueNNReal) Q := by
    refine Integrable.of_bound
      (measurable_integral_secondOrderOperator ha hb hf2 t).aestronglyMeasurable
      (B * (t : ℝ)) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs]
    exact hIntBound w
  have heval0 : ∫ w, f.1 (w 0) ∂Q = f.1 x :=
    integral_eval_zero_eq hQinit f.1
  have h0 := hIntZero
  unfold martingaleProblemProcess at h0
  have h0' : (∫ w, f.1 (w t) - f.1 (w 0) -
      ∫ s in Set.Ioc 0 t, secondOrderOperator (a (w s)) (b (w s)) f.1 (w s)
        ∂lebesgueNNReal ∂Q) = 0 := by
    simpa [stateFunctional] using h0
  have hA : (∫ w, (f.1 (w t) - f.1 (w 0)) ∂Q) =
      (∫ w, f.1 (w t) ∂Q) - (∫ w, f.1 (w 0) ∂Q) :=
    integral_sub (hInt_t) hInt_0
  have hB : (∫ w, (f.1 (w t) - f.1 (w 0) -
        ∫ s in Set.Ioc 0 t, secondOrderOperator (a (w s)) (b (w s)) f.1 (w s)
          ∂lebesgueNNReal) ∂Q) =
      (∫ w, (f.1 (w t) - f.1 (w 0)) ∂Q) -
        ∫ w, ∫ s in Set.Ioc 0 t, secondOrderOperator (a (w s)) (b (w s)) f.1 (w s)
          ∂lebesgueNNReal ∂Q :=
    integral_sub ((hInt_t).sub hInt_0) (hInt_avg)
  rw [hB, hA] at h0'
  rw [heval0] at h0'
  linarith

end MartingaleIdentity

/-! ### The escape estimate for the solution kernel -/

section EscapeEstimate

/-- A smooth bump function with compact support inside the unit ball, equal to `1` near `0`. -/
private lemma exists_unitBall_bump (d : ℕ) :
    ∃ h : (Fin d → ℝ) → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h ∧ HasCompactSupport h ∧
      (∀ y, 0 ≤ h y) ∧ (∀ y, h y ≤ 1) ∧ (∀ y, 1 ≤ ‖y‖ → h y = 0) ∧ h =ᶠ[𝓝 0] 1 := by
  obtain ⟨h, hh_smooth, hh_cs, hh_nonneg, hh_le_one, hh_supp, hh_one⟩ :=
    Kallenberg.Internal.Feller.exists_smooth_bump_subset (E := Fin d → ℝ)
      (Metric.isOpen_ball (x := (0 : Fin d → ℝ)) (ε := 1))
      (by rw [Metric.mem_ball, dist_self]; norm_num)
  refine ⟨h, hh_smooth, hh_cs, hh_nonneg, hh_le_one, fun y hy => ?_, hh_one⟩
  have hnotmem : y ∉ tsupport h := fun hmem => by
    have hball := hh_supp hmem
    rw [Metric.mem_ball, dist_zero_right] at hball
    exact absurd hball (not_lt.mpr hy)
  exact image_eq_zero_of_notMem_tsupport hnotmem

private lemma scaledBump_contDiff {d : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h) (x : Fin d → ℝ) (R : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun y : Fin d → ℝ => h (fun i => (y i - x i) / R)) := by
  let φ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := (R⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (Fin d → ℝ)
  let c : Fin d → ℝ := fun i => R⁻¹ * x i
  have hψ : (fun y : Fin d → ℝ => φ y - c) = (fun y i => (y i - x i) / R) := by
    funext y i
    change R⁻¹ * y i - R⁻¹ * x i = (y i - x i) / R
    rw [div_eq_mul_inv]
    ring
  have hcomp : (fun y : Fin d → ℝ => h (fun i => (y i - x i) / R)) =
      h ∘ (fun y : Fin d → ℝ => φ y - c) := by
    funext y
    change h (fun i => (y i - x i) / R) = h (φ y - c)
    rw [congrFun hψ y]
  rw [hcomp]
  exact hh_smooth.comp (φ.contDiff.sub contDiff_const)

private lemma scaledBump_hasCompactSupport {d : ℕ} {h : (Fin d → ℝ) → ℝ}
    (hh_out : ∀ z : Fin d → ℝ, 1 ≤ ‖z‖ → h z = 0) (x : Fin d → ℝ) {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (fun y : Fin d → ℝ => h (fun i => (y i - x i) / R)) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin d → ℝ) (R + ‖x‖)) fun y hy => ?_
  have hy_gt : R + ‖x‖ < ‖y‖ := by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
    exact hy
  have hz : (fun i : Fin d => (y i - x i) / R) = (R⁻¹ : ℝ) • (y - x) := by
    funext i
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [div_eq_mul_inv]
    ring
  have hnorm : ‖(fun i : Fin d => (y i - x i) / R)‖ = R⁻¹ * ‖y - x‖ := by
    rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  have hsub : ‖y‖ - ‖x‖ ≤ ‖y - x‖ :=
    (le_abs_self _).trans (abs_norm_sub_norm_le y x)
  have h1 : R < ‖y - x‖ := by linarith
  have h2 : 1 < R⁻¹ * ‖y - x‖ := by
    calc (1 : ℝ) = R⁻¹ * R := by field_simp [ne_of_gt hR]
      _ < R⁻¹ * ‖y - x‖ := mul_lt_mul_of_pos_left h1 (inv_pos.mpr hR)
  exact hh_out _ (le_of_lt (by rwa [hnorm]))

private noncomputable def scaledBump {d : ℕ} (h : (Fin d → ℝ) → ℝ)
    (hh_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh_out : ∀ z : Fin d → ℝ, 1 ≤ ‖z‖ → h z = 0)
    (x : Fin d → ℝ) {R : ℝ} (hR : 0 < R) : smoothCompactSupport (Fin d → ℝ) :=
  Kallenberg.Internal.Feller.smoothCompactSupportOfContDiff
    (fun y : Fin d → ℝ => h (fun i => (y i - x i) / R))
    (scaledBump_contDiff hh_smooth x R)
    (scaledBump_hasCompactSupport hh_out x hR)

/-- The second-order operator applied to the scaled bump `y ↦ h((y - x)/R)` is `O(1/R)`
uniformly in `y` and `x`. -/
private lemma abs_secondOrderOperator_scaledBump_le
    {d : ℕ} (h : (Fin d → ℝ) → ℝ) (hh_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h)
    (hh_cs : HasCompactSupport h)
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {K : ℝ} (hK : 0 ≤ K) (ha : ∀ y i j, |a y i j| ≤ K) (hb : ∀ y i, |b y i| ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin d → ℝ) (R : ℝ), 1 ≤ R → ∀ y : Fin d → ℝ,
      |secondOrderOperator (a y) (b y) (fun z => h (fun i => (z i - x i) / R)) y| ≤ C / R := by
  obtain ⟨M, hM0, hM⟩ := hh_cs.exists_bound_iteratedFDeriv hh_smooth 2
  have hM1 : ∀ z, ‖fderiv ℝ h z‖ ≤ M := fun z => by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ) (x := z) h]
    exact hM 1 (by norm_num) z
  have hM2 : ∀ z, ‖iteratedFDeriv ℝ 2 h z‖ ≤ M := fun z => hM 2 le_rfl z
  let C : ℝ := 1 / 2 * (d : ℝ) ^ 2 * K * M + (d : ℝ) * K * M
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, fun x R hR y => ?_⟩
  have hRpos : 0 < R := by linarith
  let φ : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := (R⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (Fin d → ℝ)
  let c : Fin d → ℝ := fun i => R⁻¹ * x i
  have hψ : (fun y : Fin d → ℝ => φ y - c) = (fun y i => (y i - x i) / R) := by
    funext y i
    change R⁻¹ * y i - R⁻¹ * x i = (y i - x i) / R
    rw [div_eq_mul_inv]
    ring
  let g : (Fin d → ℝ) → ℝ := fun y => h (fun i => (y i - x i) / R)
  have hg_eq : g = h ∘ (fun y : Fin d → ℝ => φ y - c) := by
    funext y
    change h (fun i => (y i - x i) / R) = h (φ y - c)
    rw [congrFun hψ y]
  have hg_smooth2 : ContDiff ℝ 2 g := by
    rw [hg_eq]
    have hψs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y : Fin d → ℝ => φ y - c) :=
      φ.contDiff.sub contDiff_const
    exact (hh_smooth.comp hψs).of_le (by simp)
  have hφ_apply (v : Fin d → ℝ) : ‖φ v‖ ≤ R⁻¹ * ‖v‖ := by
    change ‖(R⁻¹ : ℝ) • v‖ ≤ R⁻¹ * ‖v‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRpos)]
  have hφe (i : Fin d) : ‖φ (Pi.single i (1 : ℝ))‖ ≤ R⁻¹ := by
    let e : Fin d → ℝ := Pi.single i (1 : ℝ)
    have h := hφ_apply e
    have he : ‖e‖ = 1 := by simp [e, Pi.norm_single]
    simpa [e, he] using h
  have hg_fderiv (y : Fin d → ℝ) : fderiv ℝ g y = (fderiv ℝ h (φ y - c)).comp φ := by
    rw [hg_eq]
    have hψ' : HasFDerivAt (fun z : Fin d → ℝ => φ z - c) φ y := φ.hasFDerivAt.sub_const c
    have hdiff_h : DifferentiableAt ℝ h (φ y - c) :=
      (hh_smooth.differentiable (by simp)) (φ y - c)
    have hcomp := fderiv_comp (𝕜 := ℝ) y hdiff_h hψ'.differentiableAt
    rw [hψ'.fderiv] at hcomp
    exact hcomp
  have hg_iter (y : Fin d → ℝ) :
      iteratedFDeriv ℝ 2 g y =
        (iteratedFDeriv ℝ 2 h (φ y - c)).compContinuousLinearMap fun _ : Fin 2 => φ := by
    rw [hg_eq]
    have hshift : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Fin d → ℝ => h (z - c)) :=
      hh_smooth.comp (contDiff_id.sub contDiff_const)
    have hcomp := ContinuousLinearMap.iteratedFDeriv_comp_right (𝕜 := ℝ)
      (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) φ hshift y (i := 2) (by simp)
    have hg_comp : h ∘ (fun y : Fin d → ℝ => φ y - c) =
        (fun z : Fin d → ℝ => h (z - c)) ∘ φ := by
      funext z; rfl
    rw [hg_comp, hcomp, iteratedFDeriv_comp_sub 2 c (φ y)]
  have hpartial1 (i : Fin d) (y : Fin d → ℝ) : |partialDeriv i g y| ≤ M * R⁻¹ := by
    rw [partialDeriv, hg_fderiv y]
    change |fderiv ℝ h (φ y - c) (φ (Pi.single i (1 : ℝ)))| ≤ M * R⁻¹
    have h1 : |fderiv ℝ h (φ y - c) (φ (Pi.single i (1 : ℝ)))| ≤
        ‖fderiv ℝ h (φ y - c)‖ * ‖φ (Pi.single i (1 : ℝ))‖ := by
      simpa [Real.norm_eq_abs] using (fderiv ℝ h (φ y - c)).le_opNorm (φ (Pi.single i (1 : ℝ)))
    exact h1.trans (mul_le_mul (hM1 (φ y - c)) (hφe i) (norm_nonneg _) hM0)
  have hpartial2 (i j : Fin d) (y : Fin d → ℝ) :
      |partialDeriv i (partialDeriv j g) y| ≤ M * R⁻¹ ^ 2 := by
    rw [partialDeriv_partialDeriv_eq_iteratedFDeriv hg_smooth2.contDiffAt i j]
    rw [hg_iter y]
    let e_i : Fin d → ℝ := Pi.single i (1 : ℝ)
    let e_j : Fin d → ℝ := Pi.single j (1 : ℝ)
    let T : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Fin d → ℝ) ℝ :=
      iteratedFDeriv ℝ 2 h (φ y - c)
    have hTnorm : ‖T‖ ≤ M := hM2 (φ y - c)
    have happ : ((T.compContinuousLinearMap fun _ : Fin 2 => φ) ![e_i, e_j]) =
        T (fun k : Fin 2 => φ ((![e_i, e_j] : Fin 2 → Fin d → ℝ) k)) := rfl
    rw [happ]
    have hT := T.le_opNorm (fun k : Fin 2 => φ ((![e_i, e_j] : Fin 2 → Fin d → ℝ) k))
    have hprod : ∏ k : Fin 2, ‖φ ((![e_i, e_j] : Fin 2 → Fin d → ℝ) k)‖ ≤ R⁻¹ * R⁻¹ := by
      rw [Fin.prod_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, e_i, e_j]
      exact mul_le_mul (hφe i) (hφe j) (norm_nonneg _) (by positivity)
    have hbound : ‖T (fun k : Fin 2 => φ ((![e_i, e_j] : Fin 2 → Fin d → ℝ) k))‖ ≤
        M * (R⁻¹ * R⁻¹) :=
      hT.trans (mul_le_mul hTnorm hprod (by positivity) hM0)
    rw [Real.norm_eq_abs] at hbound
    calc |T (fun k : Fin 2 => φ ((![e_i, e_j] : Fin 2 → Fin d → ℝ) k))|
        ≤ M * (R⁻¹ * R⁻¹) := hbound
      _ = M * R⁻¹ ^ 2 := by ring
  have hRinv_nonneg : 0 ≤ R⁻¹ := inv_nonneg.mpr (le_of_lt hRpos)
  have hRinv_le_one : R⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hRpos]
    exact hR
  have hRinv_sq_le : R⁻¹ ^ 2 ≤ R⁻¹ := by nlinarith
  have hsum1 : (∑ i : Fin d, ∑ j : Fin d, K * (M * R⁻¹ ^ 2)) ≤
      (d : ℝ) ^ 2 * (K * (M * R⁻¹)) := by
    have hterm : ∀ i j : Fin d, K * (M * R⁻¹ ^ 2) ≤ K * (M * R⁻¹) := fun i j =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRinv_sq_le hM0) hK
    calc (∑ i : Fin d, ∑ j : Fin d, K * (M * R⁻¹ ^ 2))
        ≤ ∑ i : Fin d, ∑ j : Fin d, K * (M * R⁻¹) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = (d : ℝ) ^ 2 * (K * (M * R⁻¹)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hsum2 : (∑ i : Fin d, K * (M * R⁻¹)) = (d : ℝ) * (K * (M * R⁻¹)) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpoint : ∀ z : Fin d → ℝ, |secondOrderOperator (a z) (b z) g z| ≤
      1 / 2 * ((d : ℝ) ^ 2 * (K * (M * R⁻¹))) + (d : ℝ) * (K * (M * R⁻¹)) := by
    intro z
    unfold secondOrderOperator
    have h1 : |∑ i : Fin d, ∑ j : Fin d, a z i j * partialDeriv i (partialDeriv j g) z| ≤
        (d : ℝ) ^ 2 * (K * (M * R⁻¹)) := by
      calc |∑ i : Fin d, ∑ j : Fin d, a z i j * partialDeriv i (partialDeriv j g) z|
          ≤ ∑ i : Fin d, |∑ j : Fin d, a z i j * partialDeriv i (partialDeriv j g) z| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, ∑ j : Fin d, |a z i j * partialDeriv i (partialDeriv j g) z| :=
            Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, ∑ j : Fin d, K * (M * R⁻¹ ^ 2) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [abs_mul]
              exact mul_le_mul (ha z i j) (hpartial2 i j z) (abs_nonneg _) hK
        _ ≤ _ := hsum1
    have h2 : |∑ i : Fin d, b z i * partialDeriv i g z| ≤
        (d : ℝ) * (K * (M * R⁻¹)) := by
      calc |∑ i : Fin d, b z i * partialDeriv i g z|
          ≤ ∑ i : Fin d, |b z i * partialDeriv i g z| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, K * (M * R⁻¹) := Finset.sum_le_sum fun i _ => by
              rw [abs_mul]
              exact mul_le_mul (hb z i) (hpartial1 i z) (abs_nonneg _) hK
        _ = _ := hsum2
    calc |1 / 2 * ∑ i : Fin d, ∑ j : Fin d, a z i j * partialDeriv i (partialDeriv j g) z +
          ∑ i : Fin d, b z i * partialDeriv i g z|
        ≤ |1 / 2 * ∑ i : Fin d, ∑ j : Fin d, a z i j * partialDeriv i (partialDeriv j g) z| +
            |∑ i : Fin d, b z i * partialDeriv i g z| := abs_add_le _ _
      _ = |(1 / 2 : ℝ)| * |∑ i : Fin d, ∑ j : Fin d, a z i j * partialDeriv i (partialDeriv j g) z| +
            |∑ i : Fin d, b z i * partialDeriv i g z| := by rw [abs_mul]
      _ ≤ 1 / 2 * ((d : ℝ) ^ 2 * (K * (M * R⁻¹))) + (d : ℝ) * (K * (M * R⁻¹)) := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            gcongr
  have hCeq : 1 / 2 * ((d : ℝ) ^ 2 * (K * (M * R⁻¹))) + (d : ℝ) * (K * (M * R⁻¹)) = C / R := by
    simp only [C]
    rw [div_eq_mul_inv]
    ring
  rw [← hCeq]
  exact hpoint y

end EscapeEstimate

/-- Escape estimate: for the unique solution kernel `κ` of the martingale problem for bounded
coefficients, the mass of paths with `|w_t - x| > R` is `O(t / R)`, uniformly in `x`. -/
private lemma exists_kernel_eval_norm_gt_le
    {d : ℕ} {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)}
    (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin d → ℝ) (t : ℝ≥0) (R : ℝ), 1 ≤ R →
      (κ x {w : C(ℝ≥0, Fin d → ℝ) | R < ‖w t - x‖}).toReal ≤ C * (t : ℝ) / R := by
  obtain ⟨h, hh_smooth, hh_cs, hh_nonneg, hh_le_one, hh_out, hh_one⟩ := exists_unitBall_bump d
  let K0 : ℝ := hbdd.choose
  have hK0 := hbdd.choose_spec
  let K : ℝ := max K0 0
  have hK0nonneg : 0 ≤ K := le_max_right _ _
  have haK : ∀ y i j, |a y i j| ≤ K := fun y i j => ((hK0 y).1 i j).trans (le_max_left _ _)
  have hbK : ∀ y i, |b y i| ≤ K := fun y i => ((hK0 y).2 i).trans (le_max_left _ _)
  obtain ⟨C, hC0, hC⟩ := abs_secondOrderOperator_scaledBump_le h hh_smooth hh_cs hK0nonneg haK hbK
  have h0 : h 0 = 1 := hh_one.self_of_nhds
  refine ⟨C, hC0, fun x t R hR => ?_⟩
  have instProbabilityMeasure : IsProbabilityMeasure (κ x) :=
    (hκ x).isLocalMartingaleProblemLaw.isProbabilityMeasure
  have hRpos : 0 < R := by linarith
  let gR : smoothCompactSupport (Fin d → ℝ) := scaledBump h hh_smooth hh_out x hRpos
  have hgR_apply : ∀ y : Fin d → ℝ, gR.1 y = h (fun i => (y i - x i) / R) := fun y => rfl
  have hgRx : gR.1 x = 1 := by
    rw [hgR_apply]
    have hzero : (fun i : Fin d => (x i - x i) / R) = 0 := by
      funext i; simp
    rw [hzero, h0]
  have hident := integral_eval_eq_add_integral_secondOrderOperator ha hb hbdd hκ gR x t
  have hfinIoc : lebesgueNNReal (Set.Ioc 0 t) < ∞ := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.coe_lt_top
  have hrealIoc : lebesgueNNReal.real (Set.Ioc 0 t) = (t : ℝ) := by
    rw [measureReal_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  have hInnerBound (w : C(ℝ≥0, Fin d → ℝ)) :
      |∫ s in Set.Ioc 0 t, secondOrderOperator (a (w s)) (b (w s)) gR.1 (w s) ∂lebesgueNNReal| ≤
        (C / R) * (t : ℝ) := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := lebesgueNNReal) (s := Set.Ioc 0 t)
      (f := fun s => secondOrderOperator (a (w s)) (b (w s)) gR.1 (w s)) hfinIoc (C := C / R)
      (fun s _ => by
        rw [Real.norm_eq_abs]
        change |secondOrderOperator (a (w s)) (b (w s))
          (fun y : Fin d → ℝ => h (fun i => (y i - x i) / R)) (w s)| ≤ C / R
        exact hC x R hR (w s))
    rw [hrealIoc] at h
    simpa [Real.norm_eq_abs, mul_comm] using h
  have hgR_contDiff : ContDiff ℝ 2 gR.1 := contDiff_two_of_mem_smoothCompactSupport gR.2
  have hInner_meas : Measurable (fun w : C(ℝ≥0, Fin d → ℝ) =>
      ∫ s in Set.Ioc 0 t, secondOrderOperator (a (w s)) (b (w s)) gR.1 (w s)
        ∂lebesgueNNReal) :=
    measurable_integral_secondOrderOperator ha hb hgR_contDiff t
  have hInner_int : Integrable (fun w : C(ℝ≥0, Fin d → ℝ) =>
      ∫ s in Set.Ioc 0 t, secondOrderOperator (a (w s)) (b (w s)) gR.1 (w s)
        ∂lebesgueNNReal) (κ x) :=
    Integrable.of_bound hInner_meas.aestronglyMeasurable ((C / R) * (t : ℝ)) (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs]
      exact hInnerBound w)
  have hOuterBound :
      |∫ w, ∫ s in Set.Ioc 0 t, secondOrderOperator (a (w s)) (b (w s)) gR.1 (w s)
          ∂lebesgueNNReal ∂κ x| ≤ (C / R) * (t : ℝ) := by
    refine (abs_integral_le_integral_abs).trans ?_
    have hIntAbs : Integrable (fun w : C(ℝ≥0, Fin d → ℝ) =>
        |∫ s in Set.Ioc 0 t, secondOrderOperator (a (w s)) (b (w s)) gR.1 (w s)
          ∂lebesgueNNReal|) (κ x) := by
      refine Integrable.of_bound (continuous_abs.measurable.comp hInner_meas).aestronglyMeasurable ((C / R) * (t : ℝ)) ?_
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_abs]
      exact hInnerBound w
    calc ∫ w, |∫ s in Set.Ioc 0 t, secondOrderOperator (a (w s)) (b (w s)) gR.1 (w s)
          ∂lebesgueNNReal| ∂κ x
        ≤ ∫ _w : C(ℝ≥0, Fin d → ℝ), (C / R) * (t : ℝ) ∂κ x :=
          integral_mono hIntAbs (integrable_const _) (fun w => hInnerBound w)
      _ = (C / R) * (t : ℝ) := by simp
  have hLower : 1 - (C / R) * (t : ℝ) ≤ ∫ w, gR.1 (w t) ∂κ x := by
    have habs := abs_le.mp hOuterBound
    rw [hident, hgRx]
    linarith
  let S : Set C(ℝ≥0, Fin d → ℝ) := {w | R < ‖w t - x‖}
  have hSmeas : MeasurableSet S := by
    have hcont : Continuous fun w : C(ℝ≥0, Fin d → ℝ) => ‖w t - x‖ :=
      continuous_norm.comp ((continuous_eval_const t).sub continuous_const)
    exact (isOpen_lt continuous_const hcont).measurableSet
  have hgR_zero_S : ∀ w ∈ S, gR.1 (w t) = 0 := by
    intro w hw
    have h1 : R < ‖w t - x‖ := hw
    have h2 : 1 ≤ ‖(fun i : Fin d => ((w t) i - x i) / R)‖ := by
      have hz : (fun i : Fin d => ((w t) i - x i) / R) = (R⁻¹ : ℝ) • (w t - x) := by
        funext i
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [div_eq_mul_inv]
        ring
      have hnorm : ‖(fun i : Fin d => ((w t) i - x i) / R)‖ = R⁻¹ * ‖w t - x‖ := by
        rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRpos)]
      rw [hnorm]
      calc (1 : ℝ) = R⁻¹ * R := by field_simp [ne_of_gt hRpos]
        _ ≤ R⁻¹ * ‖w t - x‖ :=
            mul_le_mul_of_nonneg_left (le_of_lt h1) (inv_nonneg.mpr (le_of_lt hRpos))
    rw [hgR_apply]
    exact hh_out _ h2
  have hgR_le_one : ∀ w : C(ℝ≥0, Fin d → ℝ), gR.1 (w t) ≤ 1 := fun w => by
    rw [hgR_apply]
    exact hh_le_one _
  have hIntOne : Integrable (fun w : C(ℝ≥0, Fin d → ℝ) => gR.1 (w t)) (κ x) :=
    Integrable.of_bound
      ((gR.1.continuous.comp (continuous_eval_const t)).measurable.aestronglyMeasurable)
      ‖gR.1‖ (ae_of_all _ fun w => gR.1.toBCF.norm_coe_le_norm (w t))
  have hindicator_le : ∀ w : C(ℝ≥0, Fin d → ℝ), S.indicator (1 : C(ℝ≥0, Fin d → ℝ) → ℝ) w ≤
      1 - gR.1 (w t) := by
    intro w
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem hw, (hgR_zero_S w hw)]
      norm_num
    · rw [Set.indicator_of_notMem hw]
      have hle := hgR_le_one w
      linarith
  have hmeasure_le : (κ x).real S ≤ (C / R) * (t : ℝ) := by
    have hInd_int : Integrable (S.indicator (1 : C(ℝ≥0, Fin d → ℝ) → ℝ)) (κ x) := by
      have hInd_meas : Measurable (S.indicator (1 : C(ℝ≥0, Fin d → ℝ) → ℝ)) :=
        measurable_const.indicator hSmeas
      refine Integrable.of_bound hInd_meas.aestronglyMeasurable (1 : ℝ) ?_
      filter_upwards with w
      by_cases hw : w ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hw]
    have hcomp_int : Integrable (fun w : C(ℝ≥0, Fin d → ℝ) => 1 - gR.1 (w t)) (κ x) :=
      (integrable_const (1 : ℝ)).sub hIntOne
    have hm : (κ x).real S ≤ ∫ w, (1 - gR.1 (w t)) ∂κ x := by
      rw [← integral_indicator_one hSmeas]
      exact integral_mono hInd_int hcomp_int hindicator_le
    have hsub : ∫ w, (1 - gR.1 (w t)) ∂κ x = 1 - ∫ w, gR.1 (w t) ∂κ x := by
      rw [integral_sub (integrable_const (1 : ℝ)) hIntOne, integral_const, probReal_univ]
      simp
    rw [hsub] at hm
    linarith
  have hfinal : (κ x {w : C(ℝ≥0, Fin d → ℝ) | R < ‖w t - x‖}).toReal = (κ x).real S := by
    rw [measureReal_def]
  rw [hfinal]
  calc (κ x).real S ≤ (C / R) * (t : ℝ) := hmeasure_le
    _ = C * (t : ℝ) / R := by ring

/-! ### Vanishing at infinity of the transition function -/

section VanishingAtInfinity

variable {d : ℕ} {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
  {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)}

/-- For `f ∈ C₀(ℝ^d)` and fixed `t`, the function `x ↦ ∫ f(w_t) ∂κ_x` vanishes at infinity, by
the escape estimate and the vanishing at infinity of `f`. -/
private lemma tendsto_integral_eval_cocompact
    (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y))
    (f : C₀(Fin d → ℝ, ℝ)) (t : ℝ≥0) :
    Tendsto (fun x : Fin d → ℝ => ∫ w, f (w t) ∂κ x) (cocompact (Fin d → ℝ)) (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_kernel_eval_norm_gt_le ha hb hbdd hκ
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hfzero : ∀ᶠ y in cocompact (Fin d → ℝ), ‖f y‖ < ε / 2 := by
    have h := Metric.tendsto_nhds.mp f.zero_at_infty' (ε / 2) (by linarith)
    simpa [dist_zero_right] using h
  obtain ⟨K₀, hK₀_comp, hK₀_sub⟩ := mem_cocompact.mp hfzero
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)).mp hK₀_comp.isBounded
  let B' : ℝ := max B 0
  let A : ℝ := ‖f‖ * C * (t : ℝ)
  have hA0 : 0 ≤ A := by positivity
  let R : ℝ := max 1 (2 * A / ε + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRgt : 2 * A / ε < R := by
    have : 2 * A / ε + 1 ≤ R := le_max_right _ _
    linarith
  have hRpos : 0 < R := by linarith
  have hAR_lt : A / R < ε / 2 := by
    have h2A : 2 * A < R * ε := by
      have h := hRgt
      rw [div_lt_iff₀ hε] at h
      linarith
    rw [div_lt_iff₀ hRpos]
    linarith
  refine mem_cocompact.mpr ⟨Metric.closedBall (0 : Fin d → ℝ) (B' + R),
    isCompact_closedBall _ _, ?_⟩
  intro x hx
  have instProbabilityMeasure : IsProbabilityMeasure (κ x) :=
    (hκ x).isLocalMartingaleProblemLaw.isProbabilityMeasure
  let S : Set C(ℝ≥0, Fin d → ℝ) := {w | R < ‖w t - x‖}
  have hSmeas : MeasurableSet S := by
    have hcont : Continuous fun w : C(ℝ≥0, Fin d → ℝ) => ‖w t - x‖ :=
      continuous_norm.comp ((continuous_eval_const t).sub continuous_const)
    exact (isOpen_lt continuous_const hcont).measurableSet
  have hCompl_bound : ∀ w : C(ℝ≥0, Fin d → ℝ), ¬ (R < ‖w t - x‖) → |f (w t)| < ε / 2 := by
    intro w hw
    have hwle : ‖w t - x‖ ≤ R := le_of_not_gt hw
    have hxnorm : B' + R < ‖x‖ := by
      have hx' : x ∉ Metric.closedBall (0 : Fin d → ℝ) (B' + R) := hx
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx'
      exact hx'
    have hwt_ge : B' < ‖w t‖ := by
      have hrev : ‖x‖ - ‖w t‖ ≤ ‖w t - x‖ := by
        calc ‖x‖ - ‖w t‖ ≤ |‖x‖ - ‖w t‖| := le_abs_self _
          _ ≤ ‖x - w t‖ := abs_norm_sub_norm_le x (w t)
          _ = ‖w t - x‖ := norm_sub_rev x (w t)
      linarith
    have hnotK : w t ∉ K₀ := by
      intro hmem
      have hle : ‖w t‖ ≤ B := by
        have := hB hmem
        rw [Metric.mem_closedBall, dist_zero_right] at this
        exact this
      have hBB' : B ≤ B' := le_max_left _ _
      linarith
    have hlt : ‖f (w t)‖ < ε / 2 := hK₀_sub hnotK
    rwa [← Real.norm_eq_abs]
  have hInt_f : Integrable (fun w : C(ℝ≥0, Fin d → ℝ) => f (w t)) (κ x) :=
    Integrable.of_bound
      ((f.continuous.comp (continuous_eval_const t)).measurable.aestronglyMeasurable)
      ‖f‖ (ae_of_all _ fun w => by simpa [Real.norm_eq_abs] using f.toBCF.norm_coe_le_norm (w t))
  have hInt_abs : Integrable (fun w : C(ℝ≥0, Fin d → ℝ) => |f (w t)|) (κ x) := by
    refine Integrable.of_bound
      ((continuous_abs.measurable.comp
        ((f.continuous.comp (continuous_eval_const t)).measurable)).aestronglyMeasurable)
      ‖f‖ ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_abs]
    exact f.toBCF.norm_coe_le_norm (w t)
  have hInd_int : Integrable (S.indicator (1 : C(ℝ≥0, Fin d → ℝ) → ℝ)) (κ x) := by
    have hInd_meas : Measurable (S.indicator (1 : C(ℝ≥0, Fin d → ℝ) → ℝ)) :=
      measurable_const.indicator hSmeas
    refine Integrable.of_bound hInd_meas.aestronglyMeasurable (1 : ℝ) ?_
    filter_upwards with w
    by_cases hw : w ∈ S <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hw]
  have hRHS_int : Integrable (fun w : C(ℝ≥0, Fin d → ℝ) =>
      ‖f‖ * S.indicator (1 : C(ℝ≥0, Fin d → ℝ) → ℝ) w + ε / 2) (κ x) :=
    (hInd_int.const_mul ‖f‖).add (integrable_const _)
  have hbound_point : ∀ w : C(ℝ≥0, Fin d → ℝ),
      |f (w t)| ≤ ‖f‖ * S.indicator (1 : C(ℝ≥0, Fin d → ℝ) → ℝ) w + ε / 2 := by
    intro w
    by_cases hw : w ∈ S
    · rw [Set.indicator_of_mem hw, Pi.one_apply, mul_one]
      have h1 : |f (w t)| ≤ ‖f‖ := by
        simpa [Real.norm_eq_abs] using f.toBCF.norm_coe_le_norm (w t)
      linarith
    · rw [Set.indicator_of_notMem hw, mul_zero, zero_add]
      exact le_of_lt (hCompl_bound w (by simpa [S] using hw))
  have habs_le : |∫ w, f (w t) ∂κ x| ≤
      ∫ w, (‖f‖ * S.indicator (1 : C(ℝ≥0, Fin d → ℝ) → ℝ) w + ε / 2) ∂κ x :=
    (abs_integral_le_integral_abs).trans (integral_mono hInt_abs hRHS_int hbound_point)
  have hRHS_eq : ∫ w, (‖f‖ * S.indicator (1 : C(ℝ≥0, Fin d → ℝ) → ℝ) w + ε / 2) ∂κ x =
      ‖f‖ * (κ x {w : C(ℝ≥0, Fin d → ℝ) | R < ‖w t - x‖}).toReal + ε / 2 := by
    rw [integral_add (hInd_int.const_mul ‖f‖) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul, integral_indicator_one hSmeas]
    have hreal : (κ x).real S = (κ x {w : C(ℝ≥0, Fin d → ℝ) | R < ‖w t - x‖}).toReal := by
      rw [measureReal_def]
    rw [hreal]
  calc dist (∫ w, f (w t) ∂κ x) 0 = |∫ w, f (w t) ∂κ x| := by
        rw [dist_zero_right, Real.norm_eq_abs]
    _ ≤ ‖f‖ * (κ x {w : C(ℝ≥0, Fin d → ℝ) | R < ‖w t - x‖}).toReal + ε / 2 := by
        rw [← hRHS_eq]
        exact habs_le
    _ ≤ ‖f‖ * (C * (t : ℝ) / R) + ε / 2 := by
        have hesc := hC x t R hR1
        gcongr
    _ < ε := by
        have hAeq : ‖f‖ * (C * (t : ℝ) / R) = A / R := by
          simp only [A]
          ring
        rw [hAeq]
        linarith

end VanishingAtInfinity

/-! ### The transition operators -/

section TransitionOperator

variable {d : ℕ} {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
  {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)}

private lemma integrable_eval_of_c0 (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y)) (x : Fin d → ℝ) (t : ℝ≥0) (f : C₀(Fin d → ℝ, ℝ)) :
    Integrable (fun w : C(ℝ≥0, Fin d → ℝ) => f (w t)) (κ x) := by
  have instProbabilityMeasure : IsProbabilityMeasure (κ x) :=
    (hκ x).isLocalMartingaleProblemLaw.isProbabilityMeasure
  exact Integrable.of_bound
    ((f.continuous.comp (continuous_eval_const t)).measurable.aestronglyMeasurable)
    ‖f‖ (ae_of_all _ fun w => f.toBCF.norm_coe_le_norm (w t))

private noncomputable def transitionLinearMap (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y)) (t : ℝ≥0) :
    C₀(Fin d → ℝ, ℝ) →ₗ[ℝ] C₀(Fin d → ℝ, ℝ) where
  toFun f :=
    { toFun := fun x => ∫ w, f (w t) ∂κ x
      continuous_toFun := continuous_integral_eval ha hb hbdd hκ f t
      zero_at_infty' := tendsto_integral_eval_cocompact ha hb hbdd hκ f t }
  map_add' f g := by
    ext x
    have instProbabilityMeasure : IsProbabilityMeasure (κ x) :=
      (hκ x).isLocalMartingaleProblemLaw.isProbabilityMeasure
    have hf_int : Integrable (fun w : C(ℝ≥0, Fin d → ℝ) => f (w t)) (κ x) :=
      integrable_eval_of_c0 hκ x t f
    have hg_int : Integrable (fun w : C(ℝ≥0, Fin d → ℝ) => g (w t)) (κ x) :=
      integrable_eval_of_c0 hκ x t g
    change ∫ w, (f + g) (w t) ∂κ x = ∫ w, f (w t) ∂κ x + ∫ w, g (w t) ∂κ x
    have hfg : (fun w : C(ℝ≥0, Fin d → ℝ) => (f + g) (w t)) =
        fun w => f (w t) + g (w t) := by
      funext w
      rfl
    rw [hfg, integral_add hf_int hg_int]
  map_smul' c f := by
    ext x
    have instProbabilityMeasure : IsProbabilityMeasure (κ x) :=
      (hκ x).isLocalMartingaleProblemLaw.isProbabilityMeasure
    have hf_int : Integrable (fun w : C(ℝ≥0, Fin d → ℝ) => f (w t)) (κ x) :=
      integrable_eval_of_c0 hκ x t f
    change ∫ w, (c • f) (w t) ∂κ x = c • ∫ w, f (w t) ∂κ x
    have hcf : (fun w : C(ℝ≥0, Fin d → ℝ) => (c • f) (w t)) =
        fun w => c * f (w t) := by
      funext w
      rfl
    rw [hcf, integral_const_mul]
    rfl

private noncomputable def transitionOperator (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y)) (t : ℝ≥0) :
    C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ) :=
  (transitionLinearMap ha hb hbdd hκ t).mkContinuous 1 fun f => by
    rw [one_mul]
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
      BoundedContinuousFunction.norm_le (norm_nonneg f)]
    intro x
    have instProbabilityMeasure : IsProbabilityMeasure (κ x) :=
      (hκ x).isLocalMartingaleProblemLaw.isProbabilityMeasure
    have hf_int : Integrable (fun w : C(ℝ≥0, Fin d → ℝ) => f (w t)) (κ x) :=
      integrable_eval_of_c0 hκ x t f
    have hInt_abs : Integrable (fun w : C(ℝ≥0, Fin d → ℝ) => |f (w t)|) (κ x) := by
      refine Integrable.of_bound
        ((continuous_abs.measurable.comp
          ((f.continuous.comp (continuous_eval_const t)).measurable)).aestronglyMeasurable)
        ‖f‖ ?_
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_abs]
      exact f.toBCF.norm_coe_le_norm (w t)
    have hval : (transitionLinearMap ha hb hbdd hκ t f).toBCF x = ∫ w, f (w t) ∂κ x := rfl
    rw [hval, Real.norm_eq_abs]
    calc |∫ w, f (w t) ∂κ x|
        ≤ ∫ w, |f (w t)| ∂κ x := abs_integral_le_integral_abs
      _ ≤ ∫ _w : C(ℝ≥0, Fin d → ℝ), ‖f‖ ∂κ x :=
          integral_mono hInt_abs (integrable_const _) (fun w => by
            simpa [Real.norm_eq_abs] using f.toBCF.norm_coe_le_norm (w t))
      _ = ‖f‖ := by
          rw [integral_const, probReal_univ, one_smul]

private lemma transitionOperator_apply (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y)) (t : ℝ≥0) (f : C₀(Fin d → ℝ, ℝ)) (x : Fin d → ℝ) :
    (transitionOperator ha hb hbdd hκ t f) x = ∫ w, f (w t) ∂κ x := rfl

end TransitionOperator

/-! ### The transition operators form a Feller semigroup -/

section FellerSemigroup

variable {d : ℕ} {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
  {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)}

private lemma transitionOperator_zero (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y)) :
    transitionOperator ha hb hbdd hκ 0 = ContinuousLinearMap.id ℝ C₀(Fin d → ℝ, ℝ) := by
  refine ContinuousLinearMap.ext fun f => ?_
  ext x
  rw [transitionOperator_apply, ContinuousLinearMap.id_apply]
  exact integral_eval_zero_eq (hκ x).map_eval_zero f

private lemma transitionOperator_nonneg (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y)) (t : ℝ≥0) (f : C₀(Fin d → ℝ, ℝ)) (hf : ∀ x, 0 ≤ f x)
    (x : Fin d → ℝ) :
    0 ≤ (transitionOperator ha hb hbdd hκ t f) x := by
  rw [transitionOperator_apply]
  exact integral_nonneg fun w => hf (w t)

private lemma transitionOperator_norm_le_one (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y)) (t : ℝ≥0) :
    ‖transitionOperator ha hb hbdd hκ t‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma transitionOperator_add (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y)) (s t : ℝ≥0) :
    transitionOperator ha hb hbdd hκ (s + t) =
      (transitionOperator ha hb hbdd hκ s).comp (transitionOperator ha hb hbdd hκ t) := by
  refine ContinuousLinearMap.ext fun f => ?_
  ext x
  rw [ContinuousLinearMap.comp_apply, transitionOperator_apply, transitionOperator_apply]
  have instProbabilityMeasure : IsProbabilityMeasure (κ x) :=
    (hκ x).isLocalMartingaleProblemLaw.isProbabilityMeasure
  have instMarkovKernel : IsMarkovKernel κ :=
    ⟨fun y => (hκ y).isLocalMartingaleProblemLaw.isProbabilityMeasure⟩
  have hforget_meas : Measurable (fun (z : C(ℝ≥0, Fin d → ℝ)) (r : ℝ≥0) => z r) := by
    rw [measurable_pi_iff]
    intro r
    exact measurable_eval r
  let Q : Kernel (Fin d → ℝ) (ℝ≥0 → Fin d → ℝ) :=
    κ.map fun (z : C(ℝ≥0, Fin d → ℝ)) (r : ℝ≥0) => z r
  have instMarkovPush : IsMarkovKernel Q := Kernel.IsMarkovKernel.map κ hforget_meas
  let X : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ := fun r ω => ω r
  have hτ : IsStoppingTime (evalFiltration (Fin d → ℝ)).rightCont
      (fun _ : C(ℝ≥0, Fin d → ℝ) => (s : WithTop ℝ≥0)) :=
    isStoppingTime_const _ s
  have hle : hτ.ambientSpace ≤ (inferInstance : MeasurableSpace C(ℝ≥0, Fin d → ℝ)) :=
    fun A hA => hA.1
  have hSM := hasStrongMarkovAt_of_isUniqueLocalMartingaleProblemLaw ha.measurable hb.measurable
    hκ (Measure.dirac x) hτ
  rw [Measure.dirac_bind κ.measurable x] at hSM
  have hshift_meas : Measurable (fun ω : C(ℝ≥0, Fin d → ℝ) =>
      shiftPath s (fun r : ℝ≥0 => X r ω)) := by
    rw [measurable_pi_iff]
    intro r
    exact measurable_eval (r + s)
  have hθ : ∀ A, MeasurableSet A →
      MeasurableSet {ω : C(ℝ≥0, Fin d → ℝ) |
        shiftPath s (fun r : ℝ≥0 => X r ω) ∈ A ∧
          (fun _ : C(ℝ≥0, Fin d → ℝ) => (s : WithTop ℝ≥0)) ω ≠ ⊤} := by
    intro A hA
    have hset : {ω : C(ℝ≥0, Fin d → ℝ) |
        shiftPath s (fun r : ℝ≥0 => X r ω) ∈ A ∧
          (fun _ : C(ℝ≥0, Fin d → ℝ) => (s : WithTop ℝ≥0)) ω ≠ ⊤} =
        (fun ω : C(ℝ≥0, Fin d → ℝ) => shiftPath s (fun r : ℝ≥0 => X r ω)) ⁻¹' A := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage]
      constructor
      · intro h
        exact h.1
      · intro h
        exact ⟨h, WithTop.coe_ne_top⟩
    rw [hset]
    exact hshift_meas hA
  let ξ : (ℝ≥0 → Fin d → ℝ) → ℝ := fun y => f (y t)
  have hξ_meas : Measurable ξ :=
    f.continuous.measurable.comp (measurable_pi_apply t)
  have hξ_bdd : ∃ C : ℝ, ∀ y, |ξ y| ≤ C :=
    ⟨‖f‖, fun y => by
      simpa [ξ, Real.norm_eq_abs] using f.toBCF.norm_coe_le_norm (y t)⟩
  have hcond := (HasStrongMarkovAt.condExp_ae_eq hle hSM (fun _ _ => rfl) hθ).1 ξ hξ_meas hξ_bdd
  have hRHS : ∀ ω : C(ℝ≥0, Fin d → ℝ),
      ∫ y, ξ y ∂Q (X s ω) = (transitionOperator ha hb hbdd hκ t f) (ω s) := by
    intro ω
    have hQapp : Q (X s ω) =
        (κ (ω s)).map (fun (z : C(ℝ≥0, Fin d → ℝ)) (r : ℝ≥0) => z r) :=
      Kernel.map_apply κ hforget_meas (ω s)
    rw [hQapp, transitionOperator_apply]
    rw [integral_map (μ := κ (ω s)) hforget_meas.aemeasurable
      (f := ξ) hξ_meas.aestronglyMeasurable]
  have hae : (fun ω : C(ℝ≥0, Fin d → ℝ) =>
      (κ x)[fun ω' => f (ω' (s + t)) | hτ.ambientSpace] ω) =ᵐ[κ x]
      fun ω => (transitionOperator ha hb hbdd hκ t f) (ω s) := by
    filter_upwards [hcond] with ω hω
    have hω' := hω WithTop.coe_ne_top
    have hfun : ({ω : C(ℝ≥0, Fin d → ℝ) |
          (fun _ : C(ℝ≥0, Fin d → ℝ) => (s : WithTop ℝ≥0)) ω ≠ ⊤}.indicator fun ω' =>
          ξ (shiftPath s (fun r : ℝ≥0 => X r ω'))) =
        fun ω' => f (ω' (s + t)) := by
      have huniv : {ω : C(ℝ≥0, Fin d → ℝ) |
          (fun _ : C(ℝ≥0, Fin d → ℝ) => (s : WithTop ℝ≥0)) ω ≠ ⊤} = Set.univ := by
        ext ω
        constructor
        · intro _
          trivial
        · intro _
          exact WithTop.coe_ne_top
      rw [huniv, Set.indicator_univ]
      funext ω'
      simp [ξ, X, shiftPath, add_comm]
    rw [hfun] at hω'
    rw [hω', hRHS ω]
  have hleft : ∫ ω, (κ x)[fun ω' => f (ω' (s + t)) | hτ.ambientSpace] ω ∂κ x =
      ∫ ω, f (ω (s + t)) ∂κ x :=
    integral_condExp hle
  calc ∫ w, f (w (s + t)) ∂κ x
      = ∫ w, (κ x)[fun ω' => f (ω' (s + t)) | hτ.ambientSpace] w ∂κ x := hleft.symm
    _ = ∫ w, (transitionOperator ha hb hbdd hκ t f) (w s) ∂κ x := integral_congr_ae hae

private lemma transitionOperator_tendsto_zero (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y)) (f : C₀(Fin d → ℝ, ℝ)) (x : Fin d → ℝ) :
    Tendsto (fun t : ℝ≥0 => (transitionOperator ha hb hbdd hκ t f) x) (𝓝 0) (𝓝 (f x)) := by
  have instProbabilityMeasure : IsProbabilityMeasure (κ x) :=
    (hκ x).isLocalMartingaleProblemLaw.isProbabilityMeasure
  have hcongr : (fun t : ℝ≥0 => (transitionOperator ha hb hbdd hκ t f) x) =
      fun t => ∫ w, f (w t) ∂κ x := by
    funext t
    exact transitionOperator_apply ha hb hbdd hκ t f x
  rw [hcongr]
  have hlim : Tendsto (fun t : ℝ≥0 => ∫ w, f (w t) ∂κ x) (𝓝 0)
      (𝓝 (∫ w, f (w 0) ∂κ x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (μ := κ x) (l := 𝓝 (0 : ℝ≥0))
      (bound := fun _ : C(ℝ≥0, Fin d → ℝ) => ‖f‖) ?_ ?_ (integrable_const _) ?_
    · exact Eventually.of_forall fun t =>
        ((f.continuous.comp (continuous_eval_const t)).measurable).aestronglyMeasurable
    · exact Eventually.of_forall fun t => ae_of_all _ fun w => f.toBCF.norm_coe_le_norm (w t)
    · filter_upwards with w
      have hw : Tendsto (fun t : ℝ≥0 => w t) (𝓝 0) (𝓝 (w 0)) :=
        w.continuous.tendsto 0
      exact (f.continuous.tendsto (w 0)).comp hw
  have hf0 : ∫ w, f (w 0) ∂κ x = f x :=
    integral_eval_zero_eq (hκ x).map_eval_zero f
  rwa [hf0] at hlim

private lemma transitionOperator_isFellerSemigroup (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y)) :
    IsFellerSemigroup (transitionOperator ha hb hbdd hκ) where
  zero := transitionOperator_zero ha hb hbdd hκ
  add := transitionOperator_add ha hb hbdd hκ
  nonneg := transitionOperator_nonneg ha hb hbdd hκ
  norm_le_one := transitionOperator_norm_le_one ha hb hbdd hκ
  tendsto_zero := transitionOperator_tendsto_zero ha hb hbdd hκ

end FellerSemigroup

/-! ### The generator extends the second-order operator -/

section GeneratorExtension

variable {d : ℕ} {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
  {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)}

private lemma continuous_secondOrderOperatorMap (ha : Continuous a) (hb : Continuous b)
    (f : smoothCompactSupport (Fin d → ℝ)) :
    Continuous fun x : Fin d → ℝ => secondOrderOperator (a x) (b x) f.1 x := by
  have hf2 : ContDiff ℝ 2 f.1 := contDiff_two_of_mem_smoothCompactSupport f.2
  have hp : Continuous fun x : Fin d → ℝ => (a x, (b x, x)) :=
    ha.prodMk (hb.prodMk continuous_id)
  exact (continuous_secondOrderOperator hf2).comp hp

private lemma hasCompactSupport_secondOrderOperatorMap (f : smoothCompactSupport (Fin d → ℝ)) :
    HasCompactSupport fun x : Fin d → ℝ => secondOrderOperator (a x) (b x) f.1 x := by
  refine HasCompactSupport.intro f.2.2 fun x hx => ?_
  have hzero : f.1 =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [secondOrderOperator_congr hzero (a x) (b x)]
  have hpd0 (j : Fin d) : partialDeriv j (0 : (Fin d → ℝ) → ℝ) = 0 := by
    funext z
    simp [partialDeriv]
  simp [secondOrderOperator, hpd0]

private noncomputable def secondOrderOperatorMap (ha : Continuous a) (hb : Continuous b)
    (f : smoothCompactSupport (Fin d → ℝ)) : C₀(Fin d → ℝ, ℝ) :=
  { toFun := fun x : Fin d → ℝ => secondOrderOperator (a x) (b x) f.1 x
    continuous_toFun := continuous_secondOrderOperatorMap ha hb f
    zero_at_infty' := (hasCompactSupport_secondOrderOperatorMap (a := a) (b := b) (f := f)).is_zero_at_infty }

private noncomputable def evalAtCLM (x : Fin d → ℝ) :
    C₀(Fin d → ℝ, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun g => g x
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
    1 fun g => by
      rw [one_mul]
      simpa using g.toBCF.norm_coe_le_norm x

private lemma integrable_transitionOperator_Ioc (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y)) (t : ℝ≥0) (g : C₀(Fin d → ℝ, ℝ)) :
    Integrable (fun s : ℝ≥0 => transitionOperator ha hb hbdd hκ s g)
      (lebesgueNNReal.restrict (Set.Ioc 0 t)) := by
  let T := transitionOperator ha hb hbdd hκ
  have hT : IsFellerSemigroup T := transitionOperator_isFellerSemigroup ha hb hbdd hκ
  have hcont : Continuous fun s : ℝ≥0 => T s g :=
    (Kallenberg.continuous_and_sub_eq_integral hT).1 g
  have hfin : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc 0 t)) :=
    isFiniteMeasure_restrict.2 (by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      exact ENNReal.coe_ne_top)
  refine Integrable.of_bound hcont.aestronglyMeasurable ‖g‖ (ae_of_all _ fun s => ?_)
  calc ‖T s g‖ ≤ ‖T s‖ * ‖g‖ := (T s).le_opNorm g
    _ ≤ 1 * ‖g‖ := by
        exact mul_le_mul_of_nonneg_right (hT.norm_le_one s) (norm_nonneg g)
    _ = ‖g‖ := one_mul _

private lemma transitionOperator_sub_eq_integral (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y)) (f : smoothCompactSupport (Fin d → ℝ)) (t : ℝ≥0) :
    transitionOperator ha hb hbdd hκ t f.1 - (f.1 : C₀(Fin d → ℝ, ℝ)) =
      ∫ s in Set.Ioc 0 t,
        transitionOperator ha hb hbdd hκ s (secondOrderOperatorMap ha hb f) ∂lebesgueNNReal := by
  let T := transitionOperator ha hb hbdd hκ
  let Af := secondOrderOperatorMap ha hb f
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rw [ZeroAtInftyContinuousMap.sub_apply]
  have hint_apply : (∫ s in Set.Ioc 0 t, T s Af ∂lebesgueNNReal) x =
      ∫ s in Set.Ioc 0 t, (T s Af) x ∂lebesgueNNReal :=
    (ContinuousLinearMap.integral_comp_comm (evalAtCLM x)
      (integrable_transitionOperator_Ioc ha hb hbdd hκ t Af)).symm
  rw [hint_apply]
  rw [transitionOperator_apply]
  have hident := integral_eval_eq_add_integral_secondOrderOperator ha hb hbdd hκ f x t
  rw [hident, add_sub_cancel_left]
  let F : C(ℝ≥0, Fin d → ℝ) × ℝ≥0 → ℝ := fun p =>
    secondOrderOperator (a (p.1 p.2)) (b (p.1 p.2)) f.1 (p.1 p.2)
  have hF_cont : Continuous F := by
    have hjoint : Continuous fun p : C(ℝ≥0, Fin d → ℝ) × ℝ≥0 =>
        (a (p.1 p.2), (b (p.1 p.2), p.1 p.2)) := by
      have hev : Continuous fun p : C(ℝ≥0, Fin d → ℝ) × ℝ≥0 => p.1 p.2 :=
        continuous_eval.comp (continuous_fst.prodMk continuous_snd)
      exact (ha.comp hev).prodMk ((hb.comp hev).prodMk hev)
    have hf2 : ContDiff ℝ 2 f.1 := contDiff_two_of_mem_smoothCompactSupport f.2
    exact (continuous_secondOrderOperator hf2).comp hjoint
  obtain ⟨K0, hK0⟩ := hbdd
  let Kb : ℝ := max K0 0
  have hKb0 : 0 ≤ Kb := le_max_right _ _
  have hf2 : ContDiff ℝ 2 f.1 := contDiff_two_of_mem_smoothCompactSupport f.2
  obtain ⟨B, hB0, hB⟩ := abs_secondOrderOperator_le_of_bound hf2 f.2.2 hKb0
  have hF_bound : ∀ p : C(ℝ≥0, Fin d → ℝ) × ℝ≥0, ‖F p‖ ≤ B := fun p => by
    rw [Real.norm_eq_abs]
    exact hB (a (p.1 p.2)) (b (p.1 p.2)) (p.1 p.2)
      (fun i j => ((hK0 (p.1 p.2)).1 i j).trans (le_max_left _ _))
      (fun i => ((hK0 (p.1 p.2)).2 i).trans (le_max_left _ _))
  have instProbabilityMeasure : IsProbabilityMeasure (κ x) :=
    (hκ x).isLocalMartingaleProblemLaw.isProbabilityMeasure
  have hνfin : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc 0 t)) :=
    isFiniteMeasure_restrict.2 (by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      exact ENNReal.coe_ne_top)
  have hF_int : Integrable F ((κ x).prod (lebesgueNNReal.restrict (Set.Ioc 0 t))) :=
    Integrable.of_bound hF_cont.aestronglyMeasurable B (ae_of_all _ hF_bound)
  rw [integral_integral_swap hF_int]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  rw [transitionOperator_apply]
  rfl

private lemma semigroupGenerator_transitionOperator_extends (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y)) :
    (semigroupGenerator (transitionOperator ha hb hbdd hκ)).ExtendsSecondOrderOperator a b := by
  let T := transitionOperator ha hb hbdd hκ
  have hT : IsFellerSemigroup T := transitionOperator_isFellerSemigroup ha hb hbdd hκ
  have h_tendsto : ∀ f : smoothCompactSupport (Fin d → ℝ),
      Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ •
        (T t (f.1 : C₀(Fin d → ℝ, ℝ)) - (f.1 : C₀(Fin d → ℝ, ℝ))))
        (𝓝[>] 0) (𝓝 (secondOrderOperatorMap ha hb f)) := by
    intro f
    have hcongr : (fun t : ℝ≥0 => (t : ℝ)⁻¹ •
        (T t (f.1 : C₀(Fin d → ℝ, ℝ)) - (f.1 : C₀(Fin d → ℝ, ℝ)))) =
        fun t : ℝ≥0 => (t : ℝ)⁻¹ • ∫ s in Set.Ioc (0 : ℝ≥0) t,
          T s (secondOrderOperatorMap ha hb f) ∂lebesgueNNReal := by
      funext t
      rw [transitionOperator_sub_eq_integral ha hb hbdd hκ f t]
    rw [hcongr]
    have hcont : Continuous fun s : ℝ≥0 => T s (secondOrderOperatorMap ha hb f) :=
      (Kallenberg.continuous_and_sub_eq_integral hT).1 (secondOrderOperatorMap ha hb f)
    have hlim := tendsto_inv_smul_integral_Ioc (E := C₀(Fin d → ℝ, ℝ)) hcont
    have h0 : T 0 (secondOrderOperatorMap ha hb f) = secondOrderOperatorMap ha hb f := by
      rw [show T 0 = ContinuousLinearMap.id ℝ C₀(Fin d → ℝ, ℝ) from
        transitionOperator_zero ha hb hbdd hκ]
      rfl
    rwa [h0] at hlim
  have hD : smoothCompactSupport (Fin d → ℝ) ≤ (semigroupGenerator T).domain :=
    fun f hf => ⟨secondOrderOperatorMap ha hb ⟨f, hf⟩, h_tendsto ⟨f, hf⟩⟩
  refine ⟨hD, fun f x => ?_⟩
  have heq : (semigroupGenerator T) ⟨f, hD f.2⟩ = secondOrderOperatorMap ha hb f :=
    tendsto_nhds_unique (hD f.2).choose_spec (h_tendsto f)
  change (semigroupGenerator T) ⟨f, hD f.2⟩ x = secondOrderOperator (a x) (b x) f.1 x
  rw [heq]
  rfl

end GeneratorExtension

/-! ### Existence of the Feller semigroup -/

section Existence

variable {d : ℕ} {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
  {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)}

/-- Step for [kallenberg2021], Theorem 32.11 (ii), existence part: if `a` and `b` are bounded and
continuous and the local martingale problem for `(a, b)` has the unique solution `κ x` started from
`x`, then `T_t f(x) = E_x f(X_t)` defines a Feller semigroup on `C₀(ℝ^d)` whose generator extends
the operator `A`. -/
theorem exists_isFellerSemigroup_extendsSecondOrderOperator (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ x, (∀ i j, |a x i j| ≤ K) ∧ ∀ i, |b x i| ≤ K)
    (hκ : ∀ x, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b) (Measure.dirac x) (κ x)) :
    ∃ T : ℝ≥0 → C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ), IsFellerSemigroup T ∧ (∀ t f x, T t f x = ∫ w, f (w t) ∂κ x) ∧
      (semigroupGenerator T).ExtendsSecondOrderOperator a b := by
  exact ⟨transitionOperator ha hb hbdd hκ,
    transitionOperator_isFellerSemigroup ha hb hbdd hκ,
    fun t f x => transitionOperator_apply ha hb hbdd hκ t f x,
    semigroupGenerator_transitionOperator_extends ha hb hbdd hκ⟩

/-- [kallenberg2021], Theorem 32.11 (ii): for bounded continuous coefficients with a well-posed
local martingale problem, the transition operators form a Feller semigroup whose generator extends
the second order operator, and it is the only such Feller semigroup. -/
theorem exists_isFellerSemigroup_extendsSecondOrderOperator_and_unique {d : ℕ} {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : (Fin d → ℝ) → Fin d → ℝ} {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)} (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ x, (∀ i j, |a x i j| ≤ K) ∧ ∀ i, |b x i| ≤ K)
    (hκ : ∀ x, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b) (Measure.dirac x) (κ x)) :
    ∃ T : ℝ≥0 → C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ), IsFellerSemigroup T ∧ (∀ t f x, T t f x = ∫ w, f (w t) ∂κ x) ∧
      (semigroupGenerator T).ExtendsSecondOrderOperator a b ∧
        ∀ T' : ℝ≥0 → C₀(Fin d → ℝ, ℝ) →L[ℝ] C₀(Fin d → ℝ, ℝ), IsFellerSemigroup T' →
          (semigroupGenerator T').ExtendsSecondOrderOperator a b → T' = T := by
  obtain ⟨T, hT, hTint, hgen⟩ := exists_isFellerSemigroup_extendsSecondOrderOperator ha hb hbdd hκ
  refine ⟨T, hT, hTint, hgen, fun T' hT' hgen' ↦ funext fun t ↦ ContinuousLinearMap.ext fun f ↦ DFunLike.ext _ _ fun x ↦ ?_⟩
  rw [hTint, apply_eq_integral_of_extendsSecondOrderOperator ha hb hbdd hκ hT' hgen']

end Existence
