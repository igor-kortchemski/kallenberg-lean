/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticEquations.SolutionSymmetrization
public import Kallenberg.Internal.StochasticEquations.SolutionMartingaleProblemBounds
public import Kallenberg.Internal.Exchangeability.RotationMatrixAction
public import Kallenberg.Feller.Diffusion

/-! # The diffusion matrix of a well-posed martingale problem

If the martingale problem for bounded continuous coefficients `(a, b)` has a solution from every
starting point, the second-order operator satisfies the positive maximum principle. So the symmetric
part of `a` is positive semidefinite, and it is `σ σᵀ` for a bounded continuous `σ`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology ZeroAtInfty MatrixOrder Matrix.Norms.L2Operator

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

namespace Kallenberg.Internal.StochasticEquations

/-! ### Time averages of a continuous function -/

/-- The averages `t⁻¹ ∫_0^t g ds` of a continuous function `g` tend to `g 0` as `t → 0`. -/
theorem tendsto_inv_smul_integral_Ioc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    {g : ℝ≥0 → E} (hg : Continuous g) :
    Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ • ∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal)
      (𝓝[>] 0) (𝓝 (g 0)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : (0 : ℝ) < ε / 2 := by linarith
  rcases Metric.mem_nhds_iff.1 (hg.continuousAt (Metric.ball_mem_nhds (g 0) hε2)) with
    ⟨δ, hδpos, hδ⟩
  have hclose : ∀ s : ℝ≥0, s < δ → ‖g s - g 0‖ < ε / 2 := by
    intro s hs
    have hsball : s ∈ Metric.ball (0 : ℝ≥0) δ := by
      rw [Metric.mem_ball, NNReal.dist_eq]
      simpa using hs
    have hd := hδ hsball
    simpa [dist_eq_norm] using hd
  have hball0 : Metric.ball (0 : ℝ≥0) δ ∈ 𝓝 (0 : ℝ≥0) := Metric.ball_mem_nhds 0 hδpos
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hball0, self_mem_nhdsWithin] with t htball htpos
  have htδ : (t : ℝ) < δ := by
    rw [NNReal.dist_eq] at htball
    simpa using htball
  have htRpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast htpos
  have ht0 : (t : ℝ) ≠ 0 := ne_of_gt htRpos
  have hfin : lebesgueNNReal (Set.Ioc 0 t) < ∞ := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.coe_lt_top
  have hreal : lebesgueNNReal.real (Set.Ioc 0 t) = (t : ℝ) := by
    rw [measureReal_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  have hg_int : IntegrableOn g (Set.Ioc 0 t) lebesgueNNReal := by
    change Integrable g (lebesgueNNReal.restrict (Set.Ioc 0 t))
    have hfin_restrict : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc 0 t)) :=
      isFiniteMeasure_restrict.2 (by
        rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
        exact ENNReal.coe_ne_top)
    obtain ⟨B, hB⟩ :=
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn hg.continuousOn
    refine Integrable.of_bound hg.aestronglyMeasurable (max B 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (hB s (Set.Ioc_subset_Icc_self hs)).trans (le_max_left _ _)
  have hc_int : IntegrableOn (fun _ : ℝ≥0 => g 0) (Set.Ioc 0 t) lebesgueNNReal :=
    integrableOn_const (by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      exact ENNReal.coe_ne_top)
  have hconst : (∫ _s in Set.Ioc 0 t, g 0 ∂lebesgueNNReal) = (t : ℝ) • g 0 := by
    rw [setIntegral_const, hreal]
  have hAeq : (∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal) =
      (∫ s in Set.Ioc 0 t, (g s - g 0) ∂lebesgueNNReal) + (t : ℝ) • g 0 := by
    rw [integral_sub hg_int hc_int, hconst, sub_add_cancel]
  have hnorm : ‖∫ s in Set.Ioc 0 t, (g s - g 0) ∂lebesgueNNReal‖ ≤ (ε / 2) * (t : ℝ) := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := lebesgueNNReal) (s := Set.Ioc 0 t)
      (f := fun s => g s - g 0) hfin (C := ε / 2) (fun s hs =>
        le_of_lt (hclose s (lt_of_le_of_lt hs.2 htδ)))
    simpa [hreal, mul_comm] using h
  have hfinal : (t : ℝ)⁻¹ • (∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal) - g 0 =
      (t : ℝ)⁻¹ • ∫ s in Set.Ioc 0 t, (g s - g 0) ∂lebesgueNNReal := by
    rw [hAeq, smul_add, smul_smul, inv_mul_cancel₀ ht0, one_smul, add_sub_cancel_right]
  rw [dist_eq_norm, hfinal, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr htRpos)]
  have hle : (t : ℝ)⁻¹ * ‖∫ s in Set.Ioc 0 t, (g s - g 0) ∂lebesgueNNReal‖ ≤
      (t : ℝ)⁻¹ * ((ε / 2) * (t : ℝ)) :=
    mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (le_of_lt htRpos))
  have heq : (t : ℝ)⁻¹ * ((ε / 2) * (t : ℝ)) = ε / 2 := by field_simp [ht0]
  linarith

/-! ### The positive maximum principle for a solution of the martingale problem -/

section PositiveMaximum

variable {d : ℕ}

/-- Bounded functions of the state give bounded coefficients. -/
theorem isBoundedCoefficients_stateFunctional
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    (hbdd : ∃ K : ℝ, ∀ x, (∀ i j, |a x i j| ≤ K) ∧ ∀ i, |b x i| ≤ K) :
    IsBoundedCoefficients (stateFunctional a) (stateFunctional b) :=
  ⟨hbdd.choose, fun _ x => hbdd.choose_spec (x _)⟩

/-- Under a law with initial law `δ_x`, the mean of `f (w_0)` is `f x`. -/
theorem integral_eval_zero_eq {Q : Measure C(ℝ≥0, Fin d → ℝ)}
    {x : Fin d → ℝ} (hinit : Q.map (fun w : C(ℝ≥0, Fin d → ℝ) ↦ w 0) = Measure.dirac x)
    (f : C₀(Fin d → ℝ, ℝ)) :
    ∫ w, f (w 0) ∂Q = f x := by
  have hm : Measurable (fun w : C(ℝ≥0, Fin d → ℝ) ↦ w 0) := measurable_eval 0
  have hfm : Measurable (fun y : Fin d → ℝ ↦ f y) := f.continuous.measurable
  calc ∫ w, f (w 0) ∂Q
      = ∫ y, f y ∂(Q.map (fun w : C(ℝ≥0, Fin d → ℝ) ↦ w 0)) := by
          rw [integral_map hm.aemeasurable hfm.aestronglyMeasurable]
    _ = ∫ y, f y ∂(Measure.dirac x) := by rw [hinit]
    _ = f x := by simp

/-- If `M^f` is a martingale, its mean is `0` at all times. -/
theorem integral_martingaleProblemProcess_eq_zero
    {a : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : ℝ≥0 → C(ℝ≥0, Fin d → ℝ) → Fin d → ℝ}
    {f : (Fin d → ℝ) → ℝ} {Q : Measure C(ℝ≥0, Fin d → ℝ)} [IsProbabilityMeasure Q]
    (hM : Martingale (martingaleProblemProcess a b f) (evalFiltration (Fin d → ℝ)) Q)
    (t : ℝ≥0) :
    ∫ ω, martingaleProblemProcess a b f t ω ∂Q = 0 := by
  have h0t : (0 : ℝ≥0) ≤ t := bot_le
  have hcond := hM.condExp_ae_eq h0t
  calc ∫ ω, martingaleProblemProcess a b f t ω ∂Q
      = ∫ ω, Q[martingaleProblemProcess a b f t | (evalFiltration (Fin d → ℝ)) 0] ω ∂Q := by
          rw [integral_condExp ((evalFiltration (Fin d → ℝ)).le 0)]
    _ = ∫ ω, martingaleProblemProcess a b f 0 ω ∂Q := by
          refine integral_congr_ae ?_
          filter_upwards [hcond] with ω hω
          exact hω
    _ = 0 := by
          simp [martingaleProblemProcess_zero]

/-- For continuous coefficients, the integral `∫_0^t A f(w_s) ds` is a measurable function of the
path `w`. -/
theorem measurable_integral_secondOrderOperator
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    (ha : Continuous a) (hb : Continuous b) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (t : ℝ≥0) :
    Measurable fun w : C(ℝ≥0, Fin d → ℝ) ↦
      ∫ s in Set.Ioc 0 t, secondOrderOperator (a (w s)) (b (w s)) f (w s) ∂lebesgueNNReal := by
  have hjoint : Continuous fun p : C(ℝ≥0, Fin d → ℝ) × ℝ≥0 ↦
      (a (p.1 p.2), (b (p.1 p.2), p.1 p.2)) := by
    have hev : Continuous fun p : C(ℝ≥0, Fin d → ℝ) × ℝ≥0 ↦ p.1 p.2 :=
      continuous_eval.comp (continuous_fst.prodMk continuous_snd)
    exact (ha.comp hev).prodMk ((hb.comp hev).prodMk hev)
  have hop : Continuous fun p : C(ℝ≥0, Fin d → ℝ) × ℝ≥0 ↦
      secondOrderOperator (a (p.1 p.2)) (b (p.1 p.2)) f (p.1 p.2) :=
    (continuous_secondOrderOperator hf).comp hjoint
  let F : C(ℝ≥0, Fin d → ℝ) × ℝ≥0 → ℝ := fun p ↦
    (Set.Ioc 0 t).indicator
      (fun s ↦ secondOrderOperator (a (p.1 s)) (b (p.1 s)) f (p.1 s)) p.2
  have hFsm : StronglyMeasurable F :=
    hop.stronglyMeasurable.indicator (measurableSet_Ioc.preimage measurable_snd)
  have hsm : StronglyMeasurable fun w : C(ℝ≥0, Fin d → ℝ) ↦
      ∫ s : ℝ≥0, F (w, s) ∂lebesgueNNReal :=
    hFsm.integral_prod_right' (ν := lebesgueNNReal)
  convert hsm.measurable using 1
  funext w
  exact (integral_indicator measurableSet_Ioc).symm

variable {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)}

/-- The positive maximum principle: if the martingale problem has a solution from every starting
point, then `A f(x) ≤ 0` at a global maximum `x` of a smooth function `f` with compact support. -/
private lemma secondOrderOperator_nonpos_of_isGlobalMax
    {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y))
    (f : smoothCompactSupport (Fin d → ℝ)) {x : Fin d → ℝ} (hmax : ∀ y, f.1 y ≤ f.1 x) :
    secondOrderOperator (a x) (b x) f.1 x ≤ 0 := by
  let a' : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun y ↦ symmMatrix (a y)
  have ha' : Continuous a' := continuous_symmMatrix ha
  have hbdd' : ∃ K : ℝ, ∀ y, (∀ i j, |a' y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K := by
    obtain ⟨K, hK⟩ := exists_abs_symmMatrix_le (a := a)
      ⟨hbdd.choose, fun y i j ↦ (hbdd.choose_spec y).1 i j⟩
    refine ⟨max K hbdd.choose, fun y ↦ ⟨fun i j ↦ (hK y i j).trans (le_max_left _ _), fun i ↦ ?_⟩⟩
    exact ((hbdd.choose_spec y).2 i).trans (le_max_right _ _)
  have ha_prog : IsProgressiveFunctional (stateFunctional a') :=
    isProgressiveFunctional_stateFunctional ha'.stronglyMeasurable
  have hb_prog : IsProgressiveFunctional (stateFunctional b) :=
    isProgressiveFunctional_stateFunctional hb.stronglyMeasurable
  have hbdd_coeff : IsBoundedCoefficients (stateFunctional a') (stateFunctional b) := by
    obtain ⟨K, hK⟩ := hbdd'
    exact ⟨K, fun _ w ↦ hK (w _)⟩
  have hκ' : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a') (stateFunctional b)
      (Measure.dirac y) (κ y) := fun y ↦
    (isUniqueLocalMartingaleProblemLaw_symmMatrix_iff ha hb hbdd (Measure.dirac y) (κ y)).2 (hκ y)
  let Q : Measure C(ℝ≥0, Fin d → ℝ) := κ x
  have hQprob : IsProbabilityMeasure Q := (hκ' x).isLocalMartingaleProblemLaw.isProbabilityMeasure
  have hQinit : Q.map (fun w : C(ℝ≥0, Fin d → ℝ) ↦ w 0) = Measure.dirac x := (hκ' x).map_eval_zero
  have hQlaw : IsLocalMartingaleProblemLaw (stateFunctional a') (stateFunctional b) Q :=
    (hκ' x).isLocalMartingaleProblemLaw
  have hf2 : ContDiff ℝ 2 f.1 := contDiff_two_of_mem_smoothCompactSupport f.2
  have hM : Martingale (martingaleProblemProcess (stateFunctional a') (stateFunctional b) f.1)
      (evalFiltration (Fin d → ℝ)) Q :=
    (isLocalMartingaleProblemLaw_iff_martingale ha_prog hb_prog hbdd_coeff).1 hQlaw f.1 f.2
  have hIntZero (t : ℝ≥0) :
      ∫ w, martingaleProblemProcess (stateFunctional a') (stateFunctional b) f.1 t w ∂Q = 0 :=
    integral_martingaleProblemProcess_eq_zero hM t
  have hAcont : Continuous fun y : Fin d → ℝ ↦ secondOrderOperator (a' y) (b y) f.1 y := by
    have hp : Continuous fun y : Fin d → ℝ ↦ (a' y, (b y, y)) :=
      ha'.prodMk (hb.prodMk continuous_id)
    exact (continuous_secondOrderOperator hf2).comp hp
  obtain ⟨Kb, hKb⟩ := hbdd'
  let K0 : ℝ := max Kb 0
  have hK00 : 0 ≤ K0 := le_max_right _ _
  obtain ⟨B, hB0, hB⟩ := abs_secondOrderOperator_le_of_bound hf2 f.2.2 hK00
  have hAbound : ∀ y, |secondOrderOperator (a' y) (b y) f.1 y| ≤ B := fun y ↦
    hB (a' y) (b y) y (fun i j ↦ (hKb y).1 i j |>.trans (le_max_left _ _))
      (fun i ↦ (hKb y).2 i |>.trans (le_max_left _ _))
  have hfinIoc (t : ℝ≥0) : lebesgueNNReal (Set.Ioc 0 t) < ∞ := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.coe_lt_top
  have hrealIoc (t : ℝ≥0) : lebesgueNNReal.real (Set.Ioc 0 t) = (t : ℝ) := by
    rw [measureReal_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  have hIntBound (t : ℝ≥0) : ∀ w : C(ℝ≥0, Fin d → ℝ),
      |∫ s in Set.Ioc 0 t, secondOrderOperator (a' (w s)) (b (w s)) f.1 (w s) ∂lebesgueNNReal| ≤
        B * (t : ℝ) := by
    intro w
    have h := norm_setIntegral_le_of_norm_le_const (μ := lebesgueNNReal) (s := Set.Ioc 0 t)
      (f := fun s => secondOrderOperator (a' (w s)) (b (w s)) f.1 (w s)) (hfinIoc t) (C := B)
      (fun s _ ↦ by rw [Real.norm_eq_abs]; exact hAbound (w s))
    rw [hrealIoc] at h
    simpa [Real.norm_eq_abs, mul_comm] using h
  have hInt_t (t : ℝ≥0) : Integrable (fun w : C(ℝ≥0, Fin d → ℝ) ↦ f.1 (w t)) Q :=
    Integrable.of_bound
      ((f.1.continuous.comp (continuous_eval_const t)).measurable.aestronglyMeasurable)
      ‖f.1‖ (ae_of_all _ fun w => f.1.toBCF.norm_coe_le_norm (w t))
  have hInt_0 : Integrable (fun w : C(ℝ≥0, Fin d → ℝ) ↦ f.1 (w 0)) Q :=
    Integrable.of_bound
      ((f.1.continuous.comp (continuous_eval_const 0)).measurable.aestronglyMeasurable)
      ‖f.1‖ (ae_of_all _ fun w => f.1.toBCF.norm_coe_le_norm (w 0))
  have hInt_avg (t : ℝ≥0) : Integrable (fun w : C(ℝ≥0, Fin d → ℝ) ↦
      ∫ s in Set.Ioc 0 t, secondOrderOperator (a' (w s)) (b (w s)) f.1 (w s)
        ∂lebesgueNNReal) Q := by
    refine Integrable.of_bound
      (measurable_integral_secondOrderOperator ha' hb hf2 t).aestronglyMeasurable
      (B * (t : ℝ)) ?_
    filter_upwards with w
    rw [Real.norm_eq_abs]
    exact hIntBound t w
  have heval0 : ∫ w, f.1 (w 0) ∂Q = f.1 x := by
    have := integral_eval_zero_eq (Q := Q) hQinit (f.1 : C₀(Fin d → ℝ, ℝ))
    simpa using this
  have hident (t : ℝ≥0) :
      ∫ w, f.1 (w t) ∂Q = f.1 x +
        ∫ w, ∫ s in Set.Ioc 0 t, secondOrderOperator (a' (w s)) (b (w s)) f.1 (w s)
          ∂lebesgueNNReal ∂Q := by
    have h0 := hIntZero t
    unfold martingaleProblemProcess at h0
    have h0' : (∫ w, ((fun w : C(ℝ≥0, Fin d → ℝ) ↦ f.1 (w t)) -
        (fun w : C(ℝ≥0, Fin d → ℝ) ↦ f.1 (w 0)) -
        (fun w : C(ℝ≥0, Fin d → ℝ) ↦ ∫ s in Set.Ioc 0 t,
          secondOrderOperator (stateFunctional a' s w) (stateFunctional b s w) f.1 (w s)
            ∂lebesgueNNReal)) w ∂Q) = 0 := by
      simpa [Pi.sub_apply] using h0
    have hAvg_int' : Integrable (fun w : C(ℝ≥0, Fin d → ℝ) ↦
        ∫ s in Set.Ioc 0 t, secondOrderOperator (stateFunctional a' s w) (stateFunctional b s w)
          f.1 (w s) ∂lebesgueNNReal) Q := by
      simpa [stateFunctional] using hInt_avg t
    have h0' : (∫ w, f.1 (w t) - f.1 (w 0) -
        ∫ s in Set.Ioc 0 t, secondOrderOperator (a' (w s)) (b (w s)) f.1 (w s)
          ∂lebesgueNNReal ∂Q) = 0 := by
      simpa [stateFunctional] using h0
    have h0'' : (∫ w, f.1 (w t) ∂Q) - (∫ w, f.1 (w 0) ∂Q) -
        (∫ w, ∫ s in Set.Ioc 0 t, secondOrderOperator (a' (w s)) (b (w s)) f.1 (w s)
          ∂lebesgueNNReal ∂Q) = 0 := by
      have hA : (∫ w, (f.1 (w t) - f.1 (w 0)) ∂Q) =
          (∫ w, f.1 (w t) ∂Q) - (∫ w, f.1 (w 0) ∂Q) :=
        integral_sub (hInt_t t) hInt_0
      have hB : (∫ w, (f.1 (w t) - f.1 (w 0) -
            ∫ s in Set.Ioc 0 t, secondOrderOperator (a' (w s)) (b (w s)) f.1 (w s)
              ∂lebesgueNNReal) ∂Q) =
          (∫ w, (f.1 (w t) - f.1 (w 0)) ∂Q) -
            (∫ w, ∫ s in Set.Ioc 0 t, secondOrderOperator (a' (w s)) (b (w s)) f.1 (w s)
              ∂lebesgueNNReal ∂Q) :=
        integral_sub ((hInt_t t).sub hInt_0) (hInt_avg t)
      rw [hB, hA] at h0'
      linarith
    rw [heval0] at h0''
    linarith
  have hnonneg_le (t : ℝ≥0) :
      ∫ w, f.1 (w t) ∂Q ≤ f.1 x := by
    calc ∫ w, f.1 (w t) ∂Q ≤ ∫ _w, f.1 x ∂Q := by
          refine integral_mono (hInt_t t) (integrable_const _) (fun w => hmax (w t))
      _ = f.1 x := by simp
  have hAvg_nonpos (t : ℝ≥0) (ht : 0 < t) :
      ∫ w, (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t,
        secondOrderOperator (a' (w s)) (b (w s)) f.1 (w s) ∂lebesgueNNReal ∂Q ≤ 0 := by
    have h1 := hident t
    have h2 := hnonneg_le t
    have h3 : ∫ w, ∫ s in Set.Ioc 0 t, secondOrderOperator (a' (w s)) (b (w s)) f.1 (w s)
        ∂lebesgueNNReal ∂Q ≤ 0 := by linarith
    have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    calc ∫ w, (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t,
          secondOrderOperator (a' (w s)) (b (w s)) f.1 (w s) ∂lebesgueNNReal ∂Q
        = (t : ℝ)⁻¹ * ∫ w, ∫ s in Set.Ioc 0 t,
            secondOrderOperator (a' (w s)) (b (w s)) f.1 (w s) ∂lebesgueNNReal ∂Q := by
          rw [integral_const_mul]
      _ ≤ (t : ℝ)⁻¹ * 0 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr (le_of_lt htpos))
      _ = 0 := by simp
  have hlimAe : ∀ᵐ w ∂Q, Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t,
        secondOrderOperator (a' (w s)) (b (w s)) f.1 (w s) ∂lebesgueNNReal)
      (𝓝[>] 0) (𝓝 (secondOrderOperator (a' x) (b x) f.1 x)) := by
    have hw0_ae : ∀ᵐ w ∂Q, w 0 = x := by
      have hmeas0 : Measurable (fun w : C(ℝ≥0, Fin d → ℝ) ↦ w 0) := measurable_eval 0
      have hsing : MeasurableSet {y : Fin d → ℝ | y = x} := measurableSet_singleton x
      exact (ae_map_iff hmeas0.aemeasurable hsing).1 (by rw [hQinit]; simp)
    filter_upwards [hw0_ae] with w hw0
    have hg : Continuous fun s : ℝ≥0 ↦ secondOrderOperator (a' (w s)) (b (w s)) f.1 (w s) :=
      hAcont.comp w.continuous
    have h := tendsto_inv_smul_integral_Ioc hg
    simpa [hw0] using h
  have hlim : Tendsto (fun t : ℝ≥0 ↦ ∫ w, (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t,
        secondOrderOperator (a' (w s)) (b (w s)) f.1 (w s) ∂lebesgueNNReal ∂Q)
      (𝓝[>] 0) (𝓝 (secondOrderOperator (a' x) (b x) f.1 x)) := by
    have hbound : ∀ᶠ t in (nhdsWithin (0 : ℝ≥0) (Set.Ioi (0 : ℝ≥0)) : Filter ℝ≥0), ∀ᵐ w ∂Q,
        ‖((t : ℝ≥0) : ℝ)⁻¹ * ∫ s in Set.Ioc (0 : ℝ≥0) t, secondOrderOperator (a' (w s)) (b (w s)) f.1 (w s)
          ∂lebesgueNNReal‖ ≤ B := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards with w
      have htpos : (0 : ℝ) < ((t : ℝ≥0) : ℝ) := by exact_mod_cast ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr htpos)]
      have hb := hIntBound t w
      calc ((t : ℝ≥0) : ℝ)⁻¹ * |∫ s in Set.Ioc (0 : ℝ≥0) t, secondOrderOperator (a' (w s)) (b (w s)) f.1 (w s)
            ∂lebesgueNNReal|
          ≤ ((t : ℝ≥0) : ℝ)⁻¹ * (B * ((t : ℝ≥0) : ℝ)) := mul_le_mul_of_nonneg_left hb (le_of_lt (inv_pos.mpr htpos))
        _ = B := by field_simp [ne_of_gt htpos]
    have hmeas : ∀ᶠ t in (nhdsWithin (0 : ℝ≥0) (Set.Ioi (0 : ℝ≥0)) : Filter ℝ≥0), AEStronglyMeasurable
        (fun w : C(ℝ≥0, Fin d → ℝ) ↦ ((t : ℝ≥0) : ℝ)⁻¹ * ∫ s in Set.Ioc (0 : ℝ≥0) t,
          secondOrderOperator (a' (w s)) (b (w s)) f.1 (w s) ∂lebesgueNNReal) Q :=
      Eventually.of_forall fun t =>
        ((measurable_integral_secondOrderOperator ha' hb hf2 t).const_mul ((t : ℝ≥0) : ℝ)⁻¹).aestronglyMeasurable
    have hlim_const : ∫ w, secondOrderOperator (a' x) (b x) f.1 x ∂Q =
        secondOrderOperator (a' x) (b x) f.1 x := by simp
    rw [← hlim_const]
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ : C(ℝ≥0, Fin d → ℝ) => B)
      hmeas hbound (integrable_const B) ?_
    filter_upwards [hlimAe] with w hw
    exact hw
  have hlim' : Tendsto (fun t : ℝ≥0 ↦ ∫ w, (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t,
        secondOrderOperator (a' (w s)) (b (w s)) f.1 (w s) ∂lebesgueNNReal ∂Q)
      (𝓝[>] 0) (𝓝 (secondOrderOperator (a x) (b x) f.1 x)) := by
    simpa [a', secondOrderOperator_symmMatrix (a := a x) (b := b x) hf2.contDiffAt] using hlim
  exact le_of_tendsto_of_tendsto hlim' tendsto_const_nhds
    (eventually_nhdsWithin_of_forall fun t ht ↦ hAvg_nonpos t ht)

private lemma sum_symmMatrix_mul {A : Matrix (Fin d) (Fin d) ℝ} (v : Fin d → ℝ) :
    (∑ i, ∑ j, symmMatrix A i j * (v i * v j)) =
      ∑ i, ∑ j, A i j * (v i * v j) := by
  have hswap : (∑ i, ∑ j, A j i * (v i * v j)) =
      ∑ i, ∑ j, A i j * (v i * v j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hEq : ∀ i j, symmMatrix A i j * (v i * v j) =
      (1 / 2 : ℝ) * (A i j * (v i * v j)) + (1 / 2 : ℝ) * (A j i * (v i * v j)) := by
    intro i j
    rw [symmMatrix_apply]
    ring
  calc (∑ i, ∑ j, symmMatrix A i j * (v i * v j))
      = ∑ i, ∑ j, ((1 / 2 : ℝ) * (A i j * (v i * v j)) +
          (1 / 2 : ℝ) * (A j i * (v i * v j))) := by simp_rw [hEq]
    _ = (1 / 2 : ℝ) * (∑ i, ∑ j, A i j * (v i * v j)) +
          (1 / 2 : ℝ) * (∑ i, ∑ j, A j i * (v i * v j)) := by
        simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = ∑ i, ∑ j, A i j * (v i * v j) := by rw [hswap]; ring

private lemma symmMatrix_posSemidef {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : (Fin d → ℝ) → Fin d → ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y))
    (x : Fin d → ℝ) : (symmMatrix (a x)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · change (symmMatrix (a x)).conjTranspose = symmMatrix (a x)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact symmMatrix_transpose (a x)
  · intro v
    obtain ⟨χ, hχ0, hχ1, hχone⟩ := Kallenberg.Internal.Feller.exists_smoothCompactSupport_bump x
    let lin : (Fin d → ℝ) →L[ℝ] ℝ :=
      ∑ i, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i
    have hlin_apply : ∀ y : Fin d → ℝ, lin y = ∑ i, v i * y i := by
      intro y
      simp [lin]
    let L : (Fin d → ℝ) → ℝ := fun y ↦ lin y - lin x
    have hL_eq : L = fun y => ∑ i, v i * (y i - x i) := by
      funext y
      simp only [L, hlin_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hLdiff : ∀ y, HasFDerivAt L lin y := by
      intro y
      have h1 : HasFDerivAt (fun z : Fin d → ℝ => lin z - lin x) lin y :=
        lin.hasFDerivAt.sub_const (lin x)
      exact h1
    have hLp (i : Fin d) (y : Fin d → ℝ) : partialDeriv i L y = v i := by
      simp only [partialDeriv, (hLdiff y).fderiv, hlin_apply, Pi.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hi
        simp at hi
    let q : (Fin d → ℝ) → ℝ := (fun _ : Fin d → ℝ => (1 : ℝ)) - fun z => (L z) ^ 2
    have hq_contDiff : ContDiff ℝ (⊤ : ℕ∞) q := by
      have hLcd : ContDiff ℝ (⊤ : ℕ∞) L := by
        rw [hL_eq]
        refine ContDiff.sum fun i _ ↦ contDiff_const.mul ?_
        exact (contDiff_apply ℝ (fun _ : Fin d => ℝ) i).sub contDiff_const
      exact contDiff_const.sub (hLcd.pow 2)
    have hqx : q x = 1 := by simp [q, L, Pi.sub_apply]
    have hq_le_one : ∀ y, q y ≤ 1 := fun y ↦ by
      have hsq : 0 ≤ (L y) ^ 2 := sq_nonneg _
      show 1 - (L y) ^ 2 ≤ 1
      linarith
    have hqdiff : ∀ y, HasFDerivAt q ((-(2 * L y)) • lin) y := by
      intro y
      have hLd := hLdiff y
      have hld2 : HasFDerivAt (fun z => (L z) ^ 2) ((2 * L y) • lin) y := by
        simpa using hLd.pow 2
      have h1 := (hasFDerivAt_const (1 : ℝ) y).sub hld2
      simpa [q, zero_sub] using h1
    have hqp (i : Fin d) (y : Fin d → ℝ) : partialDeriv i q y = -2 * L y * v i := by
      rw [partialDeriv, (hqdiff y).fderiv]
      change (-(2 * L y)) * lin (Pi.single i 1) = -2 * L y * v i
      rw [hlin_apply]
      simp [Pi.single_apply]
    have hLx : L x = 0 := by simp [L]
    let f : smoothCompactSupport (Fin d → ℝ) :=
      Kallenberg.Internal.Feller.mulSmooth χ q hq_contDiff
    have hf_apply : f.1 = (fun y ↦ χ.1 y * q y) := rfl
    have hf_nhds : f.1 =ᶠ[𝓝 x] q := by
      rw [hf_apply]
      filter_upwards [hχone] with y hy
      simp [hy]
    have hf_nhds_set : f.1 =ᶠ[𝓝ˢ ({x} : Set (Fin d → ℝ))] q := by
      rw [nhdsSet_singleton]
      exact hf_nhds
    have hχx : χ.1 x = 1 := hχone.self_of_nhds
    have hfx : f.1 x = 1 := by
      rw [hf_apply]
      simp [hχx, hqx]
    have hmax : ∀ y, f.1 y ≤ f.1 x := by
      intro y
      rw [hf_apply]
      have hx1 : (fun y => χ.1 y * q y) x = 1 := by simp [hχx, hqx]
      rw [hx1]
      show χ.1 y * q y ≤ 1
      by_cases hqy : q y ≤ 1
      · by_cases hq0 : 0 ≤ q y
        · calc χ.1 y * q y ≤ 1 * q y := mul_le_mul_of_nonneg_right (hχ1 y) hq0
            _ = q y := one_mul _
            _ ≤ 1 := hqy
        · have hqneg : q y ≤ 0 := le_of_not_ge hq0
          exact (mul_nonpos_of_nonneg_of_nonpos (hχ0 y) hqneg).trans (by norm_num)
      · exact absurd (hq_le_one y) hqy
    have hle := secondOrderOperator_nonpos_of_isGlobalMax ha hb hbdd hκ f hmax
    have hfirst (i : Fin d) : partialDeriv i f.1 x = 0 := by
      rw [Kallenberg.Internal.StochasticCalculus.partialDeriv_eq_of_eventuallyEq i hf_nhds]
      rw [hqp i x, hLx]
      ring
    have hsecondD (i j : Fin d) : partialDeriv i (partialDeriv j f.1) x = -2 * v i * v j := by
      rw [Kallenberg.Internal.StochasticCalculus.partialDeriv_partialDeriv_eq_of_eventuallyEq i j
        hf_nhds_set (Set.mem_singleton x)]
      have hpdj : partialDeriv j q =ᶠ[𝓝 x] fun y => -2 * L y * v j := by
        filter_upwards with y
        exact hqp j y
      rw [Kallenberg.Internal.StochasticCalculus.partialDeriv_eq_of_eventuallyEq i hpdj]
      have hlin2 : HasFDerivAt (fun y => -2 * L y * v j) ((-2 * v j) • lin) x := by
        have h := (hLdiff x).const_mul (-2 * v j)
        convert h using 1
        funext y
        ring
      rw [partialDeriv, hlin2.fderiv]
      change (-2 * v j) * lin (Pi.single i 1) = -2 * v i * v j
      rw [hlin_apply]
      simp [Pi.single_apply]
      ring
    have hquad : (∑ i, ∑ j, a x i j * (v i * v j)) =
        ∑ i, ∑ j, symmMatrix (a x) i j * (v i * v j) :=
      (sum_symmMatrix_mul (d := d) (A := a x) v).symm
    have hsecond : secondOrderOperator (a x) (b x) f.1 x =
        - ∑ i, ∑ j, symmMatrix (a x) i j * v i * v j := by
      unfold secondOrderOperator
      simp_rw [hsecondD, hfirst, mul_zero, Finset.sum_const_zero, add_zero]
      have hsum : (∑ i, ∑ j, a x i j * (-2 * v i * v j)) =
          -2 * ∑ i, ∑ j, a x i j * (v i * v j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hsum, hquad]
      ring_nf
    rw [hsecond] at hle
    have hnonneg : 0 ≤ ∑ i, ∑ j, symmMatrix (a x) i j * v i * v j := by linarith
    have hdot : dotProduct (star v) (Matrix.mulVec (symmMatrix (a x)) v) =
        ∑ i, ∑ j, symmMatrix (a x) i j * v i * v j := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    change 0 ≤ dotProduct (star v) (Matrix.mulVec (symmMatrix (a x)) v)
    rw [hdot]
    exact hnonneg

end PositiveMaximum

/-! ### The positive semidefinite square root of the symmetrized matrix -/

section SquareRoot

/-- The positive semidefinite square root of the symmetric part of the matrix `a y`. -/
noncomputable def sqrtMatrix {d : ℕ} (a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (y : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Kallenberg.Internal.Exchangeability.posSemidefSqrt d (symmMatrix (a y))

/-- The square root `σ` satisfies `σ σᵀ = (a + aᵀ) / 2`, for the coefficients of a well-posed
martingale problem. -/
theorem sqrtMatrix_mul_transpose {d : ℕ} {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : (Fin d → ℝ) → Fin d → ℝ} {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)}
    (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y)) (y : Fin d → ℝ) :
    sqrtMatrix a y * (sqrtMatrix a y).transpose = symmMatrix (a y) :=
  Kallenberg.Internal.Exchangeability.posSemidefSqrt_mul_transpose
    (symmMatrix_posSemidef ha hb hbdd hκ y)

/-- The square root of the symmetric part of `a` is continuous, for the coefficients of a well-posed
martingale problem. -/
theorem continuous_sqrtMatrix {d : ℕ} {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    {b : (Fin d → ℝ) → Fin d → ℝ} {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)}
    (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y)) :
    Continuous (sqrtMatrix a) := by
  have hcont : ContinuousOn
      (fun A : Matrix (Fin d) (Fin d) ℝ => Kallenberg.Internal.Exchangeability.posSemidefSqrt d A)
      {A : Matrix (Fin d) (Fin d) ℝ | 0 ≤ A} := by
    simpa [Kallenberg.Internal.Exchangeability.posSemidefSqrt] using
      (CFC.continuousOn_sqrt (A := Matrix (Fin d) (Fin d) ℝ))
  exact hcont.comp_continuous (continuous_symmMatrix ha) fun y =>
    (symmMatrix_posSemidef ha hb hbdd hκ y).nonneg

end SquareRoot

/-! ### Boundedness of the positive semidefinite square root -/

section SquareRootBounds

variable {d : ℕ} {a : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b : (Fin d → ℝ) → Fin d → ℝ}
  {κ : Kernel (Fin d → ℝ) C(ℝ≥0, Fin d → ℝ)}

/-- The entries of the positive semidefinite square root `σ = √ā` of the symmetrized matrix are
bounded, since `∑_k σ_ik σ_jk = ā_ij` and `ā_ii ≤ K`. -/
private lemma sqrtMatrix_bound (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y)) :
    ∃ K : ℝ, ∀ y (i j : Fin d), |sqrtMatrix a y i j| ≤ K := by
  let K0 : ℝ := hbdd.choose
  have hK0 := hbdd.choose_spec
  let K : ℝ := max K0 0
  have hK0nonneg : 0 ≤ K := le_max_right _ _
  have hsym : ∀ y (i j : Fin d), |symmMatrix (a y) i j| ≤ K := by
    intro y i j
    rw [symmMatrix_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : |a y i j + a y j i| ≤ 2 * K := by
      calc |a y i j + a y j i| ≤ |a y i j| + |a y j i| := abs_add_le _ _
        _ ≤ K + K := add_le_add ((hK0 y).1 i j |>.trans (le_max_left _ _))
            ((hK0 y).1 j i |>.trans (le_max_left _ _))
        _ = 2 * K := by ring
    linarith
  refine ⟨Real.sqrt K, fun y i j => ?_⟩
  have hpos := sqrtMatrix_mul_transpose ha hb hbdd hκ y
  have hdiag_nonneg : 0 ≤ symmMatrix (a y) i i := by
    let e_i : Fin d → ℝ := Pi.single i (1 : ℝ)
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (symmMatrix_posSemidef ha hb hbdd hκ y)).2 e_i
    have hdot : dotProduct (star e_i)
        (Matrix.mulVec (symmMatrix (a y)) e_i) = symmMatrix (a y) i i := by
      simp [dotProduct, Matrix.mulVec, e_i, Pi.single_apply]
    exact hdot ▸ h
  have hsq : (sqrtMatrix a y i j) ^ 2 ≤ symmMatrix (a y) i i := by
    rw [← hpos]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have hle_sum : (sqrtMatrix a y i j) ^ 2 ≤
        ∑ k : Fin d, sqrtMatrix a y i k * sqrtMatrix a y i k := by
      calc (sqrtMatrix a y i j) ^ 2
          = sqrtMatrix a y i j * sqrtMatrix a y i j := sq _
        _ ≤ ∑ k : Fin d, sqrtMatrix a y i k * sqrtMatrix a y i k :=
            Finset.single_le_sum (f := fun k : Fin d => sqrtMatrix a y i k * sqrtMatrix a y i k)
              (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
    exact hle_sum
  calc |sqrtMatrix a y i j|
      = Real.sqrt ((sqrtMatrix a y i j) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (symmMatrix (a y) i i) := Real.sqrt_le_sqrt hsq
    _ ≤ Real.sqrt K := Real.sqrt_le_sqrt (abs_le.mp (hsym y i i)).2

/-- The square root coefficients `(t, w) ↦ √ā(w_t)` and the drift `b` are bounded. -/
theorem isBoundedCoefficients_sqrtMatrix (ha : Continuous a) (hb : Continuous b)
    (hbdd : ∃ K : ℝ, ∀ y, (∀ i j, |a y i j| ≤ K) ∧ ∀ i, |b y i| ≤ K)
    (hκ : ∀ y, IsUniqueLocalMartingaleProblemLaw (stateFunctional a) (stateFunctional b)
      (Measure.dirac y) (κ y)) :
    IsBoundedCoefficients (stateFunctional fun y => sqrtMatrix a y) (stateFunctional b) := by
  obtain ⟨Kσ, hKσ⟩ := sqrtMatrix_bound ha hb hbdd hκ
  obtain ⟨Kb, hKb⟩ := hbdd
  refine ⟨max Kσ Kb, fun t w => ⟨fun i j => ?_, fun i => ?_⟩⟩
  · exact (hKσ (w t) i j).trans (le_max_left _ _)
  · exact ((hKb (w t)).2 i).trans (le_max_right _ _)

end SquareRootBounds

end Kallenberg.Internal.StochasticEquations
