/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.Internal.FunctionalConvergence.EscapingState
-- `import all` for the private `constPath`, `continuous_constPath`, `zeroIndicator`
import all Kallenberg.Internal.FunctionalConvergence.EscapingState
public import Kallenberg.Internal.FunctionalConvergence.ChainModels
-- `import all` for the private `measurable_floorMap`
import all Kallenberg.Internal.FunctionalConvergence.ChainModels
import Kallenberg.Feller.Operators
import Kallenberg.Feller.Regularization
import Kallenberg.Feller.Dynkin
import Kallenberg.Markov.Recurrence
import Kallenberg.Internal.LimitTheorems.WeakConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Pow
import Kallenberg.Internal.Feller.ZeroAtInfty

/-! # Auxiliary results: A moving exceptional row in discrete time

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.MarkovChainLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty BoundedContinuousFunction

universe v w

namespace Kallenberg.Internal.FunctionalConvergence
private lemma weight_mem_Icc (n : ℕ) : (n : ℝ) / (n + 1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · positivity
  · rw [div_le_one (by positivity)]
    linarith

private noncomputable def chainKernel (n : ℕ) : Kernel ℕ ℕ where
  toFun := fun k ↦ if k = n then
    ENNReal.ofReal (1 / (n + 1 : ℝ)) • Measure.dirac 0 +
      ENNReal.ofReal ((n : ℝ) / (n + 1 : ℝ)) • Measure.dirac n
    else Measure.dirac k
  measurable' := measurable_of_countable _

private lemma chainKernel_apply (n k : ℕ) :
    chainKernel n k = if k = n then
      ENNReal.ofReal (1 / (n + 1 : ℝ)) • Measure.dirac 0 +
        ENNReal.ofReal ((n : ℝ) / (n + 1 : ℝ)) • Measure.dirac n
      else Measure.dirac k := rfl

private lemma chainKernel_apply_of_ne (n k : ℕ) (hk : k ≠ n) :
    chainKernel n k = Measure.dirac k := by
  simp [chainKernel_apply, hk]

private lemma chainKernel_isMarkov (n : ℕ) : IsMarkovKernel (chainKernel n) := by
  refine ⟨fun k ↦ ?_⟩
  rw [isProbabilityMeasure_iff]
  by_cases hk : k = n
  · rw [chainKernel_apply]
    simp only [hk, ↓reduceIte]
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum : (1 : ℝ) / (n + 1 : ℝ) + (n : ℝ) / (n + 1 : ℝ) = 1 := by
      field_simp
      ring
    rw [hsum, ENNReal.ofReal_one]
  · rw [chainKernel_apply]
    simp only [hk, ↓reduceIte]
    exact measure_univ

private instance escapingChainKernelMarkov (n : ℕ) : IsMarkovKernel (chainKernel n) :=
  chainKernel_isMarkov n

private noncomputable def chainOp (n : ℕ) : C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ) :=
  (EscapingState.exists_rowOperator n ((n : ℝ) / (n + 1 : ℝ)) (weight_mem_Icc n)).choose

private lemma chainOp_apply (n : ℕ) (f : C₀(ℕ, ℝ)) (k : ℕ) :
    chainOp n f k = if k = n then
      ((n : ℝ) / (n + 1 : ℝ)) * f n + (1 - (n : ℝ) / (n + 1 : ℝ)) * f 0 else f k :=
  (EscapingState.exists_rowOperator n ((n : ℝ) / (n + 1 : ℝ)) (weight_mem_Icc n)).choose_spec.1 f k

private lemma chainOp_apply_of_ne (n : ℕ) (f : C₀(ℕ, ℝ)) {k : ℕ} (hk : k ≠ n) :
    chainOp n f k = f k := by
  rw [chainOp_apply]
  simp [hk]

private lemma chainOp_apply_at (n : ℕ) (f : C₀(ℕ, ℝ)) :
    chainOp n f n = ((n : ℝ) / (n + 1 : ℝ)) * f n + (1 - (n : ℝ) / (n + 1 : ℝ)) * f 0 := by
  rw [chainOp_apply]
  simp

private lemma chainOp_apply_zero (n : ℕ) (f : C₀(ℕ, ℝ)) :
    chainOp n f 0 = f 0 := by
  rw [chainOp_apply]
  by_cases h : (0 : ℕ) = n
  · have hn : n = 0 := h.symm
    subst hn
    simp
  · simp [h]

private lemma uniformKilling_zero_eq_id :
    uniformKilling (S := ℕ) 0 = fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℝ C₀(ℕ, ℝ) := by
  funext t
  simp [uniformKilling]

private lemma chainOp_transitionOp (n : ℕ) (f : C₀(ℕ, ℝ)) (k : ℕ) :
    chainOp n f k = (chainKernel n).transitionOp (f : ℕ → ℝ) k := by
  rw [Kernel.transitionOp]
  by_cases hk : k = n
  · rw [hk, chainKernel_apply]
    simp only [↓reduceIte]
    rw [chainOp_apply_at n f]
    have h1 : Integrable (fun y : ℕ ↦ (f : ℕ → ℝ) y)
        (ENNReal.ofReal (1 / (n + 1 : ℝ)) • Measure.dirac 0) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have h2 : Integrable (fun y : ℕ ↦ (f : ℕ → ℝ) y)
        (ENNReal.ofReal ((n : ℝ) / (n + 1 : ℝ)) • Measure.dirac n) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [integral_add_measure h1 h2]
    rw [integral_smul_measure, integral_smul_measure]
    rw [integral_dirac, integral_dirac]
    have hc1 : (ENNReal.ofReal (1 / (n + 1 : ℝ))).toReal = 1 / (n + 1 : ℝ) := by
      rw [ENNReal.toReal_ofReal (by positivity)]
    have hc2 : (ENNReal.ofReal ((n : ℝ) / (n + 1 : ℝ))).toReal = (n : ℝ) / (n + 1 : ℝ) := by
      rw [ENNReal.toReal_ofReal (by positivity)]
    rw [hc1, hc2]
    simp only [smul_eq_mul]
    have hsub : 1 - (n : ℝ) / (n + 1 : ℝ) = 1 / (n + 1 : ℝ) := by
      field_simp
      ring
    rw [hsub]
    ring
  · rw [chainKernel_apply_of_ne n k hk, chainOp_apply_of_ne n f hk]
    exact (integral_dirac (fun y : ℕ ↦ (f : ℕ → ℝ) y) k).symm

private noncomputable def chainClock (n : ℕ) : ℝ≥0 := 1 / (n + 1 : ℝ≥0)

private noncomputable def floorPath (n : ℕ) (y : ℕ → ℕ) : CadlagMap ℝ≥0 (OnePoint ℕ) :=
  ⟨fun t : ℝ≥0 ↦ (y ⌊t / chainClock n⌋₊ : OnePoint ℕ),
    isCadlag_comp_floor_div (fun i : ℕ ↦ (y i : OnePoint ℕ)) (chainClock n)⟩

private lemma canonical_paths_tendsto
    [MeasurableSpace (OnePoint ℕ)] [BorelSpace (OnePoint ℕ)]
    {Q : Kernel (OnePoint ℕ) (FellerPath ℕ)}
    (hQ : IsFellerFamily (fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) Q)
    [IsMarkovKernel Q]
    (ν : ℕ → Measure ℕ) (ν' : Measure (OnePoint ℕ))
    [∀ n, IsProbabilityMeasure (ν n)] [IsProbabilityMeasure ν']
    (hν'A : ∀ᵐ x ∂ν', x ∈ Set.range ((↑) : ℕ → OnePoint ℕ))
    (hνconv : TendstoInDistribution (fun _ (x : ℕ) ↦ (x : OnePoint ℕ)) atTop (fun x ↦ x) ν ν') :
    TendstoInDistribution (floorPath) atTop
      (fun x : FellerPath ℕ ↦ (⟨x.1, x.2.isCadlag⟩ : CadlagMap ℝ≥0 (OnePoint ℕ)))
      (fun n ↦ (ν n).bind ((chainKernel n).pathKernel)) (ν'.bind Q) := by
  classical
  let toCad : FellerPath ℕ → CadlagMap ℝ≥0 (OnePoint ℕ) :=
    fun x ↦ ⟨x.1, x.2.isCadlag⟩
  have htoCad : Measurable toCad := CanonicalPaths.measurable_fellerPathToCadlag
  have hXmeas : ∀ n, Measurable (floorPath n) :=
    ChainModels.measurable_floorMap (h := chainClock) (X := floorPath)
      (fun _ _ _ ↦ rfl)
  rw [tendstoInDistribution_iff_forall_integral_rclike_tendsto (𝕜 := ℝ)
    (fun n ↦ (hXmeas n).aemeasurable) htoCad.aemeasurable]
  intro g
  let A : ℕ → ℝ := fun n ↦
    ∫ y : ℕ → ℕ, g (floorPath n y) ∂((ν n).bind ((chainKernel n).pathKernel))
  let B : ℕ → ℝ := fun n ↦ ∫ x : ℕ, g (constPath (x : OnePoint ℕ)) ∂ν n
  let C : ℝ := ∫ x : OnePoint ℕ, g (constPath x) ∂ν'
  let inner : ℕ → ℕ → ℝ := fun n x ↦
    ∫ y : ℕ → ℕ, g (floorPath n y) ∂((chainKernel n).pathKernel x)
  let innerQ : OnePoint ℕ → ℝ := fun x ↦ ∫ y : FellerPath ℕ, g (toCad y) ∂Q x
  have hgbound : ∀ z : CadlagMap ℝ≥0 (OnePoint ℕ), |g z| ≤ ‖g‖ := fun z ↦ by
    simpa [Real.norm_eq_abs] using g.norm_coe_le_norm z
  have hgi_path (n : ℕ) :
      Integrable (fun y : ℕ → ℕ ↦ g (floorPath n y))
        ((ν n).bind ((chainKernel n).pathKernel)) := by
    refine Integrable.of_bound ?_ ‖g‖ (ae_of_all _ fun y ↦ ?_)
    · exact (g.continuous.measurable.comp (hXmeas n)).aestronglyMeasurable
    · simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (floorPath n y)
  have hgi (μ : Measure (FellerPath ℕ)) [IsProbabilityMeasure μ] :
      Integrable (fun y ↦ g (toCad y)) μ := by
    refine Integrable.of_bound ?_ ‖g‖ (ae_of_all _ fun y ↦ ?_)
    · exact ((g.continuous.measurable.comp htoCad).aestronglyMeasurable)
    · simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (toCad y)
  have hinner_bound (n : ℕ) (x : ℕ) : |inner n x| ≤ ‖g‖ := by
    calc
      |inner n x| ≤ ∫ y : ℕ → ℕ, |g (floorPath n y)| ∂((chainKernel n).pathKernel x) :=
        abs_integral_le_integral_abs
      _ ≤ ∫ y : ℕ → ℕ, ‖g‖ ∂((chainKernel n).pathKernel x) := by
        apply integral_mono_of_nonneg (ae_of_all _ fun y ↦ abs_nonneg _) (integrable_const ‖g‖)
        filter_upwards with y
        simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (floorPath n y)
      _ = ‖g‖ := by simp
  have hinnerQ_bound (x : OnePoint ℕ) : |innerQ x| ≤ ‖g‖ := by
    calc
      |innerQ x| ≤ ∫ y, |g (toCad y)| ∂Q x := abs_integral_le_integral_abs
      _ ≤ ∫ y, ‖g‖ ∂Q x := by
        apply integral_mono_of_nonneg (ae_of_all _ fun y ↦ abs_nonneg _) (integrable_const ‖g‖)
        filter_upwards with y
        simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (toCad y)
      _ = ‖g‖ := by simp
  have hinner_meas (n : ℕ) : Measurable (inner n) := by
    have hgmeas : StronglyMeasurable (fun y : ℕ → ℕ ↦ g (floorPath n y)) :=
      (g.continuous.measurable.comp (hXmeas n)).stronglyMeasurable
    simpa [inner] using (hgmeas.integral_kernel (κ := (chainKernel n).pathKernel)).measurable
  have hinnerQ_meas : Measurable innerQ := by
    have hgmeas : StronglyMeasurable (fun y : FellerPath ℕ ↦ g (toCad y)) :=
      (g.continuous.measurable.comp htoCad).stronglyMeasurable
    simpa [innerQ] using (hgmeas.integral_kernel (κ := Q)).measurable
  have hpow (n x : ℕ) (hx : x ≠ n) (j : ℕ) :
      (chainKernel n ^ j) x = Measure.dirac x := by
    induction j with
    | zero =>
        rw [pow_zero]
        exact Kernel.id_apply x
    | succ j ih =>
        rw [pow_succ]
        change ((chainKernel n ^ j) ∘ₖ chainKernel n) x = Measure.dirac x
        rw [Kernel.comp_apply, chainKernel_apply_of_ne n x hx,
          Measure.dirac_bind (chainKernel n ^ j).measurable x, ih]
  have hae_chain (n x : ℕ) (hx : x ≠ n) :
      ∀ᵐ w ∂(chainKernel n).pathKernel x, ∀ j : ℕ, w j = x := by
    rw [ae_all_iff]
    intro j
    rw [ae_iff]
    have hmap := Kernel.map_eval_pathKernel (κ := chainKernel n) j x
    rw [hpow n x hx j] at hmap
    have hmeas : Measurable fun w : ℕ → ℕ ↦ w j := measurable_pi_apply j
    have h1 : ((chainKernel n).pathKernel x) {w : ℕ → ℕ | w j = x} = 1 := by
      have hpre : (fun w : ℕ → ℕ ↦ w j) ⁻¹' ({x} : Set ℕ) = {w : ℕ → ℕ | w j = x} := rfl
      rw [← hpre, ← Measure.map_apply hmeas (measurableSet_singleton x), hmap,
        Measure.dirac_apply' _ (measurableSet_singleton x)]
      simp
    have hcompl : ((chainKernel n).pathKernel x) {w : ℕ → ℕ | ¬ w j = x} =
        ((chainKernel n).pathKernel x) ({w : ℕ → ℕ | w j = x})ᶜ := rfl
    have hmeas_set : MeasurableSet {w : ℕ → ℕ | w j = x} :=
      hmeas (measurableSet_singleton x)
    rw [hcompl, measure_compl (μ := (chainKernel n).pathKernel x) hmeas_set (measure_ne_top _ _),
      measure_univ, h1]
    simp
  have hinner_const (n x : ℕ) (hx : x ≠ n) :
      inner n x = g (constPath (x : OnePoint ℕ)) := by
    have hXconst : ∀ᵐ w ∂(chainKernel n).pathKernel x,
        floorPath n w = constPath (x : OnePoint ℕ) := by
      filter_upwards [hae_chain n x hx] with w hw
      apply CadlagMap.ext
      intro t
      change (w ⌊t / chainClock n⌋₊ : OnePoint ℕ) = (x : OnePoint ℕ)
      rw [hw]
    change (∫ w, g (floorPath n w) ∂((chainKernel n).pathKernel x)) = _
    rw [integral_congr_ae (by
      filter_upwards [hXconst] with w hw
      rw [hw])]
    simp
  have hinnerQ_const (k : ℕ) :
      innerQ (k : OnePoint ℕ) = g (constPath (k : OnePoint ℕ)) := by
    have hT : ∀ t : ℝ≥0, ∀ f : C₀(ℕ, ℝ),
        ((fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) t) f k = f k := by
      intro t f
      rfl
    have hAbs : IsAbsorbingState (Q (k : OnePoint ℕ)) (k : OnePoint ℕ) :=
      ((Kallenberg.isAbsorbingState_tfae hQ k).out 3 1).1 hT
    have hae : ∀ᵐ y ∂Q (k : OnePoint ℕ),
        g (toCad y) = g (constPath (k : OnePoint ℕ)) := by
      filter_upwards [hAbs] with y hy
      have hy_eq : toCad y = constPath (k : OnePoint ℕ) := by
        apply CadlagMap.ext
        intro t
        exact hy t
      rw [hy_eq]
    change (∫ y, g (toCad y) ∂Q (k : OnePoint ℕ)) = _
    rw [integral_congr_ae hae]
    simp
  have hpoint_exc (n : ℕ) :
      |inner n n - g (constPath (n : OnePoint ℕ))| ≤ 2 * ‖g‖ := by
    have hgconst : |g (constPath (n : OnePoint ℕ))| ≤ ‖g‖ := hgbound _
    calc
      |inner n n - g (constPath (n : OnePoint ℕ))| ≤
          |inner n n| + |g (constPath (n : OnePoint ℕ))| := by
            simpa [sub_eq_add_neg] using abs_add_le (inner n n)
              (-(g (constPath (n : OnePoint ℕ))))
      _ ≤ ‖g‖ + ‖g‖ := add_le_add (hinner_bound n n) hgconst
      _ = 2 * ‖g‖ := by ring
  have hpoint (n k : ℕ) :
      |inner n k - g (constPath (k : OnePoint ℕ))| ≤
        if k = n then 2 * ‖g‖ else 0 := by
    by_cases hk : k = n
    · have h := hpoint_exc n
      simpa [hk] using h
    · have heq := hinner_const n k hk
      simp [hk, heq]
  have hinner_int (n : ℕ) : Integrable (inner n) (ν n) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ‖g‖
      (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hinner_bound n x)
  have hgconst_int (n : ℕ) :
      Integrable (fun x : ℕ ↦ g (constPath (x : OnePoint ℕ))) (ν n) := by
    refine Integrable.of_bound ?_ ‖g‖ (ae_of_all _ fun x ↦ ?_)
    · exact (measurable_of_countable _).aestronglyMeasurable
    · simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (constPath (x : OnePoint ℕ))
  have hA_eq (n : ℕ) :
      A n = ∫ x, inner n x ∂ν n := by
    exact Kallenberg.Internal.LimitTheorems.integral_bind_kernel (ν n) ((chainKernel n).pathKernel)
      (fun y ↦ g (floorPath n y)) (hgi_path n)
  have hA_sub_B (n : ℕ) :
      A n - B n = ∫ x, (inner n x - g (constPath (x : OnePoint ℕ))) ∂ν n := by
    rw [hA_eq n]
    exact (integral_sub (hinner_int n) (hgconst_int n)).symm
  have herr (n : ℕ) :
      |A n - B n| ≤ 2 * ‖g‖ * (ν n).real {x : ℕ | x = n} := by
    rw [hA_sub_B n]
    have hpoint_ae : ∀ᵐ x ∂ν n,
        |inner n x - g (constPath (x : OnePoint ℕ))| ≤
          ({x : ℕ | x = n}.indicator (fun _ : ℕ ↦ 2 * ‖g‖) x) := by
      filter_upwards with x
      have h := hpoint n x
      by_cases hx : x = n
      · simpa [hx, Set.indicator] using h
      · simpa [hx, Set.indicator] using h
    have hind_int : Integrable
        ({x : ℕ | x = n}.indicator (fun _ : ℕ ↦ 2 * ‖g‖)) (ν n) := by
      have hmeas : Measurable
          ({x : ℕ | x = n}.indicator (fun _ : ℕ ↦ 2 * ‖g‖)) :=
        measurable_const.indicator (measurableSet_singleton n)
      refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * ‖g‖) (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ {x : ℕ | x = n}
      · rw [Set.indicator_of_mem hx]
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ‖g‖)]
      · rw [Set.indicator_of_notMem hx]
        simp
    calc
      |∫ x, (inner n x - g (constPath (x : OnePoint ℕ))) ∂ν n| ≤
          ∫ x, |inner n x - g (constPath (x : OnePoint ℕ))| ∂ν n := abs_integral_le_integral_abs
      _ ≤ ∫ x, ({x : ℕ | x = n}.indicator (fun _ : ℕ ↦ 2 * ‖g‖) x) ∂ν n :=
        integral_mono_of_nonneg (ae_of_all _ fun x ↦ abs_nonneg _) hind_int hpoint_ae
      _ = (ν n).real {x : ℕ | x = n} • (2 * ‖g‖) :=
        integral_indicator_const _ (measurableSet_singleton n)
      _ = 2 * ‖g‖ * (ν n).real {x : ℕ | x = n} := by
        rw [smul_eq_mul]
        ring
  have hA'_eq : (∫ y : FellerPath ℕ, g (toCad y) ∂(ν'.bind Q)) = C := by
    rw [Kallenberg.Internal.LimitTheorems.integral_bind_kernel ν' Q
      (fun y ↦ g (toCad y)) (hgi (ν'.bind Q))]
    change (∫ x : OnePoint ℕ, innerQ x ∂ν') = ∫ x : OnePoint ℕ, g (constPath x) ∂ν'
    apply integral_congr_ae
    filter_upwards [hν'A] with x hx
    rcases hx with ⟨k, rfl⟩
    exact hinnerQ_const k
  have hB_tend : Tendsto B atTop (𝓝 C) := by
    have hconv := (MeasureTheory.tendstoInDistribution_iff_forall_integral_rclike_tendsto
      (𝕜 := ℝ) (X := fun _ (x : ℕ) ↦ (x : OnePoint ℕ)) (Z := fun (x : OnePoint ℕ) ↦ x)
      (μ := ν) (μ' := ν') (fun _ ↦ (OnePoint.continuous_coe.measurable).aemeasurable)
      measurable_id.aemeasurable).1 hνconv
    let hconst : C(OnePoint ℕ, CadlagMap ℝ≥0 (OnePoint ℕ)) :=
      ⟨constPath, continuous_constPath⟩
    let hg : OnePoint ℕ →ᵇ ℝ := g.compContinuous hconst
    have h := hconv hg
    change Tendsto (fun n ↦ ∫ x : ℕ, g (constPath (x : OnePoint ℕ)) ∂ν n) atTop
      (𝓝 (∫ x : OnePoint ℕ, g (constPath x) ∂ν'))
    simpa [hg, hconst] using h
  have hrare_enn :
      Tendsto (fun n ↦ (ν n) {x : ℕ | x = n}) atTop (𝓝 0) := by
    have h := EscapingState.tendsto_measure_singleton_nat_atTop (Ω := fun _ ↦ ℕ) (m := fun _ ↦ inferInstance)
      (P := ν) (W := fun _ (x : ℕ) ↦ (x : OnePoint ℕ))
      (D := OnePoint ℕ) (q := ν') (V := fun x ↦ x) hνconv hν'A
    simpa [OnePoint.coe_eq_coe] using h
  have hrare_real :
      Tendsto (fun n ↦ (ν n).real {x : ℕ | x = n}) atTop (𝓝 0) := by
    have hf : ∀ n, (ν n) {x : ℕ | x = n} ≠ ∞ :=
      fun n ↦ measure_ne_top _ _
    have h := (ENNReal.tendsto_toReal_iff hf ENNReal.zero_ne_top).2 hrare_enn
    simpa [Measure.real_def] using h
  have hA_tend : Tendsto A atTop (𝓝 C) := by
    have h_e_tend : Tendsto
        (fun n ↦ 2 * ‖g‖ * (ν n).real {x : ℕ | x = n}) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds.mul hrare_real :
        Tendsto (fun n ↦ 2 * ‖g‖ * (ν n).real {x : ℕ | x = n}) atTop
          (𝓝 (2 * ‖g‖ * 0)))
      simpa using h
    have hconstC : Tendsto (fun _ : ℕ ↦ C) atTop (𝓝 C) := tendsto_const_nhds
    have hB_sub : Tendsto (fun n ↦ |B n - C|) atTop (𝓝 0) := by
      have h := (hB_tend.sub hconstC).abs
      simpa using h
    have h_rhs : Tendsto
        (fun n ↦ 2 * ‖g‖ * (ν n).real {x : ℕ | x = n} + |B n - C|)
        atTop (𝓝 0) := by
      simpa using h_e_tend.add hB_sub
    have h_abs_le : ∀ n, |A n - C| ≤
        2 * ‖g‖ * (ν n).real {x : ℕ | x = n} + |B n - C| := by
      intro n
      have htri : |A n - C| ≤ |A n - B n| + |B n - C| := by
        have h := abs_add_le (A n - B n) (B n - C)
        have heq : (A n - B n) + (B n - C) = A n - C := by ring
        rwa [heq] at h
      exact htri.trans (add_le_add (herr n) le_rfl)
    have hsq : Tendsto (fun n ↦ |A n - C|) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs
        (fun n ↦ abs_nonneg _) h_abs_le
    have hsub : Tendsto (fun n ↦ A n - C) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      exact hsq
    have h := hsub.add hconstC
    simpa using h
  change Tendsto A atTop (𝓝 (∫ y : FellerPath ℕ, g (toCad y) ∂(ν'.bind Q)))
  rw [hA'_eq]
  exact hA_tend

private lemma chainOp_pow_zeroIndicator_zero (n m : ℕ) :
    (chainOp n ^ m) zeroIndicator 0 = 1 := by
  induction m with
  | zero =>
      rw [pow_zero]
      change (ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) zeroIndicator 0 = 1
      simp [zeroIndicator]
  | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      rw [chainOp_apply_zero]
      exact ih

private lemma chainOp_pow_zeroIndicator_at_pos {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (chainOp n ^ m) zeroIndicator n = 1 - ((n : ℝ) / (n + 1 : ℝ)) ^ m := by
  induction m with
  | zero =>
      rw [pow_zero]
      change (ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) zeroIndicator n = 1 - ((n : ℝ) / (n + 1)) ^ 0
      simp [zeroIndicator, hn.ne']
  | succ m ih =>
      rw [pow_succ', mul_apply_eq_comp]
      rw [chainOp_apply_at, ih, chainOp_pow_zeroIndicator_zero]
      rw [pow_succ']
      ring

private lemma eventually_geom_bound (t : ℝ≥0) (ht : 0 < t) :
    ∃ N : ℕ, ∀ n ≥ N, 1 ≤ n →
      1 - ((n : ℝ) / (n + 1 : ℝ)) ^ ⌊t / (1 / (n + 1 : ℝ≥0))⌋₊ ≥
        (t : ℝ) / ((t : ℝ) + 2) := by
  let T : ℝ := (t : ℝ)
  have hT : 0 < T := ht
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / T)
  refine ⟨max N₀ 1, fun n hn hn1 ↦ ?_⟩
  have hnN : N₀ ≤ n := le_of_max_le_left hn
  have hn_gt : 2 / T < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hnN)
  have hposn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnR : 2 < T * (n : ℝ) := by
    have := (div_lt_iff₀ hT).mp hn_gt
    simpa [mul_comm] using this
  have h_inv_lt : (1 : ℝ) / (n : ℝ) < T / 2 := by
    rw [div_lt_div_iff₀ hposn (by norm_num : (0 : ℝ) < 2)]
    linarith
  let m : ℕ := ⌊t / (1 / (n + 1 : ℝ≥0))⌋₊
  have hm_arg : t / (1 / (n + 1 : ℝ≥0)) = t * (n + 1 : ℝ≥0) := by simp
  have hfloor_lt : t * (n + 1 : ℝ≥0) < (m : ℝ≥0) + 1 := by
    rw [← hm_arg]
    exact Nat.lt_floor_add_one _
  have hfloor_lt_R : T * ((n : ℝ) + 1) < (m : ℝ) + 1 := by
    have h : (t : ℝ) * ((n : ℝ) + 1) < (m : ℝ) + 1 := by
      exact_mod_cast hfloor_lt
    simpa [T] using h
  have hmn : T / 2 < (m : ℝ) / (n : ℝ) := by
    have hml : T * ((n : ℝ) + 1) - 1 < (m : ℝ) := by linarith
    have h1 : (T * ((n : ℝ) + 1) - 1) / (n : ℝ) < (m : ℝ) / (n : ℝ) := by
      gcongr
    have h2 : T - 1 / (n : ℝ) < (T * ((n : ℝ) + 1) - 1) / (n : ℝ) := by
      have hcalc : (T * ((n : ℝ) + 1) - 1) / (n : ℝ) = T + (T - 1) / (n : ℝ) := by
        field_simp
        ring
      have hpos : 0 < T / (n : ℝ) := div_pos hT hposn
      have hcalc2 : T + (T - 1) / (n : ℝ) = T - 1 / (n : ℝ) + T / (n : ℝ) := by
        field_simp
        ring
      linarith
    have h3 : T / 2 < T - 1 / (n : ℝ) := by linarith
    linarith
  let p : ℝ := (n : ℝ) / (n + 1 : ℝ)
  have hp_eq : p = 1 / (1 + 1 / (n : ℝ)) := by
    have hn1' : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [p]
    field_simp [hposn.ne']
  have h1p : (1 : ℝ) + 1 / (n : ℝ) = 1 / p := by
    rw [hp_eq]
    have h1 : (1 : ℝ) + 1 / (n : ℝ) ≠ 0 := by positivity
    field_simp [h1, hposn.ne']
  have hp_pos : 0 < p := by
    simp only [p]
    positivity
  have hbern : (1 : ℝ) + (m : ℝ) * (1 / (n : ℝ)) ≤ (1 + 1 / (n : ℝ)) ^ m := by
    apply one_add_mul_le_pow
    rw [neg_le_iff_add_nonneg]
    positivity
  have hmul : p ^ m * (1 + 1 / (n : ℝ)) ^ m = 1 := by
    rw [← mul_pow, h1p, mul_one_div_cancel hp_pos.ne']
    simp
  have hpow_le : p ^ m ≤ 1 / (1 + T / 2) := by
    have hpos_bern : (0 : ℝ) < (1 + 1 / (n : ℝ)) ^ m := by
      have : (0 : ℝ) < 1 + 1 / (n : ℝ) := by positivity
      positivity
    have h_le : p ^ m ≤ 1 / ((1 + 1 / (n : ℝ)) ^ m) :=
      (le_div_iff₀ hpos_bern).mpr (le_of_eq hmul)
    have hden : (1 : ℝ) + T / 2 ≤ (1 + 1 / (n : ℝ)) ^ m := by
      have : T / 2 ≤ (m : ℝ) * (1 / (n : ℝ)) := by
        rw [mul_one_div]
        exact le_of_lt hmn
      linarith
    have hfrac : (1 : ℝ) / ((1 + 1 / (n : ℝ)) ^ m) ≤ 1 / (1 + T / 2) := by
      exact one_div_le_one_div_of_le (by positivity) hden
    linarith
  have hgap : 1 - p ^ m ≥ T / (T + 2) := by
    have hfrac : 1 / (1 + T / 2) = 2 / (T + 2) := by
      field_simp
      ring
    rw [hfrac] at hpow_le
    have h : T / (T + 2) = 1 - 2 / (T + 2) := by
      field_simp [show T + 2 ≠ 0 by positivity]
      ring
    linarith
  simpa [m, p, T] using hgap

private lemma not_tendsto_chainOp :
    ∀ t : ℝ≥0, 0 < t →
      ¬ Tendsto (fun n : ℕ ↦ (chainOp n ^ ⌊t / (1 / (n + 1 : ℝ≥0))⌋₊) zeroIndicator)
        atTop (𝓝 zeroIndicator) := by
  intro t ht hconv
  let m : ℕ → ℕ := fun n ↦ ⌊t / (1 / (n + 1 : ℝ≥0))⌋₊
  have hnorm : Tendsto (fun n ↦ ‖(chainOp n ^ m n) zeroIndicator - zeroIndicator‖)
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ (chainOp n ^ m n) zeroIndicator - zeroIndicator)
        atTop (𝓝 0) := by
      have hconst : Tendsto (fun _ : ℕ ↦ zeroIndicator) atTop (𝓝 zeroIndicator) :=
        tendsto_const_nhds
      have h := hconv.sub hconst
      rw [sub_self] at h
      exact h
    exact tendsto_zero_iff_norm_tendsto_zero.mp hsub
  have hc_pos : 0 < (t : ℝ) / ((t : ℝ) + 2) := by positivity
  obtain ⟨N, hN⟩ := eventually_geom_bound t ht
  have hev : ∀ᶠ n in atTop,
      (t : ℝ) / ((t : ℝ) + 2) ≤ ‖(chainOp n ^ m n) zeroIndicator - zeroIndicator‖ := by
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hnN : N ≤ n := le_of_max_le_left hn
    have hn1 : 1 ≤ n := le_of_max_le_right hn
    have hn_pos : 0 < n := by omega
    have hgap := hN n hnN hn1
    have heval : ((chainOp n ^ m n) zeroIndicator - zeroIndicator) n =
        1 - ((n : ℝ) / (n + 1 : ℝ)) ^ m n := by
      change (chainOp n ^ m n) zeroIndicator n - zeroIndicator n = _
      rw [chainOp_pow_zeroIndicator_at_pos hn_pos]
      simp [zeroIndicator, hn_pos.ne']
    have hpow_le_one : ((n : ℝ) / (n + 1 : ℝ)) ^ m n ≤ 1 := by
      have hp0 : 0 ≤ (n : ℝ) / (n + 1 : ℝ) := by positivity
      have hp1 : (n : ℝ) / (n + 1 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      exact pow_le_one₀ hp0 hp1
    have heval_norm : ‖((chainOp n ^ m n) zeroIndicator - zeroIndicator) n‖ =
        1 - ((n : ℝ) / (n + 1 : ℝ)) ^ m n := by
      rw [heval, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hpow_le_one)]
    calc
      (t : ℝ) / ((t : ℝ) + 2) ≤ 1 - ((n : ℝ) / (n + 1 : ℝ)) ^ m n := hgap
      _ = ‖((chainOp n ^ m n) zeroIndicator - zeroIndicator) n‖ := heval_norm.symm
      _ ≤ ‖(chainOp n ^ m n) zeroIndicator - zeroIndicator‖ :=
        Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty _ n
  have hsmall : ∀ᶠ n in atTop,
      ‖(chainOp n ^ m n) zeroIndicator - zeroIndicator‖ < (t : ℝ) / ((t : ℝ) + 2) :=
    (tendsto_order.1 hnorm).2 _ hc_pos
  obtain ⟨n, hn1, hn2⟩ := (hev.and hsmall).exists
  linarith

/-- A counterexample for the reading of [kallenberg2021], Theorem 17.28, in which path convergence
tested on limits started in `S` implies uniform convergence of the iterated transition operators on
`S`. On `S = ℕ`, with `h n = 1 / (n + 1)`, the `n`-th chain jumps from `n` to `0` with probability
`1 / (n + 1)` at each step from `n` and stays at `n` otherwise. Every other state is absorbing. The
path convergence condition holds with a limit constant in time, and the one-step operators `U n`
preserve `C₀(S)`. For `f = 1_{0}` and every `t > 0`, the value of `(U n)^[t / h n] f` at `n` is at
least `t / (t + 2)` for all sufficiently large `n`, while `f n = 0` for `n ≥ 1`. Hence the iterates
do not converge to `f` in norm. -/
theorem exists_markovChainPathsTendstoFrom_range_and_not_tendsto [MeasurableSpace (OnePoint ℕ)] [BorelSpace (OnePoint ℕ)] :
    ∃ (κ : ℕ → Kernel ℕ ℕ) (U : ℕ → C₀(ℕ, ℝ) →L[ℝ] C₀(ℕ, ℝ)),
      (∀ n k, κ n k = if k = n then ENNReal.ofReal (1 / (n + 1)) • Measure.dirac 0 + ENNReal.ofReal (n / (n + 1)) • Measure.dirac n
        else Measure.dirac k) ∧
        (∀ n, IsMarkovKernel (κ n)) ∧ (∀ n f k, U n f k = (κ n).transitionOp f k) ∧
          MarkovChainPathsTendstoFrom.{0, v, w} (Set.range ((↑) : ℕ → OnePoint ℕ)) κ (fun n ↦ 1 / (n + 1))
            (fun _ ↦ ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) ∧
            ∃ f : C₀(ℕ, ℝ), ∀ t : ℝ≥0, 0 < t → ¬ Tendsto (fun n : ℕ ↦ (U n ^ ⌊t / (1 / (n + 1) : ℝ≥0)⌋₊) f) atTop (𝓝 f) := by
  have hFeller : MarkovChainPathsTendstoFrom.{0, v, w}
      (Set.range ((↑) : ℕ → OnePoint ℕ)) chainKernel (fun n ↦ 1 / (n + 1 : ℝ≥0))
      (fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) := by
    have hT₀ : IsFellerSemigroup (uniformKilling (S := ℕ) 0) :=
      (Kallenberg.uniformKilling_spec (S := ℕ) 0).1
    have hT : IsFellerSemigroup (fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) := by
      rw [← uniformKilling_zero_eq_id]
      exact hT₀
    obtain ⟨Q, hQ⟩ := (Kallenberg.existsUnique_isFellerFamily hT).exists
    have hQmarkov : IsMarkovKernel Q :=
      (Kallenberg.isMarkovKernel_of_isFellerFamily hQ).1
    have : IsMarkovKernel Q := hQmarkov
    have hA : MeasurableSet (Set.range ((↑) : ℕ → OnePoint ℕ)) :=
      OnePoint.isOpen_range_coe.measurableSet
    have hX : ∀ n y t, floorPath n y t = (y ⌊t / (1 / (n + 1 : ℝ≥0))⌋₊ : OnePoint ℕ) :=
      fun _ _ _ ↦ rfl
    refine (markovChainPathsTendstoFrom_iff_canonical (κ := chainKernel)
      (h := fun n ↦ 1 / (n + 1 : ℝ≥0))
      (T := fun _ : ℝ≥0 ↦ ContinuousLinearMap.id ℝ C₀(ℕ, ℝ)) (Q := Q) hQ hA
      (X := floorPath) hX).2 ?_
    intro ν ν' hνprob hν'prob hν'A hνconv
    exact canonical_paths_tendsto hQ ν ν' hν'A hνconv
  refine ⟨chainKernel, chainOp, ?_, ?_, ?_, hFeller, zeroIndicator, not_tendsto_chainOp⟩
  · intro n k
    exact chainKernel_apply n k
  · intro n
    exact chainKernel_isMarkov n
  · intro n f k
    simpa using chainOp_transitionOp n f k

end Kallenberg.Internal.FunctionalConvergence
