/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.BridgeDefinitions
import Kallenberg.Internal.Brownian.BrownianTimeInversion
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-! # Auxiliary results: the bridge and 14.6

Lemmas for the proofs of the statements of `Kallenberg.Brownian.BridgeTransformations`.

* `identDistrib_restrict_of_covariance_eq`: two centered Gaussian processes with the same covariance
  function have the same finite-dimensional laws.
* `identDistrib_path_of_forall_finset`: the finite-dimensional laws determine the law on the product
  space.
* `aemeasurable_path_of_ae_continuous`: a process with almost surely continuous paths is almost
  everywhere equal to a measurable map into the product space. -/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.Supplements

/-! ### General facts on processes -/

section General

variable {T Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'}

/-- The covariance depends only on the almost everywhere classes. -/
private lemma covariance_congr_ae {X Y X' Y' : Ω → ℝ} (hX : X =ᵐ[P] X') (hY : Y =ᵐ[P] Y') :
    cov[X, Y; P] = cov[X', Y'; P] := by
  rw [covariance, covariance, integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω h1 h2
  rw [h1, h2]

/-- The mean of a finite-dimensional law of a centered Gaussian process, on the Euclidean space. -/
private lemma integral_id_map_restrict {X : T → Ω → ℝ} (hX : IsGaussianProcess X P)
    (h0 : ∀ t, ∫ ω, X t ω ∂P = 0) (J : Finset T) :
    ∫ x, id x ∂((P.map fun ω ↦ J.restrict (X · ω)).map
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : J ↦ ℝ).symm) = 0 := by
  have hm : AEMeasurable (fun ω ↦ J.restrict (X · ω)) P := .of_eval fun _ ↦ hX.aemeasurable _
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp only [id_eq]
  rw [ContinuousLinearEquiv.integral_comp_id_comm, integral_map hm (by fun_prop)]
  have h : ∫ ω, J.restrict (X · ω) ∂P = 0 := by
    ext i
    exact (eval_integral (f := fun ω ↦ J.restrict (X · ω))
      (fun i ↦ (hX.hasGaussianLaw_eval i).integrable) i).trans (h0 i)
  rw [h, map_zero]

/-- The covariance form of a finite-dimensional law of a Gaussian process, on the Euclidean space.
-/
private lemma covarianceBilin_map_restrict {X : T → Ω → ℝ} (hX : IsGaussianProcess X P) (J : Finset T)
    (x : EuclideanSpace ℝ J) :
    covarianceBilin ((P.map fun ω ↦ J.restrict (X · ω)).map
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : J ↦ ℝ).symm) x x =
      ∑ i, ∑ j, x i * x j * cov[X i, X j; P] := by
  have hm : AEMeasurable (fun ω ↦ J.restrict (X · ω)) P := .of_eval fun _ ↦ hX.aemeasurable _
  have := (hX.hasGaussianLaw J).isGaussian_map
  rw [PiLp.coe_symm_continuousLinearEquiv, covarianceBilin_apply_pi]
  · congrm ∑ i, ∑ j, _ * ?_
    rw [covariance_map (Measurable.aestronglyMeasurable (by fun_prop))
      (Measurable.aestronglyMeasurable (by fun_prop)) hm]
    rfl
  · exact fun i ↦ ((hX.hasGaussianLaw J).isGaussian_map.hasGaussianLaw_id.eval i).memLp_two

/-- Two centered Gaussian processes with the same covariance function have the same
finite-dimensional laws. -/
theorem identDistrib_restrict_of_covariance_eq {X : T → Ω → ℝ} {Y : T → Ω' → ℝ}
    (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y P') (hX0 : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hY0 : ∀ t, ∫ ω, Y t ω ∂P' = 0) (h : ∀ s t, cov[X s, X t; P] = cov[Y s, Y t; P']) (J : Finset T) :
    IdentDistrib (fun ω ↦ J.restrict (X · ω)) (fun ω ↦ J.restrict (Y · ω)) P P' := by
  refine ⟨.of_eval fun _ ↦ hX.aemeasurable _, .of_eval fun _ ↦ hY.aemeasurable _, ?_⟩
  apply (MeasurableEquiv.toLp 2 (_ → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
  have := (hX.hasGaussianLaw J).isGaussian_map
  have := (hY.hasGaussianLaw J).isGaussian_map
  apply IsGaussian.ext
  · rw [integral_id_map_restrict hX hX0, integral_id_map_restrict hY hY0]
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
      isPosSemidef_covarianceBilin.isSymm fun x ↦ ?_
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [covarianceBilin_map_restrict hX, covarianceBilin_map_restrict hY]
    simp only [h]

/-- The finite-dimensional laws determine the law of a process on the product space, for processes
on possibly different probability spaces. -/
theorem identDistrib_path_of_forall_finset [IsFiniteMeasure P'] {X : T → Ω → ℝ} {Y : T → Ω' → ℝ}
    (hX : AEMeasurable (fun ω t ↦ X t ω) P) (hY : AEMeasurable (fun ω t ↦ Y t ω) P')
    (h : ∀ J : Finset T,
      IdentDistrib (fun ω ↦ J.restrict (X · ω)) (fun ω ↦ J.restrict (Y · ω)) P P') :
    IdentDistrib (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P P' := by
  refine ⟨hX, hY, ?_⟩
  have hX' := isProjectiveLimit_map hX
  simp_rw [fun J ↦ (h J).map_eq] at hX'
  exact hX'.unique (isProjectiveLimit_map hY)

/-- A process whose variables are almost everywhere measurable and whose paths are almost surely
continuous is almost everywhere equal to a measurable map into the product space. -/
theorem aemeasurable_path_of_ae_continuous [TopologicalSpace T] [TopologicalSpace.SeparableSpace T]
    [FirstCountableTopology T] {X : T → Ω → ℝ} (hX : ∀ t, AEMeasurable (X t) P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) :
    AEMeasurable (fun ω t ↦ X t ω) P := by
  classical
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense T
  have : Countable D := hDc.to_subtype
  have hgood : ∀ᵐ ω ∂P, (Continuous fun t ↦ X t ω) ∧ ∀ d : D, X d ω = (hX d).mk (X d) ω :=
    hc.and (ae_all_iff.2 fun d ↦ (hX d).ae_eq_mk)
  obtain ⟨G, hGP, hGm, hG⟩ := hgood.exists_measurable_mem
  refine ⟨fun ω t ↦ G.indicator (X t) ω, measurable_pi_iff.2 fun t ↦ ?_, ?_⟩
  · obtain ⟨u, huD, hut⟩ := mem_closure_iff_seq_limit.1 (hD t)
    refine measurable_of_tendsto_metrizable
      (f := fun n ↦ G.indicator ((hX (u n)).mk (X (u n))))
      (fun n ↦ (hX (u n)).measurable_mk.indicator hGm) (tendsto_pi_nhds.2 fun ω ↦ ?_)
    by_cases hω : ω ∈ G
    · simp only [Set.indicator_of_mem hω]
      have h1 : Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (X t ω)) := ((hG ω hω).1.tendsto t).comp hut
      exact h1.congr fun n ↦ (hG ω hω).2 ⟨u n, huD n⟩
    · simp only [Set.indicator_of_notMem hω]
      exact tendsto_const_nhds
  · filter_upwards [hGP] with ω hω
    funext t
    rw [Set.indicator_of_mem hω]

end General

/-! ### Checks of the definitions -/

section Checks

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'}

/-- [kallenberg2021], after Theorem 14.5: the covariance function of a Brownian bridge, in the form
`s (1 - t)` for `s ≤ t`. -/
theorem covariance_bridge_eq_mul_one_sub [IsProbabilityMeasure P] {X : I → Ω → ℝ}
    (hX : IsPreBrownianBridgeReal X P) {s t : I} (hst : s ≤ t) : cov[X s, X t; P] = s * (1 - t) := by
  rw [hX.covariance_eval, min_eq_left (by exact_mod_cast hst)]
  ring

/-- [kallenberg2021], after Theorem 14.5: if `W` has the finite-dimensional laws of a Brownian
motion, then `W t - t W 1`, `t ∈ [0, 1]`, is a pre-Brownian bridge. No path is assumed continuous.
-/
theorem isPreBrownianBridgeReal_sub_mul [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) :
    IsPreBrownianBridgeReal (fun (t : I) ω ↦ W (unitInterval.toNNReal t) ω - t * W 1 ω) P := by
  classical
  have hG := hW.isGaussianProcess
  have h2 (t : ℝ≥0) : MemLp (W t) 2 P := (hG.hasGaussianLaw_eval t).memLp_two
  refine ⟨hG.of_isGaussianProcess fun t ↦ ⟨{unitInterval.toNNReal t, 1},
    { toFun x := x ⟨unitInterval.toNNReal t, by simp⟩ - t * x ⟨1, by simp⟩
      map_add' x y := by simp; ring
      map_smul' c x := by simp; ring }, by simp⟩, fun t ↦ ?_, fun s t ↦ ?_⟩
  · rw [integral_sub (hW.integrable_eval _) ((hW.integrable_eval _).const_mul _), integral_const_mul,
      hW.integral_eval, hW.integral_eval, mul_zero, sub_zero]
  · rw [covariance_fun_sub_fun_sub (h2 _) ((h2 _).const_mul _) (h2 _) ((h2 _).const_mul _),
      covariance_const_mul_left, covariance_const_mul_right, covariance_const_mul_left,
      covariance_const_mul_right, hW.covariance_eval, hW.covariance_eval, hW.covariance_eval,
      hW.covariance_eval]
    have hs : min (unitInterval.toNNReal s) 1 = unitInterval.toNNReal s := min_eq_left s.2.2
    have ht : min 1 (unitInterval.toNNReal t) = unitInterval.toNNReal t := min_eq_right t.2.2
    rw [hs, ht]
    simp
    ring

/-- [kallenberg2021], after Theorem 14.5: if `W` is a Brownian motion, then `W t - t W 1`,
`t ∈ [0, 1]`, is a Brownian bridge. -/
theorem isBrownianBridgeReal_sub_mul [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsBrownianReal W P) :
    IsBrownianBridgeReal (fun (t : I) ω ↦ W (unitInterval.toNNReal t) ω - t * W 1 ω) P := by
  refine ⟨isPreBrownianBridgeReal_sub_mul hW.toIsPreBrownianReal, ?_⟩
  filter_upwards [hW.cont] with ω hω
  fun_prop

/-- [kallenberg2021], after Theorem 14.5: let `W` be any Brownian motion, possibly on another
probability space. A process `X` on `[0, 1]` is a pre-Brownian bridge iff, for every finite set of
times, the values of `X` at these times have the joint law of those of `W t - t W 1`. Only the
finite-dimensional laws of `W` matter. -/
theorem isPreBrownianBridgeReal_iff_forall_finset_identDistrib [IsProbabilityMeasure P]
    [IsProbabilityMeasure P'] {X : I → Ω → ℝ} {W : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P') :
    IsPreBrownianBridgeReal X P ↔
      ∀ J : Finset I, IdentDistrib (fun ω (t : J) ↦ X t ω)
        (fun ω (t : J) ↦ W (unitInterval.toNNReal t) ω - (t : I) * W 1 ω) P P' := by
  classical
  have hZ := isPreBrownianBridgeReal_sub_mul hW
  refine ⟨fun hX J ↦ identDistrib_restrict_of_covariance_eq hX.isGaussianProcess hZ.isGaussianProcess
    hX.integral_eval hZ.integral_eval (fun s t ↦ ?_) J,
    fun h ↦ ⟨⟨fun J ↦ ⟨(h J).aemeasurable_fst, ?_⟩⟩, fun t ↦ ?_, fun s t ↦ ?_⟩⟩
  · rw [hX.covariance_eval, hZ.covariance_eval]
  · have h1 := (hZ.isGaussianProcess.hasGaussianLaw J).isGaussian_map
    have h2 := (h J).map_eq
    change IsGaussian (P.map fun ω (t : J) ↦ X t ω)
    rw [h2]
    exact h1
  · rw [← hZ.integral_eval t]
    have hu : Measurable fun x : ({t} : Finset I) → ℝ ↦ x ⟨t, by simp⟩ := by fun_prop
    exact ((h {t}).comp hu).integral_eq
  · rw [← hZ.covariance_eval s t]
    have hlX : HasLaw _ _ P := ⟨(h {s, t}).aemeasurable_fst, (h {s, t}).map_eq⟩
    have hlZ : HasLaw _ _ P' := ⟨(h {s, t}).aemeasurable_snd, rfl⟩
    have hs : Measurable fun x : ({s, t} : Finset I) → ℝ ↦ x ⟨s, by simp⟩ := by fun_prop
    have ht : Measurable fun x : ({s, t} : Finset I) → ℝ ↦ x ⟨t, by simp⟩ := by fun_prop
    exact (hlX.covariance_fun_comp hs.aemeasurable ht.aemeasurable).trans
      (hlZ.covariance_fun_comp hs.aemeasurable ht.aemeasurable).symm

/-- [kallenberg2021], after Theorem 14.5: the same characterization by the law of the whole process,
on the product space `[0, 1] → ℝ` with the product σ-field. Here all the variables are measurable,
as in the book, so that the two laws are well defined. -/
theorem isPreBrownianBridgeReal_iff_identDistrib [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : I → Ω → ℝ} (hXm : ∀ t, Measurable (X t))
    {W : ℝ≥0 → Ω' → ℝ} (hWm : ∀ t, Measurable (W t)) (hW : IsPreBrownianReal W P') :
    IsPreBrownianBridgeReal X P ↔
      IdentDistrib (fun ω (t : I) ↦ X t ω)
        (fun ω (t : I) ↦ W (unitInterval.toNNReal t) ω - t * W 1 ω) P P' := by
  rw [isPreBrownianBridgeReal_iff_forall_finset_identDistrib hW]
  refine ⟨fun h ↦ identDistrib_path_of_forall_finset (measurable_pi_iff.2 hXm).aemeasurable
    (measurable_pi_iff.2 fun t ↦ (hWm _).sub ((hWm 1).const_mul _)).aemeasurable h, fun h J ↦ ?_⟩
  exact h.comp (Finset.measurable_restrict J)

/-- [kallenberg2021], after Theorem 14.5: let `W` be any Brownian motion, possibly on another
probability space. A process on `[0, 1]` is a Brownian bridge iff almost every path is continuous
and the process has the law of `W t - t W 1`, for the product σ-field. No measurability is assumed:
each side of the equivalence, and the hypothesis on `W`, contain what is needed. -/
theorem isBrownianBridgeReal_iff_identDistrib [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : I → Ω → ℝ} {W : ℝ≥0 → Ω' → ℝ} (hW : IsBrownianReal W P') :
    IsBrownianBridgeReal X P ↔
      (∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) ∧
        IdentDistrib (fun ω (t : I) ↦ X t ω)
          (fun ω (t : I) ↦ W (unitInterval.toNNReal t) ω - t * W 1 ω) P P' := by
  have hZ := isBrownianBridgeReal_sub_mul hW
  have hiff := isPreBrownianBridgeReal_iff_forall_finset_identDistrib (P := P) (X := X)
    hW.toIsPreBrownianReal
  refine ⟨fun hX ↦ ⟨hX.cont, ?_⟩, fun h ↦ ⟨hiff.2 fun J ↦ h.2.comp (Finset.measurable_restrict J), h.1⟩⟩
  exact identDistrib_path_of_forall_finset
    (aemeasurable_path_of_ae_continuous hX.isGaussianProcess.aemeasurable hX.cont)
    (aemeasurable_path_of_ae_continuous hZ.isGaussianProcess.aemeasurable hZ.cont)
    (hiff.1 hX.toIsPreBrownianBridgeReal)

/-- Check of `divOneAdd` and `oneDivOneAdd`: their values as real numbers, and the relation
`1 - t / (1 + t) = 1 / (1 + t)`. -/
theorem coe_divOneAdd_and_coe_oneDivOneAdd (t : ℝ≥0) :
    (unitInterval.divOneAdd t : ℝ) = t / (1 + t) ∧
      (unitInterval.oneDivOneAdd t : ℝ) = 1 / (1 + t) ∧
      unitInterval.symm (unitInterval.divOneAdd t) = unitInterval.oneDivOneAdd t := by
  refine ⟨rfl, rfl, Subtype.ext ?_⟩
  have h : (1 + (t : ℝ)) ≠ 0 := by positivity
  change 1 - (t : ℝ) / (1 + t) = 1 / (1 + t)
  field_simp
  ring

end Checks

/-! ### 14.6: the transformations between Brownian motion and bridge -/

section Transformations

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- [kallenberg2021], Lemma 14.6 (ii), first assertion, for the finite-dimensional laws alone: if
`X` is a pre-Brownian bridge, then so is `X (1 - t)`. No path is assumed continuous. -/
theorem isPreBrownianBridgeReal_symm [IsProbabilityMeasure P] {X : I → Ω → ℝ}
    (hX : IsPreBrownianBridgeReal X P) :
    IsPreBrownianBridgeReal (fun t ω ↦ X (unitInterval.symm t) ω) P := by
  refine ⟨hX.isGaussianProcess.comp_right unitInterval.symm, fun t ↦ hX.integral_eval _, fun s t ↦ ?_⟩
  refine (hX.covariance_eval _ _).trans ?_
  simp only [unitInterval.coe_symm_eq]
  rcases le_total (s : ℝ) t with h | h
  · rw [min_eq_left h, min_eq_right (by linarith)]
    ring
  · rw [min_eq_right h, min_eq_left (by linarith)]
    ring

/-- [kallenberg2021], Lemma 14.6 (ii), first assertion: if `X` is a Brownian bridge, then so is
`X (1 - t)`. -/
theorem isBrownianBridgeReal_symm [IsProbabilityMeasure P] {X : I → Ω → ℝ}
    (hX : IsBrownianBridgeReal X P) :
    IsBrownianBridgeReal (fun t ω ↦ X (unitInterval.symm t) ω) P := by
  refine ⟨isPreBrownianBridgeReal_symm hX.toIsPreBrownianBridgeReal, ?_⟩
  filter_upwards [hX.cont] with ω hω
  exact hω.comp unitInterval.continuous_symm

/-- The first half of `isPreBrownianReal_of_isPreBrownianBridgeReal`. -/
private lemma isPreBrownianReal_divOneAdd {X : I → Ω → ℝ} (hX : IsPreBrownianBridgeReal X P) :
    IsPreBrownianReal (fun t ω ↦ (1 + (t : ℝ)) * X (unitInterval.divOneAdd t) ω) P := by
  refine IsGaussianProcess.isPreBrownianReal_of_covariance
    ((hX.isGaussianProcess.comp_right unitInterval.divOneAdd).smul _) (fun t ↦ ?_) fun s t hst ↦ ?_
  · rw [integral_const_mul, hX.integral_eval, mul_zero]
  · have hst' : (s : ℝ) ≤ t := hst
    have hs : (0 : ℝ) < 1 + s := by positivity
    have ht : (0 : ℝ) < 1 + t := by positivity
    rw [covariance_const_mul_left, covariance_const_mul_right, hX.covariance_eval]
    change (1 + (s : ℝ)) *
      ((1 + t) * (min ((s : ℝ) / (1 + s)) (t / (1 + t)) - s / (1 + s) * (t / (1 + t)))) = s
    rw [min_eq_left (by rw [div_le_div_iff₀ hs ht]; linarith)]
    field_simp
    ring

/-- [kallenberg2021], Lemma 14.6 (ii), second assertion, for the finite-dimensional laws alone: if
`X` is a pre-Brownian bridge, then `(1 + t) X (t / (1 + t))` and `(1 + t) X (1 / (1 + t))`, `t ≥ 0`,
have the finite-dimensional laws of a Brownian motion. No path is assumed continuous. -/
theorem isPreBrownianReal_of_isPreBrownianBridgeReal [IsProbabilityMeasure P] {X : I → Ω → ℝ}
    (hX : IsPreBrownianBridgeReal X P) :
    IsPreBrownianReal (fun t ω ↦ (1 + (t : ℝ)) * X (unitInterval.divOneAdd t) ω) P ∧
      IsPreBrownianReal (fun t ω ↦ (1 + (t : ℝ)) * X (unitInterval.oneDivOneAdd t) ω) P := by
  refine ⟨isPreBrownianReal_divOneAdd hX, ?_⟩
  have h := isPreBrownianReal_divOneAdd (isPreBrownianBridgeReal_symm hX)
  simpa only [(coe_divOneAdd_and_coe_oneDivOneAdd _).2.2] using h

/-- [kallenberg2021], Lemma 14.6 (ii), second assertion: if `X` is a Brownian bridge, then
`(1 + t) X (t / (1 + t))` and `(1 + t) X (1 / (1 + t))`, `t ≥ 0`, are Brownian motions. -/
theorem isBrownianReal_of_isBrownianBridgeReal [IsProbabilityMeasure P] {X : I → Ω → ℝ}
    (hX : IsBrownianBridgeReal X P) :
    IsBrownianReal (fun t ω ↦ (1 + (t : ℝ)) * X (unitInterval.divOneAdd t) ω) P ∧
      IsBrownianReal (fun t ω ↦ (1 + (t : ℝ)) * X (unitInterval.oneDivOneAdd t) ω) P := by
  obtain ⟨h1, h2⟩ := isPreBrownianReal_of_isPreBrownianBridgeReal hX.toIsPreBrownianBridgeReal
  have hne (t : ℝ≥0) : 1 + (t : ℝ) ≠ 0 := by positivity
  have hd : Continuous unitInterval.divOneAdd :=
    Continuous.subtype_mk (by fun_prop (disch := exact hne _)) _
  have ho : Continuous unitInterval.oneDivOneAdd :=
    Continuous.subtype_mk (by fun_prop (disch := exact hne _)) _
  refine ⟨⟨h1, ?_⟩, ⟨h2, ?_⟩⟩
  · filter_upwards [hX.cont] with ω hω
    exact (by fun_prop : Continuous fun t : ℝ≥0 ↦ 1 + (t : ℝ)).mul (hω.comp hd)
  · filter_upwards [hX.cont] with ω hω
    exact (by fun_prop : Continuous fun t : ℝ≥0 ↦ 1 + (t : ℝ)).mul (hω.comp ho)

/-- The process `(1 - t) B (t / (1 - t))`, with the convention `x / 0 = 0` at `t = 1`, is a
pre-Brownian bridge. -/
private lemma isPreBrownianBridgeReal_mul_div {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    IsPreBrownianBridgeReal (fun (t : I) ω ↦ (1 - (t : ℝ)) *
      B (unitInterval.toNNReal t / unitInterval.toNNReal (unitInterval.symm t)) ω) P := by
  have key (s t : I) (hst : s ≤ t) : cov[fun ω ↦ (1 - (s : ℝ)) *
      B (unitInterval.toNNReal s / unitInterval.toNNReal (unitInterval.symm s)) ω, fun ω ↦ (1 - (t : ℝ)) *
      B (unitInterval.toNNReal t / unitInterval.toNNReal (unitInterval.symm t)) ω; P] = s - s * t := by
    have hst' : (s : ℝ) ≤ t := hst
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    rw [covariance_const_mul_left, covariance_const_mul_right, hB.covariance_eval]
    rcases eq_or_lt_of_le (show (t : ℝ) ≤ 1 from t.2.2) with ht | ht
    · rw [ht]
      ring
    · have ht' : (0 : ℝ) < 1 - t := by linarith
      have hs' : (0 : ℝ) < 1 - s := by linarith
      rw [NNReal.coe_min]
      simp only [NNReal.coe_div, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
      rw [min_eq_left (by rw [div_le_div_iff₀ hs' ht']; nlinarith)]
      field_simp
  refine ⟨(hB.isGaussianProcess.comp_right fun t : I ↦
    unitInterval.toNNReal t / unitInterval.toNNReal (unitInterval.symm t)).smul _, fun t ↦ ?_, fun s t ↦ ?_⟩
  · rw [integral_const_mul, hB.integral_eval, mul_zero]
  · rcases le_total s t with h | h
    · rw [key s t h, min_eq_left (by exact_mod_cast h)]
    · rw [covariance_comm, key t s h, min_eq_right (by exact_mod_cast h), mul_comm]

/-- The first half of `isBrownianBridgeReal_of_isBrownianReal`. Continuity at `1` comes from the
inversion `u B (1 / u)`, which is continuous at `0`. -/
private lemma isBrownianBridgeReal_mul_div [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    IsBrownianBridgeReal (fun (t : I) ω ↦ if t = 0 ∨ t = 1 then 0 else (1 - (t : ℝ)) *
      B (unitInterval.toNNReal t / unitInterval.toNNReal (unitInterval.symm t)) ω) P := by
  have h0 := hB.eval_zero_ae_eq_zero
  have hpre := isPreBrownianBridgeReal_mul_div hB.toIsPreBrownianReal
  -- off a null set, the values given at the end points are those of the formula
  have heq (ω : Ω) (hω : B 0 ω = 0) (t : I) : (1 - (t : ℝ)) *
      B (unitInterval.toNNReal t / unitInterval.toNNReal (unitInterval.symm t)) ω =
      if t = 0 ∨ t = 1 then 0 else (1 - (t : ℝ)) *
        B (unitInterval.toNNReal t / unitInterval.toNNReal (unitInterval.symm t)) ω := by
    split_ifs with h
    · rcases h with rfl | rfl
      · simp [hω]
      · simp
    · rfl
  have hmod (t : I) : (fun ω ↦ (1 - (t : ℝ)) *
      B (unitInterval.toNNReal t / unitInterval.toNNReal (unitInterval.symm t)) ω) =ᵐ[P] fun ω ↦
      if t = 0 ∨ t = 1 then 0 else (1 - (t : ℝ)) *
        B (unitInterval.toNNReal t / unitInterval.toNNReal (unitInterval.symm t)) ω := by
    filter_upwards [h0] with ω hω using heq ω hω t
  refine ⟨⟨hpre.isGaussianProcess.congr hmod, fun t ↦ ?_, fun s t ↦ ?_⟩, ?_⟩
  · rw [← integral_congr_ae (hmod t)]
    exact hpre.integral_eval t
  · rw [← covariance_congr_ae (hmod s) (hmod t)]
    exact hpre.covariance_eval s t
  · filter_upwards [h0, hB.cont, (Internal.Brownian.isBrownianReal_inversion hB).cont] with ω hω hc hi
    simp_rw [← heq ω hω]
    have hcs : Continuous fun t : I ↦ unitInterval.toNNReal (unitInterval.symm t) :=
      unitInterval.toNNReal_continuous.comp unitInterval.continuous_symm
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    by_cases ht : t = 1
    · -- near `1` the process is `t C ((1 - t) / t)`, where `C u = u B (1 / u)`
      subst ht
      have hd : ContinuousAt (fun t : I ↦
          unitInterval.toNNReal (unitInterval.symm t) / unitInterval.toNNReal t) 1 :=
        hcs.continuousAt.div₀ unitInterval.toNNReal_continuous.continuousAt (by simp)
      have hf : ContinuousAt (fun t : I ↦ (t : ℝ) *
          (((unitInterval.toNNReal (unitInterval.symm t) / unitInterval.toNNReal t : ℝ≥0) : ℝ) *
            B (1 / (unitInterval.toNNReal (unitInterval.symm t) / unitInterval.toNNReal t)) ω)) 1 :=
        continuous_subtype_val.continuousAt.mul (hi.continuousAt.comp hd)
      refine hf.congr ?_
      filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : I) ≠ 0)] with t ht
      have ht' : (t : ℝ) ≠ 0 := fun h ↦ ht (Subtype.ext h)
      rw [one_div_div, NNReal.coe_div, unitInterval.coe_toNNReal, unitInterval.coe_toNNReal,
        unitInterval.coe_symm_eq, ← mul_assoc, mul_div_cancel₀ _ ht']
    · have hne : unitInterval.toNNReal (unitInterval.symm t) ≠ 0 := fun h ↦ ht (Subtype.ext (by
        have h1 : 1 - (t : ℝ) = 0 := congrArg NNReal.toReal h
        change (t : ℝ) = 1
        linarith))
      have hd : ContinuousAt (fun t : I ↦
          unitInterval.toNNReal t / unitInterval.toNNReal (unitInterval.symm t)) t :=
        unitInterval.toNNReal_continuous.continuousAt.div₀ hcs.continuousAt hne
      exact (continuous_const.sub continuous_subtype_val).continuousAt.mul
        (ContinuousAt.comp (g := fun u ↦ B u ω) hc.continuousAt hd)

/-- [kallenberg2021], Lemma 14.6 (i), second assertion: if `B` is a Brownian motion, then the
processes `(1 - t) B (t / (1 - t))` and `t B ((1 - t) / t)`, `t ∈ (0, 1)`, are Brownian bridges once
they are given the value `0` at `t = 0` and at `t = 1`. In particular they tend to `0` almost surely
at both endpoints. The first assertion, on `t B (1 / t)`, is `Kallenberg.isBrownianReal_inversion`.
-/
theorem isBrownianBridgeReal_of_isBrownianReal [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) :
    IsBrownianBridgeReal (fun (t : I) ω ↦ if t = 0 ∨ t = 1 then 0 else
        (1 - (t : ℝ)) *
          B (unitInterval.toNNReal t / unitInterval.toNNReal (unitInterval.symm t)) ω) P ∧
      IsBrownianBridgeReal (fun (t : I) ω ↦ if t = 0 ∨ t = 1 then 0 else
        (t : ℝ) *
          B (unitInterval.toNNReal (unitInterval.symm t) / unitInterval.toNNReal t) ω) P := by
  refine ⟨isBrownianBridgeReal_mul_div hB, ?_⟩
  have h := isBrownianBridgeReal_symm (isBrownianBridgeReal_mul_div hB)
  have hiff (t : I) : (unitInterval.symm t = 0 ∨ unitInterval.symm t = 1) ↔ (t = 0 ∨ t = 1) := by
    rw [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]
  simpa only [hiff, unitInterval.symm_symm, unitInterval.coe_symm_eq, sub_sub_cancel] using h

end Transformations

end Kallenberg.Internal.Supplements
