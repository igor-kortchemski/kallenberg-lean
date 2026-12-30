/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.Internal.StochasticGeometry.DeterministicMarkov
import Kallenberg.Internal.Feller.CanonicalFellerProcess

/-! # Auxiliary results: Operators preserving vanishing at infinity

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.DiffusionKernels`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.StochasticGeometry

section FellerCriterion

variable {S : Type*} [TopologicalSpace S] [T2Space S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)] {κ : Kernel (OnePoint S) (FellerPath S)}

omit [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] in
/-- The one-point extension of a function in `C₀(S, ℝ)` is bounded by its norm. -/
private lemma norm_toOnePoint_le (f : C₀(S, ℝ)) (z : OnePoint S) :
    ‖f.toOnePoint z‖ ≤ ‖f‖ := by
  induction z using OnePoint.rec with
  | infty => simp
  | coe x =>
    rw [ZeroAtInftyContinuousMap.toOnePoint_coe]
    calc ‖f x‖ ≤ ‖f.toBCF‖ := f.toBCF.norm_coe_le_norm x
      _ = ‖f‖ := ZeroAtInftyContinuousMap.norm_toBCF_eq_norm

omit [T2Space S] [BorelSpace (OnePoint S)] in
/-- Under the law of the cemetery point, a path is absorbed at `∞` and equals `∞` at every time. -/
private lemma ae_eval_eq_infty (h : IsDiffusionFamily κ) :
    ∀ᵐ y ∂κ OnePoint.infty, ∀ t : ℝ≥0, y.1 t = OnePoint.infty := by
  filter_upwards [h.eval_zero OnePoint.infty] with y hy t
  exact y.2.absorbing 0 (Or.inl hy) t (zero_le : (0 : ℝ≥0) ≤ t)

omit [T2Space S] [BorelSpace (OnePoint S)] in
/-- The evaluation kernel at time `t` started from `∞` is the Dirac mass at `∞`. -/
private lemma map_eval_infty (h : IsDiffusionFamily κ) (t : ℝ≥0) :
    (κ OnePoint.infty).map (fun y : FellerPath S ↦ y.1 t) = Measure.dirac OnePoint.infty := by
  have : IsMarkovKernel κ := h.isMarkovKernel
  have : IsProbabilityMeasure (κ OnePoint.infty) := h.isMarkovKernel.isProbabilityMeasure _
  have hae : (fun y : FellerPath S ↦ y.1 t) =ᵐ[κ OnePoint.infty] fun _ => OnePoint.infty :=
    (ae_eval_eq_infty h).mono fun y hy => hy t
  rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]

/-- The transition kernel at time `t` obtained by evaluating a path at `t`. -/
private noncomputable def evalKernel (κ : Kernel (OnePoint S) (FellerPath S)) (t : ℝ≥0) :
    Kernel (OnePoint S) (OnePoint S) :=
  κ.map fun y => y.1 t

omit [T2Space S] [BorelSpace (OnePoint S)] in
/-- The transition kernel `evalKernel κ t` pushes a probability measure forward by the evaluation.
-/
private lemma evalKernel_apply (t : ℝ≥0) (x : OnePoint S) :
    evalKernel κ t x = (κ x).map (fun y : FellerPath S ↦ y.1 t) :=
  Kernel.map_apply κ (Kallenberg.Internal.Feller.measurable_fellerPath_eval t) x

/-- A function vanishing at infinity, evaluated along a path at time `t`, is integrable. -/
private lemma integrable_toOnePoint_eval [IsMarkovKernel κ] (t : ℝ≥0) (f : C₀(S, ℝ))
    (x : OnePoint S) :
    Integrable (fun y : FellerPath S ↦ f.toOnePoint (y.1 t)) (κ x) :=
  Integrable.of_bound
    (f.toOnePoint.continuous.measurable.comp
      (Kallenberg.Internal.Feller.measurable_fellerPath_eval t)).aestronglyMeasurable
    ‖f‖ (ae_of_all _ fun y => norm_toOnePoint_le f (y.1 t))

/-- Integrating along a path at time `t` is integrating against the evaluation kernel. -/
private lemma integral_toOnePoint_eval (t : ℝ≥0) (f : C₀(S, ℝ))
    (x : OnePoint S) :
    ∫ y : FellerPath S, f.toOnePoint (y.1 t) ∂κ x =
      ∫ z : OnePoint S, f.toOnePoint z ∂(evalKernel κ t) x := by
  rw [evalKernel_apply]
  exact (integral_map (Kallenberg.Internal.Feller.measurable_fellerPath_eval t).aemeasurable
    f.toOnePoint.continuous.measurable.aestronglyMeasurable).symm

/-- A choice of transition operators from the preservation hypothesis. -/
private noncomputable def opFun
    (H : ∀ (t : ℝ≥0) (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x : S, ∫ y, (y.1 t).elim 0 f ∂κ x = g x)
    (t : ℝ≥0) (f : C₀(S, ℝ)) : C₀(S, ℝ) :=
  (H t f).choose

omit [BorelSpace (OnePoint S)] in
/-- The chosen operator computes the path integral at every starting point in `S`. -/
private lemma opFun_spec
    (H : ∀ (t : ℝ≥0) (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x : S, ∫ y, (y.1 t).elim 0 f ∂κ x = g x)
    (t : ℝ≥0) (f : C₀(S, ℝ)) (x : S) :
    opFun H t f x = ∫ y : FellerPath S, f.toOnePoint (y.1 t) ∂κ x :=
  ((H t f).choose_spec x).symm

omit [BorelSpace (OnePoint S)] in
/-- The chosen operator extended to `OnePoint S` computes the path integral at every starting point.
-/
private lemma opFun_toOnePoint (h : IsDiffusionFamily κ)
    (H : ∀ (t : ℝ≥0) (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x : S, ∫ y, (y.1 t).elim 0 f ∂κ x = g x)
    (t : ℝ≥0) (f : C₀(S, ℝ)) (x : OnePoint S) :
    (opFun H t f).toOnePoint x = ∫ y : FellerPath S, f.toOnePoint (y.1 t) ∂κ x := by
  induction x using OnePoint.rec with
  | coe x =>
    rw [ZeroAtInftyContinuousMap.toOnePoint_coe]
    exact opFun_spec H t f x
  | infty =>
    rw [ZeroAtInftyContinuousMap.toOnePoint_infty]
    have hae : ∀ᵐ y ∂κ OnePoint.infty, f.toOnePoint (y.1 t) = 0 := by
      filter_upwards [ae_eval_eq_infty h] with y hy
      rw [hy t, ZeroAtInftyContinuousMap.toOnePoint_infty]
    rw [integral_congr_ae hae]
    simp

/-- The chosen operators are additive in the function argument. -/
private lemma opFun_add
    (h : IsDiffusionFamily κ)
    (H : ∀ (t : ℝ≥0) (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x : S, ∫ y, (y.1 t).elim 0 f ∂κ x = g x)
    (t : ℝ≥0) (f g : C₀(S, ℝ)) :
    opFun H t (f + g) = opFun H t f + opFun H t g := by
  have : IsMarkovKernel κ := h.isMarkovKernel
  ext x
  rw [ZeroAtInftyContinuousMap.add_apply, opFun_spec, opFun_spec, opFun_spec]
  have h1 : ∀ y : FellerPath S,
      (f + g).toOnePoint (y.1 t) = f.toOnePoint (y.1 t) + g.toOnePoint (y.1 t) := by
    intro y
    rw [ZeroAtInftyContinuousMap.toOnePoint_add]
    rfl
  rw [integral_congr_ae (ae_of_all _ h1),
    integral_add (integrable_toOnePoint_eval t f x) (integrable_toOnePoint_eval t g x)]

omit [BorelSpace (OnePoint S)] in
/-- The chosen operators are homogeneous in the function argument. -/
private lemma opFun_smul
    (H : ∀ (t : ℝ≥0) (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x : S, ∫ y, (y.1 t).elim 0 f ∂κ x = g x)
    (t : ℝ≥0) (c : ℝ) (f : C₀(S, ℝ)) :
    opFun H t (c • f) = c • opFun H t f := by
  ext x
  rw [ZeroAtInftyContinuousMap.smul_apply, opFun_spec, opFun_spec]
  have h1 : ∀ y : FellerPath S, (c • f).toOnePoint (y.1 t) = c * f.toOnePoint (y.1 t) := by
    intro y
    rw [ZeroAtInftyContinuousMap.toOnePoint_smul]
    rfl
  rw [integral_congr_ae (ae_of_all _ h1), integral_const_mul, smul_eq_mul]

/-- The chosen operators are contractions for the sup norm. -/
private lemma norm_opFun_le
    (h : IsDiffusionFamily κ)
    (H : ∀ (t : ℝ≥0) (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x : S, ∫ y, (y.1 t).elim 0 f ∂κ x = g x)
    (t : ℝ≥0) (f : C₀(S, ℝ)) :
    ‖opFun H t f‖ ≤ ‖f‖ := by
  have : IsMarkovKernel κ := h.isMarkovKernel
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  rw [BoundedContinuousFunction.norm_le (norm_nonneg f)]
  intro x
  change ‖opFun H t f x‖ ≤ ‖f‖
  rw [opFun_spec]
  calc ‖∫ y : FellerPath S, f.toOnePoint (y.1 t) ∂κ x‖
      ≤ ∫ y : FellerPath S, ‖f.toOnePoint (y.1 t)‖ ∂κ x := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : FellerPath S, ‖f‖ ∂κ x :=
        integral_mono (integrable_toOnePoint_eval t f x).norm (integrable_const _)
          (fun y => norm_toOnePoint_le f (y.1 t))
    _ = ‖f‖ := by
        rw [integral_const, probReal_univ, one_smul]

/-- The chosen operators as linear maps on `C₀(S, ℝ)`. -/
private noncomputable def opLin
    (h : IsDiffusionFamily κ)
    (H : ∀ (t : ℝ≥0) (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x : S, ∫ y, (y.1 t).elim 0 f ∂κ x = g x)
    (t : ℝ≥0) : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ) where
  toFun := opFun H t
  map_add' := opFun_add h H t
  map_smul' := opFun_smul H t

/-- The chosen operators as continuous linear maps on `C₀(S, ℝ)`. -/
private noncomputable def op
    (h : IsDiffusionFamily κ)
    (H : ∀ (t : ℝ≥0) (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x : S, ∫ y, (y.1 t).elim 0 f ∂κ x = g x)
    (t : ℝ≥0) : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ) :=
  (opLin h H t).mkContinuous 1 (fun f => by
    rw [one_mul]
    exact norm_opFun_le h H t f)

/-- The continuous linear operator acts through the chosen functions. -/
private lemma op_apply
    (h : IsDiffusionFamily κ)
    (H : ∀ (t : ℝ≥0) (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x : S, ∫ y, (y.1 t).elim 0 f ∂κ x = g x)
    (t : ℝ≥0) (f : C₀(S, ℝ)) :
    op h H t f = opFun H t f :=
  LinearMap.mkContinuous_apply _ _ _ f

/-- The chosen operators have operator norm at most one. -/
private lemma norm_op_le_one
    (h : IsDiffusionFamily κ)
    (H : ∀ (t : ℝ≥0) (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x : S, ∫ y, (y.1 t).elim 0 f ∂κ x = g x)
    (t : ℝ≥0) :
    ‖op h H t‖ ≤ 1 := by
  unfold op
  refine LinearMap.mkContinuous_norm_le (opLin h H t) zero_le_one fun f => ?_
  show ‖opFun H t f‖ ≤ 1 * ‖f‖
  rw [one_mul]
  exact norm_opFun_le h H t f

/-- At time `0`, the chosen operators are the identity. -/
private lemma op_zero
    (h : IsDiffusionFamily κ)
    (H : ∀ (t : ℝ≥0) (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x : S, ∫ y, (y.1 t).elim 0 f ∂κ x = g x)
    (f : C₀(S, ℝ)) :
    op h H 0 f = f := by
  have : IsMarkovKernel κ := h.isMarkovKernel
  rw [op_apply]
  ext x
  rw [opFun_spec]
  have hconst : ∀ᵐ y ∂κ x, f.toOnePoint (y.1 0) = f x := by
    filter_upwards [h.eval_zero (x : OnePoint S)] with y hy
    rw [hy, ZeroAtInftyContinuousMap.toOnePoint_coe]
  rw [integral_congr_ae hconst, integral_const, probReal_univ, one_smul]

/-- The chosen operators form a semigroup. -/
private lemma op_add
    (h : IsDiffusionFamily κ)
    (H : ∀ (t : ℝ≥0) (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x : S, ∫ y, (y.1 t).elim 0 f ∂κ x = g x)
    (s t : ℝ≥0) (f : C₀(S, ℝ)) :
    op h H (s + t) f = op h H s (op h H t f) := by
  have : IsMarkovKernel κ := h.isMarkovKernel
  rw [op_apply, op_apply, op_apply]
  ext x
  rw [opFun_spec, opFun_spec]
  have hμ : Kernel.IsTransitionSemigroup (evalKernel κ) :=
    IsDiffusionFamily_isTransitionSemigroup h
  have hadd : evalKernel κ (s + t) = evalKernel κ t ∘ₖ evalKernel κ s := hμ.add s t
  have hMt : IsMarkovKernel (evalKernel κ t) := hμ.isMarkovKernel t
  have hMs : IsMarkovKernel (evalKernel κ s) := hμ.isMarkovKernel s
  calc ∫ y : FellerPath S, f.toOnePoint (y.1 (s + t)) ∂κ x
      = ∫ z : OnePoint S, f.toOnePoint z ∂(evalKernel κ (s + t)) x :=
        integral_toOnePoint_eval (s + t) f x
    _ = ∫ z : OnePoint S, f.toOnePoint z ∂((evalKernel κ t ∘ₖ evalKernel κ s) x) := by
        rw [hadd]
    _ = ∫ z : OnePoint S, ∫ w : OnePoint S, f.toOnePoint w ∂(evalKernel κ t) z ∂(evalKernel κ s) x := by
        refine Kernel.integral_comp (f := f.toOnePoint) ?_
        exact Integrable.of_bound f.toOnePoint.continuous.measurable.aestronglyMeasurable
          ‖f.toOnePoint‖ (ae_of_all _ f.toOnePoint.norm_coe_le_norm)
    _ = ∫ z : OnePoint S, (opFun H t f).toOnePoint z ∂(evalKernel κ s) x := by
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        exact ((opFun_toOnePoint h H t f z).trans (integral_toOnePoint_eval t f z)).symm
    _ = ∫ y : FellerPath S, (opFun H t f).toOnePoint (y.1 s) ∂κ x :=
        (integral_toOnePoint_eval s (opFun H t f) x).symm

/-- The chosen operators satisfy the pointwise continuity at time `0`. -/
private lemma op_tendsto_zero
    (h : IsDiffusionFamily κ)
    (H : ∀ (t : ℝ≥0) (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x : S, ∫ y, (y.1 t).elim 0 f ∂κ x = g x)
    (f : C₀(S, ℝ)) (x : S) :
    Tendsto (fun t : ℝ≥0 ↦ op h H t f x) (𝓝 0) (𝓝 (f x)) := by
  have : IsMarkovKernel κ := h.isMarkovKernel
  have hspec : ∀ t : ℝ≥0, op h H t f x = ∫ y : FellerPath S, f.toOnePoint (y.1 t) ∂κ x := by
    intro t; rw [op_apply, opFun_spec]
  simp_rw [hspec]
  have hD := h.isDiffusion (Measure.dirac (x : OnePoint S)) inferInstance
  rw [Measure.dirac_bind (Kernel.measurable κ) x] at hD
  have hcont : ∀ᵐ y ∂κ x, Continuous fun t : ℝ≥0 => f.toOnePoint (y.1 t) :=
    hD.continuous.mono fun y hy => f.toOnePoint.continuous.comp hy
  have h0 : f x = ∫ y : FellerPath S, f.toOnePoint (y.1 0) ∂κ x := by
    have hae : ∀ᵐ y ∂κ x, f.toOnePoint (y.1 0) = f x := by
      filter_upwards [h.eval_zero (x : OnePoint S)] with y hy
      rw [hy, ZeroAtInftyContinuousMap.toOnePoint_coe]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (l := 𝓝 0)
    (F := fun (t : ℝ≥0) (y : FellerPath S) => f.toOnePoint (y.1 t))
    (f := fun y : FellerPath S => f.toOnePoint (y.1 0))
    (bound := fun _ : FellerPath S => ‖f‖) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t =>
      (f.toOnePoint.continuous.measurable.comp
        (Kallenberg.Internal.Feller.measurable_fellerPath_eval t)).aestronglyMeasurable
  · exact Eventually.of_forall fun t => ae_of_all _ fun y => norm_toOnePoint_le f (y.1 t)
  · exact integrable_const _
  · refine hcont.mono fun y hy => ?_
    exact hy.tendsto 0

/-- The chosen operators form a Feller semigroup. -/
private theorem op_isFellerSemigroup
    (h : IsDiffusionFamily κ)
    (H : ∀ (t : ℝ≥0) (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x : S, ∫ y, (y.1 t).elim 0 f ∂κ x = g x) :
    IsFellerSemigroup (op h H) where
  zero := by
    refine ContinuousLinearMap.ext fun f => ?_
    exact op_zero h H f
  add := by
    intro s t
    refine ContinuousLinearMap.ext fun f => ?_
    exact op_add h H s t f
  nonneg := by
    intro t f hf x
    rw [op_apply, opFun_spec]
    refine integral_nonneg ?_
    intro y
    change (0 : ℝ) ≤ f.toOnePoint (y.1 t)
    cases hyt : y.1 t with
    | infty => rw [ZeroAtInftyContinuousMap.toOnePoint_infty]
    | coe z =>
        rw [ZeroAtInftyContinuousMap.toOnePoint_coe]
        exact hf z
  norm_le_one := fun t => norm_op_le_one h H t
  tendsto_zero := fun f x => op_tendsto_zero h H f x

omit [T2Space S] [BorelSpace (OnePoint S)] in
/-- From a path law, the time-`t` marginal of the starting law is the evaluation kernel. -/
private lemma map_eval_eq_of_isFellerFamily
    {μ : ℝ≥0 → Kernel (OnePoint S) (OnePoint S)}
    (hpath : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) ((κ x).map Subtype.val))
    (x : OnePoint S) (t : ℝ≥0) :
    (κ x).map (fun y : FellerPath S ↦ y.1 t) = μ t x := by
  have hk := (hpath x).hasTransitionKernels
  have hprob : IsProbabilityMeasure ((κ x).map Subtype.val) := (hpath x).isProbabilityMeasure
  have hM : IsMarkovKernel (μ (t - 0)) := hk.isMarkovKernel zero_le
  have h := (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict (Filtration.piLE.le 0)
    (hk.adapted 0) (measurable_pi_apply t) (μ (t - 0))).1 (hk.condProb zero_le)
    Set.univ MeasurableSet.univ
  have h0 : ((κ x).map Subtype.val).map (fun w : ℝ≥0 → OnePoint S ↦ w 0) = Measure.dirac x :=
    (hpath x).map_bot
  rw [Measure.restrict_univ, h0, Measure.dirac_bind (μ (t - 0)).measurable, tsub_zero,
    Measure.map_map (measurable_pi_apply t) measurable_subtype_coe] at h
  exact h

/-- The evaluation kernels represent the chosen Feller semigroup. -/
private theorem op_hasFellerKernels
    (h : IsDiffusionFamily κ)
    (H : ∀ (t : ℝ≥0) (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x : S, ∫ y, (y.1 t).elim 0 f ∂κ x = g x) :
    HasFellerKernels (op h H) (evalKernel κ) where
  isTransitionSemigroup := IsDiffusionFamily_isTransitionSemigroup h
  apply_eq := by
    intro t f x
    have : IsMarkovKernel κ := h.isMarkovKernel
    rw [op_apply, opFun_spec]
    exact integral_toOnePoint_eval t f (x : OnePoint S)
  absorbing_infty := by
    intro t
    rw [evalKernel_apply]
    exact map_eval_infty h t

/-- The chosen operators form a Feller family with the given diffusion laws. -/
private theorem op_isFellerFamily
    (h : IsDiffusionFamily κ)
    (H : ∀ (t : ℝ≥0) (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x : S, ∫ y, (y.1 t).elim 0 f ∂κ x = g x) :
    IsFellerFamily (op h H) κ where
  isFellerSemigroup := op_isFellerSemigroup h H
  exists_kernels := by
    refine ⟨evalKernel κ, op_hasFellerKernels h H, fun x => ?_⟩
    have : IsMarkovKernel κ := h.isMarkovKernel
    have hD := h.isDiffusion (Measure.dirac x) inferInstance
    rw [Measure.dirac_bind (Kernel.measurable κ) x] at hD
    have htr := DeterministicMarkov.transitions hD
    have hmap0 : (κ x).map (fun y : FellerPath S => y.1 ⊥) = Measure.dirac x := by
      have : IsProbabilityMeasure (κ x) := h.isMarkovKernel.isProbabilityMeasure x
      have hae : ∀ᵐ y ∂κ x, y.1 ⊥ = x := h.eval_zero x
      rw [Measure.map_congr hae, Measure.map_const, measure_univ, one_smul]
    have h1 := Kallenberg.Internal.Markov.isPathLaw_map htr
    rw [hmap0] at h1
    exact h1

/-- Check of `IsDiffusionFamily`: the diffusion is a Feller diffusion, in the sense of Chapter 17,
if and only if its transition operators preserve the continuous functions that vanish at infinity.
-/
theorem IsDiffusionFamily_exists_isFellerFamily_iff (h : IsDiffusionFamily κ) :
    (∃ T, IsFellerFamily T κ) ↔
      ∀ (t : ℝ≥0) (f : C₀(S, ℝ)), ∃ g : C₀(S, ℝ), ∀ x : S, ∫ y, (y.1 t).elim 0 f ∂κ x = g x := by
  constructor
  · rintro ⟨T, hT⟩
    obtain ⟨μ, hμ, hpath⟩ := hT.exists_kernels
    intro t f
    refine ⟨T t f, fun x => ?_⟩
    have hmap := map_eval_eq_of_isFellerFamily hpath (x : OnePoint S) t
    calc ∫ y : FellerPath S, (y.1 t).elim 0 f ∂κ x
        = ∫ y : FellerPath S, f.toOnePoint (y.1 t) ∂κ x := rfl
      _ = ∫ z : OnePoint S, f.toOnePoint z ∂((κ x).map (fun y : FellerPath S ↦ y.1 t)) :=
          (integral_map (Kallenberg.Internal.Feller.measurable_fellerPath_eval t).aemeasurable
            f.toOnePoint.continuous.measurable.aestronglyMeasurable).symm
      _ = ∫ z : OnePoint S, f.toOnePoint z ∂(μ t (x : OnePoint S)) := by rw [hmap]
      _ = T t f x := (hμ.apply_eq t f x).symm
  · intro H
    exact ⟨op h H, op_isFellerFamily h H⟩

end FellerCriterion

end Kallenberg.Internal.StochasticGeometry
