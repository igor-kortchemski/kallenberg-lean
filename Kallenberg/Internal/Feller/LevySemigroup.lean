/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.LevyProcess
public import Kallenberg.Internal.Feller.ZeroAtInfty
public import Kallenberg.Internal.Feller.LevyProcessChecks
public import Kallenberg.Internal.Markov.Groups
public import Kallenberg.Internal.Brownian.FutureIncrements
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! # Auxiliary results ([kallenberg2021], 17.10 (i): the Feller semigroup of a Lévy process)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Levy`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.Feller

variable {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- The kernel of translations of a measure by addition on an additive measurable space. -/
private noncomputable def translateKernel {E : Type*} [Add E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (ν : Measure E) : Kernel E E :=
  (Kernel.id ×ₖ Kernel.const E ν).map fun p : E × E ↦ p.1 + p.2

/-- The value at `x` of the kernel of translations of `ν` is the image of `ν` by `y ↦ x + y`. -/
private lemma translateKernel_apply {E : Type*} [Add E] [MeasurableSpace E] [MeasurableAdd₂ E]
    (ν : Measure E) [SFinite ν] (x : E) :
    translateKernel ν x = ν.map fun y ↦ x + y := by
  rw [translateKernel, Kernel.map_apply _ measurable_add, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map measurable_add measurable_prodMk_left]
  rfl

/-- The kernel of translations of a probability measure is a probability kernel. -/
private lemma isMarkovKernel_translateKernel {E : Type*} [Add E] [MeasurableSpace E]
    [MeasurableAdd₂ E] (ν : Measure E) [IsProbabilityMeasure ν] :
    IsMarkovKernel (translateKernel ν) :=
  Kernel.IsMarkovKernel.map _ measurable_add

/-- If `U` is `𝓖`-measurable and `V` is independent of `𝓖`, the translations of the law of `V` give
the conditional probabilities of `U + V` given `𝓖`. -/
private theorem condProb_add_of_indep {Ω E : Type*} [Add E] [MeasurableSpace E] [MeasurableAdd₂ E]
    {𝓖 m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (h𝓖 : 𝓖 ≤ m) {U V : Ω → E}
    (hU : Measurable[𝓖] U) (hV : Measurable V)
    (h : Indep (MeasurableSpace.comap V inferInstance) 𝓖 P) (κ : Kernel E E) [IsMarkovKernel κ]
    (hκ : ∀ z, κ z = (P.map V).map (z + ·)) {B : Set E} (hB : MeasurableSet B) :
    P⟦(fun ω ↦ U ω + V ω) ⁻¹' B | 𝓖⟧ =ᵐ[P] fun ω ↦ (κ (U ω)).real B := by
  have hUm : Measurable U := hU.mono h𝓖 le_rfl
  refine (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict h𝓖 hU (hUm.add hV) κ).2
    (fun A hA ↦ Measure.ext fun B hB ↦ ?_) hB
  have hprod : ((P.restrict A).map U).prod (P.map V) = (P.restrict A).map fun ω ↦ (U ω, V ω) := by
    refine Measure.prod_eq fun a b ha hb ↦ ?_
    rw [Measure.map_apply (hUm.prodMk hV) (ha.prod hb), Measure.map_apply hUm ha,
      Measure.map_apply hV hb, Measure.restrict_apply ((hUm.prodMk hV) (ha.prod hb)),
      Measure.restrict_apply (hUm ha), mul_comm,
      ← (Indep_iff _ _ _).1 h _ _ ⟨b, hb, rfl⟩ (MeasurableSet.inter (hU ha) hA)]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  have hS : MeasurableSet ((fun p : E × E ↦ p.1 + p.2) ⁻¹' B) := measurable_add hB
  have h1 := congrArg (fun ν : Measure (E × E) ↦ ν ((fun p : E × E ↦ p.1 + p.2) ⁻¹' B)) hprod
  simp only [Measure.prod_apply hS, Measure.map_apply (hUm.prodMk hV) hS] at h1
  rw [Measure.bind_apply hB κ.aemeasurable, Measure.map_apply (hUm.add hV) hB]
  refine h1.symm.trans (lintegral_congr fun z ↦ ?_)
  rw [hκ, Measure.map_apply (measurable_const_add z) hB]
  rfl

/-- [kallenberg2021], before Theorem 17.10: a Lévy process `X` in `ℝᵈ` is a Markov process for its
induced filtration, not completed. Its transition kernels `μ_t(x, ·)`, the laws of `x + X_t`, form a
transition semigroup, and the transition operators are `T_t f (x) = E f(x + X_t)`. -/
theorem IsLevyProcess_exists_transitionKernels (hX : IsLevyProcess X P)
    (hXm : ∀ t, Measurable (X t)) :
    ∃ μ : ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)),
      Kernel.IsTransitionSemigroup μ ∧
      (∀ t x, μ t x = P.map fun ω ↦ x + X t ω) ∧
      HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ μ (t - s)) P ∧
      ∀ t (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) x,
        (μ t).transitionOp f x = ∫ ω, f (x + X t ω) ∂P := by
  have hP : IsProbabilityMeasure P :=
    (IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).1
  let μ : ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    fun t ↦ translateKernel (P.map (X t))
  have hμ_apply : ∀ t x, μ t x = P.map fun ω ↦ x + X t ω := by
    intro t x
    dsimp only [μ]
    rw [translateKernel_apply, Measure.map_map (measurable_const_add x) (hXm t)]
    rfl
  have hzero_law : P.map (X 0) = Measure.dirac 0 := by
    rw [Measure.map_congr hX.zero, Measure.map_const, measure_univ, one_smul]
  have hmap_const_add : ∀ (s : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      μ s x = (P.map (X s)).map (fun y ↦ x + y) := by
    intro s x
    rw [hμ_apply s x, Measure.map_map (measurable_const_add x) (hXm s)]
    rfl
  have hcomp : ∀ (s t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
      (μ t ∘ₖ μ s) x = (μ s x).conv (P.map (X t)) := by
    intro s t x
    refine Measure.ext fun B hB ↦ ?_
    rw [Kernel.comp_apply, Measure.bind_apply hB (μ t).aemeasurable, Measure.conv,
      Measure.map_apply measurable_add hB, Measure.prod_apply (measurable_add hB)]
    refine lintegral_congr fun y ↦ ?_
    rw [hμ_apply t y]
    change (Measure.map ((fun z ↦ y + z) ∘ X t) P) B =
      (Measure.map (X t) P) ((fun z ↦ y + z) ⁻¹' B)
    rw [← Measure.map_map (measurable_const_add y) (hXm t),
      Measure.map_apply (measurable_const_add y) hB]
  have hμsem : Kernel.IsTransitionSemigroup μ := by
    refine ⟨fun t ↦ isMarkovKernel_translateKernel (P.map (X t)), ?_, fun s t ↦ ?_⟩
    · refine Kernel.ext fun x ↦ ?_
      dsimp only [μ]
      rw [translateKernel_apply, hzero_law, Measure.map_dirac' (measurable_const_add x) 0,
        add_zero]
      rfl
    · refine Kernel.ext fun x ↦ Measure.ext fun B hB ↦ ?_
      rw [hcomp s t x, hmap_const_add s x]
      have hstat : μ (s + t) x = (P.map (X (s + t))).map (fun y ↦ x + y) :=
        hmap_const_add (s + t) x
      rw [hstat, ← Measure.dirac_conv x (P.map (X (s + t))),
        IsLevyProcess.map_add_eq_conv hX s t, ← Measure.conv_assoc]
      rw [Measure.dirac_conv x (P.map (X s))]
  have hIndepFuture : HasIndepFutureIncrements X (Filtration.induced X hXm) P :=
    Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced_of_hasIndepIncrements hXm hX.zero
      hX.hasIndepIncrements
  obtain ⟨had, hind⟩ := Kallenberg.Internal.Brownian.hasIndepFutureIncrements_iff_forall_le.1 hIndepFuture
  have hStoch : ∀ s t : ℝ≥0, s ≤ t → P.map (fun ω ↦ X t ω - X s ω) = P.map (X (t - s)) := by
    intro s t hst
    have h := hX.hasStationaryIncrements s 0 (t - s)
    have hleft : (fun ω ↦ X (s + (t - s)) ω - X s ω) = fun ω ↦ X t ω - X s ω := by
      funext ω
      rw [add_tsub_cancel_of_le hst]
    have hright : (fun ω ↦ X (0 + (t - s)) ω - X 0 ω) =ᵐ[P] X (t - s) := by
      filter_upwards [hX.zero] with ω hω
      simp [hω]
    rw [← hleft, h.map_eq, Measure.map_congr hright]
  have hker : HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ μ (t - s)) P := by
    refine ⟨had, fun s t _ ↦ isMarkovKernel_translateKernel (P.map (X (t - s))), ?_⟩
    intro s t hst B hB
    have hV : Measurable (fun ω ↦ X t ω - X s ω) := (hXm t).sub (hXm s)
    have hmarkov : IsMarkovKernel (μ (t - s)) :=
      isMarkovKernel_translateKernel (P.map (X (t - s)))
    have hκ : ∀ z, μ (t - s) z = (P.map fun ω ↦ X t ω - X s ω).map (z + ·) := by
      intro z
      rw [hμ_apply (t - s) z, hStoch s t hst,
        Measure.map_map (measurable_const_add z) (hXm (t - s))]
      rfl
    have hsum : (fun ω ↦ X s ω + (X t ω - X s ω)) = X t := by
      funext ω
      exact add_sub_cancel _ _
    simpa [hsum] using condProb_add_of_indep ((Filtration.induced X hXm).le s) (had s) hV
      (hind s t hst) (μ (t - s)) hκ hB
  refine ⟨μ, hμsem, hμ_apply, hker, ?_⟩
  intro t f x
  rw [Kernel.transitionOp, hμ_apply t x]
  exact integral_map (φ := fun ω ↦ x + X t ω)
    ((measurable_const_add x).comp (hXm t)).aemeasurable f.continuous.aestronglyMeasurable

/-! ### The transition operators `T_t f (x) = E f(x + X_t)` on `C₀(ℝᵈ)` -/

/-- Translates of a function in `C₀(ℝᵈ)` are integrable against any finite measure. -/
private lemma integrable_translate_C0 (f : C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ] :
    Integrable (fun y ↦ f (x + y)) μ := by
  refine Integrable.of_bound
    ((f.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable) ‖f‖ ?_
  exact ae_of_all _ fun y => norm_apply_le_norm_zeroAtInfty f (x + y)

/-- Translates of a function in `C₀(ℝᵈ)` composed with `X t` are integrable. -/
private lemma integrable_translate_X [IsProbabilityMeasure P]
    (hAe : ∀ t, AEMeasurable (X t) P) (t : ℝ≥0) (f : C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) : Integrable (fun ω ↦ f (x + X t ω)) P := by
  refine Integrable.of_bound ?_ ‖f‖ ?_
  · have hmeas : AEMeasurable (fun ω ↦ x + X t ω) P :=
      (measurable_const_add x).comp_aemeasurable (hAe t)
    have hcomp : AEMeasurable (fun ω ↦ f (x + X t ω)) P :=
      (f.continuous.measurable.comp_aemeasurable hmeas)
    exact hcomp.aestronglyMeasurable
  · exact ae_of_all _ fun ω => norm_apply_le_norm_zeroAtInfty f (x + X t ω)

/-- The linear map `f ↦ (x ↦ E f(x + X_t))`, with values in `C₀(ℝᵈ)`. -/
private noncomputable def translateIntegralLinearMap [IsProbabilityMeasure P]
    (hAe : ∀ t, AEMeasurable (X t) P) (t : ℝ≥0) :
    C₀(EuclideanSpace ℝ (Fin d), ℝ) →ₗ[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ) where
  toFun f :=
    { toFun := fun x => ∫ ω, f (x + X t ω) ∂P
      continuous_toFun := by
        refine continuous_of_dominated (bound := fun _ : Ω => ‖f‖) ?_ ?_ (integrable_const _) ?_
        · intro x
          exact (integrable_translate_X hAe t f x).aestronglyMeasurable
        · intro x
          exact ae_of_all _ fun ω => norm_apply_le_norm_zeroAtInfty f (x + X t ω)
        · exact ae_of_all _ fun ω =>
            f.continuous.comp (continuous_id.add continuous_const)
      zero_at_infty' := by
        have hcg := isCountablyGenerated_cocompact (EuclideanSpace ℝ (Fin d))
        simpa using tendsto_integral_filter_of_dominated_convergence (μ := P) (l := cocompact _)
          (F := fun x ω => f (x + X t ω)) (f := fun _ => (0 : ℝ)) (bound := fun _ => ‖f‖)
          (Eventually.of_forall fun x => (integrable_translate_X hAe t f x).aestronglyMeasurable)
          (Eventually.of_forall fun x =>
            ae_of_all _ fun ω => norm_apply_le_norm_zeroAtInfty f (x + X t ω))
          (integrable_const _)
          (ae_of_all _ fun ω => (zero_at_infty f).comp (tendsto_add_right_cocompact (X t ω))) }
  map_add' f g := by
    ext x
    change (∫ ω, (f + g) (x + X t ω) ∂P) =
      (∫ ω, f (x + X t ω) ∂P) + ∫ ω, g (x + X t ω) ∂P
    simp_rw [ZeroAtInftyContinuousMap.add_apply]
    exact integral_add (integrable_translate_X hAe t f x) (integrable_translate_X hAe t g x)
  map_smul' c f := by
    ext x
    change (∫ ω, (c • f) (x + X t ω) ∂P) = c • ∫ ω, f (x + X t ω) ∂P
    simp_rw [ZeroAtInftyContinuousMap.smul_apply]
    exact integral_smul c (fun ω => f (x + X t ω))

/-- Norm bound for the linear map `f ↦ (x ↦ E f(x + X_t))`. -/
private lemma translateIntegralLinearMap_bound [IsProbabilityMeasure P]
    (hAe : ∀ t, AEMeasurable (X t) P) (t : ℝ≥0)
    (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) :
    ‖translateIntegralLinearMap hAe t f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm,
    BoundedContinuousFunction.norm_le (norm_nonneg f)]
  intro x
  change ‖∫ ω, f (x + X t ω) ∂P‖ ≤ ‖f‖
  calc ‖∫ ω, f (x + X t ω) ∂P‖
      ≤ ∫ ω, ‖f (x + X t ω)‖ ∂P := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : Ω, ‖f‖ ∂P :=
        integral_mono_ae (integrable_translate_X hAe t f x).norm (integrable_const ‖f‖)
          (ae_of_all _ fun ω => norm_apply_le_norm_zeroAtInfty f (x + X t ω))
    _ = ‖f‖ := by simp

/-- The transition operator `T_t` as a continuous linear map on `C₀(ℝᵈ)`. -/
private noncomputable def translateIntegralOp [IsProbabilityMeasure P]
    (hAe : ∀ t, AEMeasurable (X t) P) (t : ℝ≥0) :
    C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ) :=
  LinearMap.mkContinuous (translateIntegralLinearMap hAe t) 1
    (translateIntegralLinearMap_bound hAe t)

/-- Pointwise formula for the transition operator. -/
private lemma translateIntegralOp_apply [IsProbabilityMeasure P]
    (hAe : ∀ t, AEMeasurable (X t) P) (t : ℝ≥0) (f : C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    translateIntegralOp hAe t f x = ∫ ω, f (x + X t ω) ∂P := rfl

/-- At time `0`, the transition operator is the identity. -/
private lemma translateIntegralOp_zero [IsProbabilityMeasure P]
    (hX : IsLevyProcess X P) (hAe : ∀ t, AEMeasurable (X t) P) :
    translateIntegralOp hAe 0 = ContinuousLinearMap.id ℝ C₀(EuclideanSpace ℝ (Fin d), ℝ) := by
  refine ContinuousLinearMap.ext fun f => ?_
  refine ZeroAtInftyContinuousMap.ext fun x => ?_
  rw [translateIntegralOp_apply, ContinuousLinearMap.id_apply]
  have hcongr : (fun ω => f (x + X 0 ω)) =ᵐ[P] fun _ => f x := by
    filter_upwards [hX.zero] with ω hω
    simp [hω]
  rw [integral_congr_ae hcongr, integral_const, probReal_univ, one_smul]

/-- The semigroup property of the transition operators, by the convolution identity and Fubini. -/
private lemma translateIntegralOp_add [IsProbabilityMeasure P]
    (hX : IsLevyProcess X P) (hAe : ∀ t, AEMeasurable (X t) P) (s t : ℝ≥0) :
    translateIntegralOp hAe (s + t) =
      (translateIntegralOp hAe s).comp (translateIntegralOp hAe t) := by
  refine ContinuousLinearMap.ext fun f => ?_
  refine ZeroAtInftyContinuousMap.ext fun x => ?_
  simp only [ContinuousLinearMap.comp_apply]
  simp_rw [translateIntegralOp_apply]
  have hstep1 : ∫ ω, f (x + X (s + t) ω) ∂P =
      ∫ y, f (x + y) ∂(P.map (X (s + t))) := by
    exact (integral_map (hAe (s + t)) (f.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable).symm
  rw [hstep1, IsLevyProcess.map_add_eq_conv hX s t]
  have hint_conv : Integrable (fun y => f (x + y))
      ((P.map (X s)).conv (P.map (X t))) :=
    integrable_translate_C0 f x
  rw [integral_conv hint_conv]
  have hstep2 : ∫ z, ∫ y, f (x + (z + y)) ∂(P.map (X t)) ∂(P.map (X s)) =
      ∫ z, ∫ y, f ((x + z) + y) ∂(P.map (X t)) ∂(P.map (X s)) := by
    exact integral_congr_ae (ae_of_all _ fun z =>
      integral_congr_ae (ae_of_all _ fun y => by simp [add_assoc]))
  rw [hstep2]
  have hstep3 : ∫ z, ∫ y, f ((x + z) + y) ∂(P.map (X t)) ∂(P.map (X s)) =
      ∫ z, (∫ ω, f ((x + z) + X t ω) ∂P) ∂(P.map (X s)) := by
    exact integral_congr_ae (ae_of_all _ fun z =>
      (integral_map (hAe t) (f.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable))
  rw [hstep3]
  have hstep4 : ∫ z, (∫ ω, f ((x + z) + X t ω) ∂P) ∂(P.map (X s)) =
      ∫ ω, (∫ ω', f ((x + X s ω) + X t ω') ∂P) ∂P := by
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin d) =>
        (translateIntegralLinearMap hAe t f) (x + z) :=
      (translateIntegralLinearMap hAe t f).continuous.comp
        ((continuous_const (y := x)).add continuous_id)
    exact integral_map (hAe s) hcont.aestronglyMeasurable
  rw [hstep4]

/-- Positivity of the transition operator. -/
private lemma translateIntegralOp_nonneg [IsProbabilityMeasure P]
    (hAe : ∀ t, AEMeasurable (X t) P) (t : ℝ≥0) (f : C₀(EuclideanSpace ℝ (Fin d), ℝ))
    (hf : ∀ x, 0 ≤ f x) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ translateIntegralOp hAe t f x := by
  rw [translateIntegralOp_apply]
  exact integral_nonneg fun ω => hf (x + X t ω)

/-- Norm bound for the transition operator. -/
private lemma translateIntegralOp_norm_le_one [IsProbabilityMeasure P]
    (hAe : ∀ t, AEMeasurable (X t) P) (t : ℝ≥0) :
    ‖translateIntegralOp hAe t‖ ≤ 1 := by
  unfold translateIntegralOp
  exact LinearMap.mkContinuous_norm_le (translateIntegralLinearMap hAe t) zero_le_one
    (translateIntegralLinearMap_bound hAe t)

/-- Continuity at `0`: if `X t → 0` in probability, then `T_t f (x) → f (x)`. -/
private lemma translateIntegralOp_tendsto_zero [IsProbabilityMeasure P]
    (hX : IsLevyProcess X P) (hAe : ∀ t, AEMeasurable (X t) P)
    (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun t : ℝ≥0 => translateIntegralOp hAe t f x) (𝓝 0) (𝓝 (f x)) := by
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  have htim0 : TendstoInMeasure P X (𝓝 0) (X 0) := hX.tendstoInMeasure 0
  have htim_ns : TendstoInMeasure P (fun n => X (ns n)) atTop (X 0) := htim0.comp hns
  have htim_ns0 : TendstoInMeasure P (fun n => X (ns n)) atTop (fun _ => (0 : EuclideanSpace ℝ (Fin d))) :=
    htim_ns.congr_right hX.zero
  obtain ⟨ms, _, hms_ae⟩ := TendstoInMeasure.exists_seq_tendsto_ae' htim_ns0
  refine ⟨ms, ?_⟩
  have hseq : (fun n => translateIntegralOp hAe (ns (ms n)) f x) =
      fun n => ∫ ω, f (x + X (ns (ms n)) ω) ∂P := by
    funext n
    exact translateIntegralOp_apply hAe (ns (ms n)) f x
  rw [hseq]
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => f (x + X (ns (ms n)) ω)) atTop (𝓝 (f x)) := by
    filter_upwards [hms_ae] with ω hω
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) => f (x + y) :=
      f.continuous.comp (continuous_const.add continuous_id)
    have := (hcont.tendsto (0 : EuclideanSpace ℝ (Fin d))).comp hω
    simpa [Function.comp_def, add_zero] using this
  have hmain := tendsto_integral_of_dominated_convergence (μ := P)
    (bound := fun _ : Ω => ‖f‖)
    (F := fun n ω => f (x + X (ns (ms n)) ω))
    (f := fun _ => f x)
    (fun n => by
      have hmeas : AEMeasurable (fun ω ↦ x + X (ns (ms n)) ω) P :=
        (measurable_const_add x).comp_aemeasurable (hAe (ns (ms n)))
      exact ((f.continuous.measurable.comp_aemeasurable hmeas)).aestronglyMeasurable)
    (integrable_const ‖f‖)
    (fun n => ae_of_all _ fun ω => norm_apply_le_norm_zeroAtInfty f (x + X (ns (ms n)) ω))
    hlim
  simpa [integral_const, probReal_univ] using hmain

/-- A radial `C₀` bump function equal to `1` on the ball of radius `n` and supported in the
ball of radius `n + 1`. -/
private noncomputable def radialBump (n : ℕ) : C₀(EuclideanSpace ℝ (Fin d), ℝ) where
  toFun y := min (1 : ℝ) (max 0 ((n : ℝ) + 1 - ‖y‖))
  continuous_toFun := continuous_const.min (continuous_const.max (continuous_const.sub continuous_norm))
  zero_at_infty' := by
    have hnorm : Tendsto (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖) (cocompact _) atTop := by
      simpa [dist_eq_norm] using
        tendsto_dist_left_cocompact_atTop (0 : EuclideanSpace ℝ (Fin d))
    have hev : ∀ᶠ y in cocompact (EuclideanSpace ℝ (Fin d)), (n : ℝ) + 1 ≤ ‖y‖ :=
      hnorm.eventually (eventually_ge_atTop ((n : ℝ) + 1))
    refine (tendsto_congr' ?_).2 tendsto_const_nhds
    filter_upwards [hev] with y hy
    have hle : (n : ℝ) + 1 - ‖y‖ ≤ 0 := sub_nonpos.mpr hy
    simp [max_eq_left hle]

/-- The radial bump functions are nonnegative. -/
private lemma radialBump_nonneg (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ radialBump n y :=
  le_min zero_le_one (le_max_left _ _)

/-- The radial bump functions are bounded by `1`. -/
private lemma radialBump_le_one (n : ℕ) (y : EuclideanSpace ℝ (Fin d)) : radialBump n y ≤ 1 :=
  min_le_left _ _

/-- The radial bump functions converge pointwise to `1`. -/
private lemma radialBump_tendsto_one (y : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ => radialBump n y) atTop (𝓝 1) := by
  have hge : ∀ᶠ n : ℕ in atTop, ‖y‖ ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖y‖)
  refine (tendsto_congr' ?_).2 tendsto_const_nhds
  filter_upwards [hge] with n hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 - ‖y‖ := by linarith
  have hmax : max (0 : ℝ) ((n : ℝ) + 1 - ‖y‖) = (n : ℝ) + 1 - ‖y‖ := by
    exact max_eq_right (by linarith)
  have hmin : min (1 : ℝ) ((n : ℝ) + 1 - ‖y‖) = 1 := min_eq_left h1
  change min (1 : ℝ) (max 0 ((n : ℝ) + 1 - ‖y‖)) = 1
  rw [hmax, hmin]

/-- [kallenberg2021], Theorem 17.10 (i): the transition operators `T_t f (x) = E f(x + X_t)` of a
Lévy process `X` in `ℝᵈ` map `C₀(ℝᵈ)` into itself, and they form a Feller semigroup. It is
conservative. -/
theorem IsLevyProcess_exists_isFellerSemigroup (hX : IsLevyProcess X P) :
    ∃ U : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ),
      (∀ t f x, U t f x = ∫ ω, f (x + X t ω) ∂P) ∧ IsFellerSemigroup U ∧
        IsConservativeSemigroup U := by
  have hP : IsProbabilityMeasure P :=
    (IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).1
  have hAe : ∀ t, AEMeasurable (X t) P :=
    (IsLevyProcess_isProbabilityMeasure_and_aemeasurable hX).2
  refine ⟨fun t => translateIntegralOp hAe t, fun t f x => translateIntegralOp_apply hAe t f x, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact translateIntegralOp_zero hX hAe
    · intro s t
      exact translateIntegralOp_add hX hAe s t
    · intro t f hf x
      exact translateIntegralOp_nonneg hAe t f hf x
    · intro t
      exact translateIntegralOp_norm_le_one hAe t
    · intro f x
      exact translateIntegralOp_tendsto_zero hX hAe f x
  · intro t x
    refine ⟨?_, ?_⟩
    · rintro r ⟨f, hf, rfl⟩
      rw [translateIntegralOp_apply]
      calc ∫ ω, f (x + X t ω) ∂P
          ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
            integral_mono_ae (integrable_translate_X hAe t f x) (integrable_const (1 : ℝ))
              (ae_of_all _ fun ω => hf (x + X t ω))
        _ = 1 := by simp
    · intro b hb
      have hlim_bump : Tendsto (fun n : ℕ => (fun t => translateIntegralOp hAe t) t (radialBump n) x)
          atTop (𝓝 1) := by
        have hlim_bump' : Tendsto (fun n : ℕ => translateIntegralOp hAe t (radialBump n) x)
            atTop (𝓝 1) := by
          simp_rw [translateIntegralOp_apply]
          have hlim_ae : ∀ᵐ ω ∂P,
              Tendsto (fun n : ℕ => radialBump n (x + X t ω)) atTop (𝓝 1) :=
            ae_of_all _ fun ω => radialBump_tendsto_one (x + X t ω)
          have hmain := tendsto_integral_of_dominated_convergence (μ := P)
            (bound := fun _ : Ω => (1 : ℝ))
            (F := fun n ω => radialBump n (x + X t ω))
            (f := fun _ => (1 : ℝ))
            (fun n => (((radialBump n).continuous.measurable).comp_aemeasurable
              ((measurable_const_add x).comp_aemeasurable (hAe t))).aestronglyMeasurable)
            (integrable_const (1 : ℝ))
            (fun n => ae_of_all _ fun ω => by
              rw [Real.norm_eq_abs, abs_of_nonneg (radialBump_nonneg n _)]
              exact radialBump_le_one n _)
            hlim_ae
          simpa using hmain
        exact hlim_bump'
      have hb_le : ∀ n : ℕ, translateIntegralOp hAe t (radialBump n) x ≤ b := fun n =>
        hb (show translateIntegralOp hAe t (radialBump n) x ∈
          {r | ∃ f : C₀(EuclideanSpace ℝ (Fin d), ℝ), (∀ y, f y ≤ 1) ∧
            translateIntegralOp hAe t f x = r} from
          ⟨radialBump n, fun y => radialBump_le_one n y, rfl⟩)
      exact le_of_tendsto hlim_bump (Eventually.of_forall hb_le)

end Kallenberg.Internal.Feller
