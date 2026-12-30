/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Feller.BoundedMeasurable
public import Kallenberg.Internal.Feller.ExpSemigroup
public import Kallenberg.Internal.Feller.BoundedRateJumpProcesses
public import Kallenberg.JumpProcess.Poisson
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Auxiliary results ([kallenberg2021], 17.2: the semigroup of a pseudo-Poisson process)

Lemmas for the proofs of the statements of `Kallenberg.Feller.Semigroup`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Feller

section BoundedMeasurable

variable {S : Type*} [MeasurableSpace S]

private lemma integrable_of_boundedMeasurable (F : boundedMeasurable S)
    {ν : Measure S} [IsFiniteMeasure ν] :
    Integrable (fun y => F.1 y) ν :=
  Integrable.of_bound F.2.stronglyMeasurable.aestronglyMeasurable ‖F‖
    (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      exact abs_apply_le_norm F y)

private lemma boundedMeasurable_smul_apply (a : ℝ) (F : boundedMeasurable S) (y : S) :
    ((a • F : boundedMeasurable S).1 y) = a * F.1 y := by
  rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]

private lemma boundedMeasurable_sub_apply (F G : boundedMeasurable S) (y : S) :
    ((F - G : boundedMeasurable S).1 y) = F.1 y - G.1 y := by
  rw [Submodule.coe_sub, lp.coeFn_sub, Pi.sub_apply]

private noncomputable def evalAtPointCLM (x : S) : boundedMeasurable S →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun F => F.1 x
      map_add' := fun F G => by
        rw [Submodule.coe_add, lp.coeFn_add, Pi.add_apply]
      map_smul' := fun a F => by
        simp [lp.coeFn_smul] }
    1 (fun F => by
      rw [Real.norm_eq_abs]
      calc
        |F.1 x| ≤ ‖F‖ := abs_apply_le_norm F x
        _ = 1 * ‖F‖ := by rw [one_mul])

private lemma evalAtPointCLM_apply (x : S) (F : boundedMeasurable S) :
    evalAtPointCLM x F = F.1 x := rfl

end BoundedMeasurable

section KernelOperator

variable {S : Type*} [MeasurableSpace S]

/-- The transition operator of a Markov kernel preserves bounded measurable functions. -/
private lemma measurable_kernelTransitionOp (κ : Kernel S S)
    (F : boundedMeasurable S) :
    Measurable fun x => κ.transitionOp (fun y => F.1 y) x :=
  (F.2.stronglyMeasurable.integral_kernel).measurable

private lemma abs_kernelTransitionOp_le (κ : Kernel S S) [IsMarkovKernel κ]
    (F : boundedMeasurable S) (x : S) :
    |κ.transitionOp (fun y => F.1 y) x| ≤ ‖F‖ := by
  change |∫ y, F.1 y ∂κ x| ≤ ‖F‖
  have h := norm_integral_le_of_norm_le_const (μ := κ x) (f := fun y => F.1 y)
    (C := ‖F‖) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]
      exact abs_apply_le_norm F y)
  rw [probReal_univ, mul_one] at h
  simpa [Real.norm_eq_abs] using h

/-- The transition operator of a Markov kernel as a continuous linear map on bounded measurable
functions. -/
private noncomputable def kernelTransitionOpCLM (κ : Kernel S S) [IsMarkovKernel κ] :
    boundedMeasurable S →L[ℝ] boundedMeasurable S :=
  LinearMap.mkContinuous
    { toFun := fun F =>
        mkBoundedMeasurable (fun x => κ.transitionOp (fun y => F.1 y) x)
          (measurable_kernelTransitionOp κ F)
          ⟨‖F‖, fun x => abs_kernelTransitionOp_le κ F x⟩
      map_add' := fun F G => by
        apply Subtype.ext
        apply lp.ext
        funext x
        simp only [mkBoundedMeasurable_apply, Submodule.coe_add, lp.coeFn_add, Pi.add_apply]
        rw [Kernel.transitionOp, Kernel.transitionOp, Kernel.transitionOp]
        rw [integral_add (integrable_of_boundedMeasurable F) (integrable_of_boundedMeasurable G)]
      map_smul' := fun a F => by
        apply Subtype.ext
        apply lp.ext
        funext x
        simp only [mkBoundedMeasurable_apply, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply,
          smul_eq_mul]
        rw [Kernel.transitionOp, Kernel.transitionOp, integral_const_mul]
        simp }
    1 fun F => by
      have hnorm : ‖(mkBoundedMeasurable (fun x => κ.transitionOp (fun y => F.1 y) x)
          (measurable_kernelTransitionOp κ F)
          ⟨‖F‖, fun x => abs_kernelTransitionOp_le κ F x⟩).1‖ ≤ 1 * ‖F‖ := by
        apply lp.norm_le_of_forall_le (by positivity)
        intro x
        rw [Real.norm_eq_abs, mkBoundedMeasurable_apply]
        simpa using abs_kernelTransitionOp_le κ F x
      simpa using hnorm

private lemma kernelTransitionOpCLM_apply (κ : Kernel S S) [IsMarkovKernel κ]
    (F : boundedMeasurable S) (x : S) :
    ((kernelTransitionOpCLM κ) F).1 x = κ.transitionOp (fun y => F.1 y) x := rfl

private lemma integral_sub_const_prob {ν : Measure S} [IsProbabilityMeasure ν]
    (F : boundedMeasurable S) (x : S) :
    ∫ y, (F.1 y - F.1 x) ∂ν = (∫ y, F.1 y ∂ν) - F.1 x := by
  have hν : ν.real Set.univ = 1 := by
    simp [Measure.real]
  rw [integral_sub (integrable_of_boundedMeasurable F) (integrable_const (F.1 x)),
    integral_const]
  simp [hν]

private lemma transitionOp_restrict_compl_singleton
    [MeasurableSingletonClass S] {κ : Kernel S S} (F : boundedMeasurable S) (x : S) :
    ∫ y, (F.1 y - F.1 x) ∂(κ x).restrict ({x}ᶜ) =
      ∫ y, (F.1 y - F.1 x) ∂κ x := by
  have hs : MeasurableSet ({x}ᶜ : Set S) := (measurableSet_singleton x).compl
  have hind : Set.indicator ({x}ᶜ : Set S) (fun y => F.1 y - F.1 x) =
      fun y => F.1 y - F.1 x := by
    funext y
    by_cases hy : y = x
    · subst hy
      simp
    · simp [Set.indicator, hy]
  have h := integral_indicator (μ := κ x) (f := fun y => F.1 y - F.1 x) hs
  rw [hind] at h
  exact h.symm

private lemma jumpGenerator_eq_smul_transitionOp_sub
    [MeasurableSingletonClass S] {κ : Kernel S S} [IsMarkovKernel κ] {α : Kernel S S} {c : ℝ≥0}
    (hform : ∀ x B, MeasurableSet B → α x B = c * κ x (B \ {x}))
    (F : boundedMeasurable S) (x : S) :
    α.jumpGenerator (fun y => F.1 y) x =
      (c : ℝ) * (κ.transitionOp (fun y => F.1 y) x - F.1 x) := by
  have hαx : α x = c • (κ x).restrict ({x}ᶜ) := by
    ext B hB
    rw [Measure.smul_apply, Measure.restrict_apply hB, hform x B hB]
    simp [Set.sdiff_eq]
  change (∫ y, (F.1 y - F.1 x) ∂α x) =
    (c : ℝ) * (κ.transitionOp (fun y => F.1 y) x - F.1 x)
  rw [hαx, integral_smul_nnreal_measure, NNReal.smul_def, transitionOp_restrict_compl_singleton,
    integral_sub_const_prob]
  rfl

private lemma kernelTransitionOp_pow_apply
    [MeasurableSingletonClass S] (κ : Kernel S S) [IsMarkovKernel κ]
    (n : ℕ) (F : boundedMeasurable S) (x : S) :
    ((kernelTransitionOpCLM κ ^ n) F).1 x =
      (κ ^ n).transitionOp (fun y => F.1 y) x := by
  revert x
  induction n with
  | zero =>
      intro x
      rw [pow_zero, pow_zero]
      change F.1 x = (Kernel.id : Kernel S S).transitionOp (fun y => F.1 y) x
      rw [Kernel.transitionOp, Kernel.id_apply, integral_dirac]
  | succ n ih =>
      intro x
      rw [pow_succ', mul_apply_eq_comp, kernelTransitionOpCLM_apply, Kernel.pow_add κ n 1]
      have hfun : (fun y => ((kernelTransitionOpCLM κ ^ n) F).1 y) =
          fun y => (κ ^ n).transitionOp (fun z => F.1 z) y := funext fun y => ih y
      rw [hfun]
      simp only [pow_one, Kernel.transitionOp]
      have hpow : IsMarkovKernel (κ ^ n) := Kallenberg.Internal.JumpProcess.isMarkovKernel_pow κ n
      have hint : Integrable (fun z => F.1 z) (((κ ^ n) ∘ₖ κ) x) :=
        integrable_of_boundedMeasurable F
      exact (Kernel.integral_comp (η := κ ^ n) (κ := κ) (a := x) hint).symm

end KernelOperator

section PseudoPoisson

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]

/-- [kallenberg2021], proof of Proposition 17.2: let `X = Y ∘ N` be a pseudo-Poisson process, for a
chain `Y` with transition kernel `κ` and a Poisson process `N` of rate `c > 0`. Then `X` has a
transition semigroup `μ`, with `T_t f (x) = ∑_n e^{-c t} (c t)^n / n! K^n f (x)`, where `K^n` is the
transition operator of `κ^n`. -/
theorem exists_semigroup_of_isPseudoPoisson {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → S} (hXm : ∀ t, Measurable (X t)) {Y : ℕ → Ω → S} {N : ℝ≥0 → Ω → ℕ} {κ : Kernel S S} {c : ℝ≥0}
    (h : IsPseudoPoisson X Y N κ c P) :
    ∃ μ : ℝ≥0 → Kernel S S, Kernel.IsTransitionSemigroup μ ∧
      HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ μ (t - s)) P ∧
      ∀ (t : ℝ≥0) (f : S → ℝ), Measurable f → (∃ C, ∀ x, |f x| ≤ C) → ∀ x,
        HasSum (fun n : ℕ ↦ Real.exp (-(c * t)) * (c * t : ℝ) ^ n / n.factorial * (κ ^ n).transitionOp f x)
          ((μ t).transitionOp f x) := by
  obtain ⟨-, μ, α, hα, hform, hbdd, hT⟩ :=
    Kallenberg.hasRateKernel_of_isPseudoPoisson hXm h
  have hμsem : Kernel.IsTransitionSemigroup μ := hα.choose_spec.1.isTransitionSemigroup
  refine ⟨μ, hμsem, hT, ?_⟩
  intro t f hf hfb x
  obtain ⟨A, hA_jump, hA_exp⟩ := transitionOp_eq_exp_of_hasRateKernel hα hbdd
  have hκMarkov : IsMarkovKernel κ := h.isMarkovKernel
  let K : boundedMeasurable S →L[ℝ] boundedMeasurable S := kernelTransitionOpCLM κ
  have hA_eq (F : boundedMeasurable S) : A F = (c : ℝ) • (K F - F) := by
    apply Subtype.ext
    apply lp.ext
    funext y
    change (A F).1 y = ((c : ℝ) • (K F - F)).1 y
    rw [hA_jump F y, jumpGenerator_eq_smul_transitionOp_sub hform F y,
      boundedMeasurable_smul_apply, boundedMeasurable_sub_apply, kernelTransitionOpCLM_apply]
  have hA_clm : A = (c : ℝ) • (K - (1 : boundedMeasurable S →L[ℝ] boundedMeasurable S)) := by
    apply ContinuousLinearMap.ext
    intro F
    simpa using hA_eq F
  have hcomplete : CompleteSpace (boundedMeasurable S) := completeSpace_boundedMeasurable
  let F : boundedMeasurable S := mkBoundedMeasurable f hf hfb
  have hF_apply : ∀ y, F.1 y = f y := fun y => mkBoundedMeasurable_apply f hf hfb y
  have hKpow : ∀ (n : ℕ) (y : S), ((K ^ n) F).1 y = (κ ^ n).transitionOp f y := by
    intro n y
    simpa [K, hF_apply] using kernelTransitionOp_pow_apply κ n F y
  have hμeq : (expSemigroup A t F).1 x = (μ t).transitionOp f x := by
    simpa [hF_apply] using hA_exp t F x
  have hAeq : (expSemigroup ((c : ℝ) • (K - 1)) t F).1 x =
      (μ t).transitionOp f x := by
    rw [← hA_clm]
    exact hμeq
  have hSeries := hasSum_expSemigroup_smul_sub_one (E := boundedMeasurable S)
    (K := K) (c := (c : ℝ)) (t := t) (F := F) (ell := evalAtPointCLM x)
  have hSeries' : HasSum (fun n : ℕ =>
      Real.exp (-((c : ℝ) * (t : ℝ))) * ((c : ℝ) * (t : ℝ)) ^ n / n.factorial *
        (κ ^ n).transitionOp f x)
      ((expSemigroup ((c : ℝ) • (K - 1)) t F).1 x) := by
    rw [← evalAtPointCLM_apply x (expSemigroup ((c : ℝ) • (K - 1)) t F)]
    refine hSeries.congr_fun (fun n => ?_)
    rw [evalAtPointCLM_apply, hKpow n x]
  have hct : (c : ℝ) * (t : ℝ) = (c * t : ℝ) := by
    ring
  have hSeries'' : HasSum (fun n : ℕ =>
      Real.exp (-(c * t)) * (c * t : ℝ) ^ n / n.factorial * (κ ^ n).transitionOp f x)
      ((expSemigroup ((c : ℝ) • (K - 1)) t F).1 x) := by
    refine hSeries'.congr_fun (fun n => ?_)
    rw [hct]
  rw [← hAeq]
  exact hSeries''

end PseudoPoisson

end Kallenberg.Internal.Feller
