/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
import Kallenberg.Internal.Feller.ZeroAtInfty
public import Kallenberg.Internal.Markov.PathLaws
-- `import all` for the private `map_restrict_eq`
import all Kallenberg.Internal.Markov.PathLaws
public import Kallenberg.Internal.Feller.PseudoPoissonSemigroup
-- `import all` for the private `abs_kernelTransitionOp_le`, `kernelTransitionOpCLM`, `kernelTransitionOpCLM_apply`, `kernelTransitionOp_pow_apply`
import all Kallenberg.Internal.Feller.PseudoPoissonSemigroup

/-! # Auxiliary results: Conditional averages of bounded state tests

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.FellerProcessLimits`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.FunctionalConvergence.TransitionTests

/-- For a process with transition kernels `K`, at times `s ≤ t`, the conditional expectation of a
bounded measurable function `f` of `X t` given the past `F s` is almost surely the transition
operator of `K s t` applied to `f` at `X s`. -/
theorem condExp_comp_eq_transitionOp {I S Ω : Type*} [LinearOrder I] [MeasurableSpace S] {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration I m} {X : I → Ω → S}
    {K : I → I → Kernel S S} (h : HasTransitionKernels X F K P) {s t : I} (hst : s ≤ t)
    {f : S → ℝ} (hf : Measurable f) (hb : ∃ C, ∀ x, |f x| ≤ C) :
    P[f ∘ X t | F s] =ᵐ[P] fun ω ↦ (K s t).transitionOp f (X s ω) := by
  obtain ⟨C₀, hC₀⟩ := hb
  set C : ℝ := max C₀ 0 with hC_def
  have hC : ∀ x, |f x| ≤ C := fun x ↦ le_trans (hC₀ x) (le_max_left _ _)
  have hmark : IsMarkovKernel (K s t) := h.isMarkovKernel hst
  have hXs : Measurable (X s) := (h.adapted s).mono (F.le s) le_rfl
  have hXt : Measurable (X t) := (h.adapted t).mono (F.le t) le_rfl
  have hφ : StronglyMeasurable fun x : S ↦ (K s t).transitionOp f x := by
    change StronglyMeasurable fun x : S ↦ ∫ y, f y ∂K s t x
    exact hf.stronglyMeasurable.integral_kernel
  have hg_meas : Measurable fun ω ↦ (K s t).transitionOp f (X s ω) :=
    hφ.measurable.comp hXs
  have hg_meas_F : Measurable[F s] fun ω ↦ (K s t).transitionOp f (X s ω) :=
    hφ.measurable.comp (h.adapted s)
  have hg_bound : ∀ ω, |(K s t).transitionOp f (X s ω)| ≤ C := by
    intro ω
    have h1 : ‖∫ y, f y ∂K s t (X s ω)‖ ≤ C * (K s t (X s ω)).real Set.univ :=
      norm_integral_le_of_norm_le_const (μ := K s t (X s ω)) (f := f)
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hC y)
    rw [probReal_univ, mul_one] at h1
    simpa [Real.norm_eq_abs, Kernel.transitionOp] using h1
  have hint_ft : Integrable (f ∘ X t) P :=
    Integrable.of_bound (hf.comp hXt).aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by
        rw [Function.comp_apply, Real.norm_eq_abs]
        exact hC (X t ω))
  have hg_int : Integrable (fun ω ↦ (K s t).transitionOp f (X s ω)) P :=
    Integrable.of_bound hg_meas.aestronglyMeasurable C
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hg_bound ω)
  have hg_eq : ∀ A : Set Ω, MeasurableSet[F s] A → P A < ∞ →
      ∫ ω in A, (K s t).transitionOp f (X s ω) ∂P = ∫ ω in A, (f ∘ X t) ω ∂P := by
    intro A hA _
    have hνfin : IsFiniteMeasure ((P.restrict A).map (X s)) := inferInstance
    have hint_k : Integrable f ((K s t) ∘ₘ ((P.restrict A).map (X s))) :=
      Integrable.of_bound hf.aestronglyMeasurable C
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hC y)
    calc
      ∫ ω in A, (K s t).transitionOp f (X s ω) ∂P
          = ∫ ω, (K s t).transitionOp f (X s ω) ∂(P.restrict A) := rfl
      _ = ∫ x, (K s t).transitionOp f x ∂((P.restrict A).map (X s)) :=
            (integral_map hXs.aemeasurable hφ.aestronglyMeasurable).symm
      _ = ∫ y, f y ∂((K s t) ∘ₘ ((P.restrict A).map (X s))) := by
            rw [Measure.comp_eq_comp_const_apply (κ := K s t)
              (μ := (P.restrict A).map (X s))]
            exact (Kernel.integral_comp (κ := Kernel.const Unit ((P.restrict A).map (X s)))
              (η := K s t) (a := ()) hint_k).symm
      _ = ∫ y, f y ∂((P.restrict A).map (X t)) := by
            rw [Kallenberg.Internal.Markov.map_restrict_eq h hst hA]
      _ = ∫ ω, f (X t ω) ∂(P.restrict A) :=
            integral_map hXt.aemeasurable hf.aestronglyMeasurable
      _ = ∫ ω in A, (f ∘ X t) ω ∂P := rfl
  exact (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) hint_ft
    (fun _ _ _ ↦ hg_int.integrableOn) hg_eq hg_meas_F.aestronglyMeasurable).symm

/-- The transition operators of a sequence of Markov kernels act as contractions on bounded
measurable functions, their powers are the transition operators of the kernel powers, and
`C₀(S)` embeds into the space of bounded measurable functions. -/
theorem exists_boundedMeasurable_embedding_and_contraction {S : Type u} [TopologicalSpace S] [SecondCountableTopology S]
    [T2Space S] [MeasurableSpace S] [BorelSpace S] (κ : ℕ → Kernel S S)
    [∀ n, IsMarkovKernel (κ n)] :
    ∃ (J : C₀(S, ℝ) →L[ℝ] boundedMeasurable S)
      (V : ℕ → boundedMeasurable S →L[ℝ] boundedMeasurable S),
      (∀ f x, (J f).1 x = f x) ∧ (∀ n, ‖V n‖ ≤ 1) ∧
        ∀ n k (f : boundedMeasurable S) x,
          ((V n ^ (k : ℕ)) f).1 x = (κ n ^ k).transitionOp (fun y ↦ f.1 y) x := by
  classical
  let J : C₀(S, ℝ) →L[ℝ] boundedMeasurable S :=
    LinearMap.mkContinuous
      { toFun := fun f =>
          Kallenberg.Internal.Feller.mkBoundedMeasurable (fun x => f x) f.continuous.measurable
            ⟨‖f‖, fun x => by
              rw [← Real.norm_eq_abs]
              exact Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty f x⟩
        map_add' := fun f g => by
          apply Subtype.ext
          apply lp.ext
          funext x
          simp only [Kallenberg.Internal.Feller.mkBoundedMeasurable_apply, Submodule.coe_add, lp.coeFn_add, Pi.add_apply]
          rfl
        map_smul' := fun c f => by
          apply Subtype.ext
          apply lp.ext
          funext x
          simp only [Kallenberg.Internal.Feller.mkBoundedMeasurable_apply, Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply,
            smul_eq_mul]
          rfl }
      1 fun f => by
        have hnorm : ‖(Kallenberg.Internal.Feller.mkBoundedMeasurable (fun x => f x) f.continuous.measurable
            ⟨‖f‖, fun x => by
              rw [← Real.norm_eq_abs]
              exact Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty f x⟩).1‖ ≤ 1 * ‖f‖ := by
          apply lp.norm_le_of_forall_le (by positivity)
          intro x
          rw [Real.norm_eq_abs, Kallenberg.Internal.Feller.mkBoundedMeasurable_apply]
          simpa [mul_one] using Kallenberg.Internal.Feller.norm_apply_le_norm_zeroAtInfty f x
        simpa using hnorm
  refine ⟨J, fun n => Kallenberg.Internal.Feller.kernelTransitionOpCLM (κ n), ?_, ?_, ?_⟩
  · intro f x
    rfl
  · intro n
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro F
    rw [one_mul]
    have hbound : ∀ x, ‖((Kallenberg.Internal.Feller.kernelTransitionOpCLM (κ n)) F).1 x‖ ≤ ‖F‖ := by
      intro x
      rw [Real.norm_eq_abs, Kallenberg.Internal.Feller.kernelTransitionOpCLM_apply]
      exact Kallenberg.Internal.Feller.abs_kernelTransitionOp_le (κ n) F x
    calc ‖Kallenberg.Internal.Feller.kernelTransitionOpCLM (κ n) F‖
        = ‖((Kallenberg.Internal.Feller.kernelTransitionOpCLM (κ n)) F).1‖ := rfl
      _ ≤ ‖F‖ := lp.norm_le_of_forall_le (norm_nonneg F) hbound
  · intro n k f x
    exact Kallenberg.Internal.Feller.kernelTransitionOp_pow_apply (κ n) k f x

end Kallenberg.Internal.FunctionalConvergence.TransitionTests
