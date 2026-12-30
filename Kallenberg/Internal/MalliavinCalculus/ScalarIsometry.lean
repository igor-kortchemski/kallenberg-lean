/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.IteratedKernels
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.MalliavinCalculus.BrownianIntegration
public import Kallenberg.Internal.BrownianCalculus.BrownianIntegralRepresentation
public import Kallenberg.Internal.BrownianCalculus.ZeroTerminalIntegral
import all Kallenberg.Internal.BrownianCalculus.ZeroTerminalIntegral -- private `isFiltrationBrownianReal_of_isCompleteInducedFiltration`
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.Internal.StochasticCalculus.Stopped

/-! # Auxiliary results: Closed range and distances for scalar integrals

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.IteratedIntegrals`: the
terminal integrals with respect to one real Brownian motion form a closed subspace of `L²`, and they
depend on the integrand linearly and isometrically. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

namespace Kallenberg.Internal.MalliavinCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 m}

/-- The setting of the vector-valued theory, for one Brownian motion and its complete induced
filtration. -/
private theorem ScalarIsometry.setting (hB : IsBrownianReal B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) :
    IsProbabilityMeasure P ∧ 𝓕.IsCompleteFor P ∧ 𝓕.IsRightContinuous ∧ IsContinuousLocalMartingale 𝓕 P B ∧
      ∀ k l : Fin 1, IsCovariation 𝓕 P B B fun t _ ↦ if k = l then (t : ℝ) else 0 := by
  have hP : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hc, hr, hBF⟩ := Internal.BrownianCalculus.isFiltrationBrownianReal_of_isCompleteInducedFiltration hB h𝓕
  obtain ⟨hM, hC⟩ := Internal.StochasticCalculus.isCovariation_brownian hB hBF.hasIndepFutureIncrements
  refine ⟨hP, hc, hr, hM, fun k l ↦ ?_⟩
  simpa only [Subsingleton.elim k l, ite_true] using hC

/-- Terminal integrals indexed by `Unit` and by `Fin 1` agree. -/
private theorem ScalarIsometry.unit_iff {U : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ} :
    IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ ↦ U) ξ ↔ IsTerminalIntegral 𝓕 P (fun _ : Fin 1 ↦ B) (fun _ ↦ U) ξ := by
  constructor
  · rintro ⟨J, hJ, hl⟩
    exact ⟨fun _ ↦ J (), fun _ ↦ hJ (), by simpa using hl⟩
  · rintro ⟨J, hJ, hl⟩
    exact ⟨fun _ ↦ J 0, fun _ ↦ hJ 0, by simpa using hl⟩

/-- The integrands of a scalar terminal integral are progressive. -/
private theorem ScalarIsometry.progressive {U : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}
    (h : IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ ↦ U) ξ) : IsStronglyProgressive 𝓕 U :=
  BrownianCalculus.IsTerminalIntegral.isStronglyProgressive (ScalarIsometry.unit_iff.1 h) 0

/-- The energy norm of one scalar integrand, as a vector with one component, is its norm on
`ℝ₊ × Ω`. -/
private theorem ScalarIsometry.eLpNorm_integrandVec [IsProbabilityMeasure P] {U : ℝ≥0 → Ω → ℝ} (hU : IsStronglyProgressive 𝓕 U) :
    eLpNorm (Internal.BrownianCalculus.integrandVec fun _ : Fin 1 ↦ U) 2 (P.prod lebesgueNNReal) =
      eLpNorm (Function.uncurry U) 2 (lebesgueNNReal.prod P) := by
  have hm : Measurable (Function.uncurry U) := IsStronglyProgressive.measurable_uncurry hU
  rw [← eLpNorm_comp_measurePreserving hm.aestronglyMeasurable
    (Measure.measurePreserving_swap (μ := P) (ν := lebesgueNNReal))]
  refine eLpNorm_congr_enorm_ae (Internal.BrownianCalculus.measurable_integrandVec fun _ ↦ hU).aestronglyMeasurable
    (hm.comp measurable_swap).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  rw [Internal.BrownianCalculus.enorm_integrandVec_sq, Fin.sum_univ_one]
  rfl

/-- Square integrability of one scalar integrand, as a vector with one component. -/
private theorem ScalarIsometry.memLp_iff [IsProbabilityMeasure P] {U : ℝ≥0 → Ω → ℝ} (hU : IsStronglyProgressive 𝓕 U) :
    MemLp (Internal.BrownianCalculus.integrandVec fun _ : Fin 1 ↦ U) 2 (P.prod lebesgueNNReal) ↔
      MemLp (Function.uncurry U) 2 (lebesgueNNReal.prod P) := by
  rw [MeasureTheory.memLp_iff, MeasureTheory.memLp_iff, ScalarIsometry.eLpNorm_integrandVec hU]

/-- Let `B` be a real Brownian motion with complete induced filtration `𝓕`. The variables
`∫_0^∞ V dB`, for the progressive processes `V` that are square integrable on `ℝ₊ × Ω`, form a
closed subspace of `L²`. -/
theorem ScalarIsometry.closed (hB : IsBrownianReal B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B) :
    ∃ R : Submodule ℝ (Lp ℝ 2 P), IsClosed (R : Set (Lp ℝ 2 P)) ∧ ∀ ξ : Lp ℝ 2 P, ξ ∈ R ↔
      ∃ V : ℝ≥0 → Ω → ℝ, IsStronglyProgressive 𝓕 V ∧ MemLp (Function.uncurry V) 2 (lebesgueNNReal.prod P) ∧
        IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ ↦ V) ξ := by
  obtain ⟨hP, hc, hr, hM, hC⟩ := ScalarIsometry.setting hB h𝓕
  obtain ⟨R, hR, h⟩ := Internal.BrownianCalculus.exists_submodule_isTerminalIntegral hc (W := fun _ : Fin 1 ↦ B) (fun _ ↦ hM) hC
  refine ⟨R, hR, fun ξ ↦ (h ξ).trans ⟨?_, ?_⟩⟩
  · rintro ⟨V, hV, hT⟩
    have e : V = fun _ ↦ V 0 := funext fun k ↦ by rw [Subsingleton.elim k 0]
    rw [e] at hV hT
    have hp := BrownianCalculus.IsTerminalIntegral.isStronglyProgressive hT 0
    exact ⟨V 0, hp, (ScalarIsometry.memLp_iff hp).1 hV, ScalarIsometry.unit_iff.2 hT⟩
  · rintro ⟨V, hp, hV, hT⟩
    exact ⟨fun _ ↦ V, (ScalarIsometry.memLp_iff hp).2 hV, ScalarIsometry.unit_iff.1 hT⟩

variable {U V : ℝ≥0 → Ω → ℝ} {x y : Lp ℝ 2 P}

/-- The isometry for differences: if `x = ∫_0^∞ U dB` and `y = ∫_0^∞ V dB` for integrands that are
square integrable on `ℝ₊ × Ω`, then the distance of `U` and `V` in `L²(ℝ₊ × Ω)` is the distance of
`x` and `y` in `L²`. -/
theorem ScalarIsometry.distance (hB : IsBrownianReal B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    (hu : MemLp (Function.uncurry U) 2 (lebesgueNNReal.prod P)) (hv : MemLp (Function.uncurry V) 2 (lebesgueNNReal.prod P))
    (hx : IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ ↦ U) x)
    (hy : IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ ↦ V) y) :
    eLpNorm (Function.uncurry U - Function.uncurry V) 2 (lebesgueNNReal.prod P) =
      eLpNorm ((x : Ω → ℝ) - (y : Ω → ℝ)) 2 P := by
  obtain ⟨hP, hc, hr, -, hC⟩ := ScalarIsometry.setting hB h𝓕
  have hT := BrownianCalculus.IsTerminalIntegral.linear hc (ScalarIsometry.unit_iff.1 hx) (ScalarIsometry.unit_iff.1 hy) 1 (-1)
  have hm := Internal.BrownianCalculus.memLp_integrandVec_linear ((ScalarIsometry.memLp_iff (ScalarIsometry.progressive hx)).2 hu)
    ((ScalarIsometry.memLp_iff (ScalarIsometry.progressive hy)).2 hv) 1 (-1)
  have hs : AEStronglyMeasurable (fun ω ↦ 1 * x ω + -1 * y ω) P :=
    ((Lp.aestronglyMeasurable x).const_mul 1).add ((Lp.aestronglyMeasurable y).const_mul (-1))
  have h := BrownianCalculus.IsTerminalIntegral.eLpNorm_eq hc hC hT hm hs
  rw [ScalarIsometry.eLpNorm_integrandVec (BrownianCalculus.IsTerminalIntegral.isStronglyProgressive hT 0)] at h
  have e₁ : (fun ω ↦ 1 * x ω + -1 * y ω) = (x : Ω → ℝ) - (y : Ω → ℝ) := by
    funext ω
    simp [sub_eq_add_neg]
  have e₂ : (Function.uncurry fun t ω ↦ 1 * U t ω + -1 * V t ω) = Function.uncurry U - Function.uncurry V := by
    funext p
    simp [Function.uncurry, sub_eq_add_neg]
  rw [e₁, e₂] at h
  exact h.symm

/-- Terminal integrals with respect to a real Brownian motion are additive in the integrand, for
classes in `L²`. -/
theorem ScalarIsometry.add (hB : IsBrownianReal B P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P B)
    (hx : IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ ↦ U) x)
    (hy : IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ ↦ V) y) :
    IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ B) (fun _ ↦ U + V) (x + y : Lp ℝ 2 P) := by
  obtain ⟨hP, hc, hr, -, -⟩ := ScalarIsometry.setting hB h𝓕
  have hT := BrownianCalculus.IsTerminalIntegral.linear hc (ScalarIsometry.unit_iff.1 hx) (ScalarIsometry.unit_iff.1 hy) 1 1
  simp only [one_mul] at hT
  exact ScalarIsometry.unit_iff.2 (BrownianCalculus.IsTerminalIntegral.congr hT (Lp.coeFn_add x y).symm)

end Kallenberg.Internal.MalliavinCalculus
