/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.JumpProcess.BienaymeDefinitions
public import Kallenberg.StochasticEquations.Definitions
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.BrownianCalculus.IntegralCovariation
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.StochasticCalculus.IntegrationByParts
public import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.StochasticCalculus.SemimartingaleIntegral
import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals

/-! # Auxiliary results: Deterministic weighting of a martingale bracket

Lemmas for the proofs of the statements of
`Kallenberg.FunctionalConvergence.BranchingProcessLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence.RiccatiIntegral

open Kallenberg.Internal.BrownianCalculus

attribute [local instance] Kallenberg.Internal.StochasticEquations.isFiniteMeasureOnCompacts_lebesgueNNReal

/-- A continuous function on `ℝ≥0` is integrable on every interval `(0, t]`. -/
private theorem integrableOn_of_continuous {g : ℝ≥0 → ℝ} (hg : Continuous g) (t : ℝ≥0) :
    IntegrableOn g (Set.Ioc 0 t) lebesgueNNReal :=
  hg.integrableOn_Ioc

/-- The primitive of a continuous function on `ℝ≥0` is continuous, with locally bounded variation.
-/
private theorem primitive_regular {g : ℝ≥0 → ℝ} (hg : Continuous g) :
    (Continuous fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal) ∧
      LocallyBoundedVariationOn (fun t : ℝ≥0 ↦ ∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal) Set.univ := by
  have hi : ∀ t, IntegrableOn g (Set.Ioc 0 t) (pathVariationMeasure fun t : ℝ≥0 ↦ (t : ℝ)) := by
    simpa only [pathVariationMeasure_coe] using integrableOn_of_continuous hg
  rw [setIntegral_eq_pathIntegral]
  exact ⟨Internal.StochasticCalculus.continuous_pathIntegral locallyBoundedVariationOn_coe NNReal.continuous_coe hi,
    Internal.StochasticCalculus.locallyBoundedVariationOn_pathIntegral locallyBoundedVariationOn_coe
      NNReal.continuous_coe.isRightContinuous hi⟩

/-- The denominator of the weight is positive up to the horizon. -/
private theorem denominator_pos {a : ℝ} (ha : 0 < a) {T u : ℝ} (hu : u ≤ T) : 0 < 1 + a * (T - u) / 2 := by
  have := mul_nonneg ha.le (sub_nonneg.2 hu)
  linarith

/-- The density `-p² / 2` of the weight `-p`, constant after the horizon. -/
private noncomputable def density (a T u : ℝ) : ℝ := -(a / (1 + a * (T - min u T) / 2)) ^ 2 / 2

private theorem continuous_density {a : ℝ} (ha : 0 < a) (T : ℝ) : Continuous (density a T) := by
  unfold density
  have h : Continuous fun u : ℝ ↦ a / (1 + a * (T - min u T) / 2) :=
    continuous_const.div (by fun_prop) fun u ↦ (denominator_pos ha (min_le_right u T)).ne'
  exact ((h.pow 2).neg).div_const 2

/-- The weight solves the Riccati equation, in integrated form. -/
private theorem integral_density {a : ℝ} (ha : 0 < a) {T t : ℝ≥0} (ht : t ≤ T) :
    ∫ s in Set.Ioc 0 t, density a T (s : ℝ) ∂lebesgueNNReal =
      -(a / (1 + a * ((T : ℝ) - t) / 2)) + a / (1 + a * (T : ℝ) / 2) := by
  have htT : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 ht
  rw [integral_Ioc_lebesgueNNReal_eq (F := density a T) (zero_le (a := t)), NNReal.coe_zero,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ -(a / (1 + a * ((T : ℝ) - u) / 2)))
      ?_ ((continuous_density ha T).intervalIntegrable _ _)]
  · simp only [sub_zero, sub_neg_eq_add]
  · intro u hu
    rw [Set.uIcc_of_le t.coe_nonneg] at hu
    have huT : u ≤ T := hu.2.trans htT
    have hne := (denominator_pos ha huT).ne'
    have hd : HasDerivAt (fun u : ℝ ↦ 1 + a * ((T : ℝ) - u) / 2) (a * (-1) / 2) u :=
      ((((hasDerivAt_id u).const_sub (T : ℝ)).const_mul a).div_const 2).const_add 1
    have h := ((hasDerivAt_const u a).fun_div hd hne).fun_neg
    refine h.congr_deriv ?_
    rw [density, min_eq_left huT]
    field_simp
    ring

/-- If the bracket of a continuous local martingale `X` is `∫ X ds`, then the deterministic weight
`-p`, where `p s = a / (1 + a (T - s) / 2)`, satisfies `-p X = M - [M] / 2` on `[0, T]` for some
continuous local martingale `M`, with bracket `Q = [M]`. -/
theorem weight {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsRightContinuous] (hc : F.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hx : IsContinuousLocalMartingale F P X)
    (hcont : ∀ ω, Continuous fun t ↦ X t ω)
    (hq : IsCovariation F P X X (fun t ω ↦ ∫ s in Set.Ioc 0 t, X s ω ∂lebesgueNNReal)) (T : ℝ≥0) {a : ℝ}
    (ha : 0 < a) :
    ∃ M Q : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale F P M ∧ IsCovariation F P M M Q ∧
      ∀ᵐ ω ∂P, ∀ s ≤ T, M s ω - Q s ω / 2 = -(a / (1 + a * ((T : ℝ) - s) / 2)) * X s ω := by
  set g : ℝ≥0 → ℝ := fun s ↦ density a T (s : ℝ) with hg
  have hgc : Continuous g := (continuous_density ha T).comp NNReal.continuous_coe
  set A : ℝ≥0 → Ω → ℝ := fun t _ ↦ ∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal with hA
  set c : ℝ := -(a / (1 + a * (T : ℝ) / 2)) with hcdef
  have hAc : ∀ ω, Continuous fun t ↦ A t ω := fun _ ↦ (primitive_regular hgc).1
  have hAv : HasLocallyFiniteVariation P A := .of_forall fun _ ↦ (primitive_regular hgc).2
  have hA0 : ∀ ω, A 0 ω = 0 := fun ω ↦ by simp [hA]
  have hXp : IsStronglyProgressive F X := hx.stronglyAdapted.isStronglyProgressive_of_continuous hcont
  have hAp : IsStronglyProgressive F A :=
    StronglyAdapted.isStronglyProgressive_of_continuous (fun _ ↦ stronglyMeasurable_const) hAc
  have h0 := isCovariation_const (P := P) (𝓕 := F) (ξ := fun _ ↦ (0 : ℝ)) measurable_const
  have hAdec : IsContinuousSemimartingaleDecomposition F P A (fun _ _ ↦ 0) A :=
    { adapted := fun _ ↦ measurable_const
      isContinuousLocalMartingale := h0.1
      adapted_variation := fun _ ↦ measurable_const
      continuous_variation := .of_forall hAc
      zero_variation := .of_forall hA0
      hasLocallyFiniteVariation := hAv
      indistinguishable := .of_forall fun _ _ ↦ by simp }
  have hAX : IsMartingaleIntegrand F P X A := isMartingaleIntegrand_of_continuous_paths hc hx hAp hAc
  have hXA : IsVariationIntegrand F P A X :=
    isVariationIntegrand_of_continuous (.of_forall hAc) hAv hXp (.of_forall hcont)
  obtain ⟨J, hJ, -⟩ := exists_isStochasticIntegral hc hx hAX
  have hI : IsSemimartingaleIntegral F P A X (finiteVariationIntegral X A) :=
    ((isSemimartingaleIntegral_special_cases hc).2 A hAdec hXA).2 (Indistinguishable.refl P _)
  have hJ' : IsSemimartingaleIntegral F P X A J := ((isSemimartingaleIntegral_special_cases hc).1 X hx hAX).2 hJ
  have hC : IsSemimartingaleCovariation F P X A (fun _ _ ↦ 0) :=
    ⟨X, fun _ _ ↦ 0, fun _ _ ↦ 0, A, isContinuousSemimartingaleDecomposition_self hx, hAdec,
      isCovariation_comm.1 (h0.2.2 X hx)⟩
  have hparts := (integration_by_parts hc hI hJ' hC).1
  have hJX := hJ.isCovariation X _ hx hq
  have hQ := isCovariation_bilinear hc hJ.isContinuousLocalMartingale hx hJ.isContinuousLocalMartingale hx
    (isCovariation_isStochasticIntegral hc hJ hJ hq) hJX (isCovariation_comm.1 hJX) hq 1 c 1 c
  refine ⟨_, _, StochasticCalculus.IsContinuousLocalMartingale.add hc
    (StochasticCalculus.IsContinuousLocalMartingale.const_mul hJ.isContinuousLocalMartingale 1)
    (StochasticCalculus.IsContinuousLocalMartingale.const_mul hx c), hQ, ?_⟩
  filter_upwards [hparts] with ω hω s hs
  have hAs : ∀ r ≤ T, A r ω = -(a / (1 + a * ((T : ℝ) - r) / 2)) - c := fun r hr ↦ by
    rw [hcdef, sub_neg_eq_add]
    exact integral_density ha hr
  have hXi := integrableOn_of_continuous (hcont ω)
  have hAXi : IntegrableOn (fun r ↦ A r ω * X r ω) (Set.Ioc 0 s) lebesgueNNReal :=
    integrableOn_of_continuous ((hAc ω).mul (hcont ω)) s
  have hAAXi : IntegrableOn (fun r ↦ A r ω * A r ω * X r ω) (Set.Ioc 0 s) lebesgueNNReal :=
    integrableOn_of_continuous (((hAc ω).mul (hAc ω)).mul (hcont ω)) s
  have e1 : finiteVariationIntegral (fun t ω ↦ A t ω * A t ω)
      (fun t ω ↦ ∫ s in Set.Ioc 0 t, X s ω ∂lebesgueNNReal) s ω =
        ∫ r in Set.Ioc 0 s, A r ω * A r ω * X r ω ∂lebesgueNNReal := pathIntegral_density hXi hAAXi
  have e2 : finiteVariationIntegral A (fun t ω ↦ ∫ s in Set.Ioc 0 t, X s ω ∂lebesgueNNReal) s ω =
      ∫ r in Set.Ioc 0 s, A r ω * X r ω ∂lebesgueNNReal := pathIntegral_density hXi hAXi
  have e3 : finiteVariationIntegral X A s ω = ∫ r in Set.Ioc 0 s, X r ω * g r ∂lebesgueNNReal :=
    pathIntegral_density (integrableOn_of_continuous hgc) (integrableOn_of_continuous ((hcont ω).mul hgc) s)
  have e4 : ∫ r in Set.Ioc 0 s, X r ω * g r ∂lebesgueNNReal =
      -(1 / 2) * ((∫ r in Set.Ioc 0 s, A r ω * A r ω * X r ω ∂lebesgueNNReal) +
        2 * c * (∫ r in Set.Ioc 0 s, A r ω * X r ω ∂lebesgueNNReal) +
          c ^ 2 * ∫ r in Set.Ioc 0 s, X r ω ∂lebesgueNNReal) := by
    have hsum : IntegrableOn (fun r ↦ A r ω * A r ω * X r ω + 2 * c * (A r ω * X r ω)) (Set.Ioc 0 s)
        lebesgueNNReal := hAAXi.add (hAXi.const_mul (2 * c))
    rw [← integral_const_mul (2 * c), ← integral_const_mul (c ^ 2),
      ← integral_add hAAXi (hAXi.const_mul (2 * c)), ← integral_add hsum ((hXi s).const_mul (c ^ 2)),
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have hrT : r ≤ T := hr.2.trans hs
    have hgr : g r = -(A r ω + c) ^ 2 / 2 := by
      rw [hAs r hrT, hg]
      simp only [density, min_eq_left (NNReal.coe_le_coe.2 hrT)]
      ring
    simp only [hgr]
    ring
  have h := hω s
  rw [hA0 ω, e3, e4, hAs s hs] at h
  simp only [e1, e2]
  linear_combination -h

end Kallenberg.Internal.FunctionalConvergence.RiccatiIntegral
