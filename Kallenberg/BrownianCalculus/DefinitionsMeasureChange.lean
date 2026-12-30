/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.Topology.MetricSpace.Polish
public import Kallenberg.Markov.PathSpaceDefinitions
public import Kallenberg.BrownianCalculus.DefinitionsBrownian

/-! # Definitions for change of measure

[kallenberg2021], 19.18 to 19.26.

A local density specifies the measure on each finite-time σ-field and says nothing about the whole
σ-field. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace MeasureTheory

section ChangeOfMeasure

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Lemma 19.18: `Q = Z_t · P` on `𝓕 t` for every `t`, for an adapted
process `Z`, with `Z_t ≥ 0` almost surely for `P`, for each `t`. No regularity of the paths is
assumed, and nothing is said on `⨆ t, 𝓕 t`. -/
structure IsLocalDensity (𝓕 : Filtration ℝ≥0 m) (P Q : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) : Prop where
  stronglyAdapted : StronglyAdapted 𝓕 Z
  nonneg : ∀ t, ∀ᵐ ω ∂P, 0 ≤ Z t ω
  measure_eq : ∀ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A → Q A = ∫⁻ ω in A, ENNReal.ofReal (Z t ω) ∂P

/-- [kallenberg2021], Theorem 19.20: the process `M - Z⁻¹ · C`, written `M̃` in the book. It is used
with `C = [M, Z]`, for `Z` a density process of `Q` with respect to `P`. The integral is the
Stieltjes integral, for each `ω`; it exists almost surely for `Q`. In Lean `0⁻¹ = 0`. -/
noncomputable def girsanovTransform (M Z C : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  M t ω - finiteVariationIntegral (fun s ω ↦ (Z s ω)⁻¹) C t ω

/-- [kallenberg2021], formula (9) of Chapter 19: the process `exp (M_t - Q_t / 2)`. For `Q = [M]` it
is the exponential `𝓔(M)` of a continuous local martingale. -/
noncomputable def realExponential (M Q : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (M t ω - Q t ω / 2)

end ChangeOfMeasure

/-- [kallenberg2021], Theorem 19.24, Lemma 19.25 and Corollary 19.26: the function `exp (x / 2)` on
`[0, ∞]`, with value `∞` at `∞`. -/
noncomputable def halfExp (x : ℝ≥0∞) : ℝ≥0∞ := EReal.exp ((x / 2 : ℝ≥0∞) : EReal)

section Paths

/-- [kallenberg2021], Lemma 19.19 and Theorem 19.23: on a set of paths `{x // C x}`, with times in
`ℝ≥0`, the filtration induced by the coordinate process. It is neither completed nor made
right-continuous; `Filtration.pathRightCont` is its right-continuous version. -/
def Filtration.pathInduced {S : Type*} [MeasurableSpace S] (C : (ℝ≥0 → S) → Prop) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace {x : ℝ≥0 → S // C x}) :=
  Filtration.induced (fun (t : ℝ≥0) (x : {x : ℝ≥0 → S // C x}) ↦ x.1 t)
    fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe

/-- [kallenberg2021], Theorem 19.23: the canonical process on the space of continuous paths. -/
def ContinuousPath.eval {S : Type*} [TopologicalSpace S] (t : ℝ≥0) (x : ContinuousPath S) : S := x.1 t

/-- [kallenberg2021], Theorem 19.23: the translation `x ↦ x + h` of continuous paths. If the
canonical process `B` has the law `P₀`, then `P₀.map (ContinuousPath.translate h)` is the law `P_h`
of `B + h`. -/
def ContinuousPath.translate {S : Type*} [TopologicalSpace S] [Add S] [ContinuousAdd S] (h x : ContinuousPath S) : ContinuousPath S :=
  ⟨fun t ↦ x.1 t + h.1 t, x.2.add h.2⟩

/-- [kallenberg2021], Theorem 19.23 (ii): `h = f · λ` with `f` in `L²_loc`: `f` is measurable,
`|f|²` is integrable on every `(0, t]`, and `h_t = ∫_0^t f_s ds` for every `t`. -/
structure IsCameronMartinDensity {d : ℕ} (f h : ℝ≥0 → EuclideanSpace ℝ (Fin d)) : Prop where
  measurable : Measurable f
  lintegral_lt_top : ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal < ∞
  eq_integral : ∀ t : ℝ≥0, h t = ∫ s in Set.Ioc 0 t, f s ∂lebesgueNNReal

end Paths

end MeasureTheory

namespace Kallenberg

/-! ### 19.20 and 19.21: transformation of the drift, preservation properties -/

section Girsanov

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ}

/-! The same results with no completeness. The measure `Q` need not be absolutely continuous with
respect to `P` on the whole σ-field. The paths are regular for every `ω`. Integrals for `P` are
taken for the filtration completed for `P`, those for `Q` for the filtration completed for `Q`. -/

end Girsanov

end Kallenberg

