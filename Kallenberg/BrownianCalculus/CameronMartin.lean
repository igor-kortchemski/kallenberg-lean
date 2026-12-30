/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.CameronMartinDensity
public import Kallenberg.Internal.BrownianCalculus.CameronMartinEquivalence
public import Kallenberg.Internal.BrownianCalculus.CameronMartinNullSets

/-! # The Cameron-Martin theorem for Brownian motion

[kallenberg2021], 19.23.

The filtration is induced by the canonical process and is not completed. The density formula holds
on each finite-time σ-field. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 19.20 and 19.21: transformation of the drift, preservation properties -/

section Girsanov

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ}

/-! The same results with no completeness. The measure `Q` need not be absolutely continuous with
respect to `P` on the whole σ-field. The paths are regular for every `ω`. Integrals for `P` are
taken for the filtration completed for `P`, those for `Q` for the filtration completed for `Q`. -/

end Girsanov

/-! ### 19.23: shifted Brownian motion -/

section CameronMartin

variable {d : ℕ} {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀]

/-- [kallenberg2021], Theorem 19.23 (Cameron, Martin), (i) ⇔ (ii): let the canonical process `B` on
the space of continuous paths in `ℝ^d` be a Brownian motion for `P₀`, let `𝓕` be the filtration that
it induces, not completed, and let `h` be a continuous path. The law `P_h` of `B + h` has the same
null sets as `P₀` in `𝓕 t`, for every `t`, iff `h = f · λ` for some `f` in `L²_loc`; each side
implies `h_0 = 0`. If `𝓕 0` contained all null sets of `P₀`, this would be false, see
`exists_isCameronMartinDensity_not_absolutelyContinuous_map_translate`. -/
theorem map_translate_eq_zero_iff_iff_exists_isCameronMartinDensity (hB : IsBrownianVec ContinuousPath.eval P₀)
    (h : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    (∀ (t : ℝ≥0) (A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))), MeasurableSet[Filtration.pathInduced Continuous t] A →
      (P₀.map (ContinuousPath.translate h) A = 0 ↔ P₀ A = 0)) ↔
      ∃ f : ℝ≥0 → EuclideanSpace ℝ (Fin d), IsCameronMartinDensity f h.1 := by
  exact Kallenberg.Internal.BrownianCalculus.map_translate_eq_zero_iff_iff_exists_isCameronMartinDensity hB h

/-- [kallenberg2021], Theorem 19.23 (iii): if `h = f · λ` with `f` in `L²_loc`, then
`P_h = 𝓔(f · B)_t · P₀` on `𝓕 t`, for every finite `t`. The process `f · B = ∑_i f^i · B^i` is a
stochastic integral for the completed filtration, `J i` is any version of `f^i · B^i`, and
`[f · B]_t = ∫_0^t |f|²`. The events are those of the filtration that is not completed; the equality
does not extend to `⨆ t, 𝓕 t`. -/
theorem map_translate_apply_eq_lintegral_realExponential (hB : IsBrownianVec ContinuousPath.eval P₀)
    {h : ContinuousPath (EuclideanSpace ℝ (Fin d))} {f : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hf : IsCameronMartinDensity f h.1) :
    (∃ J : Fin d → ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ, ∀ i,
      IsStochasticIntegral ((Filtration.pathInduced Continuous).completed P₀) P₀.completion
        (fun t x ↦ ContinuousPath.eval t x i) (fun t _ ↦ f t i) (J i)) ∧
      ∀ J : Fin d → ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ,
        (∀ i, IsStochasticIntegral ((Filtration.pathInduced Continuous).completed P₀) P₀.completion
          (fun t x ↦ ContinuousPath.eval t x i) (fun t _ ↦ f t i) (J i)) →
          ∀ (t : ℝ≥0) (A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))), MeasurableSet[Filtration.pathInduced Continuous t] A →
            P₀.map (ContinuousPath.translate h) A = ∫⁻ x in A, ENNReal.ofReal
              (realExponential (fun t x ↦ ∑ i, J i t x) (fun t _ ↦ ∫ s in Set.Ioc 0 t, ‖f s‖ ^ 2 ∂lebesgueNNReal) t x) ∂P₀ := by
  exact Kallenberg.Internal.BrownianCalculus.map_translate_apply_eq_lintegral_realExponential hB hf

/-- Theorem 19.23 does not hold for the filtration completed with all null sets of `P₀`, if `d ≥ 1`.
For some `h = f · λ` with `f` in `L²_loc`, for example `h_t = t e` with a unit vector `e`, there is
an event `A`, in the completed `𝓕 0`, with `P₀ A = 0` and `P_h A = 1`: that `B_t / t` tends to `e`.
So `P_h` and `P₀` are mutually singular, although they are equivalent on every `𝓕 t`. -/
theorem exists_isCameronMartinDensity_not_absolutelyContinuous_map_translate [NeZero d] (hB : IsBrownianVec ContinuousPath.eval P₀) :
    ∃ (h : ContinuousPath (EuclideanSpace ℝ (Fin d))) (f : ℝ≥0 → EuclideanSpace ℝ (Fin d))
      (A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))), IsCameronMartinDensity f h.1 ∧ MeasurableSet A ∧
        MeasurableSet[(Filtration.pathInduced Continuous).completed P₀ 0] A ∧ P₀ A = 0 ∧ P₀.map (ContinuousPath.translate h) A = 1 := by
  exact Kallenberg.Internal.BrownianCalculus.exists_isCameronMartinDensity_not_absolutelyContinuous_map_translate hB

end CameronMartin

end Kallenberg

