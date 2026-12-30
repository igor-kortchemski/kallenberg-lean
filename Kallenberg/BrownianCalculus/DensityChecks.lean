/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.LocalDensityChecks
public import Kallenberg.Internal.BrownianCalculus.BrownianPathChecks
public import Kallenberg.Internal.BrownianCalculus.CompletedFiltration
public import Kallenberg.Internal.BrownianCalculus.CadlagDensity

/-! # Checks of change-of-measure definitions

[kallenberg2021], 9.28, 19.18, 19.19, 19.23. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
/-- Check of `IsLocalDensity`: for an adapted process that is nonnegative almost surely, it is the
equality `Q = Z_t · P` between the restrictions to `𝓕 t`, for every `t`. -/
theorem isLocalDensity_iff_trim {Z : ℝ≥0 → Ω → ℝ} (hZ : StronglyAdapted 𝓕 Z) (h0 : ∀ t, ∀ᵐ ω ∂P, 0 ≤ Z t ω) :
    IsLocalDensity 𝓕 P Q Z ↔
      ∀ t, Q.trim (𝓕.le t) = (P.trim (𝓕.le t)).withDensity fun ω ↦ ENNReal.ofReal (Z t ω) := by
  exact Kallenberg.Internal.BrownianCalculus.isLocalDensity_iff_trim hZ h0

/-- [kallenberg2021], before Lemma 19.18: a process `Z` with `Q = Z_t · P` on `𝓕 t` for every `t`
exists iff `Q ≪ P` on every `𝓕 t`; each `Z_t` is then unique almost surely for `P`, hence for `Q`.
-/
theorem exists_isLocalDensity_iff_and_unique :
    ((∃ Z : ℝ≥0 → Ω → ℝ, IsLocalDensity 𝓕 P Q Z) ↔ ∀ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A → P A = 0 → Q A = 0) ∧
      ∀ Z Z' : ℝ≥0 → Ω → ℝ, IsLocalDensity 𝓕 P Q Z → IsLocalDensity 𝓕 P Q Z' → ∀ t, Z t =ᵐ[P] Z' t ∧ Z t =ᵐ[Q] Z' t := by
  exact Kallenberg.Internal.BrownianCalculus.exists_isLocalDensity_iff_and_unique

/-- [kallenberg2021], before Lemma 19.18, by Theorem 9.28: if `𝓕` is right-continuous and complete
for `P`, the density process has a version with right-continuous paths with left limits, for every
`ω`. -/
theorem exists_isLocalDensity_isCadlag [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hQP : ∀ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A → P A = 0 → Q A = 0) :
    ∃ Z : ℝ≥0 → Ω → ℝ, IsLocalDensity 𝓕 P Q Z ∧ ∀ ω, IsCadlag fun t ↦ Z t ω := by
  exact Kallenberg.Internal.BrownianCalculus.exists_isLocalDensity_isCadlag h𝓕 hQP

/-- A consequence of completeness, for the null sets of the whole space: if `𝓕` is complete for `P`
and `Q = Z_t · P` on `𝓕 t` for every `t`, then `Q ≪ P` on the whole σ-field, and `Z` is uniformly
integrable. So both sides of Lemma 19.18 (ii) are then true. Without completeness this fails, see
`exists_isCameronMartinDensity_not_absolutelyContinuous_map_translate`. -/
theorem absolutelyContinuous_and_uniformIntegrable_of_isLocalDensity (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℝ} (hZ : IsLocalDensity 𝓕 P Q Z) :
    Q ≪ P ∧ UniformIntegrable Z 1 P := by
  exact Kallenberg.Internal.BrownianCalculus.absolutelyContinuous_and_uniformIntegrable_of_isLocalDensity h𝓕 hZ

omit [IsProbabilityMeasure P] in
/-- Passage to the completed space, for the measure `Q`: if `𝓕` is right-continuous, then
`𝓕.completed Q` is right-continuous and complete for `Q.completion`, so that the results of Chapter
18 apply to it; and a continuous local martingale, or a continuous semi-martingale, for `𝓕` and `Q`
is one for `𝓕.completed Q`. -/
theorem isRightContinuous_completed_and_isContinuousLocalMartingale_completed [𝓕.IsRightContinuous] :
    (𝓕.completed Q).IsRightContinuous ∧ (𝓕.completed Q).IsCompleteFor Q.completion ∧
      ∀ X : ℝ≥0 → Ω → ℝ,
        (IsContinuousLocalMartingale 𝓕 Q X → IsContinuousLocalMartingale (𝓕.completed Q) Q.completion X) ∧
          (IsContinuousSemimartingale 𝓕 Q X → IsContinuousSemimartingale (𝓕.completed Q) Q.completion X) := by
  exact Kallenberg.Internal.BrownianCalculus.isRightContinuous_completed_and_isContinuousLocalMartingale_completed

/-- Check of `halfExp`: it is `exp (x / 2)` for `x < ∞`, and `∞` for `x = ∞`. -/
theorem halfExp_top_and_halfExp_coe : halfExp ∞ = ∞ ∧ ∀ x : ℝ≥0, halfExp x = ENNReal.ofReal (Real.exp (x / 2)) := by
  exact Kallenberg.Internal.BrownianCalculus.halfExp_top_and_halfExp_coe

/-- Check of `Filtration.pathInduced`: its right-continuous version is the filtration of Chapter 11.
-/
theorem rightCont_pathInduced {S : Type*} [MeasurableSpace S] (C : (ℝ≥0 → S) → Prop) :
    (Filtration.pathInduced C).rightCont = Filtration.pathRightCont C := by
  exact Kallenberg.Internal.BrownianCalculus.rightCont_pathInduced C

/-- Check of `ContinuousPath.translate`: the translation is measurable; and if the canonical process
`B` is a Brownian motion for `P₀`, then `B - h` is a Brownian motion for the measure `P_h`. -/
theorem measurable_translate_and_isBrownianVec {d : ℕ} (h : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    Measurable (ContinuousPath.translate h) ∧ ∀ P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d))),
      IsBrownianVec ContinuousPath.eval P₀ →
        IsBrownianVec (fun t x ↦ ContinuousPath.eval t x - h.1 t) (P₀.map (ContinuousPath.translate h)) := by
  exact Kallenberg.Internal.BrownianCalculus.measurable_translate_and_isBrownianVec h

/-- Check of `IsCameronMartinDensity`: such a path `h` is continuous and starts at `0`, its density
is integrable on every `(0, t]`, so that the integral has no arbitrary value, and this density is
unique almost everywhere. -/
theorem continuous_and_ae_eq_of_isCameronMartinDensity {d : ℕ} {f h : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hf : IsCameronMartinDensity f h) :
    Continuous h ∧ h 0 = 0 ∧ (∀ t : ℝ≥0, IntegrableOn f (Set.Ioc 0 t) lebesgueNNReal) ∧
      ∀ g : ℝ≥0 → EuclideanSpace ℝ (Fin d), IsCameronMartinDensity g h → f =ᵐ[lebesgueNNReal] g := by
  exact Kallenberg.Internal.BrownianCalculus.continuous_and_ae_eq_of_isCameronMartinDensity hf

end Checks

/-! ### 19.20 and 19.21: transformation of the drift, preservation properties -/

section Girsanov

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ}

/-! The same results with no completeness. The measure `Q` need not be absolutely continuous with
respect to `P` on the whole σ-field. The paths are regular for every `ω`. Integrals for `P` are
taken for the filtration completed for `P`, those for `Q` for the filtration completed for `Q`. -/

end Girsanov

end Kallenberg

