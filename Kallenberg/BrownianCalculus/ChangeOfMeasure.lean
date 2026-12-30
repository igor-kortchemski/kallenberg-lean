/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.DensityMartingales
public import Kallenberg.Internal.BrownianCalculus.DensityUniformIntegrability
public import Kallenberg.Internal.BrownianCalculus.DensityAtStoppingTimes
public import Kallenberg.Internal.BrownianCalculus.LocalMartingaleChangeMeasure
public import Kallenberg.Internal.BrownianCalculus.DensityMartingaleCounterexample
public import Kallenberg.Internal.BrownianCalculus.PositiveDensity
public import Kallenberg.Internal.BrownianCalculus.DensityPathMeasure

/-! # Change of measure for martingales

[kallenberg2021], 19.18, 19.19. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 19.18: change of measure -/

section ChangeOfMeasure

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}
  {Z : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], Lemma 19.18 (i): if `Q = Z_t · P` on `𝓕 t` for every `t`, then `Z` is a
martingale for `P`. No condition on the filtration is needed. -/
theorem martingale_of_isLocalDensity (hZ : IsLocalDensity 𝓕 P Q Z) : Martingale Z 𝓕 P := by
  exact Kallenberg.Internal.BrownianCalculus.martingale_of_isLocalDensity hZ

/-- [kallenberg2021], Lemma 19.18 (ii): `Z` is uniformly integrable for `P` iff `Q ≪ P` on
`𝓕_∞ = ⨆ t, 𝓕 t`. No condition on the filtration is needed; if it is complete for `P`, both sides
are true, see `absolutelyContinuous_and_uniformIntegrable_of_isLocalDensity`. -/
theorem uniformIntegrable_iff_of_isLocalDensity (hZ : IsLocalDensity 𝓕 P Q Z) :
    UniformIntegrable Z 1 P ↔ ∀ A : Set Ω, MeasurableSet[⨆ t, 𝓕 t] A → P A = 0 → Q A = 0 := by
  exact Kallenberg.Internal.BrownianCalculus.uniformIntegrable_iff_of_isLocalDensity hZ

/-- [kallenberg2021], proof of Lemma 19.18 (ii): if `Z` is uniformly integrable for `P`, it has a
limit `ζ` in `L¹(P)`, measurable for `𝓕_∞`, with `Q = ζ · P` on `𝓕_∞` and `Z_t = E_P (ζ | 𝓕 t)`
almost surely for `P`. -/
theorem exists_terminal_of_isLocalDensity (hZ : IsLocalDensity 𝓕 P Q Z) (hUI : UniformIntegrable Z 1 P) :
    ∃ ζ : Ω → ℝ, StronglyMeasurable[⨆ t, 𝓕 t] ζ ∧ Integrable ζ P ∧ (∀ᵐ ω ∂P, 0 ≤ ζ ω) ∧
      Tendsto (fun t ↦ eLpNorm (fun ω ↦ Z t ω - ζ ω) 1 P) atTop (𝓝 0) ∧ (∀ t, Z t =ᵐ[P] P[ζ | 𝓕 t]) ∧
        ∀ A : Set Ω, MeasurableSet[⨆ t, 𝓕 t] A → Q A = ∫⁻ ω in A, ENNReal.ofReal (ζ ω) ∂P := by
  exact Kallenberg.Internal.BrownianCalculus.exists_terminal_of_isLocalDensity hZ hUI

/-- [kallenberg2021], Lemma 19.18 (iii): an adapted process `X` is a martingale for `Q` iff `X Z` is
a martingale for `P`. Integrability is part of both sides. No condition on the filtration is needed.
-/
theorem martingale_iff_martingale_mul_of_isLocalDensity (hZ : IsLocalDensity 𝓕 P Q Z) {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) :
    Martingale X 𝓕 Q ↔ Martingale (fun t ω ↦ X t ω * Z t ω) 𝓕 P := by
  exact Kallenberg.Internal.BrownianCalculus.martingale_iff_martingale_mul_of_isLocalDensity hZ hX

/-- [kallenberg2021], Lemma 19.18 (iv): if the paths of `Z` are right-continuous, almost surely for
`P`, then `Q = Z_τ · P` on `𝓕_τ ∩ {τ < ∞}` for every optional time `τ`. The σ-field `𝓕_τ` is that of
the book, and only finite values of `τ` are used. No condition on the filtration is needed. -/
theorem measure_inter_lt_top_eq_lintegral_stoppedValue (hZ : IsLocalDensity 𝓕 P Q Z)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {A : Set Ω}
    (hA : MeasurableSet[hτ.ambientSpace] A) :
    Q (A ∩ {ω | τ ω < ⊤}) = ∫⁻ ω in A ∩ {ω | τ ω < ⊤}, ENNReal.ofReal (stoppedValue Z τ ω) ∂P := by
  exact Kallenberg.Internal.BrownianCalculus.measure_inter_lt_top_eq_lintegral_stoppedValue hZ hrc hτ hA

/-- [kallenberg2021], proof of Lemma 19.18 (v): for one fixed optional time `τ`, the stopped process
`X^τ` is a martingale for `Q` iff `(X Z)^τ` is a martingale for `P`. The paths of `X` and `Z` are
right-continuous for every `ω`, and no condition on the filtration is needed. -/
theorem martingale_stoppedProcess_iff_of_isLocalDensity (hZ : IsLocalDensity 𝓕 P Q Z) (hZrc : ∀ ω, IsRightContinuous fun t ↦ Z t ω)
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (hXrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    Martingale (stoppedProcess X τ) 𝓕 Q ↔ Martingale (stoppedProcess (fun t ω ↦ X t ω * Z t ω) τ) 𝓕 P := by
  exact Kallenberg.Internal.BrownianCalculus.martingale_stoppedProcess_iff_of_isLocalDensity hZ hZrc hX hXrc hτ

/-- [kallenberg2021], Lemma 19.18 (v), for a filtration complete for `P`: let the paths of `Z` and
of the adapted process `X` be right-continuous, almost surely for `P`. If `X Z` is a local
martingale for `P`, then `X` is a local martingale for `Q`. The converse can fail: see
`exists_isLocalMartingale_not_isLocalMartingale_mul`. The variable `X_0` need not be integrable. -/
theorem isLocalMartingale_of_isLocalMartingale_mul_of_isLocalDensity (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω) {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) (hXZ : IsLocalMartingale 𝓕 P fun t ω ↦ X t ω * Z t ω) :
    IsLocalMartingale 𝓕 Q X := by
  exact Kallenberg.Internal.BrownianCalculus.isLocalMartingale_of_isLocalMartingale_mul_of_isLocalDensity h𝓕 hZ hZrc hX hXrc hXZ

/-- [kallenberg2021], Lemma 19.18 (v), with no condition on the filtration: the paths of `Z` and `X`
are right-continuous for every `ω`. Here `Q` need not be absolutely continuous with respect to `P`
on the whole σ-field. -/
theorem isLocalMartingale_of_isLocalMartingale_mul_of_isRightContinuous (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZrc : ∀ ω, IsRightContinuous fun t ↦ Z t ω) {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (hXrc : ∀ ω, IsRightContinuous fun t ↦ X t ω)
    (hXZ : IsLocalMartingale 𝓕 P fun t ω ↦ X t ω * Z t ω) : IsLocalMartingale 𝓕 Q X := by
  exact Kallenberg.Internal.BrownianCalculus.isLocalMartingale_of_isLocalMartingale_mul_of_isRightContinuous hZ hZrc hX hXrc hXZ

/-- [kallenberg2021], Lemma 19.18 (v), the equivalence of the book, under the further hypothesis
that `P ≪ Q` on every `𝓕 t`. The filtration is complete for `P`, and the paths are right-continuous
almost surely for `P`. -/
theorem isLocalMartingale_iff_isLocalMartingale_mul_of_isLocalDensity (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hPQ : ∀ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A → Q A = 0 → P A = 0) (hZrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω)
    {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X) (hXrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) :
    IsLocalMartingale 𝓕 Q X ↔ IsLocalMartingale 𝓕 P fun t ω ↦ X t ω * Z t ω := by
  exact Kallenberg.Internal.BrownianCalculus.isLocalMartingale_iff_isLocalMartingale_mul_of_isLocalDensity h𝓕 hZ hPQ hZrc hX hXrc

/-- The converse in Lemma 19.18 (v) can fail: `X` may be a local martingale for `Q` although `X Z`
is not one for `P`. This happens on a countable space, for a right-continuous and complete
filtration, with `Q ≪ P` on the whole σ-field, a bounded density process with `Z_0 = 1`, and regular
paths. The localizing times tend to infinity almost surely for `Q`, but not for `P`. -/
theorem exists_isLocalMartingale_not_isLocalMartingale_mul :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P Q : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (Z X : ℝ≥0 → Ω → ℝ),
      Countable Ω ∧ IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ Q ≪ P ∧
        IsLocalDensity 𝓕 P Q Z ∧ (∀ ω, IsCadlag fun t ↦ Z t ω) ∧ (∃ C : ℝ, ∀ t ω, |Z t ω| ≤ C) ∧ (∀ ω, Z 0 ω = 1) ∧
          Adapted 𝓕 X ∧ (∀ ω, IsCadlag fun t ↦ X t ω) ∧ (∀ ω, X 0 ω = 0) ∧
            IsLocalMartingale 𝓕 Q X ∧ ¬ IsLocalMartingale 𝓕 P fun t ω ↦ X t ω * Z t ω := by
  exact Kallenberg.Internal.BrownianCalculus.exists_isLocalMartingale_not_isLocalMartingale_mul

omit [IsProbabilityMeasure Q] in
/-- [kallenberg2021], Lemma 19.18 (vi), for a filtration complete for `P`: if the paths of `Z` are
right-continuous, almost surely for `P`, then almost surely for `Q`, `inf_{s ≤ t} Z_s > 0` for all
`t` together. For `P` this may fail. If the set of values were not bounded below, the infimum would
be `0` in Lean and the inequality false. -/
theorem ae_forall_iInf_pos_of_isLocalDensity (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω) : ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, 0 < ⨅ s : Set.Iic t, Z s ω := by
  exact Kallenberg.Internal.BrownianCalculus.ae_forall_iInf_pos_of_isLocalDensity h𝓕 hZ hrc

omit [IsProbabilityMeasure Q] in
/-- [kallenberg2021], Lemma 19.18 (vi), with no condition on the filtration: the paths of `Z` are
right-continuous for every `ω`. -/
theorem ae_forall_iInf_pos_of_isLocalDensity_of_isRightContinuous (hZ : IsLocalDensity 𝓕 P Q Z) (hrc : ∀ ω, IsRightContinuous fun t ↦ Z t ω) :
    ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, 0 < ⨅ s : Set.Iic t, Z s ω := by
  exact Kallenberg.Internal.BrownianCalculus.ae_forall_iInf_pos_of_isLocalDensity_of_isRightContinuous hZ hrc

end ChangeOfMeasure

/-! ### 19.19: existence of the measure -/

section Existence

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]

/-- [kallenberg2021], Lemma 19.19: let `P` be a probability measure on the space of right-continuous
paths with left limits in a Polish space `S`, with the filtration `𝓕` induced by the coordinate
process, not completed. Every martingale `Z ≥ 0` for `P` and `𝓕`, with `Z_0 = 1`, is the density
process of a probability measure `Q`: `Q = Z_t · P` on `𝓕 t` for every `t`. The two conditions on
`Z` hold almost surely for `P`, at each time. -/
theorem exists_isLocalDensity_cadlagPath {P : Measure (CadlagPath S)} [IsProbabilityMeasure P] {Z : ℝ≥0 → CadlagPath S → ℝ}
    (hZ : Martingale Z (Filtration.pathInduced IsCadlag) P) (h0 : ∀ t, ∀ᵐ x ∂P, 0 ≤ Z t x) (h1 : ∀ᵐ x ∂P, Z 0 x = 1) :
    ∃ Q : Measure (CadlagPath S), IsProbabilityMeasure Q ∧ IsLocalDensity (Filtration.pathInduced IsCadlag) P Q Z := by
  exact Kallenberg.Internal.BrownianCalculus.exists_isLocalDensity_cadlagPath hZ h0 h1

/-- [kallenberg2021], Lemma 19.19, for the space of continuous paths, as it is used in the proof of
Theorem 19.23. -/
theorem exists_isLocalDensity_continuousPath {P : Measure (ContinuousPath S)} [IsProbabilityMeasure P] {Z : ℝ≥0 → ContinuousPath S → ℝ}
    (hZ : Martingale Z (Filtration.pathInduced Continuous) P) (h0 : ∀ t, ∀ᵐ x ∂P, 0 ≤ Z t x) (h1 : ∀ᵐ x ∂P, Z 0 x = 1) :
    ∃ Q : Measure (ContinuousPath S), IsProbabilityMeasure Q ∧ IsLocalDensity (Filtration.pathInduced Continuous) P Q Z := by
  exact Kallenberg.Internal.BrownianCalculus.exists_isLocalDensity_continuousPath hZ h0 h1

end Existence

/-! ### 19.20 and 19.21: transformation of the drift, preservation properties -/

section Girsanov

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous] {Z : ℝ≥0 → Ω → ℝ}

/-! The same results with no completeness. The measure `Q` need not be absolutely continuous with
respect to `P` on the whole σ-field. The paths are regular for every `ω`. Integrals for `P` are
taken for the filtration completed for `P`, those for `Q` for the filtration completed for `Q`. -/

end Girsanov

end Kallenberg

