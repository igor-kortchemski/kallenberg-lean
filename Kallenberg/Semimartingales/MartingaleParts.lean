/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.PureJumpSemimartingaleProperties
public import Kallenberg.Internal.Semimartingales.CompensatedJumpSums
public import Kallenberg.Internal.Semimartingales.MartingaleOrthogonality
public import Kallenberg.Internal.Semimartingales.ContinuousMartingalePart
public import Kallenberg.Internal.Semimartingales.PureJumpBrackets
public import Kallenberg.Internal.Semimartingales.PureJumpCharacterization
public import Kallenberg.Internal.Semimartingales.CovariationDecomposition

/-! # Continuous and purely discontinuous parts

[kallenberg2021], 20.14, 20.15. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### 20.14: the continuous and purely discontinuous parts of a semi-martingale -/

section ContinuousPart

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], before Theorem 20.14: the definition of a purely discontinuous semi-martingale
does not depend on the decomposition `X = M + A`. -/
theorem isPurelyDiscontinuousSemimartingale_iff_of_decomposition (h𝓕 : 𝓕.IsCompleteFor P) {X M A : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingaleDecomposition 𝓕 P X M A) :
    IsPurelyDiscontinuousSemimartingale 𝓕 P X ↔ ∃ N : ℕ → ℝ≥0 → Ω → ℝ,
      (∀ n, IsLocalMartingale 𝓕 P (N n) ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ N n t ω) ∧ HasLocallyFiniteVariation P (N n)) ∧
        ∀ t : ℝ≥0, 0 < t →
          Tendsto (fun n ↦ ∫⁻ ω, runningSup (fun s ω ↦ M s ω - N n s ω) t ω ^ 2 ∂P) atTop (𝓝 0) := by
  exact Kallenberg.Internal.Semimartingales.isPurelyDiscontinuousSemimartingale_iff_of_decomposition h𝓕 hX

omit [𝓕.IsRightContinuous] in
/-- Check of `IsPurelyDiscontinuousSemimartingale`: an adapted regular process of locally finite
variation is purely discontinuous, even if it is continuous. -/
theorem isPurelyDiscontinuousSemimartingale_of_hasLocallyFiniteVariation {A : ℝ≥0 → Ω → ℝ}
    (hA : Adapted 𝓕 A) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω) (hfv : HasLocallyFiniteVariation P A) :
    IsPurelyDiscontinuousSemimartingale 𝓕 P A := by
  exact Kallenberg.Internal.Semimartingales.isPurelyDiscontinuousSemimartingale_of_hasLocallyFiniteVariation hA hcad hfv

/-- Check of `IsPurelyDiscontinuousSemimartingale`: a continuous local martingale is purely
discontinuous iff it is almost surely constant in time. -/
theorem isPurelyDiscontinuousSemimartingale_iff_of_isContinuousLocalMartingale (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) :
    IsPurelyDiscontinuousSemimartingale 𝓕 P M ↔ ∀ᵐ ω ∂P, ∀ t, M t ω = M 0 ω := by
  exact Kallenberg.Internal.Semimartingales.isPurelyDiscontinuousSemimartingale_iff_of_isContinuousLocalMartingale h𝓕 hM

/-- [kallenberg2021], before Theorem 20.14: a regular local martingale `M` of locally finite
variation is a compensated sum of jumps: with `A_t = ∑_{s ≤ t} ΔM_s`, the variation of `A` is
locally integrable, and `M = M_0 + A - B`, where `B` is the compensator of `A`. -/
theorem indistinguishable_finiteVariationJumpPart_sub_of_isSignedCompensator (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hfv : HasLocallyFiniteVariation P M) :
    HasLocallyIntegrableVariation 𝓕 P (finiteVariationJumpPart M) ∧
      (∃ B : ℝ≥0 → Ω → ℝ, IsSignedCompensator 𝓕 P (finiteVariationJumpPart M) B) ∧
      ∀ B : ℝ≥0 → Ω → ℝ, IsSignedCompensator 𝓕 P (finiteVariationJumpPart M) B →
        Indistinguishable P M fun t ω ↦ M 0 ω + finiteVariationJumpPart M t ω - B t ω := by
  exact Kallenberg.Internal.Semimartingales.indistinguishable_finiteVariationJumpPart_sub_of_isSignedCompensator h𝓕 hM hcad hfv

/-- [kallenberg2021], Theorem 20.14 (i) (Yoeurp, Meyer): a semi-martingale `X` is almost surely a
sum `X_0 + Xc + Xd`, where `Xc` is a continuous local martingale, `0` at time `0`, and `Xd` is a
purely discontinuous semi-martingale. Both processes are almost surely unique. -/
theorem exists_continuous_add_purelyDiscontinuous_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingale 𝓕 P X) :
    (∃ Xc Xd : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P Xc ∧ (∀ᵐ ω ∂P, Xc 0 ω = 0) ∧
      IsPurelyDiscontinuousSemimartingale 𝓕 P Xd ∧ Indistinguishable P X fun t ω ↦ X 0 ω + Xc t ω + Xd t ω) ∧
      ∀ Xc Xd Yc Yd : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P Xc → (∀ᵐ ω ∂P, Xc 0 ω = 0) →
        IsPurelyDiscontinuousSemimartingale 𝓕 P Xd → Indistinguishable P X (fun t ω ↦ X 0 ω + Xc t ω + Xd t ω) →
          IsContinuousLocalMartingale 𝓕 P Yc → (∀ᵐ ω ∂P, Yc 0 ω = 0) →
            IsPurelyDiscontinuousSemimartingale 𝓕 P Yd → Indistinguishable P X (fun t ω ↦ X 0 ω + Yc t ω + Yd t ω) →
              Indistinguishable P Xc Yc ∧ Indistinguishable P Xd Yd := by
  exact Kallenberg.Internal.Semimartingales.exists_continuous_add_purelyDiscontinuous_and_unique h𝓕 hX

/-- [kallenberg2021], Theorem 20.14 (i), for the relation `IsContinuousMartingalePart`: a
semi-martingale `X` has a continuous martingale part `X^c`, and it is almost surely unique. For a
continuous semi-martingale with canonical decomposition `M + A`, it is `M - M_0`. -/
theorem exists_isContinuousMartingalePart_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X) :
    (∃ Y : ℝ≥0 → Ω → ℝ, IsContinuousMartingalePart 𝓕 P X Y) ∧
      (∀ Y Y' : ℝ≥0 → Ω → ℝ, IsContinuousMartingalePart 𝓕 P X Y → IsContinuousMartingalePart 𝓕 P X Y' → Indistinguishable P Y Y') ∧
      ∀ M A : ℝ≥0 → Ω → ℝ, IsContinuousSemimartingaleDecomposition 𝓕 P X M A →
        IsContinuousMartingalePart 𝓕 P X fun t ω ↦ M t ω - M 0 ω := by
  exact Kallenberg.Internal.Semimartingales.exists_isContinuousMartingalePart_and_unique h𝓕 hX

/-- [kallenberg2021], Theorem 20.14 (ii): `[X^c] = [X]^c` and `[X^d] = [X]^d`. Here `Y = X^c`,
`X^d = X - X_0 - Y`, and `Q = [X]`; the right-hand sides are the continuous part and the jump part
of the increasing process `Q`. -/
theorem isOptionalCovariation_finiteVariationContinuousPart_and_jumpPart (h𝓕 : 𝓕.IsCompleteFor P) {X Y Q : ℝ≥0 → Ω → ℝ}
    (hY : IsContinuousMartingalePart 𝓕 P X Y) (hQ : IsOptionalCovariation 𝓕 P X X Q) :
    IsOptionalCovariation 𝓕 P Y Y (finiteVariationContinuousPart Q) ∧
      IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω - X 0 ω - Y t ω) (fun t ω ↦ X t ω - X 0 ω - Y t ω) (finiteVariationJumpPart Q) := by
  exact Kallenberg.Internal.Semimartingales.isOptionalCovariation_finiteVariationContinuousPart_and_jumpPart h𝓕 hY hQ

/-- [kallenberg2021], proof of Theorem 20.14: if `N` is a continuous local martingale and `X` a
purely discontinuous semi-martingale, then `[N, X] = 0`. In particular `[X^c, X^d] = 0`. -/
theorem isOptionalCovariation_zero_of_isPurelyDiscontinuousSemimartingale (h𝓕 : 𝓕.IsCompleteFor P) {N X : ℝ≥0 → Ω → ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N) (hX : IsPurelyDiscontinuousSemimartingale 𝓕 P X) :
    IsOptionalCovariation 𝓕 P N X fun _ _ ↦ 0 := by
  exact Kallenberg.Internal.Semimartingales.isOptionalCovariation_zero_of_isPurelyDiscontinuousSemimartingale h𝓕 hN hX

/-- Characterizations that follow from Theorem 20.14: a semi-martingale `X` is purely discontinuous
iff `[X]` is the sum of its jumps, `[X] = [X]^d`, and iff `[N, X] = 0` for every continuous local
martingale `N`. -/
theorem isPurelyDiscontinuousSemimartingale_iff (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ} (hQ : IsOptionalCovariation 𝓕 P X X Q) :
    (IsPurelyDiscontinuousSemimartingale 𝓕 P X ↔ Indistinguishable P Q (finiteVariationJumpPart Q)) ∧
      (IsPurelyDiscontinuousSemimartingale 𝓕 P X ↔
        ∀ N : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P N → IsOptionalCovariation 𝓕 P N X fun _ _ ↦ 0) := by
  exact Kallenberg.Internal.Semimartingales.isPurelyDiscontinuousSemimartingale_iff h𝓕 hQ

end ContinuousPart

/-! ### 20.15: decomposition of the covariation -/

section CovariationDecomposition

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Corollary 20.15 (i): for a semi-martingale `X`, `X^c` is the almost surely
unique continuous local martingale `Y`, `0` at time `0`, such that `[X - Y]` is almost surely purely
discontinuous, that is, equal to the sum of its jumps. -/
theorem isContinuousMartingalePart_iff_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X) :
    (∀ Y : ℝ≥0 → Ω → ℝ, IsContinuousMartingalePart 𝓕 P X Y ↔ IsContinuousLocalMartingale 𝓕 P Y ∧ (∀ᵐ ω ∂P, Y 0 ω = 0) ∧
      ∃ Q : ℝ≥0 → Ω → ℝ, IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω - Y t ω) (fun t ω ↦ X t ω - Y t ω) Q ∧
        Indistinguishable P Q (finiteVariationJumpPart Q)) ∧
      ∀ Y Y' Q Q' : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P Y → (∀ᵐ ω ∂P, Y 0 ω = 0) →
        IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω - Y t ω) (fun t ω ↦ X t ω - Y t ω) Q →
          Indistinguishable P Q (finiteVariationJumpPart Q) → IsContinuousLocalMartingale 𝓕 P Y' → (∀ᵐ ω ∂P, Y' 0 ω = 0) →
            IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω - Y' t ω) (fun t ω ↦ X t ω - Y' t ω) Q' →
              Indistinguishable P Q' (finiteVariationJumpPart Q') → Indistinguishable P Y Y' := by
  exact Kallenberg.Internal.Semimartingales.isContinuousMartingalePart_iff_and_unique h𝓕 hX

/-- [kallenberg2021], Corollary 20.15 (ii): almost surely, for all `t`,
`[X, Y]_t = [X^c, Y^c]_t + ∑_{s ≤ t} ΔX_s ΔY_s`, and the sum converges absolutely. Here `C = [X, Y]`
and `D = [X^c, Y^c]`. -/
theorem ae_optionalCovariation_eq_add_tsum (h𝓕 : 𝓕.IsCompleteFor P) {X Y Xc Yc C D : ℝ≥0 → Ω → ℝ}
    (hXc : IsContinuousMartingalePart 𝓕 P X Xc) (hYc : IsContinuousMartingalePart 𝓕 P Y Yc)
    (hC : IsOptionalCovariation 𝓕 P X Y C) (hD : IsOptionalCovariation 𝓕 P Xc Yc D) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (Summable fun s : Set.Iic t ↦ |pathJump (fun r ↦ X r ω) (s : ℝ≥0) * pathJump (fun r ↦ Y r ω) (s : ℝ≥0)|) ∧
        C t ω = D t ω + ∑' s : Set.Iic t, pathJump (fun r ↦ X r ω) (s : ℝ≥0) * pathJump (fun r ↦ Y r ω) (s : ℝ≥0) := by
  exact Kallenberg.Internal.Semimartingales.ae_optionalCovariation_eq_add_tsum h𝓕 hXc hYc hC hD

/-- [kallenberg2021], Corollary 20.15, last sentence, first part: `(V · X)^c = V · X^c` for a
semi-martingale `X` and `V` locally bounded and predictable. Here `Y = V · X`, and the two sides
have the same versions. -/
theorem isContinuousMartingalePart_predictableIntegral_iff (h𝓕 : 𝓕.IsCompleteFor P) {X Xc V Y : ℝ≥0 → Ω → ℝ}
    (hXc : IsContinuousMartingalePart 𝓕 P X Xc) (hY : IsPredictableIntegral 𝓕 P X V Y) (I : ℝ≥0 → Ω → ℝ) :
    IsContinuousMartingalePart 𝓕 P Y I ↔ IsPredictableIntegral 𝓕 P Xc V I := by
  exact Kallenberg.Internal.Semimartingales.isContinuousMartingalePart_predictableIntegral_iff h𝓕 hXc hY I

/-- [kallenberg2021], Corollary 20.15, last sentence, second part: `[X^c, Y^c] = [X, Y]^c`. The
right-hand side is the continuous part of the process `C = [X, Y]` of locally finite variation. -/
theorem isOptionalCovariation_of_isContinuousMartingalePart (h𝓕 : 𝓕.IsCompleteFor P) {X Y Xc Yc C : ℝ≥0 → Ω → ℝ}
    (hXc : IsContinuousMartingalePart 𝓕 P X Xc) (hYc : IsContinuousMartingalePart 𝓕 P Y Yc)
    (hC : IsOptionalCovariation 𝓕 P X Y C) : IsOptionalCovariation 𝓕 P Xc Yc (finiteVariationContinuousPart C) := by
  exact Kallenberg.Internal.Semimartingales.isOptionalCovariation_of_isContinuousMartingalePart h𝓕 hXc hYc hC

end CovariationDecomposition

end Kallenberg

