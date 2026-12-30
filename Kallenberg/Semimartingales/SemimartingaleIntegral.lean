/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.SemimartingaleDefinitionChecks
public import Kallenberg.Internal.Semimartingales.ContinuousSemimartingaleParts
public import Kallenberg.Internal.Semimartingales.CanonicalDecomposition
public import Kallenberg.Internal.Semimartingales.MartingaleJumpTruncation
public import Kallenberg.Internal.Semimartingales.BoundedJumpDecomposition
public import Kallenberg.Internal.Semimartingales.SemimartingaleIntegralExistence
public import Kallenberg.Internal.Semimartingales.StepProcessIntegral
public import Kallenberg.Internal.Semimartingales.IntegralBilinearity
public import Kallenberg.Internal.Semimartingales.IntegralChainRule
public import Kallenberg.Internal.Semimartingales.IntegralDominatedConvergence
public import Kallenberg.Internal.Semimartingales.LocalMartingaleIntegralClosure
public import Kallenberg.Internal.Semimartingales.ContinuousIntegralAgreement

/-! # Integration with respect to semimartingales

[kallenberg2021], 20.4, 20.5. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### Before 20.4: semi-martingales -/

section SemimartingaleChecks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Check of `IsSemimartingale`: right-continuity of the paths of `X` and `M` is enough. The left
limits, and the regularity of `A`, then follow. -/
theorem isSemimartingale_iff_isRightContinuous {X : ℝ≥0 → Ω → ℝ} :
    IsSemimartingale 𝓕 P X ↔ Adapted 𝓕 X ∧ (∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) ∧ ∃ M A : ℝ≥0 → Ω → ℝ,
      IsLocalMartingale 𝓕 P M ∧ (∀ᵐ ω ∂P, IsRightContinuous fun t ↦ M t ω) ∧ Adapted 𝓕 A ∧ (∀ᵐ ω ∂P, A 0 ω = 0) ∧
        HasLocallyFiniteVariation P A ∧ Indistinguishable P X fun t ω ↦ M t ω + A t ω := by
  exact Kallenberg.Internal.Semimartingales.isSemimartingale_iff_isRightContinuous

/-- Check of `IsSemimartingale`: regular local martingales, and adapted regular processes of locally
finite variation with any initial value, are semi-martingales, and the semi-martingales form a
linear space. -/
theorem isSemimartingale_of_isLocalMartingale_and_linear (h𝓕 : 𝓕.IsCompleteFor P) :
    (∀ M : ℝ≥0 → Ω → ℝ, IsLocalMartingale 𝓕 P M → (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) → IsSemimartingale 𝓕 P M) ∧
      (∀ A : ℝ≥0 → Ω → ℝ, Adapted 𝓕 A → (∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω) → HasLocallyFiniteVariation P A →
        IsSemimartingale 𝓕 P A) ∧
      ∀ X Y : ℝ≥0 → Ω → ℝ, IsSemimartingale 𝓕 P X → IsSemimartingale 𝓕 P Y → ∀ a b : ℝ,
        IsSemimartingale 𝓕 P fun t ω ↦ a * X t ω + b * Y t ω := by
  exact Kallenberg.Internal.Semimartingales.isSemimartingale_of_isLocalMartingale_and_linear h𝓕

/-- Check of `IsSemimartingale`: the continuous semi-martingales of Chapter 18 are the
semi-martingales with almost surely continuous paths. -/
theorem isContinuousSemimartingale_iff_isSemimartingale (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} :
    IsContinuousSemimartingale 𝓕 P X ↔ IsSemimartingale 𝓕 P X ∧ ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
  exact Kallenberg.Internal.Semimartingales.isContinuousSemimartingale_iff_isSemimartingale h𝓕

/-- [kallenberg2021], before Theorem 20.7: a process `X` in `ℝ^d` is a semi-martingale iff it is
adapted and almost surely, at all times together, a sum `M + A` of a local martingale `M` in `ℝ^d`
and an adapted process `A` in `ℝ^d` of locally finite variation, `0` at time `0`, both with regular
paths. The values of `X` may be in any normed space `E` with coordinates `e`: for `e` the identity,
`E` is `Fin d → ℝ`; for `e = EuclideanSpace.equiv (Fin d) ℝ` it is `EuclideanSpace ℝ (Fin d)`, the
space used for the laws of processes, as in Corollary 16.10. The condition `A_0 = 0` can be dropped
on the right, since `A_0` can be moved to `M`. -/
theorem isVectorSemimartingale_iff_exists_decomposition (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (e : E ≃L[ℝ] (Fin d → ℝ)) {X : ℝ≥0 → Ω → E} :
    IsVectorSemimartingale 𝓕 P (fun t ω ↦ e (X t ω)) ↔ Adapted 𝓕 X ∧ ∃ M A : ℝ≥0 → Ω → E,
      IsLocalMartingale 𝓕 P M ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) ∧ Adapted 𝓕 A ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω) ∧
        (∀ᵐ ω ∂P, A 0 ω = 0) ∧ (∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ) ∧
          Indistinguishable P X fun t ω ↦ M t ω + A t ω := by
  exact Kallenberg.Internal.Semimartingales.isVectorSemimartingale_iff_exists_decomposition h𝓕 e

/-- [kallenberg2021], before Theorem 20.4: if `X = M + A` where the variation of `A` is locally
integrable, and `B` is the compensator of `A`, then `X = (M + A - B) + B` is a canonical
decomposition of `X`. -/
theorem isSpecialSemimartingaleDecomposition_of_isSignedCompensator (h𝓕 : 𝓕.IsCompleteFor P) {X M A B : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingaleDecomposition 𝓕 P X M A) (hB : IsSignedCompensator 𝓕 P A B) :
    IsSpecialSemimartingaleDecomposition 𝓕 P X (fun t ω ↦ M t ω + A t ω - B t ω) B := by
  exact Kallenberg.Internal.Semimartingales.isSpecialSemimartingaleDecomposition_of_isSignedCompensator h𝓕 hX hB

/-- [kallenberg2021], before Theorem 20.4: `X` is a special semi-martingale iff it has a
decomposition `M + A` where the variation of `A` is locally integrable. The canonical decomposition
is almost surely unique. -/
theorem isSpecialSemimartingale_iff_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} :
    (IsSpecialSemimartingale 𝓕 P X ↔ ∃ M A : ℝ≥0 → Ω → ℝ, IsSemimartingaleDecomposition 𝓕 P X M A ∧
      HasLocallyIntegrableVariation 𝓕 P A) ∧
      ∀ M A M' A' : ℝ≥0 → Ω → ℝ, IsSpecialSemimartingaleDecomposition 𝓕 P X M A →
        IsSpecialSemimartingaleDecomposition 𝓕 P X M' A' → Indistinguishable P M M' ∧ Indistinguishable P A A' := by
  exact Kallenberg.Internal.Semimartingales.isSpecialSemimartingale_iff_and_unique h𝓕

/-- [kallenberg2021], before Theorem 20.4: a local sub-martingale with right-continuous paths is a
special semi-martingale. The predictable part of its canonical decomposition is almost surely
nondecreasing. -/
theorem isSpecialSemimartingale_of_isLocalSubmartingale (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsLocalSubmartingale 𝓕 P X) (hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω) :
    ∃ M A : ℝ≥0 → Ω → ℝ, IsSpecialSemimartingaleDecomposition 𝓕 P X M A ∧ ∀ᵐ ω ∂P, Monotone fun t ↦ A t ω := by
  exact Kallenberg.Internal.Semimartingales.isSpecialSemimartingale_of_isLocalSubmartingale h𝓕 hX hrc

/-- [kallenberg2021], proof of Theorem 20.4: if the jumps of a regular local martingale `M` are
bounded, then `M - M_0` is a local `L²`-martingale. For `M` itself this can fail, since `M_0` need
not be in `L²`, see `isLocalL2Martingale_const_iff`. -/
theorem isLocalL2Martingale_sub_initial_of_abs_pathJump_le (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) {c : ℝ}
    (hc : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ c) : IsLocalL2Martingale 𝓕 P fun t ω ↦ M t ω - M 0 ω := by
  exact Kallenberg.Internal.Semimartingales.isLocalL2Martingale_sub_initial_of_abs_pathJump_le h𝓕 hM hcad hc

end SemimartingaleChecks

/-! ### 20.4 and 20.5: the integral for semi-martingales -/

section SemimartingaleIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 20.5 (Doléans-Dade, Jacod and Mémin, Yan): for every `c > 0`, a regular
local martingale is a sum `M' + M''` of regular local martingales, where `M'` has locally integrable
variation and starts at `0`, and almost surely `|ΔM''| ≤ c` at all times. The book has `c = 1`. -/
theorem exists_isLocalMartingale_add_abs_pathJump_le (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) {c : ℝ} (hc : 0 < c) :
    ∃ M' M'' : ℝ≥0 → Ω → ℝ, (∀ t ω, M t ω = M' t ω + M'' t ω) ∧
      IsLocalMartingale 𝓕 P M' ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ M' t ω) ∧
      IsLocalMartingale 𝓕 P M'' ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ M'' t ω) ∧
      (∀ᵐ ω ∂P, M' 0 ω = 0) ∧ HasLocallyIntegrableVariation 𝓕 P M' ∧
      ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M'' s ω) t| ≤ c := by
  exact Kallenberg.Internal.Semimartingales.exists_isLocalMartingale_add_abs_pathJump_le h𝓕 hM hcad hc

/-- [kallenberg2021], proof of Theorem 20.4: every semi-martingale has a decomposition `M + A` where
`M - M_0` is a local `L²`-martingale. -/
theorem exists_isSemimartingaleDecomposition_isLocalL2Martingale (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingale 𝓕 P X) : ∃ M A : ℝ≥0 → Ω → ℝ, IsSemimartingaleDecomposition 𝓕 P X M A ∧
      IsLocalL2Martingale 𝓕 P fun t ω ↦ M t ω - M 0 ω := by
  exact Kallenberg.Internal.Semimartingales.exists_isSemimartingaleDecomposition_isLocalL2Martingale h𝓕 hX

/-- [kallenberg2021], Theorem 20.4 (Doléans-Dade, Meyer), existence and uniqueness: for a
semi-martingale `X` and a locally bounded, predictable process `V`, the integral `V · X` exists and
is almost surely unique. It is a semi-martingale, `0` at time `0`. -/
theorem exists_isPredictableIntegral_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X V : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    (hV : IsLocallyBoundedPredictable 𝓕 P V) :
    (∃ Y : ℝ≥0 → Ω → ℝ, IsPredictableIntegral 𝓕 P X V Y) ∧
      (∀ Y Y' : ℝ≥0 → Ω → ℝ, IsPredictableIntegral 𝓕 P X V Y → IsPredictableIntegral 𝓕 P X V Y' → Indistinguishable P Y Y') ∧
      ∀ Y : ℝ≥0 → Ω → ℝ, IsPredictableIntegral 𝓕 P X V Y → IsSemimartingale 𝓕 P Y ∧ ∀ᵐ ω ∂P, Y 0 ω = 0 := by
  exact Kallenberg.Internal.Semimartingales.exists_isPredictableIntegral_and_unique h𝓕 hX hV

/-- [kallenberg2021], proof of Theorem 20.4: the integral does not depend on the decomposition:
`V · X = V · (M - M_0) + V · A` for every decomposition `X = M + A` where `M - M_0` is a local
`L²`-martingale. -/
theorem isPredictableIntegral_iff (h𝓕 : 𝓕.IsCompleteFor P) {X M A V I : ℝ≥0 → Ω → ℝ}
    (hX : IsSemimartingaleDecomposition 𝓕 P X M A) (hV : IsLocallyBoundedPredictable 𝓕 P V)
    (hI : IsL2MartingaleIntegral 𝓕 P (fun t ω ↦ M t ω - M 0 ω) V I) (Y : ℝ≥0 → Ω → ℝ) :
    IsPredictableIntegral 𝓕 P X V Y ↔ Indistinguishable P Y fun t ω ↦ I t ω + finiteVariationIntegral V A t ω := by
  exact Kallenberg.Internal.Semimartingales.isPredictableIntegral_iff h𝓕 hX hV hI Y

/-- [kallenberg2021], Theorem 20.4: the integral extends the integral of Theorem 20.2 and the
Stieltjes integral. In particular the two agree for a local `L²`-martingale of locally finite
variation, when the integrand is predictable. -/
theorem isPredictableIntegral_iff_isL2MartingaleIntegral_and_iff_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P) {V : ℝ≥0 → Ω → ℝ}
    (hV : IsLocallyBoundedPredictable 𝓕 P V) :
    (∀ M I : ℝ≥0 → Ω → ℝ, IsLocalL2Martingale 𝓕 P M →
      (IsPredictableIntegral 𝓕 P M V I ↔ IsL2MartingaleIntegral 𝓕 P M V I)) ∧
      ∀ A Y : ℝ≥0 → Ω → ℝ, Adapted 𝓕 A → (∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω) → HasLocallyFiniteVariation P A →
        (IsPredictableIntegral 𝓕 P A V Y ↔ Indistinguishable P Y (finiteVariationIntegral V A)) := by
  exact Kallenberg.Internal.Semimartingales.isPredictableIntegral_iff_isL2MartingaleIntegral_and_iff_indistinguishable h𝓕 hV

/-- [kallenberg2021], Theorem 20.4: the integral extends the elementary one. This holds for all step
processes, with steps at optional times and coefficients that need not be bounded. -/
theorem isPredictableIntegral_stepProcess (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    (V : StepProcess 𝓕) :
    IsLocallyBoundedPredictable 𝓕 P V.toProcess ∧ IsPredictableIntegral 𝓕 P X V.toProcess (V.integral X) := by
  exact Kallenberg.Internal.Semimartingales.isPredictableIntegral_stepProcess h𝓕 hX V

/-- [kallenberg2021], Theorem 20.4: the integral is bilinear. -/
theorem isPredictableIntegral_linear (h𝓕 : 𝓕.IsCompleteFor P) {X X' U V I J J' : ℝ≥0 → Ω → ℝ}
    (hI : IsPredictableIntegral 𝓕 P X U I) (hJ : IsPredictableIntegral 𝓕 P X V J) (hJ' : IsPredictableIntegral 𝓕 P X' V J')
    (a b : ℝ) :
    IsPredictableIntegral 𝓕 P X (fun t ω ↦ a * U t ω + b * V t ω) (fun t ω ↦ a * I t ω + b * J t ω) ∧
      IsPredictableIntegral 𝓕 P (fun t ω ↦ a * X t ω + b * X' t ω) V fun t ω ↦ a * J t ω + b * J' t ω := by
  exact Kallenberg.Internal.Semimartingales.isPredictableIntegral_linear h𝓕 hI hJ hJ' a b

/-- [kallenberg2021], Theorem 20.4, uniqueness of the extension: there is a bilinear map that
extends the integral of Theorem 20.2 and the Stieltjes integral, and a map `Φ` is one iff `Φ X V` is
a version of `V · X` for all semi-martingales `X` and all locally bounded, predictable `V`. -/
theorem exists_isBilinearIntegralExtension_and_iff_isPredictableIntegral (h𝓕 : 𝓕.IsCompleteFor P) :
    (∃ Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ, IsBilinearIntegralExtension 𝓕 P Φ) ∧
      ∀ Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ, IsBilinearIntegralExtension 𝓕 P Φ ↔
        ∀ X V : ℝ≥0 → Ω → ℝ, IsSemimartingale 𝓕 P X → IsLocallyBoundedPredictable 𝓕 P V →
          IsPredictableIntegral 𝓕 P X V (Φ X V) := by
  exact Kallenberg.Internal.Semimartingales.exists_isBilinearIntegralExtension_and_iff_isPredictableIntegral h𝓕

/-- [kallenberg2021], Theorem 20.4 (i), property (iii) of Theorem 20.2: `U · (V · X) = (U V) · X`,
for `U` and `V` locally bounded and predictable. -/
theorem isPredictableIntegral_chain_rule (h𝓕 : 𝓕.IsCompleteFor P) {X U V Y : ℝ≥0 → Ω → ℝ}
    (hU : IsLocallyBoundedPredictable 𝓕 P U) (hY : IsPredictableIntegral 𝓕 P X V Y) (Z : ℝ≥0 → Ω → ℝ) :
    IsPredictableIntegral 𝓕 P Y U Z ↔ IsPredictableIntegral 𝓕 P X (fun t ω ↦ U t ω * V t ω) Z := by
  exact Kallenberg.Internal.Semimartingales.isPredictableIntegral_chain_rule h𝓕 hU hY Z

/-- [kallenberg2021], Theorem 20.4 (i), property (iv) of Theorem 20.2: `Δ(V · X) = V ΔX`, almost
surely at all times together. -/
theorem ae_pathJump_predictableIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X V Y : ℝ≥0 → Ω → ℝ}
    (hY : IsPredictableIntegral 𝓕 P X V Y) :
    ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ Y s ω) t = V t ω * pathJump (fun s ↦ X s ω) t := by
  exact Kallenberg.Internal.Semimartingales.ae_pathJump_predictableIntegral h𝓕 hY

/-- [kallenberg2021], Theorem 20.4 (i), property (v) of Theorem 20.2:
`(V · X)^τ = V · X^τ = (V 1_{[0, τ]}) · X` for every optional time `τ`. -/
theorem isPredictableIntegral_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {X V Y : ℝ≥0 → Ω → ℝ}
    (hY : IsPredictableIntegral 𝓕 P X V Y) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsPredictableIntegral 𝓕 P (stoppedProcess X τ) V (stoppedProcess Y τ) ∧
      IsPredictableIntegral 𝓕 P X (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) (stoppedProcess Y τ) := by
  exact Kallenberg.Internal.Semimartingales.isPredictableIntegral_stoppedProcess h𝓕 hY hτ

/-- [kallenberg2021], Theorem 20.4 (ii), dominated convergence: let `V` be locally bounded and
predictable, and `W n` predictable with, outside one null set, `|W n| ≤ V` and `W n → 0` at all
times `s > 0`. Then the `W n` are locally bounded, and `(W n · X)*_t → 0` in probability for every
`t`. The book assumes that `W n` is locally bounded. -/
theorem tendstoInMeasure_runningSup_predictableIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X V : ℝ≥0 → Ω → ℝ} {W : ℕ → ℝ≥0 → Ω → ℝ}
    (hV : IsLocallyBoundedPredictable 𝓕 P V) (hW : ∀ n, IsPredictableProcess 𝓕 P (W n))
    (hbound : ∀ᵐ ω ∂P, ∀ n, ∀ s : ℝ≥0, 0 < s → |W n s ω| ≤ V s ω)
    (hlim : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, 0 < s → Tendsto (fun n ↦ W n s ω) atTop (𝓝 0)) :
    (∀ n, IsLocallyBoundedPredictable 𝓕 P (W n)) ∧
      ∀ Y : ℕ → ℝ≥0 → Ω → ℝ, (∀ n, IsPredictableIntegral 𝓕 P X (W n) (Y n)) →
        ∀ t, TendstoInMeasure P (fun n ↦ runningSup (Y n) t) atTop (fun _ ↦ 0) := by
  exact Kallenberg.Internal.Semimartingales.tendstoInMeasure_runningSup_predictableIntegral h𝓕 hV hW hbound hlim

/-- [kallenberg2021], Theorem 20.4 (iii): if `X` is a local martingale, so is `V · X`. -/
theorem isLocalMartingale_predictableIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X V Y : ℝ≥0 → Ω → ℝ} (hX : IsLocalMartingale 𝓕 P X)
    (hY : IsPredictableIntegral 𝓕 P X V Y) : IsLocalMartingale 𝓕 P Y := by
  exact Kallenberg.Internal.Semimartingales.isLocalMartingale_predictableIntegral h𝓕 hX hY

/-- The integral of Theorem 20.4 agrees with the integral of Chapter 18 where both exist: for a
continuous semi-martingale `X` and a locally bounded, predictable process `V`, the two relations are
the same. -/
theorem isPredictableIntegral_iff_isSemimartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X V : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (hV : IsLocallyBoundedPredictable 𝓕 P V) (Y : ℝ≥0 → Ω → ℝ) :
    IsPredictableIntegral 𝓕 P X V Y ↔ IsSemimartingaleIntegral 𝓕 P X V Y := by
  exact Kallenberg.Internal.Semimartingales.isPredictableIntegral_iff_isSemimartingaleIntegral h𝓕 hX hV Y

/-- The integral of Theorem 20.2 agrees with the integral of Chapter 18 for a continuous local
`L²`-martingale `M` and `V` in `L²(M)` that is both predictable and progressive for every `ω`. -/
theorem isL2MartingaleIntegral_iff_isStochasticIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hM₀ : MemLp (M 0) 2 P) (hV : IsStronglyPredictable 𝓕 V)
    (hVM : IsPredictableL2Integrand 𝓕 P M V) (I : ℝ≥0 → Ω → ℝ) :
    IsL2MartingaleIntegral 𝓕 P M V I ↔ IsStochasticIntegral 𝓕 P M V I := by
  exact Kallenberg.Internal.Semimartingales.isL2MartingaleIntegral_iff_isStochasticIntegral h𝓕 hM hM₀ hV hVM I

end SemimartingaleIntegral

end Kallenberg

