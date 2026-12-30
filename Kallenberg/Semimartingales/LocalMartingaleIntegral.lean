/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.MartingaleIntegrandClass
public import Kallenberg.Internal.Semimartingales.StepIntegralBilinearity
public import Kallenberg.Internal.Semimartingales.IntegralBracketJumpIdentities
public import Kallenberg.Internal.Semimartingales.MartingaleIntegralExistence
public import Kallenberg.Internal.Semimartingales.IntegralConvergenceInProbability
public import Kallenberg.Internal.Semimartingales.IntegralChainRuleStopping
public import Kallenberg.Internal.Semimartingales.BilinearIntegralCharacterization
public import Kallenberg.Internal.Semimartingales.IntegralVersionAgreement
public import Kallenberg.Internal.Semimartingales.ContinuousMartingaleIntegralAgreement

/-! # Integration with respect to local martingales

[kallenberg2021], 20.13. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### 20.13: the martingale integral -/

section MartingaleIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Check of `IsPredictableMartingaleIntegrand`: the class `L(M)` does not depend on the version of
`[M]`. It contains the locally bounded, predictable processes. For `V` in `L(M)`, almost surely
`(V² · [M])_t < ∞` for all `t`. -/
theorem isPredictableMartingaleIntegrand_iff_and_of_isLocallyBoundedPredictable (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hQ : IsOptionalCovariation 𝓕 P M M Q) (V : ℝ≥0 → Ω → ℝ) :
    (IsPredictableMartingaleIntegrand 𝓕 P M V ↔ IsPredictableProcess 𝓕 P V ∧
      ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧ ∀ n,
        ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ n ω),
          increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ) ∂P < ∞) ∧
      (IsLocallyBoundedPredictable 𝓕 P V → IsPredictableMartingaleIntegrand 𝓕 P M V) ∧
      (IsPredictableMartingaleIntegrand 𝓕 P M V →
        ∀ᵐ ω ∂P, ∀ t, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω < ∞) := by
  exact Kallenberg.Internal.Semimartingales.isPredictableMartingaleIntegrand_iff_and_of_isLocallyBoundedPredictable h𝓕 hM hQ V

/-- [kallenberg2021], proof of Theorem 20.13: the integral `V · [M, N]` exists: almost surely, for
every `t`, `∫_0^t |V| |d[M, N]| < ∞`. So the Stieltjes integrals in `IsLocalMartingaleIntegral` have
no arbitrary value. -/
theorem ae_lintegral_enorm_optionalCovariation_lt_top (h𝓕 : 𝓕.IsCompleteFor P) {M N V C : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hV : IsPredictableMartingaleIntegrand 𝓕 P M V)
    (hC : IsOptionalCovariation 𝓕 P M N C) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω) < ∞ := by
  exact Kallenberg.Internal.Semimartingales.ae_lintegral_enorm_optionalCovariation_lt_top h𝓕 hM hV hC

/-- [kallenberg2021], Theorem 20.13 (Meyer), existence and (iii): for a regular local martingale `M`
and `V` in `L(M)`, there is a regular local martingale `V · M`, `0` at time `0`, with
`[V · M, N] = V · [M, N]` for every regular local martingale `N`. -/
theorem exists_isLocalMartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M V : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hV : IsPredictableMartingaleIntegrand 𝓕 P M V) :
    ∃ I : ℝ≥0 → Ω → ℝ, IsLocalMartingaleIntegral 𝓕 P M V I := by
  exact Kallenberg.Internal.Semimartingales.exists_isLocalMartingaleIntegral h𝓕 hM hcad hV

/-- [kallenberg2021], Theorem 20.13, last assertion: the integral `V · M` is almost surely
determined by (iii). -/
theorem isLocalMartingaleIntegral_unique (h𝓕 : 𝓕.IsCompleteFor P) {M V I I' : ℝ≥0 → Ω → ℝ}
    (hI : IsLocalMartingaleIntegral 𝓕 P M V I) (hI' : IsLocalMartingaleIntegral 𝓕 P M V I') : Indistinguishable P I I' := by
  exact Kallenberg.Internal.Semimartingales.isLocalMartingaleIntegral_unique h𝓕 hI hI'

/-- [kallenberg2021], Theorem 20.13 (iii), for `N = V · M`: `[V · M] = V² · [M]`. -/
theorem isOptionalCovariation_localMartingaleIntegral_self (h𝓕 : 𝓕.IsCompleteFor P) {M V I Q : ℝ≥0 → Ω → ℝ}
    (hI : IsLocalMartingaleIntegral 𝓕 P M V I) (hQ : IsOptionalCovariation 𝓕 P M M Q) :
    IsOptionalCovariation 𝓕 P I I (finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q) := by
  exact Kallenberg.Internal.Semimartingales.isOptionalCovariation_localMartingaleIntegral_self h𝓕 hI hQ

/-- [kallenberg2021], Theorem 20.13: the integral `V · M` extends the elementary integral. This
holds for all step processes, and in particular for those of the class `𝓔`. -/
theorem isLocalMartingaleIntegral_stepProcess (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (V : StepProcess 𝓕) :
    IsLocalMartingaleIntegral 𝓕 P M V.toProcess (V.integral M) := by
  exact Kallenberg.Internal.Semimartingales.isLocalMartingaleIntegral_stepProcess h𝓕 hM hcad V

/-- [kallenberg2021], Theorem 20.13: the integral `V · M` is bilinear. In particular `a U + b V` is
in `L(M)`, and `V` is in `L(a M + b N)`. -/
theorem isLocalMartingaleIntegral_linear (h𝓕 : 𝓕.IsCompleteFor P) {M N U V I J K : ℝ≥0 → Ω → ℝ}
    (hI : IsLocalMartingaleIntegral 𝓕 P M U I) (hJ : IsLocalMartingaleIntegral 𝓕 P M V J)
    (hK : IsLocalMartingaleIntegral 𝓕 P N V K) (a b : ℝ) :
    IsLocalMartingaleIntegral 𝓕 P M (fun t ω ↦ a * U t ω + b * V t ω) (fun t ω ↦ a * I t ω + b * J t ω) ∧
      IsLocalMartingaleIntegral 𝓕 P (fun t ω ↦ a * M t ω + b * N t ω) V fun t ω ↦ a * J t ω + b * K t ω := by
  exact Kallenberg.Internal.Semimartingales.isLocalMartingaleIntegral_linear h𝓕 hI hJ hK a b

/-- [kallenberg2021], Theorem 20.13 (i): let `V` be in `L(M)`, and `W n` predictable with
`|W n| ≤ V`, outside one null set, at all times `s > 0`. Then the `W n` are in `L(M)`, and for every
`t`, if `(W n² · [M])_t → 0` in probability, then `(W n · M)*_t → 0` in probability. -/
theorem tendstoInMeasure_runningSup_localMartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M V Q : ℝ≥0 → Ω → ℝ}
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M) (hV : IsPredictableMartingaleIntegrand 𝓕 P M V)
    (hQ : IsOptionalCovariation 𝓕 P M M Q) (hW : ∀ n, IsPredictableProcess 𝓕 P (W n))
    (hbound : ∀ᵐ ω ∂P, ∀ n, ∀ s : ℝ≥0, 0 < s → |W n s ω| ≤ V s ω) :
    (∀ n, IsPredictableMartingaleIntegrand 𝓕 P M (W n)) ∧
      ∀ J : ℕ → ℝ≥0 → Ω → ℝ, (∀ n, IsLocalMartingaleIntegral 𝓕 P M (W n) (J n)) → ∀ t : ℝ≥0,
        TendstoInMeasure P (fun n ↦ increasingIntegral (fun s ω ↦ ‖W n s ω‖ₑ ^ 2) Q t) atTop (fun _ ↦ 0) →
          TendstoInMeasure P (fun n ↦ runningSup (J n) t) atTop (fun _ ↦ 0) := by
  exact Kallenberg.Internal.Semimartingales.tendstoInMeasure_runningSup_localMartingaleIntegral h𝓕 hM hV hQ hW hbound

/-- [kallenberg2021], Theorem 20.13, uniqueness of the extension: there is a bilinear extension of
the elementary integral with property (i), and a map `Φ` is one iff `Φ M V` is a version of `V · M`
for every regular local martingale `M` and every `V` in `L(M)`. -/
theorem exists_isBilinearMartingaleIntegral_and_iff_isLocalMartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) :
    (∃ Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ, IsBilinearMartingaleIntegral 𝓕 P Φ) ∧
      ∀ Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ, IsBilinearMartingaleIntegral 𝓕 P Φ ↔
        ∀ M V : ℝ≥0 → Ω → ℝ, IsLocalMartingale 𝓕 P M → (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) →
          IsPredictableMartingaleIntegrand 𝓕 P M V → IsLocalMartingaleIntegral 𝓕 P M V (Φ M V) := by
  exact Kallenberg.Internal.Semimartingales.exists_isBilinearMartingaleIntegral_and_iff_isLocalMartingaleIntegral h𝓕

/-- [kallenberg2021], Theorem 20.13 (ii), property (iii) of Theorem 20.2: `U · (V · M) = (U V) · M`.
For `V` in `L(M)`, `J = V · M` and `U` predictable, `U` is in `L(J)` iff `U V` is in `L(M)`, and
then the two integrals have the same versions. -/
theorem isLocalMartingaleIntegral_chain_rule (h𝓕 : 𝓕.IsCompleteFor P) {M U V J : ℝ≥0 → Ω → ℝ}
    (hU : IsPredictableProcess 𝓕 P U) (hJ : IsLocalMartingaleIntegral 𝓕 P M V J) :
    (IsPredictableMartingaleIntegrand 𝓕 P J U ↔ IsPredictableMartingaleIntegrand 𝓕 P M fun t ω ↦ U t ω * V t ω) ∧
      ∀ K : ℝ≥0 → Ω → ℝ,
        IsLocalMartingaleIntegral 𝓕 P J U K ↔ IsLocalMartingaleIntegral 𝓕 P M (fun t ω ↦ U t ω * V t ω) K := by
  exact Kallenberg.Internal.Semimartingales.isLocalMartingaleIntegral_chain_rule h𝓕 hU hJ

/-- [kallenberg2021], Theorem 20.13 (ii), property (iv) of Theorem 20.2: `Δ(V · M) = V ΔM`, almost
surely at all times together. -/
theorem ae_pathJump_localMartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M V I : ℝ≥0 → Ω → ℝ}
    (hI : IsLocalMartingaleIntegral 𝓕 P M V I) :
    ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ I s ω) t = V t ω * pathJump (fun s ↦ M s ω) t := by
  exact Kallenberg.Internal.Semimartingales.ae_pathJump_localMartingaleIntegral h𝓕 hI

/-- [kallenberg2021], Theorem 20.13 (ii), property (v) of Theorem 20.2:
`(V · M)^τ = V · M^τ = (V 1_{[0, τ]}) · M` for every optional time `τ`. -/
theorem isLocalMartingaleIntegral_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {M V I : ℝ≥0 → Ω → ℝ}
    (hI : IsLocalMartingaleIntegral 𝓕 P M V I) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsLocalMartingaleIntegral 𝓕 P (stoppedProcess M τ) V (stoppedProcess I τ) ∧
      IsLocalMartingaleIntegral 𝓕 P M (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) (stoppedProcess I τ) := by
  exact Kallenberg.Internal.Semimartingales.isLocalMartingaleIntegral_stoppedProcess h𝓕 hI hτ

/-- Agreement of the integral of Theorem 20.13 with those of Theorems 20.2 and 20.4. For a local
`L²`-martingale `M`, the class `L²(M)` is contained in `L(M)`, and on it the two integrals have the
same versions. For a regular local martingale `M` and a locally bounded, predictable `V`, the
integral is the one for semi-martingales. -/
theorem isLocalMartingaleIntegral_iff_isL2MartingaleIntegral_and_iff_isPredictableIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M V : ℝ≥0 → Ω → ℝ} :
    (IsLocalL2Martingale 𝓕 P M → IsPredictableL2Integrand 𝓕 P M V → IsPredictableMartingaleIntegrand 𝓕 P M V ∧
      ∀ I : ℝ≥0 → Ω → ℝ, IsLocalMartingaleIntegral 𝓕 P M V I ↔ IsL2MartingaleIntegral 𝓕 P M V I) ∧
      (IsLocalMartingale 𝓕 P M → (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) → IsLocallyBoundedPredictable 𝓕 P V →
        ∀ I : ℝ≥0 → Ω → ℝ, IsLocalMartingaleIntegral 𝓕 P M V I ↔ IsPredictableIntegral 𝓕 P M V I) := by
  exact Kallenberg.Internal.Semimartingales.isLocalMartingaleIntegral_iff_isL2MartingaleIntegral_and_iff_isPredictableIntegral h𝓕

/-- Agreement of the integral of Theorem 20.13 with the one of Chapter 18: for a continuous local
martingale `M` and a process `V` that is predictable for every `ω`, the two classes `L(M)` and the
two integrals are the same. -/
theorem isLocalMartingaleIntegral_iff_isStochasticIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M V : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hV : IsStronglyPredictable 𝓕 V) :
    (IsPredictableMartingaleIntegrand 𝓕 P M V ↔ IsMartingaleIntegrand 𝓕 P M V) ∧
      ∀ I : ℝ≥0 → Ω → ℝ, IsLocalMartingaleIntegral 𝓕 P M V I ↔ IsStochasticIntegral 𝓕 P M V I := by
  exact Kallenberg.Internal.Semimartingales.isLocalMartingaleIntegral_iff_isStochasticIntegral h𝓕 hM hV

end MartingaleIntegral

end Kallenberg

