/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.CovariationIncrementSums
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.OptionalCovariationCauchySchwarz
public import Kallenberg.Internal.Semimartingales.CovariationJumps
public import Kallenberg.Internal.Semimartingales.StoppedCovariation
public import Kallenberg.Internal.Semimartingales.CovariationIntegral
public import Kallenberg.Internal.Semimartingales.CovariationCompensator
public import Kallenberg.Internal.Semimartingales.FiniteVariationCovariation
public import Kallenberg.Internal.Semimartingales.ContinuousCovariationIdentity
public import Kallenberg.Internal.Semimartingales.PoissonQuadraticVariation
public import Kallenberg.Internal.Semimartingales.CovariationLocalIntegrability

/-! # Covariation of semimartingales

[kallenberg2021], 20.6, 20.8. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 20.6: covariation -/

section OptionalCovariation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], formula (1) of Chapter 20: two semi-martingales have a covariation, and it is
almost surely unique. It is adapted, `0` at time `0`, with regular paths of locally finite
variation. -/
theorem exists_isOptionalCovariation_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    (hY : IsSemimartingale 𝓕 P Y) :
    (∃ C : ℝ≥0 → Ω → ℝ, IsOptionalCovariation 𝓕 P X Y C) ∧
      (∀ C C' : ℝ≥0 → Ω → ℝ, IsOptionalCovariation 𝓕 P X Y C → IsOptionalCovariation 𝓕 P X Y C' → Indistinguishable P C C') ∧
      ∀ C : ℝ≥0 → Ω → ℝ, IsOptionalCovariation 𝓕 P X Y C → Adapted 𝓕 C ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ C t ω) ∧
        (∀ᵐ ω ∂P, C 0 ω = 0) ∧ HasLocallyFiniteVariation P C := by
  exact Kallenberg.Internal.Semimartingales.exists_isOptionalCovariation_and_unique h𝓕 hX hY

/-- [kallenberg2021], before Theorem 20.6: `[X] = X² - X_0² - 2 X_- · X`, and `[X] = [X, X]`. -/
theorem isOptionalCovariation_self_iff (h𝓕 : 𝓕.IsCompleteFor P) {X I : ℝ≥0 → Ω → ℝ}
    (hI : IsPredictableIntegral 𝓕 P X (leftLimProcess X) I) (Q : ℝ≥0 → Ω → ℝ) :
    IsOptionalCovariation 𝓕 P X X Q ↔ Indistinguishable P Q fun t ω ↦ X t ω ^ 2 - X 0 ω ^ 2 - 2 * I t ω := by
  exact Kallenberg.Internal.Semimartingales.isOptionalCovariation_self_iff h𝓕 hI Q

/-- [kallenberg2021], formula (1) of Chapter 20, last equality: `[X, Y] = ([X + Y] - [X - Y]) / 4`.
-/
theorem isOptionalCovariation_polarization (h𝓕 : 𝓕.IsCompleteFor P) {X Y S D : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    (hY : IsSemimartingale 𝓕 P Y)
    (hS : IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω + Y t ω) (fun t ω ↦ X t ω + Y t ω) S)
    (hD : IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω - Y t ω) (fun t ω ↦ X t ω - Y t ω) D) :
    IsOptionalCovariation 𝓕 P X Y fun t ω ↦ (S t ω - D t ω) / 4 := by
  exact Kallenberg.Internal.Semimartingales.isOptionalCovariation_polarization h𝓕 hX hY hS hD

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- [kallenberg2021], Theorem 20.6 (i), symmetry: `[X, Y] = [Y, X]`, as an equivalence between the
two relations. -/
theorem isOptionalCovariation_comm {X Y C : ℝ≥0 → Ω → ℝ} :
    IsOptionalCovariation 𝓕 P X Y C ↔ IsOptionalCovariation 𝓕 P Y X C := by
  exact Kallenberg.Internal.Semimartingales.isOptionalCovariation_comm

/-- [kallenberg2021], Theorem 20.6 (i), bilinearity: `[a X₁ + b X₂, Y] = a [X₁, Y] + b [X₂, Y]`. -/
theorem isOptionalCovariation_linear (h𝓕 : 𝓕.IsCompleteFor P) {X₁ X₂ Y C₁ C₂ : ℝ≥0 → Ω → ℝ}
    (hC₁ : IsOptionalCovariation 𝓕 P X₁ Y C₁) (hC₂ : IsOptionalCovariation 𝓕 P X₂ Y C₂) (a b : ℝ) :
    IsOptionalCovariation 𝓕 P (fun t ω ↦ a * X₁ t ω + b * X₂ t ω) Y fun t ω ↦ a * C₁ t ω + b * C₂ t ω := by
  exact Kallenberg.Internal.Semimartingales.isOptionalCovariation_linear h𝓕 hC₁ hC₂ a b

/-- [kallenberg2021], Theorem 20.6 (i), last assertion: `[X, Y] = [X - X_0, Y]`. -/
theorem isOptionalCovariation_sub_initial_iff (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X)
    (hY : IsSemimartingale 𝓕 P Y) (C : ℝ≥0 → Ω → ℝ) :
    IsOptionalCovariation 𝓕 P X Y C ↔ IsOptionalCovariation 𝓕 P (fun t ω ↦ X t ω - X 0 ω) Y C := by
  exact Kallenberg.Internal.Semimartingales.isOptionalCovariation_sub_initial_iff h𝓕 hX hY C

/-- [kallenberg2021], Theorem 20.6 (ii): `[X] = [X, X]` is almost surely nondecreasing. -/
theorem ae_monotone_of_isOptionalCovariation_self (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ}
    (hQ : IsOptionalCovariation 𝓕 P X X Q) : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω := by
  exact Kallenberg.Internal.Semimartingales.ae_monotone_of_isOptionalCovariation_self h𝓕 hQ

/-- [kallenberg2021], Theorem 20.6 (iii): almost surely, for all `t`,
`|[X, Y]_t| ≤ ∫_0^t |d[X, Y]| ≤ ([X]_t [Y]_t)^{1/2}`. Here `C = [X, Y]`, `Q = [X]`, `R = [Y]`, and
the middle term is the total variation of `C` on `[0, t]`. -/
theorem ae_enorm_optionalCovariation_le (h𝓕 : 𝓕.IsCompleteFor P) {X Y C Q R : ℝ≥0 → Ω → ℝ}
    (hC : IsOptionalCovariation 𝓕 P X Y C) (hQ : IsOptionalCovariation 𝓕 P X X Q) (hR : IsOptionalCovariation 𝓕 P Y Y R) :
    ∀ᵐ ω ∂P, ∀ t, ‖C t ω‖ₑ ≤ eVariationOn (fun s ↦ C s ω) (Set.Icc 0 t) ∧
      eVariationOn (fun s ↦ C s ω) (Set.Icc 0 t) ≤
        (ENNReal.ofReal (Q t ω) * ENNReal.ofReal (R t ω)) ^ (1 / 2 : ℝ) := by
  exact Kallenberg.Internal.Semimartingales.ae_enorm_optionalCovariation_le h𝓕 hC hQ hR

/-- [kallenberg2021], Theorem 20.6 (iv): `Δ[X, Y] = ΔX ΔY`, almost surely at all times together. For
`Y = X` this is `Δ[X] = (ΔX)²`. -/
theorem ae_pathJump_optionalCovariation (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ}
    (hC : IsOptionalCovariation 𝓕 P X Y C) :
    ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ C s ω) t = pathJump (fun s ↦ X s ω) t * pathJump (fun s ↦ Y s ω) t := by
  exact Kallenberg.Internal.Semimartingales.ae_pathJump_optionalCovariation h𝓕 hC

/-- [kallenberg2021], Theorem 20.6 (v): `[V · X, Y] = V · [X, Y]` for `V` locally bounded and
predictable. The right-hand side is a Stieltjes integral, for each `ω`. -/
theorem isOptionalCovariation_predictableIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X Y V I C : ℝ≥0 → Ω → ℝ}
    (hI : IsPredictableIntegral 𝓕 P X V I) (hC : IsOptionalCovariation 𝓕 P X Y C) :
    IsOptionalCovariation 𝓕 P I Y (finiteVariationIntegral V C) := by
  exact Kallenberg.Internal.Semimartingales.isOptionalCovariation_predictableIntegral h𝓕 hI hC

/-- [kallenberg2021], Theorem 20.6 (vi): `[X^τ, Y] = [X^τ, Y^τ] = [X, Y]^τ` for every optional time
`τ`. -/
theorem isOptionalCovariation_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ}
    (hC : IsOptionalCovariation 𝓕 P X Y C) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsOptionalCovariation 𝓕 P (stoppedProcess X τ) Y (stoppedProcess C τ) ∧
      IsOptionalCovariation 𝓕 P (stoppedProcess X τ) (stoppedProcess Y τ) (stoppedProcess C τ) := by
  exact Kallenberg.Internal.Semimartingales.isOptionalCovariation_stoppedProcess h𝓕 hC hτ

/-- [kallenberg2021], Theorem 20.6 (vii): for local `L²`-martingales `M` and `N`, the variation of
`[M, N]` is locally integrable, and `[M, N]` has compensator `⟨M, N⟩`. -/
theorem isSignedCompensator_optionalCovariation (h𝓕 : 𝓕.IsCompleteFor P) {M N C D : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hN : IsLocalL2Martingale 𝓕 P N) (hC : IsOptionalCovariation 𝓕 P M N C)
    (hD : IsPredictableCovariation 𝓕 P M N D) :
    HasLocallyIntegrableVariation 𝓕 P C ∧ IsSignedCompensator 𝓕 P C D := by
  exact Kallenberg.Internal.Semimartingales.isSignedCompensator_optionalCovariation h𝓕 hM hN hC hD

/-- [kallenberg2021], Theorem 20.6 (vii), for all regular local martingales: `D` is a compensator of
`[M, N]` iff it is a compensator of `M N`. So `IsPredictableCovariation` is also the notion `⟨M, N⟩`
of Theorem 20.9, where `M` and `N` need not be local `L²`-martingales. -/
theorem isPredictableCovariation_iff_isSignedCompensator (h𝓕 : 𝓕.IsCompleteFor P) {M N C : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hN : IsLocalMartingale 𝓕 P N) (hC : IsOptionalCovariation 𝓕 P M N C) (D : ℝ≥0 → Ω → ℝ) :
    IsPredictableCovariation 𝓕 P M N D ↔ IsSignedCompensator 𝓕 P C D := by
  exact Kallenberg.Internal.Semimartingales.isPredictableCovariation_iff_isSignedCompensator h𝓕 hM hN hC D

/-- [kallenberg2021], Theorem 20.6 (viii): if `A` has locally finite variation, then almost surely,
for all `t`, `[X, A]_t = ∑_{s ≤ t} ΔX_s ΔA_s`, and the sum converges absolutely. -/
theorem ae_optionalCovariation_eq_tsum (h𝓕 : 𝓕.IsCompleteFor P) {X A C : ℝ≥0 → Ω → ℝ} (hA : HasLocallyFiniteVariation P A)
    (hC : IsOptionalCovariation 𝓕 P X A C) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (Summable fun s : Set.Iic t ↦ |pathJump (fun r ↦ X r ω) (s : ℝ≥0) * pathJump (fun r ↦ A r ω) (s : ℝ≥0)|) ∧
        C t ω = ∑' s : Set.Iic t, pathJump (fun r ↦ X r ω) (s : ℝ≥0) * pathJump (fun r ↦ A r ω) (s : ℝ≥0) := by
  exact Kallenberg.Internal.Semimartingales.ae_optionalCovariation_eq_tsum h𝓕 hA hC

/-- [kallenberg2021], after Theorem 20.8: almost surely, for all `t`, `∑_{s ≤ t} (ΔX_s)² ≤ [X]_t`,
and the sum converges. -/
theorem ae_tsum_sq_pathJump_le (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ} (hQ : IsOptionalCovariation 𝓕 P X X Q) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (Summable fun s : Set.Iic t ↦ pathJump (fun r ↦ X r ω) (s : ℝ≥0) ^ 2) ∧
      ∑' s : Set.Iic t, pathJump (fun r ↦ X r ω) (s : ℝ≥0) ^ 2 ≤ Q t ω := by
  exact Kallenberg.Internal.Semimartingales.ae_tsum_sq_pathJump_le h𝓕 hQ

/-- For continuous semi-martingales, the covariation of Theorem 20.6 is the one of Chapter 18: the
two relations are the same. -/
theorem isOptionalCovariation_iff_isSemimartingaleCovariation (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (hY : IsContinuousSemimartingale 𝓕 P Y) (C : ℝ≥0 → Ω → ℝ) :
    IsOptionalCovariation 𝓕 P X Y C ↔ IsSemimartingaleCovariation 𝓕 P X Y C := by
  exact Kallenberg.Internal.Semimartingales.isOptionalCovariation_iff_isSemimartingaleCovariation h𝓕 hX hY C

/-- [kallenberg2021], proof of Theorem 20.6 (ii), the extension of Proposition 18.17: for partitions
`0 = s n 0 ≤ s n 1 ≤ ⋯ ≤ s n (κ n) = t` of `[0, t]` with mesh tending to `0`, the sums of the
products of the increments of `X` and `Y` tend to `[X, Y]_t` in probability. -/
theorem tendstoInMeasure_sum_increments_of_isOptionalCovariation (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ}
    (hC : IsOptionalCovariation 𝓕 P X Y C) {t : ℝ≥0} {κ : ℕ → ℕ} {s : ℕ → ℕ → ℝ≥0} (hs0 : ∀ n, s n 0 = 0)
    (hst : ∀ n, s n (κ n) = t) (hmono : ∀ n, ∀ k < κ n, s n k ≤ s n (k + 1))
    (hmesh : Tendsto (fun n ↦ (Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ ∑ k ∈ Finset.range (κ n),
      (X (s n (k + 1)) ω - X (s n k) ω) * (Y (s n (k + 1)) ω - Y (s n k) ω)) atTop (C t) := by
  exact Kallenberg.Internal.Semimartingales.tendstoInMeasure_sum_increments_of_isOptionalCovariation h𝓕 hC hs0 hst hmono hmesh

/-- Check of `IsOptionalCovariation`: for the compensated Poisson process `M_t = N_t - c t`,
`[M] = N`, while `⟨M⟩_t = c t` by `isPredictableCovariation_sub_of_isPoissonCounting`. -/
theorem isOptionalCovariation_sub_of_isPoissonCounting (h𝓕 : 𝓕.IsCompleteFor P) {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P) (hind : HasIndepFutureIncrements (fun t ω ↦ (N t ω : ℝ)) 𝓕 P) :
    IsOptionalCovariation 𝓕 P (fun t ω ↦ (N t ω : ℝ) - c * t) (fun t ω ↦ (N t ω : ℝ) - c * t) fun t ω ↦ (N t ω : ℝ) := by
  exact Kallenberg.Internal.Semimartingales.isOptionalCovariation_sub_of_isPoissonCounting h𝓕 hN hind

/-- Relation to the class of integrands that comes after Theorem 20.12: if `M` is a local martingale
and `V` is locally bounded and predictable, then `(V² · [M])^{1/2}` is locally integrable. -/
theorem exists_isLocalizingSequence_lintegral_rpow_lt_top (h𝓕 : 𝓕.IsCompleteFor P) {M V Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hQ : IsOptionalCovariation 𝓕 P M M Q) (hV : IsLocallyBoundedPredictable 𝓕 P V) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧ ∀ n,
      ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ n ω),
        increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ) ∂P < ∞ := by
  exact Kallenberg.Internal.Semimartingales.exists_isLocalizingSequence_lintegral_rpow_lt_top h𝓕 hM hQ hV

end OptionalCovariation

end Kallenberg

