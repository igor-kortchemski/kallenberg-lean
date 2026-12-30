/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.SquareIntegrableIntegrands
public import Kallenberg.Internal.Semimartingales.ElementaryMeanSquareIntegrals
public import Kallenberg.Internal.Semimartingales.MeanSquareIntegralRules
public import Kallenberg.Internal.Semimartingales.MartingaleJumpSquares
public import Kallenberg.Internal.Semimartingales.CompensatedPoissonBracket
public import Kallenberg.Internal.Semimartingales.PoissonJumpIntegrand
public import Kallenberg.Internal.Semimartingales.ElementaryProcessApproximation
public import Kallenberg.Internal.Semimartingales.MeanSquareIntegralExistence
public import Kallenberg.Internal.Semimartingales.MeanSquareIntegralContinuity
public import Kallenberg.Internal.Semimartingales.MeanSquareIntegralJumps

/-! # Integration with respect to local `L²`-martingales

[kallenberg2021], 20.2, 20.3. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 20.2: the integral of local `L²`-martingales -/

section L2Integral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Check of `IsPredictableL2Integrand`: the class `L²(M)` does not depend on the version of `⟨M⟩`,
and it contains the locally bounded, predictable processes. -/
theorem isPredictableL2Integrand_iff_and_of_isLocallyBoundedPredictable (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hQ : IsPredictableCovariation 𝓕 P M M Q) (V : ℝ≥0 → Ω → ℝ) :
    (IsPredictableL2Integrand 𝓕 P M V ↔ IsPredictableProcess 𝓕 P V ∧
      ∀ᵐ ω ∂P, ∀ t, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω < ∞) ∧
      (IsLocallyBoundedPredictable 𝓕 P V → IsPredictableL2Integrand 𝓕 P M V) := by
  exact Kallenberg.Internal.Semimartingales.isPredictableL2Integrand_iff_and_of_isLocallyBoundedPredictable h𝓕 hM hQ V

/-- Check of `IsL2MartingaleIntegral`: the integral `V · ⟨M, N⟩` exists. Almost surely, for every
`t`, `∫_0^t |V| |d⟨M, N⟩| < ∞`. So the Stieltjes integrals in the definition have no arbitrary
value. -/
theorem ae_lintegral_enorm_predictableCovariation_lt_top (h𝓕 : 𝓕.IsCompleteFor P) {M N V C : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalL2Martingale 𝓕 P M) (hN : IsLocalL2Martingale 𝓕 P N) (hV : IsPredictableL2Integrand 𝓕 P M V)
    (hC : IsPredictableCovariation 𝓕 P M N C) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω) < ∞ := by
  exact Kallenberg.Internal.Semimartingales.ae_lintegral_enorm_predictableCovariation_lt_top h𝓕 hM hN hV hC

/-- [kallenberg2021], Theorem 20.2 (Courrège, Kunita, Watanabe), existence and (ii): for a local
`L²`-martingale `M` and `V` in `L²(M)`, there is a local `L²`-martingale `V · M`, `0` at time `0`,
with `⟨V · M, N⟩ = V · ⟨M, N⟩` for every local `L²`-martingale `N`. -/
theorem exists_isL2MartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M V : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M)
    (hV : IsPredictableL2Integrand 𝓕 P M V) : ∃ I : ℝ≥0 → Ω → ℝ, IsL2MartingaleIntegral 𝓕 P M V I := by
  exact Kallenberg.Internal.Semimartingales.exists_isL2MartingaleIntegral h𝓕 hM hV

/-- [kallenberg2021], Theorem 20.2, last assertion: the integral `V · M` is almost surely determined
by (ii). -/
theorem isL2MartingaleIntegral_unique (h𝓕 : 𝓕.IsCompleteFor P) {M V I I' : ℝ≥0 → Ω → ℝ}
    (hI : IsL2MartingaleIntegral 𝓕 P M V I) (hI' : IsL2MartingaleIntegral 𝓕 P M V I') : Indistinguishable P I I' := by
  exact Kallenberg.Internal.Semimartingales.isL2MartingaleIntegral_unique h𝓕 hI hI'

/-- [kallenberg2021], Theorem 20.2: the integral `V · M` extends the elementary predictable integral
on the class `𝓔`. -/
theorem isL2MartingaleIntegral_of_isElementary (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalL2Martingale 𝓕 P M)
    {V : StepProcess 𝓕} (hV : V.IsElementary) : IsL2MartingaleIntegral 𝓕 P M V.toProcess (V.integral M) := by
  exact Kallenberg.Internal.Semimartingales.isL2MartingaleIntegral_of_isElementary h𝓕 hM hV

/-- [kallenberg2021], Theorem 20.2: the integral `V · M` is bilinear. In particular `a U + b V` is
in `L²(M)`, and `V` is in `L²(a M + b N)`. -/
theorem isL2MartingaleIntegral_linear (h𝓕 : 𝓕.IsCompleteFor P) {M N U V I J K : ℝ≥0 → Ω → ℝ}
    (hI : IsL2MartingaleIntegral 𝓕 P M U I) (hJ : IsL2MartingaleIntegral 𝓕 P M V J)
    (hK : IsL2MartingaleIntegral 𝓕 P N V K) (a b : ℝ) :
    IsL2MartingaleIntegral 𝓕 P M (fun t ω ↦ a * U t ω + b * V t ω) (fun t ω ↦ a * I t ω + b * J t ω) ∧
      IsL2MartingaleIntegral 𝓕 P (fun t ω ↦ a * M t ω + b * N t ω) V fun t ω ↦ a * J t ω + b * K t ω := by
  exact Kallenberg.Internal.Semimartingales.isL2MartingaleIntegral_linear h𝓕 hI hJ hK a b

/-- [kallenberg2021], Theorem 20.2 (i): for local `L²`-martingales `M n`, with `Q n = ⟨M n⟩`, and
`V n` in `L²(M n)`, and for every `t`: if `(V n² · ⟨M n⟩)_t → 0` in probability, then
`(V n · M n)*_t → 0` in probability. -/
theorem tendstoInMeasure_runningSup_l2MartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M V I Q : ℕ → ℝ≥0 → Ω → ℝ}
    (hI : ∀ n, IsL2MartingaleIntegral 𝓕 P (M n) (V n) (I n))
    (hQ : ∀ n, IsPredictableCovariation 𝓕 P (M n) (M n) (Q n)) {t : ℝ≥0}
    (hlim : TendstoInMeasure P (fun n ↦ increasingIntegral (fun s ω ↦ ‖V n s ω‖ₑ ^ 2) (Q n) t) atTop (fun _ ↦ 0)) :
    TendstoInMeasure P (fun n ↦ runningSup (I n) t) atTop (fun _ ↦ 0) := by
  exact Kallenberg.Internal.Semimartingales.tendstoInMeasure_runningSup_l2MartingaleIntegral h𝓕 hI hQ hlim

/-- [kallenberg2021], Theorem 20.2, uniqueness of the extension: there is a continuous bilinear
extension of the elementary integral, and a map `Φ` is one iff `Φ M V` is a version of `V · M` for
every local `L²`-martingale `M` and every `V` in `L²(M)`. -/
theorem exists_isContinuousBilinearIntegral_and_iff_isL2MartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) :
    (∃ Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ, IsContinuousBilinearIntegral 𝓕 P Φ) ∧
      ∀ Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ, IsContinuousBilinearIntegral 𝓕 P Φ ↔
        ∀ M V : ℝ≥0 → Ω → ℝ, IsLocalL2Martingale 𝓕 P M → IsPredictableL2Integrand 𝓕 P M V →
          IsL2MartingaleIntegral 𝓕 P M V (Φ M V) := by
  exact Kallenberg.Internal.Semimartingales.exists_isContinuousBilinearIntegral_and_iff_isL2MartingaleIntegral h𝓕

/-- [kallenberg2021], Theorem 20.2 (iii): `U · (V · M) = (U V) · M`. For `V` in `L²(M)`, `J = V · M`
and `U` predictable, `U` is in `L²(J)` iff `U V` is in `L²(M)`, and then the two integrals have the
same versions. -/
theorem isL2MartingaleIntegral_chain_rule (h𝓕 : 𝓕.IsCompleteFor P) {M U V J : ℝ≥0 → Ω → ℝ}
    (hU : IsPredictableProcess 𝓕 P U) (hJ : IsL2MartingaleIntegral 𝓕 P M V J) :
    (IsPredictableL2Integrand 𝓕 P J U ↔ IsPredictableL2Integrand 𝓕 P M fun t ω ↦ U t ω * V t ω) ∧
      (IsPredictableL2Integrand 𝓕 P J U → ∀ K : ℝ≥0 → Ω → ℝ,
        IsL2MartingaleIntegral 𝓕 P J U K ↔ IsL2MartingaleIntegral 𝓕 P M (fun t ω ↦ U t ω * V t ω) K) := by
  exact Kallenberg.Internal.Semimartingales.isL2MartingaleIntegral_chain_rule h𝓕 hU hJ

/-- [kallenberg2021], Theorem 20.2 (iv): `Δ(V · M) = V ΔM`, almost surely at all times together. -/
theorem ae_pathJump_l2MartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M V I : ℝ≥0 → Ω → ℝ}
    (hI : IsL2MartingaleIntegral 𝓕 P M V I) :
    ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ I s ω) t = V t ω * pathJump (fun s ↦ M s ω) t := by
  exact Kallenberg.Internal.Semimartingales.ae_pathJump_l2MartingaleIntegral h𝓕 hI

/-- [kallenberg2021], Theorem 20.2 (v): `(V · M)^τ = V · M^τ = (V 1_{[0, τ]}) · M` for every
optional time `τ`. -/
theorem isL2MartingaleIntegral_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P) {M V I : ℝ≥0 → Ω → ℝ}
    (hI : IsL2MartingaleIntegral 𝓕 P M V I) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsL2MartingaleIntegral 𝓕 P (stoppedProcess M τ) V (stoppedProcess I τ) ∧
      IsL2MartingaleIntegral 𝓕 P M (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) (stoppedProcess I τ) := by
  exact Kallenberg.Internal.Semimartingales.isL2MartingaleIntegral_stoppedProcess h𝓕 hI hτ

omit [𝓕.IsRightContinuous] in
/-- [kallenberg2021], proof of Theorem 20.2: `E ∑_{s ≤ t} (ΔM_s)² ≤ E M_t²` for a martingale `M` of
`𝓜²`, and almost surely `∑_{s ≤ t} (ΔM_s)² < ∞` for all `t` for a local `L²`-martingale. -/
theorem lintegral_tsum_sq_pathJump_le {M : ℝ≥0 → Ω → ℝ} :
    (IsL2BoundedMartingale 𝓕 P M → ∀ t : ℝ≥0,
      ∫⁻ ω, ∑' s : Set.Iic t, ‖pathJump (fun r ↦ M r ω) (s : ℝ≥0)‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ‖M t ω‖ₑ ^ 2 ∂P) ∧
      (IsLocalL2Martingale 𝓕 P M →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∑' s : Set.Iic t, ‖pathJump (fun r ↦ M r ω) (s : ℝ≥0)‖ₑ ^ 2 < ∞) := by
  exact Kallenberg.Internal.Semimartingales.lintegral_tsum_sq_pathJump_le

end L2Integral

/-! ### The compensated Poisson process: why the integrand must be predictable -/

section PoissonExample

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

omit [𝓕.IsRightContinuous] in
/-- Check of `IsPredictableCovariation`: let `N` be a homogeneous Poisson process of rate `c`, with
increments independent of the past of `𝓕`. Then `M_t = N_t - c t` is a local `L²`-martingale, with
`⟨M⟩_t = c t`. -/
theorem isPredictableCovariation_sub_of_isPoissonCounting {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P) (hind : HasIndepFutureIncrements (fun t ω ↦ (N t ω : ℝ)) 𝓕 P) :
    IsLocalL2Martingale 𝓕 P (fun t ω ↦ (N t ω : ℝ) - c * t) ∧
      IsPredictableCovariation 𝓕 P (fun t ω ↦ (N t ω : ℝ) - c * t) (fun t ω ↦ (N t ω : ℝ) - c * t) fun t _ ↦ (c : ℝ) * t := by
  exact Kallenberg.Internal.Semimartingales.isPredictableCovariation_sub_of_isPoissonCounting hN hind

open Classical in
/-- Check of `IsL2MartingaleIntegral`: identity (ii) of Theorem 20.2 alone can give a wrong value if
the integrand is not predictable. For the compensated Poisson process `M_t = N_t - c t`, let `V_t`
be `1` at the jump times of `N`, and `0` elsewhere. This bounded process is adapted, and
`V · ⟨M, L⟩ = 0` for every local `L²`-martingale `L`, so that the process `0` satisfies (ii). But
the Stieltjes integral `V · M` is `N`. For `c > 0`, `V` is not predictable. -/
theorem isPredictableCovariation_zero_and_not_isPredictableProcess_of_isPoissonCounting (h𝓕 : 𝓕.IsCompleteFor P) {N : ℝ≥0 → Ω → ℕ} {c : ℝ≥0}
    (hN : IsPoissonCounting N c P) (hind : HasIndepFutureIncrements (fun t ω ↦ (N t ω : ℝ)) 𝓕 P) {M V : ℝ≥0 → Ω → ℝ}
    (hM : ∀ t ω, M t ω = (N t ω : ℝ) - c * t)
    (hV : ∀ t ω, V t ω = if pathJump (fun s ↦ (N s ω : ℝ)) t = 0 then 0 else 1) :
    Adapted 𝓕 V ∧
      (∀ L C : ℝ≥0 → Ω → ℝ, IsLocalL2Martingale 𝓕 P L → IsPredictableCovariation 𝓕 P M L C →
        Indistinguishable P (finiteVariationIntegral V C) (fun _ _ ↦ 0) ∧
          IsPredictableCovariation 𝓕 P (fun _ _ ↦ 0) L (finiteVariationIntegral V C)) ∧
      Indistinguishable P (finiteVariationIntegral V M) (fun t ω ↦ (N t ω : ℝ)) ∧
      (0 < c → ¬ IsPredictableProcess 𝓕 P V) := by
  exact Kallenberg.Internal.Semimartingales.isPredictableCovariation_zero_and_not_isPredictableProcess_of_isPoissonCounting h𝓕 hN hind hM hV

end PoissonExample

/-! ### 20.3: approximation by elementary processes -/

section Approximation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

/-- [kallenberg2021], Lemma 20.3: let `A` be a process with almost surely nondecreasing
right-continuous paths, `p ≥ 1`, and `V` a predictable process with `(|V|^p · A)_t < ∞` for all `t`,
almost surely. Then there are processes `W n` of the class `𝓔` such that, almost surely, for all `t`
together, `(|W n - V|^p · A)_t → 0`. The process `A` need not be adapted, and nothing is asked of
the filtration. -/
theorem exists_isElementary_tendsto_increasingIntegral {A V : ℝ≥0 → Ω → ℝ} (hAm : ∀ t, Measurable (A t))
    (hA : ∀ᵐ ω ∂P, Monotone (fun t ↦ A t ω) ∧ IsRightContinuous fun t ↦ A t ω) {p : ℝ} (hp : 1 ≤ p)
    (hV : IsPredictableProcess 𝓕 P V) (hint : ∀ᵐ ω ∂P, ∀ t, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ p) A t ω < ∞) :
    ∃ W : ℕ → StepProcess 𝓕, (∀ n, (W n).IsElementary) ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Tendsto (fun n ↦ increasingIntegral (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ p) A t ω) atTop (𝓝 0) := by
  exact Kallenberg.Internal.Semimartingales.exists_isElementary_tendsto_increasingIntegral hAm hA hp hV hint

/-- [kallenberg2021], Lemma 20.3, as used in the proof of Theorem 20.4 (iii): if moreover `|V| ≤ C`,
the processes `W n` may be chosen with `|W n| ≤ C`. -/
theorem exists_isElementary_bounded_tendsto_increasingIntegral {A V : ℝ≥0 → Ω → ℝ} (hAm : ∀ t, Measurable (A t))
    (hA : ∀ᵐ ω ∂P, Monotone (fun t ↦ A t ω) ∧ IsRightContinuous fun t ↦ A t ω) {p : ℝ} (hp : 1 ≤ p)
    (hV : IsPredictableProcess 𝓕 P V) {C : ℝ} (hC : ∀ᵐ ω ∂P, ∀ t, |V t ω| ≤ C) :
    ∃ W : ℕ → StepProcess 𝓕, (∀ n, (W n).IsElementary ∧ ∀ t ω, |(W n).toProcess t ω| ≤ C) ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Tendsto (fun n ↦ increasingIntegral (fun s ω ↦ ‖(W n).toProcess s ω - V s ω‖ₑ ^ p) A t ω) atTop (𝓝 0) := by
  exact Kallenberg.Internal.Semimartingales.exists_isElementary_bounded_tendsto_increasingIntegral hAm hA hp hV hC

end Approximation

end Kallenberg

