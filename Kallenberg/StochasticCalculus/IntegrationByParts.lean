/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationPartitions
public import Kallenberg.Internal.StochasticCalculus.CovariationPartitionLimits

/-! # Integration by parts and approximation of covariation

[kallenberg2021], 18.16, 18.17. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg

/-! ### 18.16 and 18.17: integration by parts, approximation of the covariation -/

section Covariation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], before Theorem 18.16: `[X, Y] = [M, N]` for any canonical decompositions
`X = M + A` and `Y = N + B`. In particular, for continuous local martingales the notion is that of
Theorem 18.5. -/
theorem isSemimartingaleCovariation_iff (h𝓕 : 𝓕.IsCompleteFor P) {X M A Y N B : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A) (hY : IsContinuousSemimartingaleDecomposition 𝓕 P Y N B)
    (C : ℝ≥0 → Ω → ℝ) : IsSemimartingaleCovariation 𝓕 P X Y C ↔ IsCovariation 𝓕 P M N C := by
  exact Kallenberg.Internal.StochasticCalculus.isSemimartingaleCovariation_iff h𝓕 hX hY C

/-- Check of `IsSemimartingaleCovariation`: continuous semi-martingales have a covariation, and it
is almost surely unique. -/
theorem exists_isSemimartingaleCovariation_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (hY : IsContinuousSemimartingale 𝓕 P Y) :
    (∃ C : ℝ≥0 → Ω → ℝ, IsSemimartingaleCovariation 𝓕 P X Y C) ∧
      ∀ C C' : ℝ≥0 → Ω → ℝ, IsSemimartingaleCovariation 𝓕 P X Y C → IsSemimartingaleCovariation 𝓕 P X Y C' →
        Indistinguishable P C C' := by
  exact Kallenberg.Internal.StochasticCalculus.exists_isSemimartingaleCovariation_and_unique h𝓕 hX hY

/-- [kallenberg2021], Theorem 18.16: for continuous semi-martingales,
`X Y = X_0 Y_0 + X · Y + Y · X + [X, Y]`. Here `I = X · Y` and `J = Y · X`; these integrals exist by
`exists_isSemimartingaleIntegral_of_continuous`. In particular `X Y` is a continuous
semi-martingale. -/
theorem integration_by_parts (h𝓕 : 𝓕.IsCompleteFor P) {X Y I J C : ℝ≥0 → Ω → ℝ}
    (hI : IsSemimartingaleIntegral 𝓕 P Y X I) (hJ : IsSemimartingaleIntegral 𝓕 P X Y J)
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C) :
    Indistinguishable P (fun t ω ↦ X t ω * Y t ω) (fun t ω ↦ X 0 ω * Y 0 ω + I t ω + J t ω + C t ω) ∧
      IsContinuousSemimartingale 𝓕 P fun t ω ↦ X t ω * Y t ω := by
  exact Kallenberg.Internal.StochasticCalculus.integration_by_parts h𝓕 hI hJ hC

/-- [kallenberg2021], Proposition 18.17 (Fisk): for partitions
`0 = s n 0 ≤ s n 1 ≤ ⋯ ≤ s n (κ n) = t` of `[0, t]` with mesh tending to `0`, the sums of the
products of the increments of `X` and `Y` tend to `[X, Y]_t` in probability. -/
theorem tendstoInMeasure_sum_increments (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C) {t : ℝ≥0} {κ : ℕ → ℕ} {s : ℕ → ℕ → ℝ≥0} (hs0 : ∀ n, s n 0 = 0)
    (hst : ∀ n, s n (κ n) = t) (hmono : ∀ n, ∀ k < κ n, s n k ≤ s n (k + 1))
    (hmesh : Tendsto (fun n ↦ (Finset.range (κ n)).sup fun k ↦ s n (k + 1) - s n k) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ ∑ k ∈ Finset.range (κ n),
      (X (s n (k + 1)) ω - X (s n k) ω) * (Y (s n (k + 1)) ω - Y (s n k) ω)) atTop (C t) := by
  exact Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_sum_increments h𝓕 hC hs0 hst hmono hmesh

/-- [kallenberg2021], before Proposition 18.17: `[X, Y]` is almost surely determined by `X` and `Y`,
in a measurable way: `[X, Y]_t` is almost surely equal to a function of the variables `X_s` and
`Y_s`, `s ≤ t`, measurable for the σ-field they generate. -/
theorem exists_measurable_ae_eq_covariation (h𝓕 : 𝓕.IsCompleteFor P) {X Y C : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C) (t : ℝ≥0) :
    ∃ g : Ω → ℝ, Measurable[⨆ (s : ℝ≥0) (_ : s ≤ t),
      (MeasurableSpace.comap (X s) inferInstance ⊔ MeasurableSpace.comap (Y s) inferInstance)] g ∧ C t =ᵐ[P] g := by
  exact Kallenberg.Internal.StochasticCalculus.exists_measurable_ae_eq_covariation h𝓕 hC t

/-- [kallenberg2021], before Proposition 18.17, and its footnote: `[X, Y]` does not depend on the
filtration. If `X` and `Y` are continuous semi-martingales for two filtrations, the two covariations
are almost surely equal. -/
theorem isSemimartingaleCovariation_congr_filtration (h𝓕 : 𝓕.IsCompleteFor P) {𝓖 : Filtration ℝ≥0 m}
    [𝓖.IsRightContinuous] (h𝓖 : 𝓖.IsCompleteFor P) {X Y C C' : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C) (hC' : IsSemimartingaleCovariation 𝓖 P X Y C') :
    Indistinguishable P C C' := by
  exact Kallenberg.Internal.StochasticCalculus.isSemimartingaleCovariation_congr_filtration h𝓕 h𝓖 hC hC'

end Covariation

end Kallenberg

