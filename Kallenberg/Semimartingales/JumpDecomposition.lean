/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.AccessibleJumpCounterexamples
public import Kallenberg.Internal.Semimartingales.AccessibleJumpMartingales
public import Kallenberg.Internal.Semimartingales.AccessibleJumpDecomposition
public import Kallenberg.Internal.Semimartingales.JumpDecompositionBrackets
public import Kallenberg.Internal.Semimartingales.ThreePartMartingaleDecomposition

/-! # Decomposition of martingales by jump type

[kallenberg2021], 20.16, 20.18, 20.19. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg

/-! ### 20.16: the quasi-left-continuous and accessible parts of a local martingale -/

section MartingaleDecomposition

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Corollary 20.16 (i) (Yoeurp): a purely discontinuous, regular local martingale
`M` is almost surely a sum `M_0 + Mq + Ma` of purely discontinuous local martingales, where `Mq` is
quasi-left-continuous and `Ma` has accessible jumps, both `0` at time `0`. The two processes are
almost surely unique. -/
theorem exists_isMartingaleJumpDecomposition_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hd : IsPurelyDiscontinuousSemimartingale 𝓕 P M) :
    (∃ Mq Ma : ℝ≥0 → Ω → ℝ, IsMartingaleJumpDecomposition 𝓕 P M Mq Ma) ∧
      ∀ Mq Ma Nq Na : ℝ≥0 → Ω → ℝ, IsMartingaleJumpDecomposition 𝓕 P M Mq Ma → IsMartingaleJumpDecomposition 𝓕 P M Nq Na →
        Indistinguishable P Mq Nq ∧ Indistinguishable P Ma Na := by
  exact Kallenberg.Internal.Semimartingales.exists_isMartingaleJumpDecomposition_and_unique h𝓕 hM hcad hd

/-- Check of `IsMartingaleJumpDecomposition`: for a purely discontinuous, regular local martingale
`M`, the accessible part is `0` iff `M` is quasi-left-continuous, and the quasi-left-continuous part
is `0` iff `M` has accessible jumps. -/
theorem isMartingaleJumpDecomposition_zero_right_iff_and_zero_left_iff (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hd : IsPurelyDiscontinuousSemimartingale 𝓕 P M) :
    (IsMartingaleJumpDecomposition 𝓕 P M (fun t ω ↦ M t ω - M 0 ω) (fun _ _ ↦ 0) ↔ IsQuasiLeftContinuous 𝓕 P M) ∧
      (IsMartingaleJumpDecomposition 𝓕 P M (fun _ _ ↦ 0) (fun t ω ↦ M t ω - M 0 ω) ↔ HasAccessibleJumps 𝓕 P M) := by
  exact Kallenberg.Internal.Semimartingales.isMartingaleJumpDecomposition_zero_right_iff_and_zero_left_iff h𝓕 hM hcad hd

/-- [kallenberg2021], Corollary 20.16 (ii): the jump times of `Ma` are almost surely contained in
the union of the graphs of countably many predictable times. These graphs are pairwise disjoint, for
every `ω`. A time equal to `⊤` has an empty graph. -/
theorem exists_isPredictableTime_mem_timeGraph_of_isMartingaleJumpDecomposition (h𝓕 : 𝓕.IsCompleteFor P) {M Mq Ma : ℝ≥0 → Ω → ℝ}
    (h : IsMartingaleJumpDecomposition 𝓕 P M Mq Ma) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsPredictableTime 𝓕 P (τ n)) ∧
      Pairwise (Function.onFun Disjoint fun n ↦ timeGraph (τ n)) ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, pathJump (fun s ↦ Ma s ω) t ≠ 0 → (t, ω) ∈ ⋃ n, timeGraph (τ n) := by
  exact Kallenberg.Internal.Semimartingales.exists_isPredictableTime_mem_timeGraph_of_isMartingaleJumpDecomposition h𝓕 h

/-- [kallenberg2021], Corollary 20.16 (iii): `[Mq] = [M]^q` and `[Ma] = [M]^a`. The right-hand sides
are the parts of the increasing process `[M]` in the sense of Theorem 10.17, applied to its
Lebesgue–Stieltjes measure: the diffuse part is `0`, the quasi-left-continuous part is the measure
of `[Mq]`, and the accessible part is that of `[Ma]`. In particular `[M] = [Mq] + [Ma]`. -/
theorem isJumpDecomposition_optionalCovariation (h𝓕 : 𝓕.IsCompleteFor P) {M Mq Ma Q Qq Qa : ℝ≥0 → Ω → ℝ}
    (h : IsMartingaleJumpDecomposition 𝓕 P M Mq Ma) (hQ : IsOptionalCovariation 𝓕 P M M Q)
    (hQq : IsOptionalCovariation 𝓕 P Mq Mq Qq) (hQa : IsOptionalCovariation 𝓕 P Ma Ma Qa) :
    IsJumpDecomposition 𝓕 P (fun ω ↦ pathMeasure fun t ↦ Q t ω) (fun _ ↦ 0) (fun ω ↦ pathMeasure fun t ↦ Qq t ω)
      (fun ω ↦ pathMeasure fun t ↦ Qa t ω) ∧
      Indistinguishable P Q fun t ω ↦ Qq t ω + Qa t ω := by
  exact Kallenberg.Internal.Semimartingales.isJumpDecomposition_optionalCovariation h𝓕 h hQ hQq hQa

/-- [kallenberg2021], Corollary 20.16 (iv): if `M` is a local `L²`-martingale, so are `Mq` and `Ma`,
and `⟨Mq⟩ = ⟨M⟩^c`, `⟨Ma⟩ = ⟨M⟩^d`. Here `R = ⟨M⟩`, and the right-hand sides are its continuous part
and its jump part. -/
theorem isPredictableCovariation_of_isMartingaleJumpDecomposition (h𝓕 : 𝓕.IsCompleteFor P) {M Mq Ma R : ℝ≥0 → Ω → ℝ}
    (h : IsMartingaleJumpDecomposition 𝓕 P M Mq Ma) (hM : IsLocalL2Martingale 𝓕 P M) (hR : IsPredictableCovariation 𝓕 P M M R) :
    (IsLocalL2Martingale 𝓕 P Mq ∧ IsPredictableCovariation 𝓕 P Mq Mq (finiteVariationContinuousPart R)) ∧
      IsLocalL2Martingale 𝓕 P Ma ∧ IsPredictableCovariation 𝓕 P Ma Ma (finiteVariationJumpPart R) := by
  exact Kallenberg.Internal.Semimartingales.isPredictableCovariation_of_isMartingaleJumpDecomposition h𝓕 h hM hR

/-- [kallenberg2021], Theorem 20.14 and Corollary 20.16 together, as used in the proof of Lemma
20.19: a regular local martingale `M` is almost surely a sum `M_0 + Mc + Mq + Ma`, where `Mc = M^c`
is its continuous martingale part, and `Mq` and `Ma` are the two parts of the purely discontinuous
local martingale `M - Mc`. The three covariations `[Mc, Mq]`, `[Mc, Ma]` and `[Mq, Ma]` are `0`. -/
theorem exists_isContinuousMartingalePart_isMartingaleJumpDecomposition (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) :
    ∃ Mc Mq Ma : ℝ≥0 → Ω → ℝ, IsContinuousMartingalePart 𝓕 P M Mc ∧
      IsMartingaleJumpDecomposition 𝓕 P (fun t ω ↦ M t ω - Mc t ω) Mq Ma ∧
        (Indistinguishable P M fun t ω ↦ M 0 ω + Mc t ω + Mq t ω + Ma t ω) ∧
          IsOptionalCovariation 𝓕 P Mc Mq (fun _ _ ↦ 0) ∧ IsOptionalCovariation 𝓕 P Mc Ma (fun _ _ ↦ 0) ∧
            IsOptionalCovariation 𝓕 P Mq Ma fun _ _ ↦ 0 := by
  exact Kallenberg.Internal.Semimartingales.exists_isContinuousMartingalePart_isMartingaleJumpDecomposition h𝓕 hM hcad

end MartingaleDecomposition

/-! ### 20.18: accessible jump-type martingales -/

section AccessibleJumps

/-- [kallenberg2021], Lemma 20.18: let `N` be an adapted regular process with `N_0` integrable and
integrable total variation, equal to `N_0` plus the sum of its jumps, and with accessible jumps.
Then `N` is a martingale iff `E (ΔN_τ | 𝓕_{τ-}) = 0` for every finite predictable time `τ`. The jump
times need not be isolated. For the hypothesis that `N` is adapted, see
`exists_condExp_pathJump_eq_zero_not_martingale`. -/
theorem martingale_iff_condExp_pathJump_eq_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {N : ℝ≥0 → Ω → ℝ} (hN : Adapted 𝓕 N)
    (hN₀ : Integrable (N 0) P) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ N t ω)
    (hvar : ∫⁻ ω, eVariationOn (fun t ↦ N t ω) Set.univ ∂P < ∞)
    (hjump : Indistinguishable P N fun t ω ↦ N 0 ω + finiteVariationJumpPart N t ω) (hacc : HasAccessibleJumps 𝓕 P N) :
    Martingale N 𝓕 P ↔ ∀ τ : Ω → ℝ≥0, IsPredictableTime 𝓕 P (fun ω ↦ (τ ω : WithTop ℝ≥0)) →
      P[fun ω ↦ pathJump (fun s ↦ N s ω) (τ ω) | 𝓕.strictPast fun ω ↦ (τ ω : WithTop ℝ≥0)] =ᵐ[P] 0 := by
  exact Kallenberg.Internal.Semimartingales.martingale_iff_condExp_pathJump_eq_zero h𝓕 hN hN₀ hcad hvar hjump hacc

/-- Lemma 20.18, counterexample to the literal reading: without adaptedness, the condition on the
jumps does not give a martingale. For example, let `ε` be a fair sign revealed at time `2`, and
`N_t = ε 1 {t ≥ 1}`. All other hypotheses hold, and `N_0 = 0`. -/
theorem exists_condExp_pathJump_eq_zero_not_martingale :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (N : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ (∀ t, Measurable (N t)) ∧ (∀ ω, N 0 ω = 0) ∧
        (∀ ω, IsCadlag fun t ↦ N t ω) ∧ ∫⁻ ω, eVariationOn (fun t ↦ N t ω) Set.univ ∂P < ∞ ∧
          (∀ t ω, N t ω = N 0 ω + finiteVariationJumpPart N t ω) ∧ HasAccessibleJumps 𝓕 P N ∧
            (∀ τ : Ω → ℝ≥0, IsPredictableTime 𝓕 P (fun ω ↦ (τ ω : WithTop ℝ≥0)) →
              P[fun ω ↦ pathJump (fun s ↦ N s ω) (τ ω) | 𝓕.strictPast fun ω ↦ (τ ω : WithTop ℝ≥0)] =ᵐ[P] 0) ∧
              ¬ Martingale N 𝓕 P := by
  exact Kallenberg.Internal.Semimartingales.exists_condExp_pathJump_eq_zero_not_martingale

/-- In Lemma 20.18, adaptedness alone is not enough: `N_0` must be integrable. For example, let
`N_t = ξ` for all `t`, with `ξ` measurable for `𝓕 0` and not integrable. There is no jump, the total
variation is `0`, and `N` is not a martingale. -/
theorem exists_adapted_condExp_pathJump_eq_zero_not_martingale :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (N : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ Adapted 𝓕 N ∧ (∀ ω, IsCadlag fun t ↦ N t ω) ∧
        ∫⁻ ω, eVariationOn (fun t ↦ N t ω) Set.univ ∂P < ∞ ∧ (∀ t ω, N t ω = N 0 ω + finiteVariationJumpPart N t ω) ∧
          HasAccessibleJumps 𝓕 P N ∧
            (∀ τ : Ω → ℝ≥0, IsPredictableTime 𝓕 P (fun ω ↦ (τ ω : WithTop ℝ≥0)) →
              P[fun ω ↦ pathJump (fun s ↦ N s ω) (τ ω) | 𝓕.strictPast fun ω ↦ (τ ω : WithTop ℝ≥0)] =ᵐ[P] 0) ∧
              ¬ Martingale N 𝓕 P := by
  exact Kallenberg.Internal.Semimartingales.exists_adapted_condExp_pathJump_eq_zero_not_martingale

end AccessibleJumps

end Kallenberg

