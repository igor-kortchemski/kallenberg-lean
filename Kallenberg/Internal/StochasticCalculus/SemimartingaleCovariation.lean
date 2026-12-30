/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks

/-! # Auxiliary results: checks of the covariation of semi-martingales

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.IntegrationByParts`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

section Covariation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- [kallenberg2021], before Theorem 18.16: `[X, Y] = [M, N]` for any canonical decompositions
`X = M + A` and `Y = N + B`. -/
theorem isSemimartingaleCovariation_iff (h𝓕 : 𝓕.IsCompleteFor P) {X M A Y N B : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingaleDecomposition 𝓕 P X M A)
    (hY : IsContinuousSemimartingaleDecomposition 𝓕 P Y N B) (C : ℝ≥0 → Ω → ℝ) :
    IsSemimartingaleCovariation 𝓕 P X Y C ↔ IsCovariation 𝓕 P M N C := by
  constructor
  · rintro ⟨M', A', N', B', hX', hY', hC'⟩
    obtain ⟨hMM', -⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hX hX'
    obtain ⟨hNN', -⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hY hY'
    exact IsCovariation.congr h𝓕 hC' hMM'.symm hNN'.symm (.of_forall fun _ _ ↦ rfl)
  · intro hC
    exact ⟨M, A, N, B, hX, hY, hC⟩

/-- Check of `IsSemimartingaleCovariation`: continuous semi-martingales have a covariation, and it
is almost surely unique. -/
theorem exists_isSemimartingaleCovariation_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (hY : IsContinuousSemimartingale 𝓕 P Y) :
    (∃ C : ℝ≥0 → Ω → ℝ, IsSemimartingaleCovariation 𝓕 P X Y C) ∧
      ∀ C C' : ℝ≥0 → Ω → ℝ, IsSemimartingaleCovariation 𝓕 P X Y C → IsSemimartingaleCovariation 𝓕 P X Y C' →
        Indistinguishable P C C' := by
  obtain ⟨M, A, hXdec⟩ := hX
  obtain ⟨N, B, hYdec⟩ := hY
  have hex := exists_isCovariation h𝓕 hXdec.isContinuousLocalMartingale hYdec.isContinuousLocalMartingale
  refine ⟨⟨hex.choose, (isSemimartingaleCovariation_iff h𝓕 hXdec hYdec hex.choose).mpr hex.choose_spec.1⟩, ?_⟩
  intro C C' hC hC'
  have hCov : IsCovariation 𝓕 P M N C :=
    (isSemimartingaleCovariation_iff h𝓕 hXdec hYdec C).mp hC
  have hCov' : IsCovariation 𝓕 P M N C' :=
    (isSemimartingaleCovariation_iff h𝓕 hXdec hYdec C').mp hC'
  exact isCovariation_unique h𝓕 hXdec.isContinuousLocalMartingale hYdec.isContinuousLocalMartingale hCov hCov'

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Auxiliary result for [kallenberg2021], Theorem 18.16: The covariation relation for continuous
semi-martingales is symmetric in its two processes. -/
theorem isSemimartingaleCovariation_comm {X Y C : ℝ≥0 → Ω → ℝ} :
    IsSemimartingaleCovariation 𝓕 P X Y C ↔ IsSemimartingaleCovariation 𝓕 P Y X C := by
  constructor
  · rintro ⟨M, A, N, B, hX, hY, hC⟩
    exact ⟨N, B, M, A, hY, hX, isCovariation_comm.1 hC⟩
  · rintro ⟨N, B, M, A, hY, hX, hC⟩
    exact ⟨M, A, N, B, hX, hY, isCovariation_comm.2 hC⟩

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- For a complete filtration, the relation `IsSemimartingaleCovariation` is preserved when the two
semi-martingales and the covariation are replaced by indistinguishable processes. -/
theorem isSemimartingaleCovariation_congr (h𝓕 : 𝓕.IsCompleteFor P) {X X' Y Y' C C' : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C) (hX : Indistinguishable P X X')
    (hY : Indistinguishable P Y Y') (hCC' : Indistinguishable P C C') :
    IsSemimartingaleCovariation 𝓕 P X' Y' C' := by
  obtain ⟨M, A, N, B, hXdec, hYdec, hMN⟩ := hC
  refine ⟨M, A, N, B, IsContinuousSemimartingaleDecomposition.congr h𝓕 hXdec hX (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl),
    IsContinuousSemimartingaleDecomposition.congr h𝓕 hYdec hY (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl), ?_⟩
  exact IsCovariation.congr h𝓕 hMN (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) hCC'

/-- Auxiliary result for [kallenberg2021], Theorem 18.16: The covariation of continuous
semi-martingales is linear in its first variable, with the same real coefficients applied to the
covariation process. -/
theorem isSemimartingaleCovariation_linear (h𝓕 : 𝓕.IsCompleteFor P) {X X' Y C C' : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P X Y C)
    (hC' : IsSemimartingaleCovariation 𝓕 P X' Y C') (a b : ℝ) :
    IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ a * X t ω + b * X' t ω) Y
      fun t ω ↦ a * C t ω + b * C' t ω := by
  obtain ⟨M, A, N, B, hXdec, hYdec, hMN⟩ := hC
  obtain ⟨M', A', N', B', hX'dec, hY'dec, hM'N'⟩ := hC'
  obtain ⟨hNN', -⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hYdec hY'dec
  have hM'N : IsCovariation 𝓕 P M' N C' :=
    IsCovariation.congr h𝓕 hM'N' (.of_forall fun _ _ ↦ rfl) hNN'.symm (.of_forall fun _ _ ↦ rfl)
  have hXlin : IsContinuousSemimartingaleDecomposition 𝓕 P
      (fun t ω ↦ a * X t ω + b * X' t ω) (fun t ω ↦ a * M t ω + b * M' t ω)
      (fun t ω ↦ a * A t ω + b * A' t ω) :=
    IsContinuousSemimartingaleDecomposition.add h𝓕
      (IsContinuousSemimartingaleDecomposition.const_mul a hXdec)
      (IsContinuousSemimartingaleDecomposition.const_mul b hX'dec)
  refine ⟨fun t ω ↦ a * M t ω + b * M' t ω, fun t ω ↦ a * A t ω + b * A' t ω, N, B, hXlin, hYdec, ?_⟩
  exact isCovariation_linear h𝓕 hXdec.isContinuousLocalMartingale hX'dec.isContinuousLocalMartingale
    hYdec.isContinuousLocalMartingale hMN hM'N a b

omit [𝓕.IsRightContinuous] in
/-- Auxiliary result for [kallenberg2021], Theorem 18.16: If the martingale part in a canonical
decomposition of `Y` is almost surely constant in time, then the covariation of any continuous
semi-martingale with `Y` is `0`. -/
theorem isSemimartingaleCovariation_of_finiteVariation (h𝓕 : 𝓕.IsCompleteFor P) {X Y N B : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X)
    (hY : IsContinuousSemimartingaleDecomposition 𝓕 P Y N B)
    (hN : ∀ᵐ ω ∂P, ∀ t, N t ω = N 0 ω) :
    IsSemimartingaleCovariation 𝓕 P X Y fun _ _ ↦ 0 := by
  obtain ⟨M, A, hXdec⟩ := hX
  have hNmeas : Measurable[𝓕 0] (N 0) := (hY.isContinuousLocalMartingale.stronglyAdapted 0).measurable
  obtain ⟨-, -, hconst⟩ := isCovariation_const (P := P) (𝓕 := 𝓕) hNmeas
  have hconstM : IsCovariation 𝓕 P (fun _ ω ↦ N 0 ω) M fun _ _ ↦ 0 :=
    hconst M hXdec.isContinuousLocalMartingale
  have hNind : Indistinguishable P (fun _ ω ↦ N 0 ω) N := Indistinguishable.symm hN
  have hNM : IsCovariation 𝓕 P N M fun _ _ ↦ 0 :=
    IsCovariation.congr h𝓕 hconstM hNind (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl)
  exact ⟨M, A, N, B, hXdec, hY, isCovariation_comm.2 hNM⟩

omit [𝓕.IsRightContinuous] in
/-- A covariation of two continuous semi-martingales is itself a continuous semi-martingale, with
canonical decomposition `0 + C`. -/
theorem isContinuousSemimartingaleDecomposition_of_covariation
    {X Y C : ℝ≥0 → Ω → ℝ} (hC : IsSemimartingaleCovariation 𝓕 P X Y C) :
    IsContinuousSemimartingaleDecomposition 𝓕 P C (fun _ _ ↦ 0) C := by
  obtain ⟨M, A, N, B, hXdec, hYdec, hMN⟩ := hC
  have hstrong : StronglyAdapted 𝓕 C :=
    stronglyAdapted_of_isCovariation hXdec.isContinuousLocalMartingale.stronglyAdapted
      hYdec.isContinuousLocalMartingale.stronglyAdapted hMN
  have hadapted : Adapted 𝓕 C := (stronglyAdapted_iff_adapted (f := 𝓕) (u := C)).1 hstrong
  have hzero : IsContinuousLocalMartingale 𝓕 P (fun _ _ ↦ 0 : ℝ≥0 → Ω → ℝ) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ 0) measurable_const).1
  exact
    { adapted := hadapted
      isContinuousLocalMartingale := hzero
      adapted_variation := hadapted
      continuous_variation := hMN.continuous
      zero_variation := hMN.zero
      hasLocallyFiniteVariation := hMN.hasLocallyFiniteVariation
      indistinguishable := by
        filter_upwards with ω t
        simp }

omit [𝓕.IsRightContinuous] in
/-- Check of `IsSemimartingaleCovariation`: a covariation of two continuous semi-martingales is
itself a continuous semi-martingale. -/
theorem isContinuousSemimartingale_of_covariation
    {X Y C : ℝ≥0 → Ω → ℝ} (hC : IsSemimartingaleCovariation 𝓕 P X Y C) :
    IsContinuousSemimartingale 𝓕 P C :=
  ⟨fun _ _ ↦ 0, C, isContinuousSemimartingaleDecomposition_of_covariation hC⟩

/-- Auxiliary polarization identity for [kallenberg2021], Theorem 18.16: The covariation of
continuous semi-martingales satisfies `[X, Y] = ([X + Y, X + Y] - [X - Y, X - Y]) / 4`. -/
theorem isSemimartingaleCovariation_polarization (h𝓕 : 𝓕.IsCompleteFor P) {X Y S D : ℝ≥0 → Ω → ℝ}
    (hS : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω + Y t ω) (fun t ω ↦ X t ω + Y t ω) S)
    (hD : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω - Y t ω) (fun t ω ↦ X t ω - Y t ω) D) :
    IsSemimartingaleCovariation 𝓕 P X Y fun t ω ↦ (S t ω - D t ω) / 4 := by
  obtain ⟨M₁, A₁, M₂, A₂, hS₁, hS₂, hS_cov⟩ := hS
  obtain ⟨hM₂M₁, -⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hS₁ hS₂
  have hS_self : IsCovariation 𝓕 P M₁ M₁ S :=
    IsCovariation.congr h𝓕 hS_cov (.of_forall fun _ _ ↦ rfl) hM₂M₁.symm (.of_forall fun _ _ ↦ rfl)
  obtain ⟨N₁, B₁, N₂, B₂, hD₁, hD₂, hD_cov⟩ := hD
  obtain ⟨hN₂N₁, -⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hD₁ hD₂
  have hD_self : IsCovariation 𝓕 P N₁ N₁ D :=
    IsCovariation.congr h𝓕 hD_cov (.of_forall fun _ _ ↦ rfl) hN₂N₁.symm (.of_forall fun _ _ ↦ rfl)
  let Xp : ℝ≥0 → Ω → ℝ := fun t ω ↦ X t ω + Y t ω
  let Xm : ℝ≥0 → Ω → ℝ := fun t ω ↦ X t ω - Y t ω
  have hXraw : IsContinuousSemimartingaleDecomposition 𝓕 P
      (fun t ω ↦ (1 / 2 : ℝ) * (Xp t ω + Xm t ω))
      (fun t ω ↦ (1 / 2 : ℝ) * (M₁ t ω + N₁ t ω))
      (fun t ω ↦ (1 / 2 : ℝ) * (A₁ t ω + B₁ t ω)) :=
    IsContinuousSemimartingaleDecomposition.const_mul (1 / 2 : ℝ)
      (IsContinuousSemimartingaleDecomposition.add h𝓕 hS₁ hD₁)
  have hXeq : Indistinguishable P (fun t ω ↦ (1 / 2 : ℝ) * (Xp t ω + Xm t ω)) X :=
    .of_forall fun ω t ↦ by dsimp [Xp, Xm]; ring
  have hXdec : IsContinuousSemimartingaleDecomposition 𝓕 P X
      (fun t ω ↦ (1 / 2 : ℝ) * (M₁ t ω + N₁ t ω))
      (fun t ω ↦ (1 / 2 : ℝ) * (A₁ t ω + B₁ t ω)) :=
    IsContinuousSemimartingaleDecomposition.congr h𝓕 hXraw hXeq
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl)
  have hYraw : IsContinuousSemimartingaleDecomposition 𝓕 P
      (fun t ω ↦ (1 / 2 : ℝ) * (Xp t ω + (-1 : ℝ) * Xm t ω))
      (fun t ω ↦ (1 / 2 : ℝ) * (M₁ t ω + (-1 : ℝ) * N₁ t ω))
      (fun t ω ↦ (1 / 2 : ℝ) * (A₁ t ω + (-1 : ℝ) * B₁ t ω)) :=
    IsContinuousSemimartingaleDecomposition.const_mul (1 / 2 : ℝ)
      (IsContinuousSemimartingaleDecomposition.add h𝓕 hS₁
        (IsContinuousSemimartingaleDecomposition.const_mul (-1 : ℝ) hD₁))
  have hYeq : Indistinguishable P
      (fun t ω ↦ (1 / 2 : ℝ) * (Xp t ω + (-1 : ℝ) * Xm t ω)) Y :=
    .of_forall fun ω t ↦ by dsimp [Xp, Xm]; ring
  have hYdec : IsContinuousSemimartingaleDecomposition 𝓕 P Y
      (fun t ω ↦ (1 / 2 : ℝ) * (M₁ t ω + (-1 : ℝ) * N₁ t ω))
      (fun t ω ↦ (1 / 2 : ℝ) * (A₁ t ω + (-1 : ℝ) * B₁ t ω)) :=
    IsContinuousSemimartingaleDecomposition.congr h𝓕 hYraw hYeq
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl)
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ (1 / 2 : ℝ) * (M₁ t ω + N₁ t ω)
  let N : ℝ≥0 → Ω → ℝ := fun t ω ↦ (1 / 2 : ℝ) * (M₁ t ω + (-1 : ℝ) * N₁ t ω)
  have hMpN : IsCovariation 𝓕 P (fun t ω ↦ M t ω + N t ω) (fun t ω ↦ M t ω + N t ω) S :=
    IsCovariation.congr h𝓕 hS_self
      (.of_forall fun ω t ↦ by dsimp [M, N]; ring)
      (.of_forall fun ω t ↦ by dsimp [M, N]; ring)
      (.of_forall fun _ _ ↦ rfl)
  have hNmN : IsCovariation 𝓕 P (fun t ω ↦ M t ω - N t ω) (fun t ω ↦ M t ω - N t ω) D :=
    IsCovariation.congr h𝓕 hD_self
      (.of_forall fun ω t ↦ by dsimp [M, N]; ring)
      (.of_forall fun ω t ↦ by dsimp [M, N]; ring)
      (.of_forall fun _ _ ↦ rfl)
  have hcov : IsCovariation 𝓕 P M N fun t ω ↦ (S t ω - D t ω) / 4 :=
    isCovariation_polarization h𝓕 hXdec.isContinuousLocalMartingale hYdec.isContinuousLocalMartingale hMpN hNmN
  exact (isSemimartingaleCovariation_iff h𝓕 hXdec hYdec _).mpr hcov

end Covariation

end Kallenberg.Internal.StochasticCalculus
