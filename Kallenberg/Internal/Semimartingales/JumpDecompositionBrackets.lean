/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.Compensator.JumpDecomposition
public import Kallenberg.Internal.BrownianCalculus.ZeroIntegrator
public import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks
public import Kallenberg.Internal.Semimartingales.PredictableCovariationExistence
public import Kallenberg.Internal.Semimartingales.SignedCompensatorTheory
public import Kallenberg.Internal.Semimartingales.CovariationCompensator
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.CovariationJumps
public import Kallenberg.Internal.Semimartingales.CovariationIncrementSums
public import Kallenberg.Internal.Semimartingales.SemimartingaleIntegralExistence
public import Kallenberg.Internal.Semimartingales.JumpPathDecomposition
public import Kallenberg.Internal.Semimartingales.LocalMeanSquareMartingales
public import Kallenberg.Internal.Semimartingales.MartingaleOrthogonality
public import Kallenberg.Internal.Semimartingales.PureJumpSemimartingaleProperties
public import Kallenberg.Internal.Semimartingales.PureJumpCharacterization
public import Kallenberg.Internal.Semimartingales.CovariationDecomposition
public import Kallenberg.Internal.Semimartingales.FiniteVariationJumpParts
public import Kallenberg.Internal.Semimartingales.AccessibleJumpDecomposition
public import Kallenberg.Internal.Semimartingales.PathIntegrals

/-! # Brackets of the two parts

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.JumpDecomposition`. The two
parts of a purely discontinuous local martingale have no common jump, so their covariation is `0`
and `[M] = [Mq] + [Ma]`. For a local `L²`-martingale the compensators of the two brackets are then
read on the diffuse part of the compensator of `[M]`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Paths and measures -/

section Paths

variable {Ω : Type*}

/-- The jump part of a nondecreasing, right-continuous path is nondecreasing, and so is its
continuous part. -/
theorem monotone_finiteVariationJumpPart_and_continuousPart {A : ℝ≥0 → Ω → ℝ} {ω : Ω} (hA : Monotone fun t ↦ A t ω)
    (hrc : IsRightContinuous fun t ↦ A t ω) :
    (Monotone fun t ↦ finiteVariationJumpPart A t ω) ∧ Monotone fun t ↦ finiteVariationContinuousPart A t ω := by
  have hv := locallyBoundedVariationOn_of_monotone hA
  have hs (t : ℝ≥0) := (summable_abs_pathJump hv hrc t).of_abs
  have hJ : Monotone fun t ↦ finiteVariationJumpPart A t ω := fun s t hst ↦
    Summable.tsum_le_tsum_of_inj (Set.inclusion (Set.Iic_subset_Iic.2 hst)) (Set.inclusion_injective _)
      (fun r _ ↦ sub_nonneg.2 (hA.leftLim_le le_rfl)) (fun r ↦ le_rfl) (hs s) (hs t)
  have hJc := (isCadlag_finiteVariationJumpPart_and_pathJump_eq hv hrc).2.1.isRightContinuous
  refine ⟨hJ, fun s t hst ↦ ?_⟩
  have h1 : pathMeasure (fun t ↦ finiteVariationJumpPart A t ω) (Set.Ioc s t) ≤ pathMeasure (fun t ↦ A t ω) (Set.Ioc s t) := by
    rw [show pathMeasure (fun t ↦ finiteVariationJumpPart A t ω) = _ from pathMeasure_finiteVariationJumpPart_eq_restrict_atoms hA hrc]
    exact Measure.restrict_le_self _
  rw [(pathMeasure_spec hJ hJc).1, (pathMeasure_spec hA hrc).1, ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (hA hst))] at h1
  change A s ω - finiteVariationJumpPart A s ω ≤ A t ω - finiteVariationJumpPart A t ω
  linarith

/-- The process of the diffuse part of the measure of an increasing process `A` is the continuous
part of `A`. -/
theorem massProcess_restrict_atoms_compl {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {A : ℝ≥0 → Ω → ℝ} (hA : IsIncreasingProcess 𝓕 A) :
    massProcess (fun ω ↦ (pathMeasure fun t ↦ A t ω).restrict (Measure.atoms (pathMeasure fun t ↦ A t ω))ᶜ) =
      finiteVariationContinuousPart A := by
  funext t ω
  have hv := locallyBoundedVariationOn_of_monotone (hA.mono ω)
  have hm := (monotone_finiteVariationJumpPart_and_continuousPart (hA.mono ω) (hA.isRightContinuous ω)).2
  obtain ⟨-, hc, h0, -⟩ := continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum hv (hA.isRightContinuous ω)
  have h1 : pathMeasure (fun t ↦ finiteVariationContinuousPart A t ω) = _ :=
    pathMeasure_finiteVariationContinuousPart_eq_restrict_atoms_compl (hA.mono ω) (hA.isRightContinuous ω)
  have h2 : finiteVariationContinuousPart A 0 ω = 0 := h0.trans (hA.zero ω)
  rw [massProcess, ← h1, (pathMeasure_spec hm hc.isRightContinuous).1, h2, sub_zero,
    ENNReal.toReal_ofReal (h2.symm.le.trans (hm zero_le))]

end Paths

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-! ### The brackets of the two parts -/

/-- Step for [kallenberg2021], Corollary 20.16: the two parts `Mq` and `Ma` of a purely
discontinuous local martingale have almost surely no common jump. -/
theorem ae_pathJump_mul_pathJump_eq_zero_of_isMartingaleJumpDecomposition (h𝓕 : 𝓕.IsCompleteFor P) {M Mq Ma : ℝ≥0 → Ω → ℝ}
    (h : IsMartingaleJumpDecomposition 𝓕 P M Mq Ma) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, pathJump (fun s ↦ Mq s ω) t * pathJump (fun s ↦ Ma s ω) t = 0 := by
  obtain ⟨τ, hτ, -, hcover⟩ := exists_isPredictableTime_mem_timeGraph_of_isMartingaleJumpDecomposition h𝓕 h
  filter_upwards [hcover, ae_all_iff.2 fun n ↦ h.isQuasiLeftContinuous (τ n) (hτ n)] with ω h1 h2 t
  by_cases h3 : pathJump (fun s ↦ Ma s ω) t = 0
  · rw [h3, mul_zero]
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (h1 t h3)
    rw [h2 n t hn, zero_mul]

/-- Step for [kallenberg2021], Corollary 20.16: `[Mq, Ma] = 0`. -/
theorem isOptionalCovariation_zero_of_isMartingaleJumpDecomposition (h𝓕 : 𝓕.IsCompleteFor P) {M Mq Ma : ℝ≥0 → Ω → ℝ}
    (h : IsMartingaleJumpDecomposition 𝓕 P M Mq Ma) : IsOptionalCovariation 𝓕 P Mq Ma fun _ _ ↦ 0 := by
  have hz : IsContinuousLocalMartingale 𝓕 P fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ (0 : ℝ)) measurable_const).1
  have hzd : IsPurelyDiscontinuousSemimartingale 𝓕 P fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) :=
    isPurelyDiscontinuousSemimartingale_of_hasLocallyFiniteVariation (fun _ ↦ measurable_const) (.of_forall fun _ ↦ IsCadlag.const)
      (.of_forall fun _ ↦ locallyBoundedVariationOn_of_monotone monotone_const)
  have hpart {X : ℝ≥0 → Ω → ℝ} (hX : IsPurelyDiscontinuousSemimartingale 𝓕 P X) : IsContinuousMartingalePart 𝓕 P X fun _ _ ↦ 0 :=
    (isContinuousMartingalePart_iff_isPurelyDiscontinuousSemimartingale_sub h𝓕 (IsPurelyDiscontinuousSemimartingale.isSemimartingale hX) hz
      (.of_forall fun _ ↦ rfl)).2 (by simpa only [sub_zero] using hX)
  obtain ⟨C, hC⟩ := (exists_isOptionalCovariation_and_unique h𝓕 (IsPurelyDiscontinuousSemimartingale.isSemimartingale h.isPurelyDiscontinuous_left)
    (IsPurelyDiscontinuousSemimartingale.isSemimartingale h.isPurelyDiscontinuous_right)).1
  refine IsOptionalCovariation.congr h𝓕 hC (.refl P Mq) (.refl P Ma) ?_
  filter_upwards [ae_optionalCovariation_eq_add_tsum h𝓕 (hpart h.isPurelyDiscontinuous_left) (hpart h.isPurelyDiscontinuous_right) hC
    (isOptionalCovariation_zero_of_isPurelyDiscontinuousSemimartingale h𝓕 hz hzd),
    ae_pathJump_mul_pathJump_eq_zero_of_isMartingaleJumpDecomposition h𝓕 h] with ω h1 h2 t
  rw [(h1 t).2, tsum_congr fun s : Set.Iic t ↦ h2 (s : ℝ≥0), tsum_zero, add_zero]

/-- Step for [kallenberg2021], Corollary 20.16 (iii): `[M] = [Mq] + [Ma]`. -/
theorem indistinguishable_optionalCovariation_add (h𝓕 : 𝓕.IsCompleteFor P) {M Mq Ma Q Qq Qa : ℝ≥0 → Ω → ℝ}
    (h : IsMartingaleJumpDecomposition 𝓕 P M Mq Ma) (hQ : IsOptionalCovariation 𝓕 P M M Q)
    (hQq : IsOptionalCovariation 𝓕 P Mq Mq Qq) (hQa : IsOptionalCovariation 𝓕 P Ma Ma Qa) :
    Indistinguishable P Q fun t ω ↦ Qq t ω + Qa t ω := by
  let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ 1 * Mq t ω + 1 * Ma t ω
  have hMs := (isSemimartingale_of_isOptionalCovariation hQ).1
  have h1 := (isOptionalCovariation_sub_initial_iff h𝓕 hMs hMs Q).1 hQ
  have hLs := (isSemimartingale_of_isOptionalCovariation h1).1
  have h2 := (isOptionalCovariation_sub_initial_iff h𝓕 hMs hLs Q).1 (isOptionalCovariation_comm.1 h1)
  have hML : Indistinguishable P (fun t ω ↦ M t ω - M 0 ω) L := by
    filter_upwards [h.indistinguishable] with ω h3 t
    have h4 := h3 t
    simp only [L]
    linarith
  have h3 : IsOptionalCovariation 𝓕 P L L Q := IsOptionalCovariation.congr h𝓕 h2 hML hML (.refl P Q)
  have h0 := isOptionalCovariation_zero_of_isMartingaleJumpDecomposition h𝓕 h
  have h4 := isOptionalCovariation_comm.1 (isOptionalCovariation_linear h𝓕 hQq (isOptionalCovariation_comm.1 h0) 1 1)
  have h5 := isOptionalCovariation_comm.1 (isOptionalCovariation_linear h𝓕 h0 hQa 1 1)
  have h6 : IsOptionalCovariation 𝓕 P L L _ := isOptionalCovariation_linear h𝓕 h4 h5 1 1
  have hLs' := (isSemimartingale_of_isOptionalCovariation h3).1
  filter_upwards [(exists_isOptionalCovariation_and_unique h𝓕 hLs' hLs').2.1 _ _ h3 h6] with ω h7 t
  rw [h7 t]
  ring

/-- The bracket `[X]` has almost surely nondecreasing, right-continuous paths, and its
Lebesgue–Stieltjes measure gives the mass `(ΔX_t)²` to `{t}`. -/
theorem ae_monotone_and_pathMeasure_singleton_of_isOptionalCovariation (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ}
    (hQ : IsOptionalCovariation 𝓕 P X X Q) :
    ∀ᵐ ω ∂P, (Monotone fun t ↦ Q t ω) ∧ (IsRightContinuous fun t ↦ Q t ω) ∧
      ∀ t, pathMeasure (fun s ↦ Q s ω) {t} = ENNReal.ofReal (pathJump (fun s ↦ X s ω) t ^ 2) := by
  filter_upwards [ae_monotone_of_isOptionalCovariation_self h𝓕 hQ, ae_isCadlag_of_isOptionalCovariation h𝓕 hQ,
    ae_pathJump_optionalCovariation h𝓕 hQ] with ω h1 h2 h3
  exact ⟨h1, h2.isRightContinuous, fun t ↦ by rw [(pathMeasure_spec h1 h2.isRightContinuous).2.1 t, h3 t, sq]⟩

/-- The Lebesgue–Stieltjes measure of the bracket of a purely discontinuous semi-martingale is
almost surely purely atomic. -/
theorem ae_isPurelyAtomic_pathMeasure_optionalCovariation (h𝓕 : 𝓕.IsCompleteFor P) {X Q : ℝ≥0 → Ω → ℝ}
    (hX : IsPurelyDiscontinuousSemimartingale 𝓕 P X) (hQ : IsOptionalCovariation 𝓕 P X X Q) :
    ∀ᵐ ω ∂P, (pathMeasure fun t ↦ Q t ω).IsPurelyAtomic := by
  filter_upwards [(isPurelyDiscontinuousSemimartingale_iff h𝓕 hQ).1.1 hX, ae_monotone_and_pathMeasure_singleton_of_isOptionalCovariation h𝓕 hQ]
    with ω h1 h2
  exact isPurelyAtomic_pathMeasure_of_finiteVariationContinuousPart_eq_const h2.1 h2.2.1 (c := 0) fun t ↦ sub_eq_zero.2 (h1 t)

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
  have hsum := indistinguishable_optionalCovariation_add h𝓕 h hQ hQq hQa
  have hq := ae_monotone_and_pathMeasure_singleton_of_isOptionalCovariation h𝓕 hQq
  have ha := ae_monotone_and_pathMeasure_singleton_of_isOptionalCovariation h𝓕 hQa
  have hqat := ae_isPurelyAtomic_pathMeasure_optionalCovariation h𝓕 h.isPurelyDiscontinuous_left hQq
  have haat := ae_isPurelyAtomic_pathMeasure_optionalCovariation h𝓕 h.isPurelyDiscontinuous_right hQa
  refine ⟨?_, hsum⟩
  exact
    { ae_eq := by
        filter_upwards [hsum, hq, ha] with ω h1 h2 h3
        rw [zero_add, ← pathMeasure_add h2.1 h2.2.1 h3.1 h3.2.1, funext h1]
      diffuse := .of_forall fun ω t ↦ by simp
      isPurelyAtomic := by
        filter_upwards [hqat, haat] with ω h1 h2 using isPurelyAtomic_add h1 h2
      isQuasiLeftContinuousMeasure := fun σ hσ ↦ by
        filter_upwards [hq, h.isQuasiLeftContinuous σ hσ] with ω h1 h2 t ht
        simp [h1.2.2 t, h2 t ht]
      isAccessibleMeasure := ⟨haat, fun σ hσ ↦ by
        filter_upwards [ha, h.hasAccessibleJumps σ hσ] with ω h1 h2 t ht
        simp [h1.2.2 t, h2 t ht]⟩ }

/-! ### The case of a local `L²`-martingale -/

/-- Step for [kallenberg2021], Corollary 20.16 (iv), first part: if `M` is a local `L²`-martingale,
so are its two parts `Mq` and `Ma`. -/
theorem isLocalL2Martingale_of_isMartingaleJumpDecomposition (h𝓕 : 𝓕.IsCompleteFor P) {M Mq Ma : ℝ≥0 → Ω → ℝ}
    (h : IsMartingaleJumpDecomposition 𝓕 P M Mq Ma) (hM : IsLocalL2Martingale 𝓕 P M) :
    IsLocalL2Martingale 𝓕 P Mq ∧ IsLocalL2Martingale 𝓕 P Ma := by
  obtain ⟨hMl, hMc, -⟩ := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hM).1
  have hLd : IsPurelyDiscontinuousSemimartingale 𝓕 P fun t ω ↦ 1 * Mq t ω + 1 * Ma t ω :=
    isPurelyDiscontinuousSemimartingale_linear h𝓕 h.isPurelyDiscontinuous_left h.isPurelyDiscontinuous_right 1 1
  have hMd : IsPurelyDiscontinuousSemimartingale 𝓕 P M := by
    refine IsPurelyDiscontinuousSemimartingale.congr h𝓕
      (isPurelyDiscontinuousSemimartingale_add_initial h𝓕 hLd (hMl.stronglyAdapted 0).measurable) ?_
    filter_upwards [h.indistinguishable] with ω h1 t
    rw [h1 t]
    ring
  obtain ⟨Nq, Na, τ, -, -, hN, hNq, hNa⟩ := exists_isMartingaleJumpDecomposition_timeGraph h𝓕 hMl hMc hMd
  obtain ⟨hq, ha⟩ := IsMartingaleJumpDecomposition.unique h𝓕 hN h
  have key {V Y Z : ℝ≥0 → Ω → ℝ} (hY : IsPredictableIntegral 𝓕 P M V Y) (hYZ : Indistinguishable P Y Z) : IsLocalL2Martingale 𝓕 P Z :=
    (((isPredictableIntegral_iff_isL2MartingaleIntegral_and_iff_indistinguishable h𝓕 hY.1).1 M Z hM).1
      (IsPredictableIntegral.congr_indistinguishable h𝓕 hY (.refl P M) (.refl P V) hYZ)).isLocalL2Martingale
  exact ⟨key hNq hq, key hNa ha⟩

/-- [kallenberg2021], Corollary 20.16 (iv): if `M` is a local `L²`-martingale, so are `Mq` and `Ma`,
and `⟨Mq⟩ = ⟨M⟩^c`, `⟨Ma⟩ = ⟨M⟩^d`. Here `R = ⟨M⟩`, and the right-hand sides are its continuous part
and its jump part. -/
theorem isPredictableCovariation_of_isMartingaleJumpDecomposition (h𝓕 : 𝓕.IsCompleteFor P) {M Mq Ma R : ℝ≥0 → Ω → ℝ}
    (h : IsMartingaleJumpDecomposition 𝓕 P M Mq Ma) (hM : IsLocalL2Martingale 𝓕 P M) (hR : IsPredictableCovariation 𝓕 P M M R) :
    (IsLocalL2Martingale 𝓕 P Mq ∧ IsPredictableCovariation 𝓕 P Mq Mq (finiteVariationContinuousPart R)) ∧
      IsLocalL2Martingale 𝓕 P Ma ∧ IsPredictableCovariation 𝓕 P Ma Ma (finiteVariationJumpPart R) := by
  obtain ⟨hMq, hMa⟩ := isLocalL2Martingale_of_isMartingaleJumpDecomposition h𝓕 h hM
  obtain ⟨hMl, hMc, -⟩ := (isLocalMartingale_and_linear_of_isLocalL2Martingale h𝓕 hM hM).1
  -- increasing versions of `⟨M⟩` and of the three brackets
  obtain ⟨-, B, hB, hiff⟩ := isLocalSubmartingale_sq_and_exists_isCompensator_of_isLocalL2Martingale h𝓕 hM
  have hRB : Indistinguishable P R B := (hiff R).1 hR
  have hBM : IsPredictableCovariation 𝓕 P M M B := (hiff B).2 (.refl P B)
  have hBi := hB.isIncreasingProcess
  obtain ⟨Q, hQi, hQ, -⟩ := exists_isIncreasingProcess_isOptionalCovariation h𝓕
    ((isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 M hMl hMc)
  obtain ⟨Qq, hQqi, hQq, -⟩ := exists_isIncreasingProcess_isOptionalCovariation h𝓕
    (IsPurelyDiscontinuousSemimartingale.isSemimartingale h.isPurelyDiscontinuous_left)
  obtain ⟨Qa, -, hQa, -⟩ := exists_isIncreasingProcess_isOptionalCovariation h𝓕
    (IsPurelyDiscontinuousSemimartingale.isSemimartingale h.isPurelyDiscontinuous_right)
  obtain ⟨hdec, hsum⟩ := isJumpDecomposition_optionalCovariation h𝓕 h hQ hQq hQa
  have hQB : IsSignedCompensator 𝓕 P Q B := (isSignedCompensator_optionalCovariation h𝓕 hM hM hQ hBM).2
  obtain ⟨hξ, hξm⟩ := isTimeRandomMeasure_pathMeasure_and_massProcess.1 Q hQi
  obtain ⟨hη, hηm⟩ := isTimeRandomMeasure_pathMeasure_and_massProcess.1 B hBi
  obtain ⟨-, hqm⟩ := isTimeRandomMeasure_pathMeasure_and_massProcess.1 Qq hQqi
  -- the compensator of `[Mq]`
  have h1 := (isCompensator_diffuse_part_and_iff h𝓕 hξ (by rw [hξm]; exact hQi.adapted) hη
    (by rw [hξm, hηm]; exact (isSignedCompensator_iff_isCompensator h𝓕 hBi).1 hQB)).1 _ _ _ hdec
  simp only [zero_add] at h1
  rw [hqm, massProcess_restrict_atoms_compl hBi] at h1
  have hq : IsSignedCompensator 𝓕 P Qq (finiteVariationContinuousPart B) :=
    (isSignedCompensator_iff_isCompensator h𝓕 h1.isIncreasingProcess).2 h1
  -- the compensator of `[Ma] = [M] - [Mq]`
  have ha : IsSignedCompensator 𝓕 P Qa (finiteVariationJumpPart B) := by
    refine IsSignedCompensator.congr h𝓕 (isSignedCompensator_linear h𝓕 hQB hq 1 (-1)) ?_ (.of_forall fun ω t ↦ ?_)
    · filter_upwards [hsum] with ω h2 t
      rw [h2 t]
      ring
    · simp only [finiteVariationContinuousPart, finiteVariationJumpPart]
      ring
  obtain ⟨hJ, hC⟩ := indistinguishable_finiteVariationJumpPart_and_continuousPart hRB.symm
  exact ⟨⟨hMq, IsPredictableCovariation.congr h𝓕
      ((isPredictableCovariation_iff_isSignedCompensator h𝓕 h.isLocalMartingale_left h.isLocalMartingale_left hQq _).2 hq)
      (.refl P Mq) (.refl P Mq) hC⟩,
    hMa, IsPredictableCovariation.congr h𝓕
      ((isPredictableCovariation_iff_isSignedCompensator h𝓕 h.isLocalMartingale_right h.isLocalMartingale_right hQa _).2 ha)
      (.refl P Ma) (.refl P Ma) hJ⟩

end Kallenberg.Internal.Semimartingales
