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
public import Kallenberg.Internal.Semimartingales.FiniteVariationJumpParts
public import Kallenberg.Internal.Semimartingales.PureJumpSemimartingaleProperties
public import Kallenberg.Internal.Semimartingales.PureJumpCharacterization
public import Kallenberg.Internal.Semimartingales.SemimartingaleIntegralExistence
public import Kallenberg.Internal.Semimartingales.LocalMartingaleIntegralClosure
public import Kallenberg.Internal.Semimartingales.IntegralChainRule
public import Kallenberg.Internal.Semimartingales.IntegralBilinearity
public import Kallenberg.Internal.Semimartingales.StepProcessIntegral
public import Kallenberg.Internal.Semimartingales.CovariationJumps
public import Kallenberg.Internal.Semimartingales.CovariationIncrementSums
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.PathJumps

/-! # The quasi-left-continuous and accessible parts of a local martingale

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.JumpDecomposition`. The
random measure of `[M]` is decomposed as in [kallenberg2021], Theorem 10.17. Its accessible part is
carried by countably many predictable graphs, with union `S`, and the two parts of `M` are the
integrals of the indicators of `S` and of its complement. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Paths and predictable sets -/

section Preliminaries

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- The graph of a predictable time is a predictable set. -/
theorem measurableSet_predictable_timeGraph (h𝓕 : 𝓕.IsCompleteFor P) {σ : Ω → WithTop ℝ≥0} (hσ : IsPredictableTime 𝓕 P σ) :
    MeasurableSet[𝓕.predictable] (timeGraph σ) := by
  have hstop : IsStoppingTime 𝓕 σ := isStoppingTime_of_isPredictableTime h𝓕 hσ
  have hLt : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | σ p.2 < p.1} := by
    rw [predictable_eq_generateFrom_Ioi_time]
    exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨σ, hstop, rfl⟩)
  have hσ' : IsStronglyPredictable 𝓕 (timeProcess σ) := ((isPredictableTime_tfae h𝓕 hstop).out 1 2).1 hσ
  have hX : Measurable[𝓕.predictable] (Function.uncurry (timeProcess σ)) := hσ'.measurable
  have hLe : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | σ p.2 ≤ p.1} := by
    have hEq : {p : ℝ≥0 × Ω | σ p.2 ≤ p.1} = Function.uncurry (timeProcess σ) ⁻¹' {1} := by
      ext ⟨t, ω⟩
      simp [timeProcess]
    rw [hEq]
    exact hX (measurableSet_singleton 1)
  have hEq : timeGraph σ = {p : ℝ≥0 × Ω | σ p.2 ≤ p.1} \ {p : ℝ≥0 × Ω | σ p.2 < p.1} := by
    ext ⟨t, ω⟩
    simp only [timeGraph, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
    exact ⟨fun h ↦ ⟨h.le, h.ge⟩, fun h ↦ le_antisymm h.1 h.2⟩
  rw [hEq]
  exact hLe.diff hLt

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The indicator of a predictable set is a locally bounded, predictable process. -/
theorem isLocallyBoundedPredictable_indicator {S : Set (ℝ≥0 × Ω)} (hS : MeasurableSet[𝓕.predictable] S) :
    IsLocallyBoundedPredictable 𝓕 P fun t ω ↦ S.indicator (fun _ ↦ (1 : ℝ)) (t, ω) := by
  refine ⟨⟨_, ?_, .of_forall fun _ _ ↦ rfl⟩, fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun _ ↦ ⟨1, .of_forall fun ω t _ _ ↦ ?_⟩⟩
  · exact (Measurable.indicator (m := 𝓕.predictable) measurable_const hS).stronglyMeasurable
  · by_cases h : (t, ω) ∈ S <;> simp [h]

/-- Used for [kallenberg2021], Theorem 20.4: the integral of the constant `1` is `1 · X = X - X_0`.
-/
theorem isPredictableIntegral_one (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X) :
    IsPredictableIntegral 𝓕 P X (fun _ _ ↦ 1) fun t ω ↦ X t ω - X 0 ω := by
  refine IsPredictableIntegral.congr h𝓕 (isPredictableIntegral_indicator_Ioi h𝓕 hX (τ := fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0))
    (isStoppingTime_const 𝓕 0) (ξ := fun _ ↦ 1) measurable_const) (.refl P X)
    ⟨fun _ _ ↦ 1, stronglyMeasurable_const, .of_forall fun _ _ ↦ rfl⟩ (.of_forall fun ω t ht ↦ ?_) (.of_forall fun ω t ↦ ?_)
  · exact Set.indicator_of_mem (show ω ∈ {_ω : Ω | ((0 : ℝ≥0) : WithTop ℝ≥0) < t} from WithTop.coe_lt_coe.2 ht) _
  · have h1 : stoppedProcess X (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) t ω = X 0 ω :=
      stoppedProcess_eq_of_ge (WithTop.coe_le_coe.2 zero_le)
    simp only [h1, one_mul]

end Preliminaries

/-! ### The random measure of the bracket -/

section Bracket

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- The bracket `[X]` of a semi-martingale has a version `Q` that is an increasing process, for
every `ω`. Its Lebesgue–Stieltjes measure gives the mass `(ΔX_t)²` to `{t}`, almost surely for all
`t` at once. -/
theorem exists_isIncreasingProcess_isOptionalCovariation (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsSemimartingale 𝓕 P X) :
    ∃ Q : ℝ≥0 → Ω → ℝ, IsIncreasingProcess 𝓕 Q ∧ IsOptionalCovariation 𝓕 P X X Q ∧
      ∀ᵐ ω ∂P, ∀ t, pathMeasure (fun s ↦ Q s ω) {t} = ENNReal.ofReal (pathJump (fun s ↦ X s ω) t ^ 2) := by
  obtain ⟨⟨C, hC⟩, -, hreg⟩ := exists_isOptionalCovariation_and_unique h𝓕 hX hX
  obtain ⟨hCa, hCc, hC0, -⟩ := hreg C hC
  obtain ⟨Q, hQ, hCQ⟩ := (exists_isRightContinuous_indistinguishable h𝓕 hCa (hCc.mono fun ω h ↦ h.isRightContinuous)).2
    (by filter_upwards [hC0, ae_monotone_of_isOptionalCovariation_self h𝓕 hC] with ω h1 h2 using ⟨h1, h2⟩)
  have hQX := IsOptionalCovariation.congr h𝓕 hC (.refl P X) (.refl P X) hCQ
  refine ⟨Q, hQ, hQX, ?_⟩
  filter_upwards [ae_pathJump_optionalCovariation h𝓕 hQX] with ω h t
  rw [(pathMeasure_spec (hQ.mono ω) (hQ.isRightContinuous ω)).2.1 t, h t, sq]

/-- Step for [kallenberg2021], Corollary 20.16, uniqueness: a purely discontinuous regular local
martingale, `0` at time `0`, that is quasi-left-continuous and has accessible jumps is almost surely
`0`. -/
theorem indistinguishable_zero_of_isQuasiLeftContinuous_of_hasAccessibleJumps (h𝓕 : 𝓕.IsCompleteFor P) {L : ℝ≥0 → Ω → ℝ}
    (hL : IsLocalMartingale 𝓕 P L) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω) (h0 : ∀ᵐ ω ∂P, L 0 ω = 0)
    (hd : IsPurelyDiscontinuousSemimartingale 𝓕 P L) (hq : IsQuasiLeftContinuous 𝓕 P L) (ha : HasAccessibleJumps 𝓕 P L) :
    Indistinguishable P L fun _ _ ↦ 0 := by
  obtain ⟨Q, hQ, hQL, hjump⟩ := exists_isIncreasingProcess_isOptionalCovariation h𝓕 (IsPurelyDiscontinuousSemimartingale.isSemimartingale hd)
  let ζ : Ω → Measure ℝ≥0 := fun ω ↦ pathMeasure fun t ↦ Q t ω
  obtain ⟨hζ, hmass⟩ := isTimeRandomMeasure_pathMeasure_and_massProcess.1 Q hQ
  have hatom : ∀ᵐ ω ∂P, (ζ ω).IsPurelyAtomic := by
    filter_upwards [(isPurelyDiscontinuousSemimartingale_iff h𝓕 hQL).1.1 hd] with ω h
    exact isPurelyAtomic_pathMeasure_of_finiteVariationContinuousPart_eq_const (hQ.mono ω) (hQ.isRightContinuous ω) (c := 0)
      fun t ↦ sub_eq_zero.2 (h t)
  have hzero : (0 : Measure ℝ≥0).IsPurelyAtomic := by simp [Measure.IsPurelyAtomic]
  have hq' : IsQuasiLeftContinuousMeasure 𝓕 P ζ := fun σ hσ ↦ by
    filter_upwards [hq σ hσ, hjump] with ω h1 h2 t ht
    simp [ζ, h2 t, h1 t ht]
  have ha' : IsAccessibleMeasure 𝓕 P ζ := ⟨hatom, fun σ hσ ↦ by
    filter_upwards [ha σ hσ, hjump] with ω h1 h2 t ht
    simp [ζ, h2 t, h1 t ht]⟩
  have hd1 : IsJumpDecomposition 𝓕 P ζ (fun _ ↦ 0) ζ fun _ ↦ 0 :=
    { ae_eq := .of_forall fun ω ↦ by simp
      diffuse := .of_forall fun ω t ↦ by simp
      isPurelyAtomic := hatom.mono fun ω h ↦ by simpa using h
      isQuasiLeftContinuousMeasure := hq'
      isAccessibleMeasure := ⟨.of_forall fun _ ↦ hzero, fun _ _ ↦ .of_forall fun ω t _ ↦ by simp⟩ }
  have hd2 : IsJumpDecomposition 𝓕 P ζ (fun _ ↦ 0) (fun _ ↦ 0) ζ :=
    { ae_eq := .of_forall fun ω ↦ by simp
      diffuse := .of_forall fun ω t ↦ by simp
      isPurelyAtomic := hatom.mono fun ω h ↦ by simpa using h
      isQuasiLeftContinuousMeasure := fun _ _ ↦ .of_forall fun ω t _ ↦ by simp
      isAccessibleMeasure := ha' }
  have huniq := isJumpDecomposition_unique h𝓕 hζ (by rw [hmass]; exact hQ.adapted) hd1 hd2
  have hQ0 : Indistinguishable P Q fun _ _ ↦ 0 := by
    filter_upwards [huniq] with ω h t
    have h1 : ζ ω = 0 := h.2.1
    rw [← hmass]
    change (ζ ω (Set.Ioc 0 t)).toReal = 0
    simp [h1]
  filter_upwards [ae_eq_initial_of_isOptionalCovariation_self_zero h𝓕 hL hcad
    (IsOptionalCovariation.congr h𝓕 hQL (.refl P L) (.refl P L) hQ0), h0] with ω h1 h2 t
  rw [h1 t, h2]

end Bracket

/-! ### The decomposition -/

section Decomposition

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Step for [kallenberg2021], Corollary 20.16, construction: for a purely discontinuous, regular
local martingale `M` there are predictable times with disjoint graphs, of union `S`, such that
`Mq = 1_{Sᶜ} · M` and `Ma = 1_S · M` are the two parts of `M`. By `ae_pathJump_predictableIntegral`,
their jumps are those of `M` outside `S` and in `S`. -/
theorem exists_isMartingaleJumpDecomposition_timeGraph (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hd : IsPurelyDiscontinuousSemimartingale 𝓕 P M) :
    ∃ (Mq Ma : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → WithTop ℝ≥0), (∀ n, IsPredictableTime 𝓕 P (τ n)) ∧
      Pairwise (Function.onFun Disjoint fun n ↦ timeGraph (τ n)) ∧ IsMartingaleJumpDecomposition 𝓕 P M Mq Ma ∧
        IsPredictableIntegral 𝓕 P M (fun t ω ↦ (⋃ n, timeGraph (τ n))ᶜ.indicator (fun _ ↦ (1 : ℝ)) (t, ω)) Mq ∧
          IsPredictableIntegral 𝓕 P M (fun t ω ↦ (⋃ n, timeGraph (τ n)).indicator (fun _ ↦ (1 : ℝ)) (t, ω)) Ma := by
  have hMs := (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 M hM hcad
  obtain ⟨Q, hQ, -, hjump⟩ := exists_isIncreasingProcess_isOptionalCovariation h𝓕 hMs
  obtain ⟨hξ, hmass⟩ := isTimeRandomMeasure_pathMeasure_and_massProcess.1 Q hQ
  have hadapted : Adapted 𝓕 (massProcess fun ω ↦ pathMeasure fun t ↦ Q t ω) := by
    rw [hmass]
    exact hQ.adapted
  obtain ⟨ξc, ξq, ξa, hdec, -⟩ := exists_isJumpDecomposition h𝓕 hξ hadapted
  obtain ⟨τ, hτ, hdisj, hcarry⟩ := exists_isPredictableTime_accessible_part h𝓕 hξ hadapted hdec
  let S : Set (ℝ≥0 × Ω) := ⋃ n, timeGraph (τ n)
  have hS : MeasurableSet[𝓕.predictable] S := MeasurableSet.iUnion fun n ↦ measurableSet_predictable_timeGraph h𝓕 (hτ n)
  obtain ⟨⟨Ma, hMa⟩, -, haS⟩ := exists_isPredictableIntegral_and_unique h𝓕 hMs (isLocallyBoundedPredictable_indicator hS)
  obtain ⟨⟨Mq, hMq⟩, -, hqS⟩ := exists_isPredictableIntegral_and_unique h𝓕 hMs (isLocallyBoundedPredictable_indicator hS.compl)
  obtain ⟨has, ha0⟩ := haS Ma hMa
  obtain ⟨hqs, hq0⟩ := hqS Mq hMq
  have hreg {Y : ℝ≥0 → Ω → ℝ} (hY : IsSemimartingale 𝓕 P Y) : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω := by
    obtain ⟨N, A, hN⟩ := hY
    filter_upwards [hN.isCadlag_martingale, hN.isCadlag_variation, hN.indistinguishable] with ω h1 h2 h3
    rw [show (fun t ↦ Y t ω) = (fun t ↦ N t ω) + fun t ↦ A t ω from funext h3]
    exact h1.add h2
  have hsum : Indistinguishable P (fun t ω ↦ 1 * Mq t ω + 1 * Ma t ω) fun t ω ↦ M t ω - M 0 ω := by
    have h1 := (isPredictableIntegral_linear h𝓕 hMq hMa hMa 1 1).1
    have h2 : (fun (t : ℝ≥0) (ω : Ω) ↦ 1 * Sᶜ.indicator (fun _ ↦ (1 : ℝ)) (t, ω) + 1 * S.indicator (fun _ ↦ (1 : ℝ)) (t, ω)) =
        fun _ _ ↦ 1 := by
      funext t ω
      by_cases h : (t, ω) ∈ S <;> simp [h]
    rw [h2] at h1
    exact (exists_isPredictableIntegral_and_unique h𝓕 hMs h1.1).2.1 _ _ h1 (isPredictableIntegral_one h𝓕 hMs)
  refine ⟨Mq, Ma, τ, hτ, hdisj, ?_, hMq, hMa⟩
  exact
    { indistinguishable := by
        filter_upwards [hsum] with ω h t
        have h1 := h t
        linarith
      isLocalMartingale_left := isLocalMartingale_predictableIntegral h𝓕 hM hMq
      isLocalMartingale_right := isLocalMartingale_predictableIntegral h𝓕 hM hMa
      isCadlag_left := hreg hqs
      isCadlag_right := hreg has
      zero_left := hq0
      zero_right := ha0
      isPurelyDiscontinuous_left := isPurelyDiscontinuousSemimartingale_of_isPredictableIntegral h𝓕 hd hMq
      isPurelyDiscontinuous_right := isPurelyDiscontinuousSemimartingale_of_isPredictableIntegral h𝓕 hd hMa
      isQuasiLeftContinuous := fun σ hσ ↦ by
        filter_upwards [ae_pathJump_predictableIntegral h𝓕 hMq, hjump, hdec.ae_eq, hdec.diffuse, hdec.isQuasiLeftContinuousMeasure σ hσ,
          hcarry] with ω h1 h2 h3 h4 h5 h6 t ht
        rw [h1 t]
        by_cases h : (t, ω) ∈ S
        · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 h), zero_mul]
        · have h7 : ξa ω {t} = 0 := measure_mono_null (Set.singleton_subset_iff.2 h) h6
          have h8 : ENNReal.ofReal (pathJump (fun s ↦ M s ω) t ^ 2) = 0 := by
            rw [← h2 t, h3, Measure.add_apply, Measure.add_apply, h4 t, h5 t ht, h7, add_zero, add_zero]
          rw [pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (ENNReal.ofReal_eq_zero.1 h8) (sq_nonneg _)), mul_zero]
      hasAccessibleJumps := fun σ hσ ↦ by
        have h1 : ∀ᵐ ω ∂P, ∀ n, ¬ (τ n ω = σ ω ∧ σ ω < ⊤) := ae_all_iff.2 fun n ↦ by
          simpa only [ae_iff, not_not] using hσ.measure_eq_zero (τ n) (hτ n)
        filter_upwards [ae_pathJump_predictableIntegral h𝓕 hMa, h1] with ω h2 h3 t ht
        rw [h2 t, Set.indicator_of_notMem, zero_mul]
        intro h
        obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
        have hn' : τ n ω = t := hn
        exact h3 n ⟨hn'.trans ht.symm, ht ▸ WithTop.coe_lt_top t⟩ }

/-- Step for [kallenberg2021], Corollary 20.16 (i), uniqueness: the two parts of `M` are almost
surely unique. The process `M` need not be adapted. -/
theorem IsMartingaleJumpDecomposition.unique (h𝓕 : 𝓕.IsCompleteFor P) {M Mq Ma Nq Na : ℝ≥0 → Ω → ℝ}
    (h : IsMartingaleJumpDecomposition 𝓕 P M Mq Ma) (h' : IsMartingaleJumpDecomposition 𝓕 P M Nq Na) :
    Indistinguishable P Mq Nq ∧ Indistinguishable P Ma Na := by
  have hLa : ∀ᵐ ω ∂P, ∀ t, Mq t ω - Nq t ω = Na t ω - Ma t ω := by
    filter_upwards [h.indistinguishable, h'.indistinguishable] with ω h1 h2 t
    have h3 := h1 t
    have h4 := h2 t
    linarith
  have hzero : Indistinguishable P (fun t ω ↦ Mq t ω - Nq t ω) fun _ _ ↦ 0 := by
    refine indistinguishable_zero_of_isQuasiLeftContinuous_of_hasAccessibleJumps h𝓕 ?_ ?_ ?_ ?_ (fun σ hσ ↦ ?_) fun σ hσ ↦ ?_
    · exact IsLocalMartingale.sub h𝓕 h.isLocalMartingale_left h'.isLocalMartingale_left
        (h.isCadlag_left.mono fun ω h ↦ h.isRightContinuous) (h'.isCadlag_left.mono fun ω h ↦ h.isRightContinuous)
    · filter_upwards [h.isCadlag_left, h'.isCadlag_left] with ω h1 h2 using h1.fun_sub h2
    · filter_upwards [h.zero_left, h'.zero_left] with ω h1 h2
      rw [h1, h2, sub_self]
    · refine IsPurelyDiscontinuousSemimartingale.congr h𝓕
        (isPurelyDiscontinuousSemimartingale_linear h𝓕 h.isPurelyDiscontinuous_left h'.isPurelyDiscontinuous_left 1 (-1)) ?_
      exact .of_forall fun ω t ↦ by ring
    · filter_upwards [h.isQuasiLeftContinuous σ hσ, h'.isQuasiLeftContinuous σ hσ, h.isCadlag_left, h'.isCadlag_left] with ω h1 h2 h3 h4 t ht
      rw [pathJump_sub_of_isCadlag h3 h4, h1 t ht, h2 t ht, sub_zero]
    · filter_upwards [h.hasAccessibleJumps σ hσ, h'.hasAccessibleJumps σ hσ, h.isCadlag_right, h'.isCadlag_right, hLa]
        with ω h1 h2 h3 h4 h5 t ht
      rw [funext h5, pathJump_sub_of_isCadlag h4 h3, h1 t ht, h2 t ht, sub_zero]
  constructor
  · filter_upwards [hzero] with ω h1 t using sub_eq_zero.1 (h1 t)
  · filter_upwards [hzero, hLa] with ω h1 h2 t
    exact (sub_eq_zero.1 ((h2 t).symm.trans (h1 t))).symm

/-- [kallenberg2021], Corollary 20.16 (i) (Yoeurp): a purely discontinuous, regular local martingale
`M` is almost surely a sum `M_0 + Mq + Ma` of purely discontinuous local martingales, where `Mq` is
quasi-left-continuous and `Ma` has accessible jumps, both `0` at time `0`. The two processes are
almost surely unique. -/
theorem exists_isMartingaleJumpDecomposition_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hd : IsPurelyDiscontinuousSemimartingale 𝓕 P M) :
    (∃ Mq Ma : ℝ≥0 → Ω → ℝ, IsMartingaleJumpDecomposition 𝓕 P M Mq Ma) ∧
      ∀ Mq Ma Nq Na : ℝ≥0 → Ω → ℝ, IsMartingaleJumpDecomposition 𝓕 P M Mq Ma → IsMartingaleJumpDecomposition 𝓕 P M Nq Na →
        Indistinguishable P Mq Nq ∧ Indistinguishable P Ma Na := by
  obtain ⟨Mq, Ma, -, -, -, h, -⟩ := exists_isMartingaleJumpDecomposition_timeGraph h𝓕 hM hcad hd
  exact ⟨⟨Mq, Ma, h⟩, fun _ _ _ _ h1 h2 ↦ IsMartingaleJumpDecomposition.unique h𝓕 h1 h2⟩

/-- Check of `IsMartingaleJumpDecomposition`: for a purely discontinuous, regular local martingale
`M`, the accessible part is `0` iff `M` is quasi-left-continuous, and the quasi-left-continuous part
is `0` iff `M` has accessible jumps. -/
theorem isMartingaleJumpDecomposition_zero_right_iff_and_zero_left_iff (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hd : IsPurelyDiscontinuousSemimartingale 𝓕 P M) :
    (IsMartingaleJumpDecomposition 𝓕 P M (fun t ω ↦ M t ω - M 0 ω) (fun _ _ ↦ 0) ↔ IsQuasiLeftContinuous 𝓕 P M) ∧
      (IsMartingaleJumpDecomposition 𝓕 P M (fun _ _ ↦ 0) (fun t ω ↦ M t ω - M 0 ω) ↔ HasAccessibleJumps 𝓕 P M) := by
  have hz : IsLocalMartingale 𝓕 P fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) := isLocalMartingale_examples.2 (fun _ ↦ 0) measurable_const
  have hzc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) t ω := .of_forall fun _ ↦ IsCadlag.const
  have hz0 : ∀ᵐ ω ∂P, (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) 0 ω = 0 := .of_forall fun _ ↦ rfl
  have hzd : IsPurelyDiscontinuousSemimartingale 𝓕 P fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) :=
    isPurelyDiscontinuousSemimartingale_of_hasLocallyFiniteVariation (fun _ ↦ measurable_const) hzc
      (.of_forall fun _ ↦ locallyBoundedVariationOn_of_monotone monotone_const)
  have hzq : IsQuasiLeftContinuous 𝓕 P fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) := fun _ _ ↦ .of_forall fun _ t _ ↦ pathJump_const 0 t
  have hza : HasAccessibleJumps 𝓕 P fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) := fun _ _ ↦ .of_forall fun _ t _ ↦ pathJump_const 0 t
  have hL : IsLocalMartingale 𝓕 P fun t ω ↦ M t ω - M 0 ω := IsLocalMartingale.sub_initial hM
  have hLc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω - M 0 ω := hcad.mono fun ω h ↦ h.fun_sub IsCadlag.const
  have hL0 : ∀ᵐ ω ∂P, M 0 ω - M 0 ω = 0 := .of_forall fun _ ↦ sub_self _
  have hLd := isPurelyDiscontinuousSemimartingale_sub_initial h𝓕 hd
  have hjump : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ M s ω - M 0 ω) t = pathJump (fun s ↦ M s ω) t :=
    hcad.mono fun ω h t ↦ pathJump_sub_const_of_isCadlag h _ t
  refine ⟨⟨fun h σ hσ ↦ ?_, fun h ↦ ⟨.of_forall fun ω t ↦ by ring, hL, hz, hLc, hzc, hL0, hz0, hLd, hzd, fun σ hσ ↦ ?_, hza⟩⟩,
    ⟨fun h σ hσ ↦ ?_, fun h ↦ ⟨.of_forall fun ω t ↦ by ring, hz, hL, hzc, hLc, hz0, hL0, hzd, hLd, hzq, fun σ hσ ↦ ?_⟩⟩⟩
  · filter_upwards [h.isQuasiLeftContinuous σ hσ, hjump] with ω h1 h2 t ht using (h2 t).symm.trans (h1 t ht)
  · filter_upwards [h σ hσ, hjump] with ω h1 h2 t ht using (h2 t).trans (h1 t ht)
  · filter_upwards [h.hasAccessibleJumps σ hσ, hjump] with ω h1 h2 t ht using (h2 t).symm.trans (h1 t ht)
  · filter_upwards [h σ hσ, hjump] with ω h1 h2 t ht using (h2 t).trans (h1 t ht)

/-- [kallenberg2021], Corollary 20.16 (ii): the jump times of `Ma` are almost surely contained in
the union of the graphs of countably many predictable times. These graphs are pairwise disjoint, for
every `ω`. A time equal to `⊤` has an empty graph. -/
theorem exists_isPredictableTime_mem_timeGraph_of_isMartingaleJumpDecomposition (h𝓕 : 𝓕.IsCompleteFor P) {M Mq Ma : ℝ≥0 → Ω → ℝ}
    (h : IsMartingaleJumpDecomposition 𝓕 P M Mq Ma) :
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsPredictableTime 𝓕 P (τ n)) ∧
      Pairwise (Function.onFun Disjoint fun n ↦ timeGraph (τ n)) ∧
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, pathJump (fun s ↦ Ma s ω) t ≠ 0 → (t, ω) ∈ ⋃ n, timeGraph (τ n) := by
  -- `M` need not be adapted: work with `L = Mq + Ma`
  let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ Mq t ω + Ma t ω
  have hL : IsLocalMartingale 𝓕 P L := IsLocalMartingale.add h𝓕 h.isLocalMartingale_left h.isLocalMartingale_right
    (h.isCadlag_left.mono fun ω h ↦ h.isRightContinuous) (h.isCadlag_right.mono fun ω h ↦ h.isRightContinuous)
  have hLc : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω := by
    filter_upwards [h.isCadlag_left, h.isCadlag_right] with ω h1 h2 using h1.fun_add h2
  have hLd : IsPurelyDiscontinuousSemimartingale 𝓕 P L := by
    simpa only [one_mul] using
      isPurelyDiscontinuousSemimartingale_linear h𝓕 h.isPurelyDiscontinuous_left h.isPurelyDiscontinuous_right 1 1
  have hdec : IsMartingaleJumpDecomposition 𝓕 P L Mq Ma :=
    { h with
      indistinguishable := by
        filter_upwards [h.zero_left, h.zero_right] with ω h1 h2 t
        simp only [L, h1, h2]
        ring }
  obtain ⟨Nq, Na, τ, hτ, hdisj, hN, -, hNa⟩ := exists_isMartingaleJumpDecomposition_timeGraph h𝓕 hL hLc hLd
  refine ⟨τ, hτ, hdisj, ?_⟩
  filter_upwards [(IsMartingaleJumpDecomposition.unique h𝓕 hdec hN).2, ae_pathJump_predictableIntegral h𝓕 hNa] with ω h1 h2 t ht
  by_contra hcon
  refine ht ?_
  rw [funext h1, h2 t, Set.indicator_of_notMem hcon, zero_mul]

end Decomposition

end Kallenberg.Internal.Semimartingales
