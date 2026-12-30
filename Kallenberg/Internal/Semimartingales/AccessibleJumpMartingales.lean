/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.IntegralFoundations
public import Kallenberg.Internal.Semimartingales.PureJumpSeries
public import Kallenberg.Internal.Semimartingales.PredictableTimeJumps

/-! # Accessible jump-type martingales and conditional means of jumps

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.JumpDecomposition`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-! ### Variation measurability -/

private lemma measurable_eVariationOn_univ {Y : ℝ≥0 → Ω → ℝ}
    (hYad : Adapted 𝓕 Y) (hYrc : ∀ ω, IsRightContinuous fun t ↦ Y t ω) :
    Measurable fun ω => eVariationOn (fun t ↦ Y t ω) Set.univ := by
  have heq : (fun ω => eVariationOn (fun t ↦ Y t ω) Set.univ) =
      fun ω => ⨆ n : ℕ, eVariationOn (fun t ↦ Y t ω) (Set.Icc 0 (n : ℝ≥0)) := by
    funext ω
    rw [eVariationOn_univ_eq_iSup_Icc_natCast]
  rw [heq]
  refine Measurable.iSup fun n => ?_
  exact Measurable.mono
    (Kallenberg.Internal.StochasticCalculus.measurable_eVariationOn_Icc hYad hYrc (n : ℝ≥0))
    (𝓕.le (n : ℝ≥0)) le_rfl

private lemma measurableSet_strictPast_le_time (𝓕 : Filtration ℝ≥0 m)
    (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) :
    MeasurableSet[𝓕.strictPast τ] {ω | τ ω ≤ (t : WithTop ℝ≥0)} := by
  have hlt : MeasurableSet[𝓕.strictPast τ] {ω | (t : WithTop ℝ≥0) < τ ω} := by
    have hgen : MeasurableSet[MeasurableSpace.generateFrom
        {B | ∃ (s : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 s] A ∧
          B = A ∩ {ω | (s : WithTop ℝ≥0) < τ ω}}] {ω | (t : WithTop ℝ≥0) < τ ω} :=
      MeasurableSpace.measurableSet_generateFrom ⟨t, Set.univ, MeasurableSet.univ, by simp⟩
    exact (MeasurableSpace.le_def.mp le_sup_right) _ hgen
  have hEq : {ω | τ ω ≤ (t : WithTop ℝ≥0)} = {ω | (t : WithTop ℝ≥0) < τ ω}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  rw [hEq]
  exact hlt.compl

private lemma abs_pathJump_le_totalVariation_ae {Y : ℝ≥0 → Ω → ℝ}
    (hYlbv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ Y t ω) Set.univ)
    (hYcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω)
    (hVfin : ∀ᵐ ω ∂P, eVariationOn (fun t ↦ Y t ω) Set.univ ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      |pathJump (fun s ↦ Y s ω) t| ≤ (eVariationOn (fun t ↦ Y t ω) Set.univ).toReal := by
  filter_upwards [hYlbv, hYcad, hVfin] with ω hlbv hcad hfin
  intro t
  let v : ℝ≥0 → ℝ := fun r => pathVariation (fun s => Y s ω) r
  have hv_mono : Monotone v := Kallenberg.Internal.StochasticCalculus.monotone_pathVariation hlbv
  have hv_le : v t ≤ (eVariationOn (fun t ↦ Y t ω) Set.univ).toReal := by
    dsimp [v, pathVariation]
    exact ENNReal.toReal_mono hfin (eVariationOn.mono _ (by intro y _; exact Set.mem_univ y))
  rw [← pathJump_pathVariation hlbv hcad t]
  by_cases ht0 : t = 0
  · subst t; rw [Kallenberg.Internal.Compensator.pathJump_zero]; exact ENNReal.toReal_nonneg
  · have ht : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht0)
    have hleft_nonneg : 0 ≤ Function.leftLim v t := by
      have h := hv_mono.le_leftLim (x := 0) (y := t) ht
      simpa [v, Kallenberg.Internal.StochasticCalculus.pathVariation_zero] using h
    have hdiff : pathJump v t = v t - Function.leftLim v t := rfl
    rw [hdiff]
    linarith

private lemma stoppedValue_of_lt_top {X : ℝ≥0 → Ω → ℝ} {s : Ω → WithTop ℝ≥0} {ω : Ω}
    (h : s ω < ⊤) : stoppedValue X s ω = X ((s ω).untopD 0) ω := by
  cases hs : s ω with
  | top => exact absurd hs (ne_of_lt h)
  | coe t =>
    simp only [stoppedValue, hs]
    rfl

private lemma aestronglyMeasurable_leftLimProcess_predictableTime
    {Y : ℝ≥0 → Ω → ℝ} (hYad : Adapted 𝓕 Y)
    (hYrc : ∀ ω, IsRightContinuous fun t ↦ Y t ω)
    (hYcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsPredictableTime 𝓕 P ρ) (hρfin : ∀ ω, ρ ω < ⊤) :
    AEStronglyMeasurable (fun ω => leftLimProcess Y ((ρ ω).untopD 0) ω) P := by
  classical
  obtain ⟨σ, hσann⟩ := hρ
  let ρR : Ω → ℝ≥0 := fun ω => (ρ ω).untopD 0
  have hmeas_stopped : ∀ j, AEStronglyMeasurable (stoppedValue Y (σ j)) P := by
    intro j
    have hst := hσann.isStoppingTime j
    have hm : Measurable[hst.ambientSpace] (stoppedValue Y (σ j)) :=
      Kallenberg.Internal.StochasticCalculus.measurable_stoppedValue_ambientSpace_of_isRightContinuous
        hYad.stronglyAdapted hYrc hst
    have hle : hst.ambientSpace ≤ m := fun A hA => hA.1
    exact (Measurable.mono hm hle le_rfl).aestronglyMeasurable
  have hρ_coe : ∀ ω, ρ ω = ((ρR ω : ℝ≥0) : WithTop ℝ≥0) := by
    intro ω
    have hlt := hρfin ω
    cases hv : ρ ω with
    | top => exact absurd hv (ne_of_lt hlt)
    | coe t =>
      dsimp [ρR]
      rw [hv, WithTop.untopD_coe]
  have hσle_all : ∀ᵐ ω ∂P, ∀ n, σ n ω ≤ ρ ω := by
    filter_upwards [hσann.mono, hσann.tendsto] with ω hmono htend n
    refine ge_of_tendsto htend ?_
    exact (Filter.eventually_ge_atTop n).mono fun j hj => hmono hj
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun m => stoppedValue Y (σ m) ω) atTop
      (𝓝 (leftLimProcess Y (ρR ω) ω)) := by
    filter_upwards [hYcad, hσann.tendsto, hσann.lt, hσle_all, Filter.Eventually.of_forall hρ_coe]
      with ω hcadω htend hlt hle hρeq
    by_cases hpos : 0 < ρR ω
    · have hρ_ne_top : ρ ω ≠ ⊤ := ne_of_lt (hρfin ω)
      have hpos_top : (0 : WithTop ℝ≥0) < ρ ω := by
        rw [hρeq]
        exact WithTop.coe_lt_coe.mpr hpos
      have hσt : Tendsto (fun m => σ m ω) atTop (𝓝[<] ρ ω) :=
        tendsto_nhdsWithin_iff.mpr ⟨htend, Eventually.of_forall (hlt hpos_top)⟩
      have hσt_nhds : Tendsto (fun m => σ m ω) atTop (𝓝 (ρ ω)) :=
        hσt.mono_right nhdsWithin_le_nhds
      have hcomp := (WithTop.tendsto_untopD (0 : ℝ≥0) hρ_ne_top).comp hσt_nhds
      have hcomp' : Tendsto (fun m => (σ m ω).untopD 0) atTop (𝓝 (ρR ω)) := by
        change Tendsto (fun m => (σ m ω).untopD 0) atTop (𝓝 ((ρ ω).untopD 0))
        exact hcomp
      have hcomp_lt : Tendsto (fun m => (σ m ω).untopD 0) atTop (𝓝[<] (ρR ω)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨hcomp', Eventually.of_forall fun m => ?_⟩
        have hσlt : σ m ω < ρ ω := hlt hpos_top m
        have hσlt_top : σ m ω < ⊤ := lt_of_lt_of_le hσlt (le_of_lt (hρfin ω))
        have hσne_top : σ m ω ≠ ⊤ := ne_of_lt hσlt_top
        have hσ_coe : σ m ω = (((σ m ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) := by
          cases hv : σ m ω with
          | top => exact absurd hv hσne_top
          | coe t => rfl
        change (σ m ω).untopD 0 < ρR ω
        rw [← WithTop.coe_lt_coe, ← hσ_coe]
        rw [← hρeq]
        exact hσlt
      have hlimY := (hcadω.tendsto_nhdsLT_leftLim (ρR ω)).comp hcomp_lt
      have hstopped_eq : ∀ m, stoppedValue Y (σ m) ω = Y ((σ m ω).untopD 0) ω := by
        intro m
        have hfin : σ m ω < ⊤ := by
          have hleσ : σ m ω ≤ ρ ω := hle m
          exact lt_of_le_of_lt hleσ (hρfin ω)
        exact stoppedValue_of_lt_top hfin
      exact hlimY.congr fun m => (hstopped_eq m).symm
    · have hρR0 : ρR ω = 0 := le_antisymm (le_of_not_gt hpos) zero_le
      have hσ0 : ∀ m, σ m ω = 0 := by
        intro m
        have hleρ : σ m ω ≤ ρ ω := hle m
        rw [hρeq, hρR0] at hleρ
        exact le_antisymm hleρ zero_le
      have hleft : leftLimProcess Y (ρR ω) ω = Y 0 ω := by
        rw [hρR0]
        exact (tendsto_leftLimProcess_and_eq_add_pathJump (X := Y) (ω := ω) hcadω).2.1
      rw [hleft]
      have hconst : (fun m => stoppedValue Y (σ m) ω) = fun _ => Y 0 ω := by
        funext m
        have hfin : σ m ω < ⊤ := by rw [hσ0 m]; exact WithTop.coe_lt_top 0
        rw [stoppedValue_of_lt_top hfin, hσ0 m]
        rfl
      rw [hconst]
      exact tendsto_const_nhds
  exact aestronglyMeasurable_of_tendsto_ae atTop hmeas_stopped hlim

private lemma measurable_stoppedValue_coe {Y : ℝ≥0 → Ω → ℝ} (hYad : Adapted 𝓕 Y)
    (hYrc : ∀ ω, IsRightContinuous fun t ↦ Y t ω)
    {s : Ω → ℝ≥0} (hst : IsStoppingTime 𝓕 (fun ω => (s ω : WithTop ℝ≥0))) :
    Measurable fun ω => Y (s ω) ω := by
  have hm : Measurable[hst.ambientSpace] (stoppedValue Y (fun ω => (s ω : WithTop ℝ≥0))) :=
    Kallenberg.Internal.StochasticCalculus.measurable_stoppedValue_ambientSpace_of_isRightContinuous
      hYad.stronglyAdapted hYrc hst
  have hm' : Measurable (stoppedValue Y (fun ω => (s ω : WithTop ℝ≥0))) :=
    Measurable.mono hm (fun A hA => hA.1) le_rfl
  have hfun : stoppedValue Y (fun ω => (s ω : WithTop ℝ≥0)) = fun ω => Y (s ω) ω := by
    funext ω
    simp only [stoppedValue]
    rfl
  rwa [hfun] at hm'

private lemma martingale_of_condExp_pathJump_eq_zero
    [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {Y : ℝ≥0 → Ω → ℝ} (hYad : Adapted 𝓕 Y)
    (hYrc : ∀ ω, IsRightContinuous fun t ↦ Y t ω)
    (hYcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω)
    (hYvar : ∫⁻ ω, eVariationOn (fun t ↦ Y t ω) Set.univ ∂P < ∞)
    (hYjump : Indistinguishable P Y fun t ω ↦ Y 0 ω + finiteVariationJumpPart Y t ω)
    (hYacc : HasAccessibleJumps 𝓕 P Y)
    (hYint : ∀ t, Integrable (Y t) P)
    (hdom : ∃ B : Ω → ℝ, Integrable B P ∧ 0 ≤ᵐ[P] B ∧ ∀ᵐ ω ∂P, ∀ t, |Y t ω| ≤ B ω)
    (hcond : ∀ τ : Ω → ℝ≥0, IsPredictableTime 𝓕 P (fun ω ↦ (τ ω : WithTop ℝ≥0)) →
      P[fun ω ↦ pathJump (fun s ↦ Y s ω) (τ ω) |
        𝓕.strictPast fun ω ↦ (τ ω : WithTop ℝ≥0)] =ᵐ[P] 0) :
    Martingale Y 𝓕 P := by
  classical
  let V : Ω → ℝ≥0∞ := fun ω => eVariationOn (fun t ↦ Y t ω) Set.univ
  have hVmeas : Measurable V := measurable_eVariationOn_univ hYad hYrc
  have hVfin : ∀ᵐ ω ∂P, V ω < ∞ := ae_lt_top hVmeas hYvar.ne
  have hVfin_ne : ∀ᵐ ω ∂P, V ω ≠ ∞ := hVfin.mono fun ω hω => ne_of_lt hω
  let Vt : Ω → ℝ := fun ω => (V ω).toReal
  have hVt_int : Integrable Vt P :=
    integrable_toReal_of_lintegral_ne_top hVmeas.aemeasurable hYvar.ne
  have hVt_nonneg : ∀ ω, 0 ≤ Vt ω := fun ω => ENNReal.toReal_nonneg
  have hYlbv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ Y t ω) Set.univ := by
    filter_upwards [hVfin_ne] with ω hfin a b _ _
    exact ne_top_of_le_ne_top hfin (eVariationOn.mono _ (by intro y _; exact Set.mem_univ y))
  have hv_le : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, pathVariation (fun s ↦ Y s ω) t ≤ Vt ω := by
    intro t
    filter_upwards [hVfin_ne] with ω hfin
    exact ENNReal.toReal_mono hfin (eVariationOn.mono _ (by intro y _; exact Set.mem_univ y))
  have h_abs_jump_le : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      |pathJump (fun s ↦ Y s ω) t| ≤ Vt ω := by
    filter_upwards [abs_pathJump_le_totalVariation_ae hYlbv hYcad hVfin_ne] with ω hω
    exact hω
  let v : ℝ≥0 → Ω → ℝ := fun t ω => pathVariation (fun s ↦ Y s ω) t
  have hv_ad : Adapted 𝓕 v := Kallenberg.Internal.StochasticCalculus.adapted_pathVariation hYad hYrc
  have hv_rc_ae : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ v t ω := by
    filter_upwards [hYlbv] with ω hlbv
    exact Kallenberg.Internal.StochasticCalculus.isRightContinuous_pathVariation hlbv (hYrc ω)
  have hv0 : ∀ ω, v 0 ω = 0 := fun ω => Kallenberg.Internal.StochasticCalculus.pathVariation_zero _
  have hv_mono_ae : ∀ᵐ ω ∂P, Monotone fun t ↦ v t ω := by
    filter_upwards [hYlbv] with ω hlbv
    exact Kallenberg.Internal.StochasticCalculus.monotone_pathVariation hlbv
  obtain ⟨A, hAinc, hvA⟩ :=
    (Kallenberg.Internal.Compensator.exists_isRightContinuous_indistinguishable h𝓕 hv_ad hv_rc_ae).2
      (by filter_upwards [hv_mono_ae] with ω hω; exact ⟨hv0 ω, hω⟩)
  let ξ : Ω → Measure ℝ≥0 := fun ω => pathMeasure (fun t => A t ω)
  have hξ_info :=
    (Kallenberg.Internal.Compensator.isTimeRandomMeasure_pathMeasure_and_massProcess (𝓕 := 𝓕)).1 A hAinc
  have hξ_trm : IsTimeRandomMeasure ξ := hξ_info.1
  have hmass : massProcess ξ = A := hξ_info.2
  have hξ_ad : Adapted 𝓕 (massProcess ξ) := by rw [hmass]; exact hAinc.adapted
  have hξ_eq_var : ∀ᵐ ω ∂P, ξ ω = pathVariationMeasure (fun t ↦ Y t ω) := by
    filter_upwards [hvA] with ω hω
    have hfun : (fun t => A t ω) = fun t => pathVariation (fun s => Y s ω) t :=
      funext fun t => (hω t).symm
    simp only [ξ, pathVariationMeasure, hfun]
  have hξ_atomic : ∀ᵐ ω ∂P, (ξ ω).IsPurelyAtomic := by
    filter_upwards [hYlbv, hYcad, hYjump, hξ_eq_var] with ω hlbv hcad hYω hξω
    rw [hξω]
    have hrcω : IsRightContinuous fun t => Y t ω := hcad.isRightContinuous
    refine isPurelyAtomic_pathVariationMeasure_of_eq_add_jumpPart hlbv hrcω ?_
    intro t
    exact hYω t
  have hv_acc : HasAccessibleJumps 𝓕 P v := by
    intro θ hθ
    filter_upwards [hYacc θ hθ, hYlbv, hYcad] with ω hθω hlbv hcad
    intro t ht
    have hjump := hθω t ht
    have hvjump : pathJump (fun r => pathVariation (fun s => Y s ω) r) t =
        |pathJump (fun s => Y s ω) t| :=
      pathJump_pathVariation hlbv hcad t
    dsimp [v]
    rw [hvjump, hjump, abs_zero]
  have hA_acc : HasAccessibleJumps 𝓕 P A := by
    intro θ hθ
    filter_upwards [hv_acc θ hθ, hvA] with ω hθω hω
    intro t ht
    have hfun : (fun r => A r ω) = fun r => v r ω := funext fun r => (hω r).symm
    have hAj : pathJump (fun r => A r ω) t = pathJump (fun r => v r ω) t := by
      rw [pathJump, pathJump, hfun, hω t]
    rw [hAj]
    exact hθω t ht
  have hξ_acc : IsAccessibleMeasure 𝓕 P ξ := by
    rw [(Kallenberg.Internal.Compensator.isQuasiLeftContinuousMeasure_iff hξ_trm).2]
    refine ⟨hξ_atomic, ?_⟩
    rw [hmass]
    exact hA_acc
  have hdec : IsJumpDecomposition 𝓕 P ξ (fun _ => 0) (fun _ => 0) ξ := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · filter_upwards with ω; simp
    · filter_upwards with ω t; simp
    · filter_upwards [hξ_atomic] with ω hω; simpa using hω
    · intro θ hθ; filter_upwards with ω t ht; simp
    · exact hξ_acc
  obtain ⟨θ, hθpred, hθdisj, hθcarrier⟩ :=
    Kallenberg.Internal.Compensator.exists_isPredictableTime_accessible_part h𝓕 hξ_trm hξ_ad hdec
  have hcover_ae : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      pathJump (fun r ↦ Y r ω) s ≠ 0 → ∃ n, θ n ω = (s : WithTop ℝ≥0) := by
    filter_upwards [hYlbv, hYcad, hθcarrier, hξ_eq_var] with ω hlbv hcad hcarrier hξω
    intro s hsne
    by_contra hnone
    have hnone' : ∀ n, θ n ω ≠ (s : WithTop ℝ≥0) := by
      intro n hn; exact hnone ⟨n, hn⟩
    have hnotmem : s ∈ {t : ℝ≥0 | (t, ω) ∉ ⋃ n, timeGraph (θ n)} := by
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      rintro ⟨n, hn⟩
      exact hnone' n hn
    have hsingle_le : pathVariationMeasure (fun t ↦ Y t ω) {s} ≤
        ξ ω {t : ℝ≥0 | (t, ω) ∉ ⋃ n, timeGraph (θ n)} := by
      rw [hξω]
      refine measure_mono ?_
      intro t ht
      have hts : t = s := ht
      rw [hts]
      exact hnotmem
    have hzero : pathVariationMeasure (fun t ↦ Y t ω) {s} = 0 :=
      le_antisymm (hsingle_le.trans_eq hcarrier) zero_le
    have hpos : pathVariationMeasure (fun t ↦ Y t ω) {s} ≠ 0 := by
      rw [pathVariationMeasure_singleton_eq_ofReal_abs_pathJump hlbv hcad.isRightContinuous hcad s]
      exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr hsne)).ne'
    exact hpos hzero
  let rho : ℕ → ℕ → Ω → WithTop ℝ≥0 := fun k n ω =>
    min (((k : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0)
      (if θ n ω ≤ (k : WithTop ℝ≥0) then θ n ω else ⊤)
  let rhoR : ℕ → ℕ → Ω → ℝ≥0 := fun k n ω => (rho k n ω).untopD 0
  have hρfin : ∀ k n ω, rho k n ω < ⊤ := by
    intro k n ω
    exact lt_of_le_of_lt (min_le_left _ _) (WithTop.coe_lt_top (((k : ℝ≥0) + 1 : ℝ≥0)))
  have hρpred : ∀ k n, IsPredictableTime 𝓕 P (rho k n) := by
    intro k n
    have hAmeas : MeasurableSet[𝓕.strictPast (θ n)] {ω | θ n ω ≤ (k : WithTop ℝ≥0)} :=
      measurableSet_strictPast_le_time 𝓕 (θ n) (k : ℝ≥0)
    have hrest : IsPredictableTime 𝓕 P
        (restrictTime (θ n) {ω | θ n ω ≤ (k : WithTop ℝ≥0)}) :=
      Kallenberg.Internal.Compensator.isPredictableTime_restrictTime h𝓕 (hθpred n) hAmeas
    have hconst : IsPredictableTime 𝓕 P (fun _ : Ω => (((k : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0)) :=
      Kallenberg.Internal.Compensator.isPredictableTime_const 𝓕 P (((k : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0)
    have hmin := (Kallenberg.Internal.Compensator.isPredictableTime_min h𝓕 hrest hconst).1
    have hrho_eq_restrict : rho k n = fun ω =>
        min (((k : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0)
          (restrictTime (θ n) {ω | θ n ω ≤ (k : WithTop ℝ≥0)} ω) := by
      funext ω
      by_cases h : θ n ω ≤ (k : WithTop ℝ≥0)
      · simp [rho, restrictTime, h]
      · simp [rho, restrictTime, h]
    rw [hrho_eq_restrict]
    simpa [min_comm] using hmin
  have hρcoe : ∀ k n, (fun ω => ((rhoR k n ω : ℝ≥0) : WithTop ℝ≥0)) = rho k n := by
    intro k n
    funext ω
    have hfin := hρfin k n ω
    cases hv : rho k n ω with
    | top => exact absurd hv (ne_of_lt hfin)
    | coe t =>
      dsimp [rhoR]
      rw [hv, WithTop.untopD_coe]
  have hρR_pred : ∀ k n, IsPredictableTime 𝓕 P (fun ω => (rhoR k n ω : WithTop ℝ≥0)) := by
    intro k n
    rw [hρcoe k n]
    exact hρpred k n
  have hρR_stop : ∀ k n, IsStoppingTime 𝓕 (fun ω => (rhoR k n ω : WithTop ℝ≥0)) := by
    intro k n
    exact Kallenberg.Internal.Compensator.isStoppingTime_of_isPredictableTime h𝓕 (hρR_pred k n)
  have hcond_rho : ∀ k n,
      P[fun ω ↦ pathJump (fun s ↦ Y s ω) (rhoR k n ω) |
        𝓕.strictPast (fun ω ↦ (rhoR k n ω : WithTop ℝ≥0))] =ᵐ[P] 0 := by
    intro k n
    exact hcond (rhoR k n) (hρR_pred k n)
  have stopped_int : ∀ (σ : Ω → ℝ≥0),
      IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)) →
      Integrable (fun ω => Y (σ ω) ω) P := by
    intro σ hσst
    have hYσ_meas : Measurable fun ω => Y (σ ω) ω :=
      measurable_stoppedValue_coe hYad hYrc hσst
    rcases hdom with ⟨B, hBint, hBnn, hBbound⟩
    refine hBint.mono' hYσ_meas.aestronglyMeasurable ?_
    filter_upwards [hBbound] with ω hω
    rw [Real.norm_eq_abs]
    exact hω (σ ω)
  have integral_eq_of_bounded : ∀ (k : ℕ) (σ : Ω → ℝ≥0),
      IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)) →
      (∀ᵐ ω ∂P, σ ω ≤ (k : ℝ≥0)) →
      ∫ ω, Y (σ ω) ω ∂P = ∫ ω, Y 0 ω ∂P := by
    intro k σ hσst hσbdd
    let g : ℕ → Ω → ℝ := fun n ω =>
      if rhoR k n ω ≤ σ ω then pathJump (fun s => Y s ω) (rhoR k n ω) else 0
    have hσ_meas : Measurable σ := by
      have hm := (hσst.measurable').untopD (0 : ℝ≥0)
      convert hm using 1
      funext ω
      exact WithTop.untopD_coe 0 (σ ω)
    have hρR_meas : ∀ n, Measurable (rhoR k n) := by
      intro n
      have hm := (hρR_stop k n).measurable'.untopD (0 : ℝ≥0)
      convert hm using 1
      funext ω
      exact WithTop.untopD_coe 0 (rhoR k n ω)
    have hset_meas : ∀ n, MeasurableSet {ω | rhoR k n ω ≤ σ ω} := by
      intro n
      exact measurableSet_le (hρR_meas n) hσ_meas
    have hpath_meas : ∀ n, AEStronglyMeasurable
        (fun ω => pathJump (fun s => Y s ω) (rhoR k n ω)) P := by
      intro n
      have hYρ_meas : Measurable fun ω => Y (rhoR k n ω) ω :=
        measurable_stoppedValue_coe hYad hYrc (hρR_stop k n)
      have hleft_aesm : AEStronglyMeasurable
          (fun ω => leftLimProcess Y (rhoR k n ω) ω) P :=
        aestronglyMeasurable_leftLimProcess_predictableTime hYad hYrc hYcad (hρpred k n) (hρfin k n)
      have hfun : (fun ω => pathJump (fun s => Y s ω) (rhoR k n ω)) =
          fun ω => Y (rhoR k n ω) ω - leftLimProcess Y (rhoR k n ω) ω := by
        funext ω
        rfl
      rw [hfun]
      exact hYρ_meas.aestronglyMeasurable.sub hleft_aesm
    have hpath_int : ∀ n, Integrable
        (fun ω => pathJump (fun s => Y s ω) (rhoR k n ω)) P := by
      intro n
      refine hVt_int.mono' (hpath_meas n) ?_
      filter_upwards [h_abs_jump_le] with ω hω
      rw [Real.norm_eq_abs]
      exact hω (rhoR k n ω)
    have hg_meas : ∀ n, AEStronglyMeasurable (g n) P := by
      intro n
      have h := (hpath_meas n).indicator (hset_meas n)
      have hg_eq_ind : g n = ({ω | rhoR k n ω ≤ σ ω}).indicator
          (fun ω => pathJump (fun s => Y s ω) (rhoR k n ω)) := by
        funext ω
        by_cases hc : rhoR k n ω ≤ σ ω
        · simp [g, Set.indicator, hc]
        · simp [g, Set.indicator, hc]
      rw [hg_eq_ind]
      exact h
    have hg_int : ∀ n, Integrable (g n) P := by
      intro n
      refine hVt_int.mono' (hg_meas n) ?_
      filter_upwards [h_abs_jump_le] with ω hω
      dsimp [g]
      by_cases hcond : rhoR k n ω ≤ σ ω
      · rw [ite_eq_left hcond]
        simpa [Real.norm_eq_abs] using hω (rhoR k n ω)
      · rw [ite_eq_right hcond]
        simpa using hVt_nonneg ω
    have hg_zero : ∀ n, ∫ ω, g n ω ∂P = 0 := by
      intro n
      let mρ : MeasurableSpace Ω := 𝓕.strictPast (fun ω => (rhoR k n ω : WithTop ℝ≥0))
      have hstrict_le : mρ ≤ m := strictPast_le_of_isStoppingTime (hρR_stop k n)
      let f : Ω → ℝ := fun ω => pathJump (fun s => Y s ω) (rhoR k n ω)
      have hf_int : Integrable f P := hpath_int n
      let A : Set Ω := {ω | (σ ω : WithTop ℝ≥0) < (rhoR k n ω : WithTop ℝ≥0)}
      have hAmeas : MeasurableSet[mρ] A := by
        exact (Kallenberg.Internal.Compensator.measurableSet_strictPast_lt h𝓕 hσst (hρR_pred k n)).2
      have hA_amb : MeasurableSet[m] A := by
        have hset : A = {ω | σ ω < rhoR k n ω} := by
          ext ω
          simp only [A, Set.mem_ofPred_eq, WithTop.coe_lt_coe]
        rw [hset]
        exact measurableSet_lt hσ_meas (hρR_meas n)
      have hA_zero : ∫ ω in A, f ω ∂P = 0 := by
        rw [← setIntegral_condExp hstrict_le hf_int hAmeas]
        rw [integral_congr_ae (ae_restrict_of_ae (hcond_rho k n))]
        simp
      have huniv_zero : ∫ ω, f ω ∂P = 0 := by
        rw [← integral_condExp hstrict_le]
        rw [integral_congr_ae (hcond_rho k n)]
        simp
      have hsplit := integral_add_compl (μ := P) (s := A) (f := f) hA_amb hf_int
      rw [hA_zero, huniv_zero, zero_add] at hsplit
      have hB_zero : ∫ ω in {ω | rhoR k n ω ≤ σ ω}, f ω ∂P = 0 := by
        have hcomp : {ω | rhoR k n ω ≤ σ ω} = Aᶜ := by
          ext ω
          simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, WithTop.coe_le_coe]
        rw [hcomp]
        exact hsplit
      have hg_ind : g n = ({ω | rhoR k n ω ≤ σ ω}).indicator f := by
        funext ω
        by_cases h : rhoR k n ω ≤ σ ω
        · simp [g, f, h]
        · simp [g, f, h]
      rw [hg_ind, integral_indicator (hset_meas n)]
      exact hB_zero
    have hdisj_all : ∀ ω n m, n ≠ m → θ n ω ≠ ⊤ → θ m ω ≠ ⊤ → θ n ω ≠ θ m ω := by
      intro ω n m hnm hntop hmtop hEq
      cases hv : θ n ω with
      | top => exact absurd hv hntop
      | coe t =>
        have hmt : θ m ω = (t : WithTop ℝ≥0) := by rw [← hEq, hv]
        have h1 : (t, ω) ∈ timeGraph (θ n) := by simpa [timeGraph] using hv
        have h2 : (t, ω) ∈ timeGraph (θ m) := by simpa [timeGraph] using hmt
        exact (Set.disjoint_left.mp (hθdisj hnm)) h1 h2
    have hseries : ∀ᵐ ω ∂P, Y (σ ω) ω - Y 0 ω = ∑' n : ℕ, g n ω ∧
        Summable fun n : ℕ => |g n ω| := by
      filter_upwards [hcover_ae, hYlbv, hYcad, hYjump, hσbdd] with ω hcoverω hlbv hcad hYω hσkω
      have hpure : ∀ t, Y t ω = Y 0 ω +
          finiteVariationJumpPart (fun (r : ℝ≥0) (_ : Unit) => Y r ω) t () :=
        fun t => hYω t
      have hcoverω' : ∀ s : ℝ≥0, s ≤ (k : ℝ≥0) →
          pathJump (fun r => Y r ω) s ≠ 0 → ∃ n, θ n ω = (s : WithTop ℝ≥0) :=
        fun s _ hs => hcoverω s hs
      have h := sub_apply_zero_eq_tsum_pathJump_of_cover hlbv hcad.isRightContinuous hpure
        (hdisj_all ω) hσkω hcoverω'
      simpa [g, rhoR, rho] using h
    let S : ℕ → Ω → ℝ := fun N ω => ∑ n ∈ Finset.range N, g n ω
    have hS_meas : ∀ N, AEStronglyMeasurable (S N) P := by
      intro N
      have h := Finset.aestronglyMeasurable_sum (Finset.range N) (fun n _ => hg_meas n)
      convert h using 1
      funext ω
      rw [Finset.sum_apply]
    have hS_int : ∀ N, Integrable (S N) P := by
      intro N
      simpa [S] using integrable_finsetSum (Finset.range N) (fun n _ => hg_int n)
    have hS_bound : ∀ N, ∀ᵐ ω ∂P, ‖S N ω‖ ≤ Vt ω := by
      intro N
      filter_upwards [hYlbv, hYcad, hσbdd, hVfin_ne] with ω hlbv hcad hσkω hfin
      have hle := abs_sum_range_pathJump_le_pathVariation hlbv hcad.isRightContinuous hcad
        (hdisj_all ω) hσkω N
      have hle' : |∑ n ∈ Finset.range N, g n ω| ≤ pathVariation (fun s => Y s ω) (σ ω) := by
        simpa [g, rhoR, rho] using hle
      have hvar_le : pathVariation (fun s => Y s ω) (σ ω) ≤ Vt ω := by
        dsimp [Vt, V]
        exact ENNReal.toReal_mono hfin (eVariationOn.mono _ (by intro y _; exact Set.mem_univ y))
      dsimp [S]
      simpa [Real.norm_eq_abs] using hle'.trans hvar_le
    have hS_tendsto : ∀ᵐ ω ∂P, Tendsto (fun N => S N ω) atTop (𝓝 (Y (σ ω) ω - Y 0 ω)) := by
      filter_upwards [hseries] with ω hω
      rcases hω with ⟨hsum_eq, hsumm⟩
      have hsumm_g : Summable fun n : ℕ => g n ω :=
        Summable.of_norm (by simpa [Real.norm_eq_abs] using hsumm)
      rw [hsum_eq]
      exact hsumm_g.hasSum.tendsto_sum_nat
    have hconv := tendsto_integral_filter_of_dominated_convergence (l := atTop)
      (F := S) (f := fun ω => Y (σ ω) ω - Y 0 ω) (bound := Vt)
      (Eventually.of_forall hS_meas) (Eventually.of_forall hS_bound) hVt_int hS_tendsto
    have hS_integral_zero : ∀ N, ∫ ω, S N ω ∂P = 0 := by
      intro N
      dsimp [S]
      rw [integral_finsetSum (Finset.range N) (fun n _ => hg_int n)]
      exact Finset.sum_eq_zero fun n _ => hg_zero n
    have hconst_tend : Tendsto (fun N => ∫ ω, S N ω ∂P) atTop (𝓝 0) := by
      simp only [hS_integral_zero]
      exact tendsto_const_nhds
    have hlim_zero : ∫ ω, (Y (σ ω) ω - Y 0 ω) ∂P = 0 :=
      tendsto_nhds_unique hconv hconst_tend
    have hYσ_int : Integrable (fun ω => Y (σ ω) ω) P := stopped_int σ hσst
    have hY0_int : Integrable (Y 0) P := hYint 0
    rw [integral_sub hYσ_int hY0_int] at hlim_zero
    linarith
  have hSecond : ∀ σ τ : Ω → ℝ≥0,
      IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)) →
      IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)) →
      IsAEBoundedTime P (fun ω => (σ ω : WithTop ℝ≥0)) →
      IsAEBoundedTime P (fun ω => (τ ω : WithTop ℝ≥0)) →
      (Set.range σ).Countable → (Set.range τ).Countable →
      Integrable (fun ω => Y (σ ω) ω) P ∧ Integrable (fun ω => Y (τ ω) ω) P ∧
        ∫ ω, Y (σ ω) ω ∂P = ∫ ω, Y (τ ω) ω ∂P := by
    intro σ τ hσst hτst hσbdd hτbdd hσcnt hτcnt
    have hnat : ∀ σ : Ω → ℝ≥0, IsAEBoundedTime P (fun ω => (σ ω : WithTop ℝ≥0)) →
        ∃ k : ℕ, ∀ᵐ ω ∂P, σ ω ≤ (k : ℝ≥0) := by
      intro σ hbdd
      obtain ⟨u, hu⟩ := hbdd
      obtain ⟨k, hk⟩ := exists_nat_ge u
      refine ⟨k, hu.mono fun ω hω => ?_⟩
      exact (WithTop.coe_le_coe.mp hω).trans hk
    obtain ⟨kσ, hkσ⟩ := hnat σ hσbdd
    obtain ⟨kτ, hkτ⟩ := hnat τ hτbdd
    refine ⟨stopped_int σ hσst, stopped_int τ hτst, ?_⟩
    rw [integral_eq_of_bounded kσ σ hσst hkσ, integral_eq_of_bounded kτ τ hτst hkτ]
  have hT := Kallenberg.Internal.Martingale.martingale_tfae_integral_eq (𝓕 := 𝓕) (P := P) (M := Y)
    hYad.stronglyAdapted hYint
  exact (hT.out 2 1).mp hSecond

/-! ### The accessible jump-type martingale criterion -/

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
  classical
  obtain ⟨⟨Y, hYad, hYrc, hNY⟩, -⟩ :=
    Kallenberg.Internal.Compensator.exists_isRightContinuous_indistinguishable h𝓕 hN
      (hcad.mono fun ω hω => hω.isRightContinuous)
  have hYcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω := by
    filter_upwards [hcad, hNY] with ω hcadω hω
    have hfun : (fun t => Y t ω) = fun t => N t ω := funext fun t => (hω t).symm
    rwa [hfun]
  have hY₀ : Integrable (Y 0) P := by
    refine hN₀.congr ?_
    filter_upwards [hNY] with ω hω
    exact hω 0
  have hYvar : ∫⁻ ω, eVariationOn (fun t ↦ Y t ω) Set.univ ∂P < ∞ := by
    refine lt_of_eq_of_lt ?_ hvar
    refine lintegral_congr_ae ?_
    filter_upwards [hNY] with ω hω
    have hfun : (fun t => Y t ω) = fun t => N t ω := funext fun t => (hω t).symm
    rw [hfun]
  have hYjump : Indistinguishable P Y (fun t ω ↦ Y 0 ω + finiteVariationJumpPart Y t ω) := by
    have hNd : Indistinguishable P (finiteVariationJumpPart N) (finiteVariationJumpPart Y) :=
      (indistinguishable_finiteVariationJumpPart_and_continuousPart hNY).1
    filter_upwards [hjump, hNY, hNd] with ω hsum hNYω hNdω
    intro t
    calc Y t ω = N t ω := (hNYω t).symm
      _ = N 0 ω + finiteVariationJumpPart N t ω := hsum t
      _ = Y 0 ω + finiteVariationJumpPart Y t ω := by rw [hNYω 0, hNdω t]
  have hYacc : HasAccessibleJumps 𝓕 P Y := by
    intro τ hτ
    filter_upwards [hacc τ hτ, hNY] with ω hω hNYω
    intro t ht
    have hfun : (fun s => Y s ω) = fun s => N s ω := funext fun s => (hNYω s).symm
    simp only [pathJump]
    rw [hfun, ← hNYω t]
    simpa only [pathJump] using hω t ht
  have hVmeas : Measurable fun ω => eVariationOn (fun t ↦ Y t ω) Set.univ :=
    measurable_eVariationOn_univ hYad hYrc
  have hVfin_ne : ∀ᵐ ω ∂P, eVariationOn (fun t ↦ Y t ω) Set.univ ≠ ∞ :=
    (ae_lt_top hVmeas hYvar.ne).mono fun ω hω => ne_of_lt hω
  let Vt : Ω → ℝ := fun ω => (eVariationOn (fun t ↦ Y t ω) Set.univ).toReal
  have hVt_int : Integrable Vt P :=
    integrable_toReal_of_lintegral_ne_top hVmeas.aemeasurable hYvar.ne
  have hVt_nonneg : ∀ ω, 0 ≤ Vt ω := fun ω => ENNReal.toReal_nonneg
  have hYlbv : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ Y t ω) Set.univ := by
    filter_upwards [hVfin_ne] with ω hfin a b _ _
    exact ne_top_of_le_ne_top hfin (eVariationOn.mono _ (by intro y _; exact Set.mem_univ y))
  have hY_abs_le_V : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |Y t ω - Y 0 ω| ≤ Vt ω := by
    filter_upwards [hYlbv, hVfin_ne] with ω hlbv hfin
    intro t
    have h := Kallenberg.Internal.StochasticCalculus.abs_sub_le_pathVariation_sub hlbv
      (s := 0) (t := t) zero_le
    have hvar : pathVariation (fun s => Y s ω) t ≤ Vt ω := by
      dsimp [Vt]
      exact ENNReal.toReal_mono hfin (eVariationOn.mono _ (by intro y _; exact Set.mem_univ y))
    have h0 : pathVariation (fun s => Y s ω) 0 = 0 :=
      Kallenberg.Internal.StochasticCalculus.pathVariation_zero _
    have h' : |Y t ω - Y 0 ω| ≤ pathVariation (fun s => Y s ω) t := by
      simpa [h0] using h
    exact h'.trans hvar
  have hY_sub_int : ∀ t, Integrable (fun ω => Y t ω - Y 0 ω) P := by
    intro t
    have hmeas_t : Measurable fun ω => Y t ω := (hYad t).mono (𝓕.le t) le_rfl
    have hmeas_0 : Measurable fun ω => Y 0 ω := (hYad 0).mono (𝓕.le 0) le_rfl
    refine hVt_int.mono' (hmeas_t.sub hmeas_0).aestronglyMeasurable ?_
    filter_upwards [hY_abs_le_V] with ω hω
    rw [Real.norm_eq_abs]
    exact hω t
  have hY_int : ∀ t, Integrable (Y t) P := by
    intro t
    have h := (hY_sub_int t).add hY₀
    refine h.congr (Eventually.of_forall fun ω => ?_)
    simp
  have hdom : ∃ B : Ω → ℝ, Integrable B P ∧ 0 ≤ᵐ[P] B ∧ ∀ᵐ ω ∂P, ∀ t, |Y t ω| ≤ B ω := by
    refine ⟨fun ω => |Y 0 ω| + Vt ω, hY₀.abs.add hVt_int, ?_, ?_⟩
    · filter_upwards with ω
      exact add_nonneg (abs_nonneg _) (hVt_nonneg ω)
    · filter_upwards [hY_abs_le_V] with ω hω
      intro t
      calc |Y t ω| = |(Y t ω - Y 0 ω) + Y 0 ω| := by ring_nf
        _ ≤ |Y t ω - Y 0 ω| + |Y 0 ω| := abs_add_le _ _
        _ ≤ Vt ω + |Y 0 ω| := add_le_add (hω t) le_rfl
        _ = |Y 0 ω| + Vt ω := by ring
  have hYUI : UniformIntegrable Y 1 P := by
    rcases hdom with ⟨B, hBint, hBnn, hBbd⟩
    exact uniformIntegrable_of_ae_abs_le hBint hBnn (fun t => (hY_int t).aestronglyMeasurable)
      (fun t => hBbd.mono fun ω hω => hω t)
  have hM_NY : Martingale N 𝓕 P ↔ Martingale Y 𝓕 P := by
    constructor
    · intro hM
      refine hM.congr hYad.stronglyAdapted ?_
      intro t
      filter_upwards [hNY] with ω hω
      exact hω t
    · intro hM
      refine hM.congr hN.stronglyAdapted ?_
      intro t
      filter_upwards [hNY] with ω hω
      exact (hω t).symm
  have hpath_eq : ∀ τ : Ω → ℝ≥0,
      (fun ω => pathJump (fun s => Y s ω) (τ ω)) =ᵐ[P]
        (fun ω => pathJump (fun s => N s ω) (τ ω)) := by
    intro τ
    filter_upwards [hNY] with ω hω
    have hfun : (fun s => Y s ω) = fun s => N s ω := funext fun s => (hω s).symm
    simp only [pathJump]
    rw [hω (τ ω), hfun]
  have hcond_iff :
      (∀ τ : Ω → ℝ≥0, IsPredictableTime 𝓕 P (fun ω => (τ ω : WithTop ℝ≥0)) →
        P[fun ω => pathJump (fun s => N s ω) (τ ω) |
          𝓕.strictPast (fun ω => (τ ω : WithTop ℝ≥0))] =ᵐ[P] 0) ↔
      (∀ τ : Ω → ℝ≥0, IsPredictableTime 𝓕 P (fun ω => (τ ω : WithTop ℝ≥0)) →
        P[fun ω => pathJump (fun s => Y s ω) (τ ω) |
          𝓕.strictPast (fun ω => (τ ω : WithTop ℝ≥0))] =ᵐ[P] 0) := by
    constructor
    · intro h τ hτ
      have hce := condExp_congr_ae (m := 𝓕.strictPast (fun ω => (τ ω : WithTop ℝ≥0))) (μ := P)
        (hpath_eq τ).symm
      exact hce.symm.trans (h τ hτ)
    · intro h τ hτ
      have hce := condExp_congr_ae (m := 𝓕.strictPast (fun ω => (τ ω : WithTop ℝ≥0))) (μ := P)
        (hpath_eq τ)
      exact hce.symm.trans (h τ hτ)
  constructor
  · intro hMN τ hτpred
    have hMY : Martingale Y 𝓕 P := hM_NY.mp hMN
    have hcondY := condExp_pathJump_eq_zero_of_martingale h𝓕 hYcad hYUI hMY hτpred
    have hce := condExp_congr_ae (m := 𝓕.strictPast (fun ω => (τ ω : WithTop ℝ≥0))) (μ := P)
      (hpath_eq τ).symm
    exact hce.trans hcondY
  · intro hcondN
    have hcondY : ∀ τ : Ω → ℝ≥0, IsPredictableTime 𝓕 P (fun ω => (τ ω : WithTop ℝ≥0)) →
        P[fun ω => pathJump (fun s => Y s ω) (τ ω) |
          𝓕.strictPast (fun ω => (τ ω : WithTop ℝ≥0))] =ᵐ[P] 0 :=
      hcond_iff.mp hcondN
    have hMY : Martingale Y 𝓕 P :=
      martingale_of_condExp_pathJump_eq_zero h𝓕 hYad hYrc hYcad hYvar hYjump hYacc
        hY_int hdom hcondY
    exact hM_NY.mpr hMY

end Kallenberg.Internal.Semimartingales
