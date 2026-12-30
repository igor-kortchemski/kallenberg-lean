/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeStopping

/-! # Auxiliary results: the notions on [0, ζ) for ζ = ∞

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Ito`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] stoppedProcess_zero_time

section AnnouncedBy

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A sequence of stopping times announcing `⊤` is a localizing sequence. -/
private lemma isLocalizingSequence_of_isAnnouncedBy_top {σ : ℕ → Ω → WithTop ℝ≥0}
    (hσ : IsAnnouncedBy 𝓕 P (fun _ ↦ ⊤) σ) : IsLocalizingSequence 𝓕 σ P where
  isStoppingTime := hσ.isStoppingTime
  mono := hσ.mono
  tendsto_top := hσ.tendsto

/-- The constant sequence `n ↦ n` announces `⊤`. -/
private lemma isAnnouncedBy_top_const_nat :
    IsAnnouncedBy 𝓕 P (fun _ ↦ ⊤) (fun (n : ℕ) (_ : Ω) ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) where
  isStoppingTime n := isStoppingTime_const 𝓕 (n : ℝ≥0)
  mono := ae_of_all P fun _ m n hmn ↦
    WithTop.coe_le_coe.mpr (by exact_mod_cast hmn)
  tendsto := by
    have h : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) atTop (𝓝 ⊤) := by
      rw [WithTop.tendsto_nhds_top_iff]
      intro a
      obtain ⟨N, hN⟩ := exists_nat_ge a
      have hN' : a < ((N + 1 : ℕ) : ℝ≥0) :=
        lt_of_le_of_lt hN (by exact_mod_cast Nat.lt_succ_self N)
      filter_upwards [Filter.eventually_ge_atTop (N + 1)] with n hn
      exact WithTop.coe_lt_coe.mpr (hN'.trans_le (by exact_mod_cast hn))
    exact ae_of_all P fun _ ↦ h
  lt := ae_of_all P fun _ _ n ↦ WithTop.coe_lt_top _

end AnnouncedBy

section SemimartingaleBeforeTop

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- On `[0, ⊤)`, continuous semi-martingales are the usual ones. -/
private lemma isContinuousSemimartingaleBefore_top_iff (h𝓕 : 𝓕.IsCompleteFor P)
    (X : ℝ≥0 → Ω → ℝ) :
    IsContinuousSemimartingaleBefore 𝓕 P (fun _ ↦ ⊤) X ↔ IsContinuousSemimartingale 𝓕 P X := by
  constructor
  · rintro ⟨σ, hσ, hX⟩
    exact isContinuousSemimartingale_of_forall_stoppedProcess h𝓕
      (isLocalizingSequence_of_isAnnouncedBy_top hσ) hX
  · intro hX
    refine ⟨fun n _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0), isAnnouncedBy_top_const_nat, fun n ↦ ?_⟩
    obtain ⟨M, A, hdec⟩ := hX
    exact ⟨stoppedProcess M _, stoppedProcess A _,
      IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hdec
        (isStoppingTime_const 𝓕 (n : ℝ≥0))⟩

end SemimartingaleBeforeTop

section CovariationBeforeTop

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- If a stopped path agrees with `C` at all times below the stopping time, and is continuous there,
then `C` is continuous at that time. -/
private lemma continuousAt_of_stoppedProcess_eq_of_lt {C : ℝ≥0 → Ω → ℝ} {ω : Ω}
    {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0}
    (hcont : Continuous fun s ↦ stoppedProcess C τ s ω) (h : (t : WithTop ℝ≥0) < τ ω) :
    ContinuousAt (fun s ↦ C s ω) t := by
  cases hτ : τ ω with
  | top =>
      have hfun : (fun s ↦ stoppedProcess C τ s ω) = fun s ↦ C s ω := by
        funext s
        rw [stoppedProcess, hτ, untopA_min_top]
      rw [hfun] at hcont
      exact hcont.continuousAt
  | coe c =>
      have htc : t < c := by
        rw [hτ] at h
        exact WithTop.coe_lt_coe.mp h
      have heq : (fun s ↦ stoppedProcess C τ s ω) =ᶠ[𝓝 t] fun s ↦ C s ω := by
        filter_upwards [Iio_mem_nhds htc] with s hs
        have hsτ : (s : WithTop ℝ≥0) ≤ τ ω := by
          rw [hτ]
          exact WithTop.coe_le_coe.mpr hs.le
        exact stoppedProcess_eq_of_le hsτ
      exact hcont.continuousAt.congr heq

omit [IsProbabilityMeasure P] in
/-- If `σ n → ⊤` almost surely and every `C^{σ n}` is continuous almost surely, then `C` is
continuous almost surely. -/
private lemma continuous_of_stoppedProcess_tendsto_top {C : ℝ≥0 → Ω → ℝ}
    {σ : ℕ → Ω → WithTop ℝ≥0}
    (hσ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ σ n ω) atTop (𝓝 ⊤))
    (hcont : ∀ n, ∀ᵐ ω ∂P, Continuous fun t ↦ stoppedProcess C (σ n) t ω) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω := by
  filter_upwards [hσ, ae_all_iff.2 hcont] with ω hσω hcontω
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨n, hn⟩ := (hσω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  exact continuousAt_of_stoppedProcess_eq_of_lt (hcontω n) hn

omit [IsProbabilityMeasure P] in
/-- If `σ n → ⊤` almost surely and every `C^{σ n}` has locally finite variation, then `C` does. -/
private lemma hasLocallyFiniteVariation_of_stoppedProcess_tendsto_top {C : ℝ≥0 → Ω → ℝ}
    {σ : ℕ → Ω → WithTop ℝ≥0}
    (hσ : ∀ᵐ ω ∂P, Tendsto (fun n ↦ σ n ω) atTop (𝓝 ⊤))
    (hvar : ∀ n, HasLocallyFiniteVariation P (stoppedProcess C (σ n))) :
    HasLocallyFiniteVariation P C := by
  have hall : ∀ᵐ ω ∂P, ∀ n, LocallyBoundedVariationOn (fun t ↦ stoppedProcess C (σ n) t ω) Set.univ :=
    ae_all_iff.2 hvar
  filter_upwards [hσ, hall] with ω hσω hvarω a b _ _
  obtain ⟨n, hn⟩ := (hσω.eventually (Ioi_mem_nhds (WithTop.coe_lt_top b))).exists
  have hEqOn : ∀ x ∈ Set.univ ∩ Set.Icc a b, C x ω = stoppedProcess C (σ n) x ω := by
    intro x hx
    have hxle : x ≤ b := hx.2.2
    have hxσ : (x : WithTop ℝ≥0) ≤ σ n ω :=
      (WithTop.coe_le_coe.mpr hxle).trans hn.le
    exact (stoppedProcess_eq_of_le hxσ).symm
  rw [BoundedVariationOn, eVariationOn.eq_of_edist_zero_on]
  · exact hvarω n a b (Set.mem_univ a) (Set.mem_univ b)
  · intro x hx
    rw [hEqOn x hx]
    exact edist_self _

/-- On `[0, ⊤)`, covariations of continuous semi-martingales are the usual ones. -/
private lemma isSemimartingaleCovariationBefore_top_iff (h𝓕 : 𝓕.IsCompleteFor P)
    (X Y C : ℝ≥0 → Ω → ℝ) :
    IsSemimartingaleCovariationBefore 𝓕 P (fun _ ↦ ⊤) X Y C ↔
      IsSemimartingaleCovariation 𝓕 P X Y C := by
  constructor
  · rintro ⟨σ, hσ, hCσ⟩
    have hXσ : ∀ n, IsContinuousSemimartingale 𝓕 P (stoppedProcess X (σ n)) := by
      intro n
      obtain ⟨M, A, _, _, hXdec, -, -⟩ := hCσ n
      exact ⟨M, A, hXdec⟩
    have hYσ : ∀ n, IsContinuousSemimartingale 𝓕 P (stoppedProcess Y (σ n)) := by
      intro n
      obtain ⟨-, -, N, B, -, hYdec, -⟩ := hCσ n
      exact ⟨N, B, hYdec⟩
    have hX : IsContinuousSemimartingale 𝓕 P X :=
      isContinuousSemimartingale_of_forall_stoppedProcess h𝓕
        (isLocalizingSequence_of_isAnnouncedBy_top hσ) hXσ
    have hY : IsContinuousSemimartingale 𝓕 P Y :=
      isContinuousSemimartingale_of_forall_stoppedProcess h𝓕
        (isLocalizingSequence_of_isAnnouncedBy_top hσ) hYσ
    obtain ⟨M, A, hXdec⟩ := hX
    obtain ⟨N, B, hYdec⟩ := hY
    have hCov (n : ℕ) : IsCovariation 𝓕 P (stoppedProcess M (σ n)) (stoppedProcess N (σ n))
        (stoppedProcess C (σ n)) := by
      have hXstop : IsContinuousSemimartingaleDecomposition 𝓕 P (stoppedProcess X (σ n))
          (stoppedProcess M (σ n)) (stoppedProcess A (σ n)) :=
        IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hXdec (hσ.isStoppingTime n)
      have hYstop : IsContinuousSemimartingaleDecomposition 𝓕 P (stoppedProcess Y (σ n))
          (stoppedProcess N (σ n)) (stoppedProcess B (σ n)) :=
        IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hYdec (hσ.isStoppingTime n)
      exact (isSemimartingaleCovariation_iff h𝓕 hXstop hYstop (stoppedProcess C (σ n))).mp (hCσ n)
    have hCcont : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω :=
      continuous_of_stoppedProcess_tendsto_top hσ.tendsto fun n ↦ (hCov n).continuous
    have hCzero : ∀ᵐ ω ∂P, C 0 ω = 0 := by
      filter_upwards [(hCov 0).zero] with ω hω
      simpa only [stoppedProcess_zero_time] using hω
    have hCvar : HasLocallyFiniteVariation P C :=
      hasLocallyFiniteVariation_of_stoppedProcess_tendsto_top hσ.tendsto fun n ↦
        (hCov n).hasLocallyFiniteVariation
    have hCmart : IsLocalMartingale 𝓕 P fun t ω ↦ M t ω * N t ω - C t ω := by
      let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω * N t ω - C t ω
      have hZrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω := by
        filter_upwards [hXdec.isContinuousLocalMartingale.continuous,
          hYdec.isContinuousLocalMartingale.continuous, hCcont] with ω hMω hNω hCω
        exact ((hMω.mul hNω).sub hCω).isRightContinuous
      have hZstop (n : ℕ) : IsLocalMartingale 𝓕 P (stoppedProcess Z (σ n)) := by
        have h := (hCov n).isLocalMartingale
        have heq : stoppedProcess Z (σ n) =
            fun t ω ↦ stoppedProcess M (σ n) t ω * stoppedProcess N (σ n) t ω -
              stoppedProcess C (σ n) t ω := by
          funext t ω
          rfl
        rw [heq]
        exact h
      exact (isLocalMartingale_iff_forall_stoppedProcess h𝓕 hZrc
        (isLocalizingSequence_of_isAnnouncedBy_top hσ)).2 hZstop
    exact ⟨M, A, N, B, hXdec, hYdec, ⟨hCcont, hCzero, hCvar, hCmart⟩⟩
  · intro hC
    exact ⟨fun n _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0), isAnnouncedBy_top_const_nat,
      fun n ↦ IsSemimartingaleCovariation.stoppedProcess h𝓕 hC
        (isStoppingTime_const 𝓕 (n : ℝ≥0))⟩

end CovariationBeforeTop

section IntegralHelpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The set `{s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ a}` is measurable. -/
private lemma measurableSet_le_withTop (a : WithTop ℝ≥0) :
    MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ a} := by
  cases a with
  | top =>
      have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)} = Set.univ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact le_top
      rw [hset]
      exact MeasurableSet.univ
  | coe c =>
      have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)} = Set.Iic c := by
        ext s; exact WithTop.coe_le_coe
      rw [hset]
      exact measurableSet_Iic

/-- A measure with no mass at `0` is determined by its values on `(0, t]`. -/
private lemma measure_ext_Ioc_zero {μ ν : Measure ℝ≥0} (hμ : μ {0} = 0) (hν : ν {0} = 0)
    (hfin : ∀ t, μ (Set.Ioc 0 t) ≠ ∞) (h : ∀ t, μ (Set.Ioc 0 t) = ν (Set.Ioc 0 t)) : μ = ν := by
  have key (ρ : Measure ℝ≥0) (hρ : ρ {0} = 0) (t : ℝ≥0) : ρ (Set.Iic t) = ρ (Set.Ioc 0 t) := by
    refine le_antisymm ?_ (measure_mono fun s hs ↦ hs.2)
    calc ρ (Set.Iic t) ≤ ρ ({0} ∪ Set.Ioc 0 t) := measure_mono fun s hs ↦ by
          rcases eq_or_ne s 0 with rfl | h0
          · exact Or.inl rfl
          · exact Or.inr ⟨pos_iff_ne_zero.2 h0, hs⟩
      _ ≤ ρ {0} + ρ (Set.Ioc 0 t) := measure_union_le _ _
      _ = ρ (Set.Ioc 0 t) := by rw [hρ, zero_add]
  refine Measure.ext_of_generateFrom_of_iUnion (Set.range Set.Iic) (fun n : ℕ ↦ Set.Iic (n : ℝ≥0))
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic _)) isPiSystem_Iic ?_
    (fun n ↦ ⟨n, rfl⟩) (fun n ↦ by rw [key μ hμ]; exact hfin n) ?_
  · refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge x
    exact Set.mem_iUnion.2 ⟨n, hn⟩
  · rintro _ ⟨t, rfl⟩
    rw [key μ hμ, key ν hν, h]

/-- The path measure of a nondecreasing continuous path stopped at a `WithTop` time is the path
measure restricted to the times up to that time. -/
private lemma pathMeasure_stoppedPath {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a)
    (τ : WithTop ℝ≥0) :
    pathMeasure (fun s ↦ a (min (s : WithTop ℝ≥0) τ).untopA) =
      (pathMeasure a).restrict {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ} := by
  cases τ with
  | top =>
      have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)} = Set.univ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact le_top
      rw [hset, Measure.restrict_univ]
      have hfun : (fun s : ℝ≥0 ↦ a (min (s : WithTop ℝ≥0) (⊤ : WithTop ℝ≥0)).untopA) = a := by
        funext s; rw [untopA_min_top]
      rw [hfun]
  | coe c =>
      have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)} = Set.Iic c := by
        ext s; exact WithTop.coe_le_coe
      rw [hset]
      have hfun : (fun s : ℝ≥0 ↦ a (min (s : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA) = fun s ↦ a (min s c) := by
        funext s; simp only [untopA_min_coe]
      rw [hfun]
      have hmono : Monotone (fun s : ℝ≥0 ↦ a (min s c)) :=
        fun s t hst ↦ ha (min_le_min_right c hst)
      have hcont : Continuous (fun s : ℝ≥0 ↦ a (min s c)) :=
        hac.comp (continuous_id.min continuous_const)
      have hval (t : ℝ≥0) :
          pathMeasure (fun s : ℝ≥0 ↦ a (min s c)) (Set.Ioc 0 t) =
            (pathMeasure a).restrict (Set.Iic c) (Set.Ioc 0 t) := by
        rw [(Kallenberg.pathMeasure_spec hmono hcont.isRightContinuous).1 0 t,
          Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Iic,
          (Kallenberg.pathMeasure_spec ha hac.isRightContinuous).1 0 (min t c)]
        simp
      have hzero : (pathMeasure a).restrict (Set.Iic c) {0} = 0 := by
        rw [Measure.restrict_apply (measurableSet_singleton (0 : ℝ≥0))]
        have hsing : ({0} : Set ℝ≥0) ∩ Set.Iic c = {0} := by
          ext s
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Iic]
          constructor
          · rintro ⟨rfl, _⟩; rfl
          · rintro rfl; exact ⟨rfl, zero_le⟩
        rw [hsing]
        exact pathMeasure_singleton_zero ha hac.isRightContinuous
      have hfin : ∀ t : ℝ≥0, (pathMeasure (fun s : ℝ≥0 ↦ a (min s c))) (Set.Ioc 0 t) ≠ ∞ := by
        intro t
        rw [hval t, Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Iic]
        exact (pathMeasure_lt_top ha hac.isRightContinuous (min t c)).ne
      exact measure_ext_Ioc_zero (pathMeasure_singleton_zero hmono hcont.isRightContinuous) hzero hfin hval

/-- The variation measure of a right-continuous path of locally finite variation stopped at a
`WithTop` time is the variation measure restricted to the times up to that time. -/
private lemma pathVariationMeasure_stoppedPath {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) (τ : WithTop ℝ≥0) :
    pathVariationMeasure (fun s ↦ x (min (s : WithTop ℝ≥0) τ).untopA) =
      (pathVariationMeasure x).restrict {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ} := by
  cases τ with
  | top =>
      have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)} = Set.univ := by
        ext s
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact le_top
      rw [hset, Measure.restrict_univ]
      have hfun : (fun s : ℝ≥0 ↦ x (min (s : WithTop ℝ≥0) (⊤ : WithTop ℝ≥0)).untopA) = x := by
        funext s; rw [untopA_min_top]
      rw [hfun]
  | coe c =>
      have hset : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)} = Set.Iic c := by
        ext s; exact WithTop.coe_le_coe
      rw [hset]
      have hfun : (fun s : ℝ≥0 ↦ x (min (s : WithTop ℝ≥0) (c : WithTop ℝ≥0)).untopA) = fun s ↦ x (min s c) := by
        funext s; simp only [untopA_min_coe]
      rw [hfun, pathVariationMeasure_stop hx hrc c]

/-- The chosen covariation path measure of a stopped continuous local martingale is the restriction
of that of the original martingale. -/
private lemma pathMeasure_covariation_stoppedProcess_eq (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) :
    ∀ᵐ ω ∂P,
      pathMeasure (fun s ↦ covariation 𝓕 P (stoppedProcess M τ) (stoppedProcess M τ) s ω) =
        (pathMeasure fun s ↦ covariation 𝓕 P M M s ω).restrict
          {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω} := by
  have hMτ : IsContinuousLocalMartingale 𝓕 P (stoppedProcess M τ) :=
    ⟨isLocalMartingale_stoppedProcess h𝓕 hM.toIsLocalMartingale
        (hM.continuous.mono fun ω h ↦ h.isRightContinuous) hτ,
      hM.continuous.mono fun ω h ↦ continuous_stoppedProcess h τ⟩
  have hQ : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hM hM).1
  have hQτ : IsCovariation 𝓕 P (stoppedProcess M τ) (stoppedProcess M τ)
      (stoppedProcess (covariation 𝓕 P M M) τ) :=
    (isCovariation_stoppedProcess h𝓕 hM hM hQ hτ).2
  have hind : Indistinguishable P (covariation 𝓕 P (stoppedProcess M τ) (stoppedProcess M τ))
      (stoppedProcess (covariation 𝓕 P M M) τ) :=
    isCovariation_unique h𝓕 hMτ hMτ (isCovariation_covariation h𝓕 hMτ hMτ).1 hQτ
  have hpm := (pathMeasure_congr_of_indistinguishable hind).1
  filter_upwards [hpm, hQ.continuous, (isCovariation_self_monotone h𝓕 hM).1 _ hQ] with ω hpmω hcont hmono
  rw [hpmω]
  simp only [stoppedProcess]
  exact pathMeasure_stoppedPath hmono hcont (τ ω)

omit [IsProbabilityMeasure P] in
/-- The variation measure of a stopped continuous process of locally finite variation is the
restriction of that of the original process. -/
private lemma pathVariationMeasure_stoppedProcess_eq {A : ℝ≥0 → Ω → ℝ}
    (hAcont : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω) (hAvar : HasLocallyFiniteVariation P A)
    (τ : Ω → WithTop ℝ≥0) :
    ∀ᵐ ω ∂P,
      pathVariationMeasure (fun s ↦ stoppedProcess A τ s ω) =
        (pathVariationMeasure fun s ↦ A s ω).restrict {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ ω} := by
  filter_upwards [hAcont, hAvar] with ω hcont hvar
  simp only [stoppedProcess]
  exact pathVariationMeasure_stoppedPath hvar hcont.isRightContinuous (τ ω)

/-- The integrator measure does not change when `M` and `A` are replaced by indistinguishable
processes. -/
private lemma integratorMeasure_eq_of_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P)
    {M M' A A' : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hM' : IsContinuousLocalMartingale 𝓕 P M') (hMM' : Indistinguishable P M M')
    (hAA' : Indistinguishable P A A') :
    ∀ᵐ ω ∂P, integratorMeasure 𝓕 P M A ω = integratorMeasure 𝓕 P M' A' ω := by
  have hchosen : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hM hM).1
  have hchosen' : IsCovariation 𝓕 P M' M' (covariation 𝓕 P M' M') :=
    (isCovariation_covariation h𝓕 hM' hM').1
  have hcongr : IsCovariation 𝓕 P M' M' (covariation 𝓕 P M M) :=
    IsCovariation.congr h𝓕 hchosen hMM' hMM' (.of_forall fun _ _ ↦ rfl)
  have hcov : Indistinguishable P (covariation 𝓕 P M M) (covariation 𝓕 P M' M') :=
    isCovariation_unique h𝓕 hM' hM' hcongr hchosen'
  have hpm := (pathMeasure_congr_of_indistinguishable hcov).1
  have hvar := (pathMeasure_congr_of_indistinguishable hAA').2.1
  filter_upwards [hpm, hvar] with ω h1 h2
  simp only [integratorMeasure]
  rw [h1, h2]

/-- The indicator of `{t ≤ T}` as a function of `t` is left-continuous. -/
private lemma isLeftContinuous_indicator_withTop (T : WithTop ℝ≥0) :
    IsLeftContinuous fun t : ℝ≥0 ↦
      ({x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ T}.indicator fun _ ↦ (1 : ℝ)) t := by
  intro a
  cases T with
  | top =>
      have hconst : (fun t : ℝ≥0 ↦
          ({x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)}.indicator fun _ ↦ (1 : ℝ)) t) =
          fun _ ↦ (1 : ℝ) := by
        funext t
        rw [Set.indicator_of_mem (show t ∈ {x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)} from
          show (t : WithTop ℝ≥0) ≤ ⊤ from le_top) (fun _ ↦ (1 : ℝ))]
      rw [hconst]
      exact continuousWithinAt_const
  | coe c =>
      have hset : {x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)} = Set.Iic c := by
        ext x; exact WithTop.coe_le_coe
      rw [hset]
      by_cases hac : a ≤ c
      · refine (continuousWithinAt_const (s := Set.Iio a) (x := a) (b := (1 : ℝ))).congr ?_ ?_
        · intro y hy
          have hyc : y ≤ c := le_of_lt (hy.trans_le hac)
          exact Set.indicator_of_mem (show y ∈ Set.Iic c from hyc) (fun _ ↦ (1 : ℝ))
        · exact Set.indicator_of_mem (show a ∈ Set.Iic c from hac) (fun _ ↦ (1 : ℝ))
      · have hca : c < a := lt_of_not_ge hac
        have hev : ∀ᶠ y in 𝓝[Set.Iio a] a,
            (fun t : ℝ≥0 ↦ (Set.Iic c).indicator (fun _ ↦ (1 : ℝ)) t) y = 0 := by
          have hmem : Set.Ioi c ∈ 𝓝 a := isOpen_Ioi.mem_nhds hca
          filter_upwards [nhdsWithin_le_nhds hmem] with y hy
          exact Set.indicator_of_notMem (show y ∉ Set.Iic c from not_le.2 hy) (fun _ ↦ (1 : ℝ))
        refine (continuousWithinAt_const (s := Set.Iio a) (x := a) (b := (0 : ℝ))).congr_of_eventuallyEq
          hev ?_
        exact Set.indicator_of_notMem (show a ∉ Set.Iic c from not_le.2 hca) (fun _ ↦ (1 : ℝ))

omit [𝓕.IsRightContinuous] in
/-- Multiplying a strongly progressive process by the indicator of `{t ≤ τ}` gives a strongly
progressive process. -/
private lemma isStronglyProgressive_indicator_stoppingTime {V : ℝ≥0 → Ω → ℝ}
    (hV : IsStronglyProgressive 𝓕 V) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyProgressive 𝓕 (fun t ω ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator (V t) ω) := by
  let A : ℝ≥0 → Ω → ℝ := fun t ↦ {ω | (t : WithTop ℝ≥0) ≤ τ ω}.indicator fun _ ↦ (1 : ℝ)
  have hAad : Adapted 𝓕 A := fun t ↦ measurable_const.indicator (hτ.measurableSet_ge t)
  have hAstrong : StronglyAdapted 𝓕 A := hAad.stronglyAdapted
  have hAlc : ∀ ω, IsLeftContinuous fun t ↦ A t ω := by
    intro ω
    have h : (fun t : ℝ≥0 ↦ A t ω) =
        fun t : ℝ≥0 ↦ ({x : ℝ≥0 | (x : WithTop ℝ≥0) ≤ τ ω}.indicator fun _ ↦ (1 : ℝ)) t := rfl
    rw [h]
    exact isLeftContinuous_indicator_withTop (τ ω)
  have hApred : IsStronglyPredictable 𝓕 A :=
    Kallenberg.isStronglyPredictable_of_isLeftContinuous hAstrong hAlc
  have hAprog : IsStronglyProgressive 𝓕 A := hApred.isStronglyProgressive
  have hmul : IsStronglyProgressive 𝓕 fun t ω ↦ V t ω * A t ω := hV.mul hAprog
  convert hmul using 1
  funext t ω
  simpa [A] using (Set.indicator_mul_right (s := {x : Ω | (t : WithTop ℝ≥0) ≤ τ x})
    (f := V t) (g := fun _ ↦ (1 : ℝ)) (i := ω))

omit [𝓕.IsRightContinuous] in
/-- A finite supremum of stopping times is a stopping time. -/
private lemma isStoppingTime_finset_sup {ρ : ℕ → Ω → WithTop ℝ≥0}
    (hρ : ∀ n, IsStoppingTime 𝓕 (ρ n)) (n : ℕ) :
    IsStoppingTime 𝓕 (fun ω ↦ Finset.sup (Finset.range n) (fun j ↦ ρ j ω)) := by
  induction n with
  | zero =>
      have hfun : (fun ω ↦ Finset.sup (Finset.range 0) (fun j ↦ ρ j ω)) =
          fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0) := by
        funext ω; simp
      rw [hfun]
      exact isStoppingTime_const 𝓕 (0 : ℝ≥0)
  | succ n ih =>
      have hfun : (fun ω ↦ Finset.sup (Finset.range (n + 1)) (fun j ↦ ρ j ω)) =
          fun ω ↦ max (Finset.sup (Finset.range n) (fun j ↦ ρ j ω)) (ρ n ω) := by
        funext ω
        rw [Finset.range_add_one, Finset.sup_insert]
        exact max_comm _ _
      rw [hfun]
      exact ih.max (hρ n)

/-- Membership in the union of the sets `{ω | t ≤ ρ j ω}` over `j < n` is membership in
`{ω | t ≤ sup ρ j ω}`. -/
private lemma mem_iUnion_range_le_sup {ρ : ℕ → Ω → WithTop ℝ≥0} {n : ℕ} (hn : 0 < n)
    (t : ℝ≥0) (ω : Ω) :
    (∃ j ∈ Finset.range n, (t : WithTop ℝ≥0) ≤ ρ j ω) ↔
      (t : WithTop ℝ≥0) ≤ Finset.sup (Finset.range n) (fun j ↦ ρ j ω) := by
  have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr hn.ne'
  obtain ⟨j, hj, hmax⟩ := Finset.exists_mem_eq_sup (Finset.range n) hne (fun j ↦ ρ j ω)
  constructor
  · rintro ⟨j', hj', hle⟩
    exact hle.trans (Finset.le_sup (f := fun j ↦ ρ j ω) hj')
  · intro hle
    refine ⟨j, hj, ?_⟩
    rwa [hmax] at hle

end IntegralHelpers

section IntegralBeforeTop

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- If a sequence of stopping times localizes to `∞`, and every stopped semimartingale integral
`V · X^{ρ n}` agrees with `Y^{ρ n}`, then `Y` is a semimartingale integral `V · X`. -/
theorem isSemimartingaleIntegral_of_forall_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P)
    {X V Y : ℝ≥0 → Ω → ℝ} {ρ : ℕ → Ω → WithTop ℝ≥0} (hρ : IsLocalizingSequence 𝓕 ρ P)
    (hY : ∀ n, IsSemimartingaleIntegral 𝓕 P (stoppedProcess X (ρ n)) V (stoppedProcess Y (ρ n))) :
    IsSemimartingaleIntegral 𝓕 P X V Y := by
  classical
  -- The semi-martingale `X` and a canonical decomposition `X = M + A`.
  have hXsm : IsContinuousSemimartingale 𝓕 P X :=
    isContinuousSemimartingale_of_forall_stoppedProcess h𝓕 hρ fun n ↦
      (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 (hY n)).1
  obtain ⟨M, A, hXdec⟩ := hXsm
  -- The stopped canonical decompositions of `X^{ρ n}`.
  have hX_n (n : ℕ) : IsContinuousSemimartingaleDecomposition 𝓕 P (stoppedProcess X (ρ n))
      (stoppedProcess M (ρ n)) (stoppedProcess A (ρ n)) :=
    IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hXdec (hρ.isStoppingTime n)
  -- For each `n`, choose a representative `Vn n` in `L(X^{ρ n})` for `V`.
  have hdata (n : ℕ) : ∃ Vn : ℝ≥0 → Ω → ℝ,
      IsSemimartingaleIntegrand 𝓕 P (stoppedProcess X (ρ n)) Vn ∧
        (∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P (stoppedProcess M (ρ n))
            (stoppedProcess A (ρ n)) ω, V s ω = Vn s ω) ∧
        IsSemimartingaleIntegral 𝓕 P (stoppedProcess X (ρ n)) Vn (stoppedProcess Y (ρ n)) := by
    obtain ⟨Mn, An, Vn, hXdecn, hVn, hVVn, hVnY⟩ := IsSemimartingaleIntegral.exists_integrand (hY n)
    obtain ⟨hMMn, hAAn⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hXdecn (hX_n n)
    have hμeq : ∀ᵐ ω ∂P,
        integratorMeasure 𝓕 P Mn An ω =
          integratorMeasure 𝓕 P (stoppedProcess M (ρ n)) (stoppedProcess A (ρ n)) ω :=
      integratorMeasure_eq_of_indistinguishable h𝓕 hXdecn.isContinuousLocalMartingale
        (hX_n n).isContinuousLocalMartingale hMMn hAAn
    have hVVn' : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P (stoppedProcess M (ρ n))
        (stoppedProcess A (ρ n)) ω, V s ω = Vn s ω := by
      filter_upwards [hVVn, hμeq] with ω h1 h2
      rwa [h2] at h1
    exact ⟨Vn, hVn, hVVn', hVnY⟩
  choose Vn hVn_int hVeqVn hVnY using hdata
  -- The stopped integrator measures are restrictions of the original integrator measure.
  have hcovMeas (n : ℕ) : ∀ᵐ ω ∂P,
      pathMeasure (fun s ↦ covariation 𝓕 P (stoppedProcess M (ρ n))
        (stoppedProcess M (ρ n)) s ω) =
        (pathMeasure fun s ↦ covariation 𝓕 P M M s ω).restrict
          {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ρ n ω} :=
    pathMeasure_covariation_stoppedProcess_eq h𝓕 hXdec.isContinuousLocalMartingale
      (hρ.isStoppingTime n)
  have hvarMeas (n : ℕ) : ∀ᵐ ω ∂P,
      pathVariationMeasure (fun s ↦ stoppedProcess A (ρ n) s ω) =
        (pathVariationMeasure fun s ↦ A s ω).restrict
          {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ρ n ω} :=
    pathVariationMeasure_stoppedProcess_eq hXdec.continuous_variation
      hXdec.hasLocallyFiniteVariation (ρ n)
  have hμn (n : ℕ) : ∀ᵐ ω ∂P,
      integratorMeasure 𝓕 P (stoppedProcess M (ρ n)) (stoppedProcess A (ρ n)) ω =
        (integratorMeasure 𝓕 P M A ω).restrict
          {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ρ n ω} := by
    filter_upwards [hcovMeas n, hvarMeas n] with ω h1 h2
    simp only [integratorMeasure, h1, h2]
    rw [← Measure.restrict_add]
  -- Each `Vn n` is a martingale integrand for the stopped martingale and a variation integrand for
  -- the stopped variation.
  have hMVn (n : ℕ) : IsMartingaleIntegrand 𝓕 P (stoppedProcess M (ρ n)) (Vn n) := by
    have hQn : IsCovariation 𝓕 P (stoppedProcess M (ρ n)) (stoppedProcess M (ρ n))
        (covariation 𝓕 P (stoppedProcess M (ρ n)) (stoppedProcess M (ρ n))) :=
      (isCovariation_covariation h𝓕 (hX_n n).isContinuousLocalMartingale
        (hX_n n).isContinuousLocalMartingale).1
    have hprog : IsStronglyProgressive 𝓕 (Vn n) := by
      obtain ⟨M0, A0, _, hMV0, _⟩ := hVn_int n
      exact hMV0.isStronglyProgressive
    exact ((isSemimartingaleIntegrand_iff h𝓕 (hX_n n) hQn hprog).1.mp (hVn_int n)).1
  have hAVn (n : ℕ) : IsVariationIntegrand 𝓕 P (stoppedProcess A (ρ n)) (Vn n) := by
    have hQn : IsCovariation 𝓕 P (stoppedProcess M (ρ n)) (stoppedProcess M (ρ n))
        (covariation 𝓕 P (stoppedProcess M (ρ n)) (stoppedProcess M (ρ n))) :=
      (isCovariation_covariation h𝓕 (hX_n n).isContinuousLocalMartingale
        (hX_n n).isContinuousLocalMartingale).1
    have hprog : IsStronglyProgressive 𝓕 (Vn n) := by
      obtain ⟨M0, A0, _, hMV0, _⟩ := hVn_int n
      exact hMV0.isStronglyProgressive
    exact ((isSemimartingaleIntegrand_iff h𝓕 (hX_n n) hQn hprog).1.mp (hVn_int n)).2
  -- The glued integrand `V'`: for each `ω`, use the first `n` with `t ≤ ρ n ω`.
  let maxTime : ℕ → Ω → WithTop ℝ≥0 :=
    fun n ω ↦ Finset.sup (Finset.range n) (fun j ↦ ρ j ω)
  let I : ℕ → ℝ≥0 → Set Ω := fun n t ↦
    {ω | (t : WithTop ℝ≥0) ≤ ρ n ω} \ ⋃ j ∈ Finset.range n, {ω | (t : WithTop ℝ≥0) ≤ ρ j ω}
  let V' : ℝ≥0 → Ω → ℝ := fun t ω ↦
    if h : ∃ n, (t : WithTop ℝ≥0) ≤ ρ n ω then Vn (Nat.find h) t ω else 0
  have mem_I_iff (n : ℕ) (t : ℝ≥0) (ω : Ω) :
      ω ∈ I n t ↔ (t : WithTop ℝ≥0) ≤ ρ n ω ∧ ∀ j < n, ¬ (t : WithTop ℝ≥0) ≤ ρ j ω := by
    simp only [I, Set.mem_sdiff, Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun j hj hle ↦ h2 ⟨j, hj, hle⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rintro ⟨j, hj, hle⟩; exact h2 j hj hle⟩
  have mem_I_find (t : ℝ≥0) (ω : Ω) (h : ∃ n, (t : WithTop ℝ≥0) ≤ ρ n ω) :
      ω ∈ I (Nat.find h) t := by
    rw [mem_I_iff]
    refine ⟨Nat.find_spec h, fun j hj hle ↦ ?_⟩
    exact Nat.find_min h hj hle
  -- The progressive pieces of the gluing.
  let U : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦
    ({ω | (t : WithTop ℝ≥0) ≤ ρ n ω}).indicator (Vn n t) ω
  let W : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦
    match n with
    | 0 => U 0 t ω
    | k + 1 => U (k + 1) t ω -
        ({ω | (t : WithTop ℝ≥0) ≤ maxTime (k + 1) ω}).indicator (U (k + 1) t) ω
  have hWprog (n : ℕ) : IsStronglyProgressive 𝓕 (W n) := by
    cases n with
    | zero =>
        exact isStronglyProgressive_indicator_stoppingTime (hMVn 0).isStronglyProgressive
          (hρ.isStoppingTime 0)
    | succ k =>
        have hU : IsStronglyProgressive 𝓕 (U (k + 1)) :=
          isStronglyProgressive_indicator_stoppingTime (hMVn (k + 1)).isStronglyProgressive
            (hρ.isStoppingTime (k + 1))
        have hmax : IsStoppingTime 𝓕 (maxTime (k + 1)) :=
          isStoppingTime_finset_sup hρ.isStoppingTime (k + 1)
        have hUmax : IsStronglyProgressive 𝓕
            (fun t ω ↦ ({ω | (t : WithTop ℝ≥0) ≤ maxTime (k + 1) ω}).indicator
              (U (k + 1) t) ω) :=
          isStronglyProgressive_indicator_stoppingTime hU hmax
        exact hU.sub hUmax
  have hW_eq_I (n : ℕ) (t : ℝ≥0) (ω : Ω) :
      W n t ω = (I n t).indicator (Vn n t) ω := by
    cases n with
    | zero =>
        have hI : I 0 t = {ω | (t : WithTop ℝ≥0) ≤ ρ 0 ω} := by
          ext ω
          simp [I]
        rw [hI]
    | succ k =>
        have hI : I (k + 1) t = {ω | (t : WithTop ℝ≥0) ≤ ρ (k + 1) ω} \
            {ω | (t : WithTop ℝ≥0) ≤ maxTime (k + 1) ω} := by
          ext ω
          simp only [I, maxTime, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
          constructor
          · rintro ⟨h1, h2⟩
            refine ⟨h1, ?_⟩
            intro hmax
            obtain ⟨j, hj, hlej⟩ :=
              (mem_iUnion_range_le_sup (Nat.succ_pos k) t ω).2 hmax
            exact h2 ⟨j, hj, hlej⟩
          · rintro ⟨h1, hmax⟩
            refine ⟨h1, ?_⟩
            rintro ⟨j, hj, hlej⟩
            exact hmax ((mem_iUnion_range_le_sup (Nat.succ_pos k) t ω).1 ⟨j, hj, hlej⟩)
        rw [hI]
        simp only [W, U, Set.indicator]
        by_cases h1 : (t : WithTop ℝ≥0) ≤ ρ (k + 1) ω <;>
          by_cases h2 : (t : WithTop ℝ≥0) ≤ maxTime (k + 1) ω <;> simp_all
  -- `V'` is strongly progressive.
  have hV'prog : IsStronglyProgressive 𝓕 V' := by
    let Upartial : ℕ → ℝ≥0 → Ω → ℝ := fun N t ω ↦ Finset.sum (Finset.range N) (fun n ↦ W n t ω)
    have hUpartial : ∀ N, IsStronglyProgressive 𝓕 (Upartial N) := by
      intro N
      exact IsStronglyProgressive.finsetSum (fun n _ ↦ hWprog n)
    refine isStronglyProgressive_of_tendsto hUpartial ?_
    rw [tendsto_pi_nhds]
    intro t
    rw [tendsto_pi_nhds]
    intro ω
    by_cases hex : ∃ n, (t : WithTop ℝ≥0) ≤ ρ n ω
    · let m := Nat.find hex
      have hmemI : ω ∈ I m t := mem_I_find t ω hex
      have hev : ∀ᶠ N in atTop, Upartial N t ω = V' t ω := by
        filter_upwards [Filter.eventually_gt_atTop m] with N hN
        have hsum : Finset.sum (Finset.range N) (fun n ↦ W n t ω) = W m t ω := by
          refine Finset.sum_eq_single m ?_ ?_
          · intro n _ hnm
            have hnot : ω ∉ I n t := by
              rcases lt_or_gt_of_ne hnm with hlt | hgt
              · intro hmem
                have hnotn : ¬ (t : WithTop ℝ≥0) ≤ ρ n ω := ((mem_I_iff m t ω).1 hmemI).2 n hlt
                exact absurd ((mem_I_iff n t ω).1 hmem).1 hnotn
              · intro hmem
                exact ((mem_I_iff n t ω).1 hmem).2 m hgt ((mem_I_iff m t ω).1 hmemI).1
            rw [hW_eq_I n t ω, Set.indicator_of_notMem hnot]
          · intro hm
            exact absurd (Finset.mem_range.mpr hN) hm
        dsimp only [Upartial]
        rw [hsum, hW_eq_I m t ω, Set.indicator_of_mem hmemI]
        dsimp [V']
        have hval : (if h : ∃ n, (t : WithTop ℝ≥0) ≤ ρ n ω then Vn (Nat.find h) t ω else 0) =
            Vn m t ω := by
          dsimp only [m]
          exact dite_eq_left hex
        exact hval.symm
      exact Tendsto.congr' (hev.mono fun N hN ↦ hN.symm) tendsto_const_nhds
    · have hzero_all : ∀ n, W n t ω = 0 := by
        intro n
        rw [hW_eq_I n t ω]
        have hnot : ω ∉ I n t := by
          intro hmem
          exact hex ⟨n, (mem_I_iff n t ω).1 hmem |>.1⟩
        rw [Set.indicator_of_notMem hnot]
      have hev : ∀ᶠ N in atTop, Upartial N t ω = V' t ω := by
        filter_upwards with N
        have hsum : Finset.sum (Finset.range N) (fun n ↦ W n t ω) = 0 := by
          apply Finset.sum_eq_zero
          intro n _
          exact hzero_all n
        dsimp only [Upartial]
        rw [hsum]
        dsimp [V']
        have hval : (if h : ∃ n, (t : WithTop ℝ≥0) ≤ ρ n ω then Vn (Nat.find h) t ω else 0) = 0 :=
          dite_eq_right hex
        exact hval.symm
      exact Tendsto.congr' (hev.mono fun N hN ↦ hN.symm) tendsto_const_nhds
  -- `V'` agrees with `Vn n` for the integrator measure of `X^{ρ n}`.
  have hV'Vn (n : ℕ) : ∀ᵐ ω ∂P,
      ∀ᵐ s ∂integratorMeasure 𝓕 P (stoppedProcess M (ρ n)) (stoppedProcess A (ρ n)) ω,
        V' s ω = Vn n s ω := by
    filter_upwards [hρ.mono, ae_all_iff.2 hμn, ae_all_iff.2 hVeqVn] with ω hmono hμω hVω
    have hmem : ∀ᵐ (s : ℝ≥0) ∂integratorMeasure 𝓕 P (stoppedProcess M (ρ n))
        (stoppedProcess A (ρ n)) ω, ((s : ℝ≥0) : WithTop ℝ≥0) ≤ ρ n ω := by
      rw [hμω n]
      exact (ae_restrict_iff' (measurableSet_le_withTop (ρ n ω))).2 (ae_of_all _ fun s hs ↦ hs)
    have hpiece : ∀ᵐ (s : ℝ≥0) ∂integratorMeasure 𝓕 P (stoppedProcess M (ρ n))
        (stoppedProcess A (ρ n)) ω,
        ∀ m ∈ Finset.range (n + 1), ((s : ℝ≥0) : WithTop ℝ≥0) ≤ ρ m ω → Vn m s ω = Vn n s ω := by
      rw [eventually_all_finset]
      intro m hm
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hle : ρ m ω ≤ ρ n ω := hmono hmn
      have hμnm : integratorMeasure 𝓕 P (stoppedProcess M (ρ m)) (stoppedProcess A (ρ m)) ω =
          (integratorMeasure 𝓕 P (stoppedProcess M (ρ n)) (stoppedProcess A (ρ n)) ω).restrict
            {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ρ m ω} := by
        rw [hμω m, hμω n, Measure.restrict_restrict_of_subset (fun s hs ↦ hs.trans hle)]
      have h1 : ∀ᵐ s ∂(integratorMeasure 𝓕 P (stoppedProcess M (ρ n))
          (stoppedProcess A (ρ n)) ω).restrict {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ρ m ω},
          V s ω = Vn m s ω := by
        rw [← hμnm]
        exact hVω m
      have h2 : ∀ᵐ s ∂(integratorMeasure 𝓕 P (stoppedProcess M (ρ n))
          (stoppedProcess A (ρ n)) ω).restrict {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ρ m ω},
          V s ω = Vn n s ω :=
        (hVω n).filter_mono ae_restrict_le
      have h3 : ∀ᵐ s ∂(integratorMeasure 𝓕 P (stoppedProcess M (ρ n))
          (stoppedProcess A (ρ n)) ω).restrict {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ρ m ω},
          Vn m s ω = Vn n s ω := by
        filter_upwards [h1, h2] with s hs1 hs2
        exact hs1.symm.trans hs2
      filter_upwards [ae_imp_of_ae_restrict h3] with s hs hle_s
      exact hs hle_s
    filter_upwards [hmem, hpiece] with s hs_mem hs_piece
    by_cases hex : ∃ k, (s : WithTop ℝ≥0) ≤ ρ k ω
    · let m := Nat.find hex
      have hspec : (s : WithTop ℝ≥0) ≤ ρ m ω := Nat.find_spec hex
      have hmle : m ≤ n := Nat.find_min' hex hs_mem
      have hV'eq : V' s ω = Vn m s ω := by
        dsimp [V']
        exact dite_eq_left hex
      rw [hV'eq]
      exact hs_piece m (Finset.mem_range.mpr (Nat.lt_succ_of_le hmle)) hspec
    · exact absurd ⟨n, hs_mem⟩ hex
  -- `V = V'` almost everywhere for the integrator measure of `X`.
  have hVV' : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, V s ω = V' s ω := by
    have hVn' (n : ℕ) : ∀ᵐ ω ∂P,
        ∀ᵐ s ∂integratorMeasure 𝓕 P (stoppedProcess M (ρ n)) (stoppedProcess A (ρ n)) ω,
          V s ω = V' s ω := by
      filter_upwards [hVeqVn n, hV'Vn n] with ω h1 h2
      filter_upwards [h1, h2] with s hs1 hs2
      exact hs1.trans hs2.symm
    filter_upwards [ae_all_iff.2 hμn, ae_all_iff.2 hVn', hρ.tendsto_top] with ω hμω hVω htop
    have hImp (n : ℕ) : ∀ᵐ (s : ℝ≥0) ∂integratorMeasure 𝓕 P M A ω,
        ((s : ℝ≥0) : WithTop ℝ≥0) ≤ ρ n ω → V s ω = V' s ω := by
      have h := hVω n
      rw [hμω n] at h
      exact (ae_restrict_iff' (measurableSet_le_withTop (ρ n ω))).1 h
    filter_upwards [ae_all_iff.2 hImp] with s hs
    obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top s))).exists
    exact hs n hn.le
  -- `V'` is in `L(X)`.
  have hQ : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) :=
    (isCovariation_covariation h𝓕 hXdec.isContinuousLocalMartingale
      hXdec.isContinuousLocalMartingale).1
  have hV'Vn_path (n : ℕ) : ∀ᵐ ω ∂P,
      ∀ᵐ s ∂pathMeasure (fun s ↦ covariation 𝓕 P (stoppedProcess M (ρ n))
        (stoppedProcess M (ρ n)) s ω), V' s ω = Vn n s ω := by
    filter_upwards [hV'Vn n] with ω hω
    exact (ae_add_measure_iff.mp (by simpa only [integratorMeasure] using hω)).1
  have hV'Vn_var (n : ℕ) : ∀ᵐ ω ∂P,
      ∀ᵐ s ∂pathVariationMeasure (fun s ↦ stoppedProcess A (ρ n) s ω), V' s ω = Vn n s ω := by
    filter_upwards [hV'Vn n] with ω hω
    exact (ae_add_measure_iff.mp (by simpa only [integratorMeasure] using hω)).2
  have hMV' : IsMartingaleIntegrand 𝓕 P M V' := by
    refine ⟨hV'prog, ?_⟩
    filter_upwards [ae_all_iff.2 (fun n ↦ (hMVn n).lt_top), ae_all_iff.2 hcovMeas,
      ae_all_iff.2 hV'Vn_path, hρ.tendsto_top] with ω hltω hcovω hpathω htop
    intro t
    obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
    have hle : Set.Ioc (0 : ℝ≥0) t ⊆ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ρ n ω} := by
      intro s hs
      exact (WithTop.coe_le_coe.mpr hs.2).trans hn.le
    have hcalc :
        ∫⁻ s in Set.Ioc 0 t, ‖V' s ω‖ₑ ^ 2 ∂pathMeasure (fun s ↦ covariation 𝓕 P M M s ω) =
          ∫⁻ s in Set.Ioc 0 t, ‖Vn n s ω‖ₑ ^ 2
            ∂pathMeasure (fun s ↦ covariation 𝓕 P (stoppedProcess M (ρ n))
              (stoppedProcess M (ρ n)) s ω) := by
      calc ∫⁻ s in Set.Ioc 0 t, ‖V' s ω‖ₑ ^ 2 ∂pathMeasure (fun s ↦ covariation 𝓕 P M M s ω)
          = ∫⁻ s in Set.Ioc 0 t, ‖V' s ω‖ₑ ^ 2
              ∂(pathMeasure (fun s ↦ covariation 𝓕 P M M s ω)).restrict
                {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ρ n ω} := by
            rw [Measure.restrict_restrict_of_subset hle]
          _ = ∫⁻ s in Set.Ioc 0 t, ‖V' s ω‖ₑ ^ 2
              ∂pathMeasure (fun s ↦ covariation 𝓕 P (stoppedProcess M (ρ n))
                (stoppedProcess M (ρ n)) s ω) := by
            rw [← hcovω n]
          _ = ∫⁻ s in Set.Ioc 0 t, ‖Vn n s ω‖ₑ ^ 2
              ∂pathMeasure (fun s ↦ covariation 𝓕 P (stoppedProcess M (ρ n))
                (stoppedProcess M (ρ n)) s ω) := by
            exact lintegral_congr_ae ((ae_restrict_of_ae (hpathω n)).mono fun s hs ↦
              congrArg (fun x : ℝ ↦ ‖x‖ₑ ^ 2) hs)
    calc increasingIntegral (fun s ω ↦ ‖V' s ω‖ₑ ^ 2) (covariation 𝓕 P M M) t ω
        = ∫⁻ s in Set.Ioc 0 t, ‖V' s ω‖ₑ ^ 2 ∂pathMeasure (fun s ↦ covariation 𝓕 P M M s ω) := rfl
      _ = ∫⁻ s in Set.Ioc 0 t, ‖Vn n s ω‖ₑ ^ 2
            ∂pathMeasure (fun s ↦ covariation 𝓕 P (stoppedProcess M (ρ n))
              (stoppedProcess M (ρ n)) s ω) := hcalc
      _ = increasingIntegral (fun s ω ↦ ‖Vn n s ω‖ₑ ^ 2)
            (covariation 𝓕 P (stoppedProcess M (ρ n)) (stoppedProcess M (ρ n))) t ω := rfl
      _ < ∞ := hltω n t
  have hAV' : IsVariationIntegrand 𝓕 P A V' := by
    refine ⟨hV'prog, ?_⟩
    filter_upwards [ae_all_iff.2 (fun n ↦ (hAVn n).lt_top), ae_all_iff.2 hvarMeas,
      ae_all_iff.2 hV'Vn_var, hρ.tendsto_top] with ω hltω hvarω hpathω htop
    intro t
    obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
    have hle : Set.Ioc (0 : ℝ≥0) t ⊆ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ρ n ω} := by
      intro s hs
      exact (WithTop.coe_le_coe.mpr hs.2).trans hn.le
    have hcalc :
        ∫⁻ s in Set.Ioc 0 t, ‖V' s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω) =
          ∫⁻ s in Set.Ioc 0 t, ‖Vn n s ω‖ₑ
            ∂pathVariationMeasure (fun s ↦ stoppedProcess A (ρ n) s ω) := by
      calc ∫⁻ s in Set.Ioc 0 t, ‖V' s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω)
          = ∫⁻ s in Set.Ioc 0 t, ‖V' s ω‖ₑ
              ∂(pathVariationMeasure (fun s ↦ A s ω)).restrict
                {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ ρ n ω} := by
            rw [Measure.restrict_restrict_of_subset hle]
          _ = ∫⁻ s in Set.Ioc 0 t, ‖V' s ω‖ₑ
              ∂pathVariationMeasure (fun s ↦ stoppedProcess A (ρ n) s ω) := by
            rw [← hvarω n]
          _ = ∫⁻ s in Set.Ioc 0 t, ‖Vn n s ω‖ₑ
              ∂pathVariationMeasure (fun s ↦ stoppedProcess A (ρ n) s ω) := by
            exact lintegral_congr_ae ((ae_restrict_of_ae (hpathω n)).mono fun s hs ↦
              congrArg (fun x : ℝ ↦ ‖x‖ₑ) hs)
    calc ∫⁻ s in Set.Ioc 0 t, ‖V' s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω)
        = ∫⁻ s in Set.Ioc 0 t, ‖Vn n s ω‖ₑ
            ∂pathVariationMeasure (fun s ↦ stoppedProcess A (ρ n) s ω) := hcalc
      _ < ∞ := hltω n t
  have hV'X : IsSemimartingaleIntegrand 𝓕 P X V' :=
    ((isSemimartingaleIntegrand_iff h𝓕 hXdec hQ hV'prog).1).2 ⟨hMV', hAV'⟩
  -- A version `Y₀` of `V' · X`.
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀ : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X V' Y₀ :=
    (exists_isSemimartingaleIntegral h𝓕).2 ((exists_isSemimartingaleIntegral h𝓕).1 hV'X)
  have hVV'symm : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P M A ω, V' s ω = V s ω := by
    filter_upwards [hVV'] with ω hω
    filter_upwards [hω] with s hs
    exact hs.symm
  have hY₀V : IsSemimartingaleIntegral 𝓕 P X V Y₀ :=
    IsSemimartingaleIntegral.congr_ae h𝓕 hXdec hY₀ hVV'symm
  -- The stopped versions of `Y` and `Y₀` are indistinguishable.
  have hVV'_n (n : ℕ) : ∀ᵐ ω ∂P,
      ∀ᵐ s ∂integratorMeasure 𝓕 P (stoppedProcess M (ρ n)) (stoppedProcess A (ρ n)) ω,
        V s ω = V' s ω := by
    filter_upwards [hVV', ae_all_iff.2 hμn] with ω h1 hμ
    rw [hμ n]
    exact ae_restrict_of_ae h1

  have hVV'_n_symm (n : ℕ) : ∀ᵐ ω ∂P,
      ∀ᵐ s ∂integratorMeasure 𝓕 P (stoppedProcess M (ρ n)) (stoppedProcess A (ρ n)) ω,
        V' s ω = V s ω := by
    filter_upwards [hVV'_n n] with ω hω
    filter_upwards [hω] with s hs
    exact hs.symm
  have hInd (n : ℕ) : Indistinguishable P (stoppedProcess Y (ρ n)) (stoppedProcess Y₀ (ρ n)) := by
    have hY₀V_n : IsSemimartingaleIntegral 𝓕 P (stoppedProcess X (ρ n)) V
        (stoppedProcess Y₀ (ρ n)) :=
      IsSemimartingaleIntegral.congr_ae h𝓕 (hX_n n)
        (IsSemimartingaleIntegral.stoppedProcess h𝓕 hY₀ (hρ.isStoppingTime n))
        (hVV'_n_symm n)
    exact isSemimartingaleIntegral_unique h𝓕 (hY n) hY₀V_n
  have hYY₀ : Indistinguishable P Y Y₀ := by
    have hall : ∀ᵐ ω ∂P, ∀ n, ∀ t : ℝ≥0,
        stoppedProcess Y (ρ n) t ω = stoppedProcess Y₀ (ρ n) t ω :=
      ae_all_iff.2 hInd
    filter_upwards [hρ.tendsto_top, hall] with ω htop hω t
    obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
    have h1 : stoppedProcess Y (ρ n) t ω = Y t ω := stoppedProcess_eq_of_le hn.le
    have h2 : stoppedProcess Y₀ (ρ n) t ω = Y₀ t ω := stoppedProcess_eq_of_le hn.le
    have h := hω n t
    rwa [h1, h2] at h
  exact IsSemimartingaleIntegral.congr h𝓕 hY₀V (Indistinguishable.refl P X) hYY₀.symm

/-- On `[0, ⊤)`, semimartingale integrals are the usual ones. -/
private lemma isSemimartingaleIntegralBefore_top_iff (h𝓕 : 𝓕.IsCompleteFor P)
    (X V Y : ℝ≥0 → Ω → ℝ) :
    IsSemimartingaleIntegralBefore 𝓕 P (fun _ ↦ ⊤) X V Y ↔
      IsSemimartingaleIntegral 𝓕 P X V Y := by
  constructor
  · rintro ⟨σ, hσ, hYσ⟩
    exact isSemimartingaleIntegral_of_forall_stoppedProcess h𝓕
      (isLocalizingSequence_of_isAnnouncedBy_top hσ) hYσ
  · intro hY
    exact ⟨fun n _ ↦ ((n : ℝ≥0) : WithTop ℝ≥0), isAnnouncedBy_top_const_nat,
      fun n ↦ IsSemimartingaleIntegral.stoppedProcess h𝓕 hY
        (isStoppingTime_const 𝓕 (n : ℝ≥0))⟩

/-- Check of the notions on `[0, ζ)`: for `ζ = ∞` they are the usual ones. -/
theorem before_top_iff (h𝓕 : 𝓕.IsCompleteFor P) (X Y V C : ℝ≥0 → Ω → ℝ) :
    (IsContinuousSemimartingaleBefore 𝓕 P (fun _ ↦ ⊤) X ↔ IsContinuousSemimartingale 𝓕 P X) ∧
      (IsSemimartingaleCovariationBefore 𝓕 P (fun _ ↦ ⊤) X Y C ↔ IsSemimartingaleCovariation 𝓕 P X Y C) ∧
      (IsSemimartingaleIntegralBefore 𝓕 P (fun _ ↦ ⊤) X V Y ↔ IsSemimartingaleIntegral 𝓕 P X V Y) :=
  ⟨isContinuousSemimartingaleBefore_top_iff h𝓕 X,
    isSemimartingaleCovariationBefore_top_iff h𝓕 X Y C,
    isSemimartingaleIntegralBefore_top_iff h𝓕 X V Y⟩

end IntegralBeforeTop

end Kallenberg.Internal.StochasticCalculus
