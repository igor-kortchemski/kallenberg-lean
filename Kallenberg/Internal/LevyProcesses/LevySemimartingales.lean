/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.CompensatorIndependenceCriteria
public import Kallenberg.Internal.Semimartingales.CanonicalDecomposition
public import Kallenberg.Internal.LevyProcesses.CutoffJumpSums

/-! # Lévy processes as semi-martingales and as special semi-martingales

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.SemimartingaleIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LevyProcesses

/-- A measurable function is measurable for a complete filtration if it is almost everywhere equal
to a measurable function. -/
private lemma measurable_of_ae_eq_of_isCompleteFor {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P) {t : ℝ≥0} {E : Type*} [MeasurableSpace E]
    {Y Z : Ω → E} (hY : Measurable[𝓕 t] Y) (hZY : Z =ᵐ[P] Y) : Measurable[𝓕 t] Z := by
  intro B hB
  have hNnull : P {ω | Z ω ≠ Y ω} = 0 := by
    have h := ae_iff.mp hZY
    simpa [ne_eq] using h
  have hNmeas : MeasurableSet[𝓕 t] {ω | Z ω ≠ Y ω} :=
    h𝓕.measurableSet_of_null t _ hNnull
  have hpre : Z ⁻¹' B =
      (Y ⁻¹' B ∩ {ω | Z ω ≠ Y ω}ᶜ) ∪ (Z ⁻¹' B ∩ {ω | Z ω ≠ Y ω}) := by
    ext ω
    by_cases hω : Z ω = Y ω
    · simp [hω]
    · simp [hω]
  rw [hpre]
  refine MeasurableSet.union ((hY hB).inter hNmeas.compl) ?_
  exact h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right hNnull)

/-! ### The martingale -/

/-- A process whose increments after `s` are functions of the increments of `X` after `s`, with a
mean linear in time, is a martingale after centering. -/
private lemma martingale_sub_mul_of_shift {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {X N : ℝ≥0 → Ω → ℝ}
    (hX𝓕 : HasIndepFutureIncrements X 𝓕 P) (hN : Adapted 𝓕 N) (hint : ∀ t, Integrable (N t) P) {κ : ℝ}
    (hmean : ∀ t : ℝ≥0, ∫ ω, N t ω ∂P = (t : ℝ) * κ)
    (hshift : ∀ s u : ℝ≥0, ∃ Φ : (ℝ≥0 → ℝ) → ℝ, Measurable Φ ∧
      ∀ᵐ ω ∂P, N (s + u) ω - N s ω = Φ fun r ↦ X (s + r) ω - X s ω) :
    Martingale (fun t ω ↦ N t ω - (t : ℝ) * κ) 𝓕 P := by
  refine ⟨fun t ↦ ((hN t).sub_const _).stronglyMeasurable, fun s t hst ↦ ?_⟩
  obtain ⟨u, rfl⟩ := exists_add_of_le hst
  obtain ⟨Φ, hΦ, hΦN⟩ := hshift s u
  have hXm : ∀ t, Measurable (X t) := fun t ↦ (hX𝓕.adapted t).mono (𝓕.le t) le_rfl
  let S : Ω → ℝ≥0 → ℝ := fun ω r ↦ X (s + r) ω - X s ω
  have hS : Measurable S := measurable_pi_iff.2 fun r ↦ (hXm _).sub (hXm _)
  have hDint : Integrable (fun ω ↦ N (s + u) ω - N s ω) P := (hint _).sub (hint _)
  have hΦint : Integrable (fun ω ↦ Φ (S ω)) P := hDint.congr hΦN
  have hΦsm : StronglyMeasurable[MeasurableSpace.comap S inferInstance] fun ω ↦ Φ (S ω) :=
    (hΦ.comp (comap_measurable S)).stronglyMeasurable
  have hcond : P[fun ω ↦ Φ (S ω) | 𝓕 s] =ᵐ[P] fun _ ↦ ∫ ω, Φ (S ω) ∂P :=
    condExp_indep_eq hS.comap_le (𝓕.le s) hΦsm (hX𝓕.indep s)
  have hΦmean : ∫ ω, Φ (S ω) ∂P = (u : ℝ) * κ := by
    rw [← integral_congr_ae hΦN, integral_sub (hint _) (hint _), hmean, hmean, NNReal.coe_add]
    ring
  have hNs : Integrable (fun ω ↦ N s ω - ((s + u : ℝ≥0) : ℝ) * κ) P := (hint s).sub (integrable_const _)
  have hsplit : (fun ω ↦ N (s + u) ω - ((s + u : ℝ≥0) : ℝ) * κ) =ᵐ[P]
      (fun ω ↦ N s ω - ((s + u : ℝ≥0) : ℝ) * κ) + fun ω ↦ Φ (S ω) := by
    filter_upwards [hΦN] with ω hω
    simp only [Pi.add_apply, S]
    rw [← hω]
    ring
  have hself : P[fun ω ↦ N s ω - ((s + u : ℝ≥0) : ℝ) * κ | 𝓕 s] = fun ω ↦ N s ω - ((s + u : ℝ≥0) : ℝ) * κ :=
    condExp_of_stronglyMeasurable (𝓕.le s) ((hN s).sub_const _).stronglyMeasurable hNs
  filter_upwards [condExp_congr_ae (m := 𝓕 s) hsplit, condExp_add hNs hΦint (𝓕 s), hcond] with ω h1 h2 h3
  rw [h1, h2, Pi.add_apply, hself, h3, hΦmean, NNReal.coe_add]
  ring

/-- The increments after `s` of the process without its cut-off jumps are a measurable function of
the increments of `X` after `s`. -/
private lemma exists_jumpCompensatedProcess_shift {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) (s u : ℝ≥0) :
    ∃ Φ : (ℝ≥0 → ℝ) → ℝ, Measurable Φ ∧ ∀ᵐ ω ∂P,
      subJumpSumProcess X (s + u) ω - subJumpSumProcess X s ω = Φ fun r ↦ X (s + r) ω - X s ω := by
  obtain ⟨J, hJm, -, hJc, -⟩ := exists_measurable_jumpFunctional (EuclideanSpace ℝ (Fin 1))
  refine ⟨fun y ↦ y u - cutoffMass u (J fun r ↦ toEuclideanOne (y r)), ?_, ?_⟩
  · exact (measurable_pi_apply u).sub ((measurable_cutoffMass u).comp (hJm.comp
      (measurable_pi_iff.2 fun r ↦ measurable_toEuclideanOne.comp (measurable_pi_apply r))))
  · filter_upwards [hcad] with ω hω
    have hsh := isCadlag_shift_sub hω s
    have hJ : J (fun r ↦ toEuclideanOne (X (s + r) ω - X s ω)) =
        jumpPointMeasure fun r ↦ toEuclideanOne (X (s + r) ω - X s ω) :=
      hJc _ (hsh.continuous_comp continuous_toEuclideanOne)
    rw [hJ, ← tsum_largeJumpCutoff_eq_cutoffMass hsh u, ← tsum_largeJumpCutoff_shift hω s u]
    simp only [subJumpSumProcess, jumpSumProcess]
    ring

/-! ### Two integrability conditions on a Lévy measure -/

/-- For a Lévy measure on `ℝ`, `x² ∧ |x|` is integrable iff `|x|` is integrable on `{|x| > 1}`. -/
private lemma lintegral_min_sq_enorm_lt_top_iff {ν : Measure ℝ} (hν : ν.IsLevyMeasure) :
    ∫⁻ x, min (‖x‖ₑ ^ 2) ‖x‖ₑ ∂ν < ∞ ↔ ∫⁻ x in {x | 1 < |x|}, ‖x‖ₑ ∂ν < ∞ := by
  have hA : MeasurableSet {x : ℝ | 1 < |x|} := measurableSet_lt measurable_const (by fun_prop)
  have h1 : ∀ x : ℝ, 1 < |x| → (1 : ℝ≥0∞) ≤ ‖x‖ₑ := fun x hx ↦ by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hx.le
  constructor
  · intro h
    refine lt_of_le_of_lt ?_ h
    refine (setLIntegral_mono' hA fun x hx ↦ ?_).trans (setLIntegral_le_lintegral _ _)
    refine le_min ?_ le_rfl
    calc ‖x‖ₑ = 1 * ‖x‖ₑ := (one_mul _).symm
      _ ≤ ‖x‖ₑ * ‖x‖ₑ := by gcongr; exact h1 x hx
      _ = ‖x‖ₑ ^ 2 := (sq _).symm
  · intro h
    rw [← lintegral_add_compl _ hA]
    refine ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt (lintegral_mono fun x ↦ min_le_right _ _) h, ?_⟩
    refine lt_of_le_of_lt ?_ hν.lintegral_lt_top
    refine (setLIntegral_mono' hA.compl fun x hx ↦ ?_).trans (setLIntegral_le_lintegral _ _)
    have h2 : ‖x‖ₑ ≤ 1 := by
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (not_lt.1 hx)
    refine le_min (min_le_left _ _) ((min_le_right _ _).trans h2)

section StoppedJumps

open Kallenberg.Internal.StochasticCalculus Kallenberg.Internal.Compensator

/-! ### Jumps and variation of a stopped path -/

/-- Up to the stopping time, the jumps of a stopped path are those of the path. -/
private lemma pathJump_stoppedProcess_of_le {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω} (hA : IsCadlag fun s ↦ A s ω)
    {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ τ ω) :
    pathJump (fun s ↦ stoppedProcess A τ s ω) t = pathJump (fun s ↦ A s ω) t :=
  (Kallenberg.Internal.Semimartingales.pathJump_stoppedPath hA τ t).trans (ite_eq_left ht)

/-- The jumps up to the stopping time are bounded by the variation of the stopped path. -/
private lemma tsum_enorm_pathJump_stopped_le {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hA : IsCadlag fun s ↦ A s ω) (τ : Ω → WithTop ℝ≥0) :
    (∑' s : ℝ≥0, if (s : WithTop ℝ≥0) ≤ τ ω then ‖pathJump (fun r ↦ A r ω) s‖ₑ else 0) ≤
      eVariationOn (fun t ↦ stoppedProcess A τ t ω) Set.univ := by
  refine le_trans (ENNReal.tsum_le_tsum fun s ↦ ?_)
    (Kallenberg.Internal.Semimartingales.tsum_enorm_pathJump_le_eVariationOn (Kallenberg.Internal.Semimartingales.isCadlag_stoppedProcess hA τ))
  split_ifs with hs
  · rw [pathJump_stoppedProcess_of_le hA hs]
  · exact zero_le

/-! ### The compensator of the jump measure, stopped -/

/-- A marked random measure whose intensity is finite on bounded sets is locally integrable. -/
private lemma isLocallyIntegrableMeasure_of_bind {Ω S : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace S] [Bornology S]
    {𝓕 : Filtration ℝ≥0 m} {ξ : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedRandomMeasure ξ)
    (hμbf : (P.bind ξ).IsBoundedlyFinite) : IsLocallyIntegrableMeasure 𝓕 P ξ := by
  intro B hB hb
  have hfin : ∀ ω (t : ℝ≥0), ξ ω (Set.Ioc 0 t ×ˢ B) ≠ ∞ := fun ω t ↦
    ((hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded ((Metric.isBounded_Ioc 0 t).prod hb)).ne
  refine ⟨fun (n : ℕ) (_ : Ω) ↦ ((n : ℝ≥0) : WithTop ℝ≥0), isLocalizingSequence_natCast 𝓕 P, fun n ↦ ?_⟩
  have hle : ∀ ω, terminalValue (stoppedProcess (markProcess ξ B)
      (fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0))) ω ≤ ξ ω (Set.Ioc 0 (n : ℝ≥0) ×ˢ B) := by
    intro ω
    refine iSup_le fun t ↦ ?_
    have h1 : stoppedProcess (markProcess ξ B) (fun _ : Ω ↦ ((n : ℝ≥0) : WithTop ℝ≥0)) t ω =
        markProcess ξ B (min t n) ω := by
      rw [stoppedProcess, ← WithTop.coe_min, Kallenberg.Internal.StochasticCalculus.WithTop.untopA_coe_nnreal]
    rw [h1, markProcess, ENNReal.ofReal_toReal (hfin ω _)]
    exact measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right (min_le_right _ _)) subset_rfl)
  refine lt_of_le_of_lt (lintegral_mono hle) ?_
  rw [← Measure.bind_apply (measurableSet_Ioc.prod hB) hξ.measurable.aemeasurable]
  exact hμbf.measure_lt_top_of_isBounded ((Metric.isBounded_Ioc 0 (n : ℝ≥0)).prod hb)

/-- The stochastic interval `(0, τ]` is predictable. -/
private lemma measurableSet_predictable_stopped {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ τ p.2} := by
  have h1 : MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | τ p.2 < p.1} :=
    Kallenberg.Internal.Compensator.measurableSet_predictable_lt_time hτ
  have h2 : MeasurableSet[𝓕.predictable] (Set.Ioi (0 : ℝ≥0) ×ˢ (Set.univ : Set Ω)) :=
    measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := (0 : ℝ≥0)) MeasurableSet.univ
  have hEq : {p : ℝ≥0 × Ω | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ τ p.2} =
      Set.Ioi (0 : ℝ≥0) ×ˢ (Set.univ : Set Ω) ∩ {p : ℝ≥0 × Ω | τ p.2 < p.1}ᶜ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true,
      Set.mem_compl_iff]
    exact and_congr_right fun _ ↦ not_lt.symm
  rw [hEq]
  exact h2.inter h1.compl

private lemma measurable_lebesgueNNReal_stopped {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable fun ω ↦ lebesgueNNReal {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω} := by
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  exact measurable_measure_prodMk_right
    (Kallenberg.Internal.Compensator.node_predictable_le_product 𝓕 _ (measurableSet_predictable_stopped hτ))

/-- The compensation formula for the jumps up to a stopping time, when the compensator is `λ ⊗ κ`.
-/
private lemma lintegral_stopped_marks_eq {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {ζ : Ω → Measure (ℝ≥0 × S)} {κ : Measure S} [SFinite κ]
    (hζ : IsMarkedRandomMeasure ζ) (hadapted : IsAdaptedMeasure 𝓕 ζ)
    (hbf : (lebesgueNNReal.prod κ).IsBoundedlyFinite) (hbind : P.bind ζ = lebesgueNNReal.prod κ)
    (hindep : ∀ t : ℝ≥0, Indep (MeasurableSpace.comap (fun ω ↦ (ζ ω).restrict (Set.Ioi t ×ˢ Set.univ)) inferInstance)
      (𝓕 t) P) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, ∫⁻ p, {p : ℝ≥0 × Ω | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ τ p.2}.indicator 1 (p.1, ω) * f p.2 ∂ζ ω ∂P =
      (∫⁻ ω, lebesgueNNReal {s | 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω} ∂P) * ∫⁻ x, f x ∂κ := by
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let D : Set (ℝ≥0 × Ω) := {p | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ τ p.2}
  have hD : MeasurableSet[𝓕.predictable] D := measurableSet_predictable_stopped hτ
  have hμ0 : (lebesgueNNReal.prod κ) ({0} ×ˢ Set.univ) = 0 := by
    rw [← hbind, Measure.bind_apply ((measurableSet_singleton _).prod MeasurableSet.univ) hζ.measurable.aemeasurable]
    simp [hζ.measure_zero]
  have hcomp := isCompensatorMeasure_const hζ hadapted hbf hμ0 hbind hindep
  have hlocint : IsLocallyIntegrableMeasure 𝓕 P ζ := isLocallyIntegrableMeasure_of_bind hζ (by rwa [hbind])
  have hpred : IsPredictableMeasure 𝓕 fun _ : Ω ↦ lebesgueNNReal.prod κ := fun B hB hb ↦
    (hcomp.isCompensator B hB hb).isPredictable
  let V : ℝ≥0 → Ω → S → ℝ≥0∞ := fun t ω s ↦ D.indicator 1 (t, ω) * f s
  have hV : IsPredictableOnMarks 𝓕 V :=
    Kallenberg.Internal.Compensator.isPredictableOnMarks_mul (v := fun t ω ↦ D.indicator 1 (t, ω))
      (Measurable.indicator (@measurable_const _ _ _ 𝓕.predictable 1) hD) hf
  have hkey := (Kallenberg.Internal.Compensator.isCompensatorMeasure_iff_lintegral_eq h𝓕 hζ hadapted hlocint
    hcomp.isMarkedRandomMeasure hpred).1 hcomp V hV
  refine hkey.trans ?_
  have hDm : MeasurableSet D := Kallenberg.Internal.Compensator.node_predictable_le_product 𝓕 _ hD
  have hsec : ∀ ω, MeasurableSet {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω} := fun ω ↦
    (measurable_id.prodMk measurable_const : Measurable fun s : ℝ≥0 ↦ (s, ω)) hDm
  have hinner : ∀ ω, markedLIntegral V (fun _ ↦ lebesgueNNReal.prod κ) ω =
      lebesgueNNReal {s | 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω} * ∫⁻ x, f x ∂κ := by
    intro ω
    have h1 : (fun s : ℝ≥0 ↦ D.indicator (1 : ℝ≥0 × Ω → ℝ≥0∞) (s, ω)) =
        {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω}.indicator 1 := by
      funext s
      simp only [Set.indicator, D, Set.mem_ofPred_eq, Pi.one_apply]
    simp only [markedLIntegral, V]
    have h2 : Measurable fun s : ℝ≥0 ↦ D.indicator (1 : ℝ≥0 × Ω → ℝ≥0∞) (s, ω) := by
      rw [h1]
      exact measurable_one.indicator (hsec ω)
    rw [lintegral_prod_mul (f := fun s : ℝ≥0 ↦ D.indicator (1 : ℝ≥0 × Ω → ℝ≥0∞) (s, ω)) h2.aemeasurable
      hf.aemeasurable, h1, lintegral_indicator_one (hsec ω)]
  simp only [hinner]
  exact lintegral_mul_const'' _ (measurable_lebesgueNNReal_stopped hτ).aemeasurable

/-- The set of the times in `(0, τ]` has positive Lebesgue measure if `τ > 0`. -/
private lemma lebesgueNNReal_setOf_pos_le_pos {τ : WithTop ℝ≥0} (hτ : 0 < τ) :
    0 < lebesgueNNReal {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ} := by
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ (δ : WithTop ℝ≥0) ≤ τ := by
    induction τ with
    | top => exact ⟨1, one_pos, le_top⟩
    | coe a => exact ⟨a, by exact_mod_cast hτ, le_rfl⟩
  have hsub : Set.Ioc 0 δ ⊆ {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ} := fun s hs ↦
    ⟨hs.1, (WithTop.coe_le_coe.2 hs.2).trans hδ⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  simpa using hδ0

end StoppedJumps

/-! ### Lévy processes are semi-martingales -/

section Main

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

private lemma continuous_coe_mul (β : ℝ) : Continuous fun t : ℝ≥0 ↦ (t : ℝ) * β := by fun_prop

private lemma locallyBoundedVariationOn_coe_mul (β : ℝ) :
    LocallyBoundedVariationOn (fun t : ℝ≥0 ↦ (t : ℝ) * β) Set.univ := by
  have h := Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_const_mul
    (Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_of_monotone (x := fun t : ℝ≥0 ↦ (t : ℝ))
      NNReal.coe_mono) β
  simpa only [mul_comm] using h

private lemma jumpSumProcess_zero (X : ℝ≥0 → Ω → ℝ) (ω : Ω) : jumpSumProcess X 0 ω = 0 := by
  have h : ∀ s : Set.Iic (0 : ℝ≥0), largeJumpCutoff (pathJump (fun r ↦ X r ω) (s : ℝ≥0)) = 0 := by
    rintro ⟨s, hs⟩
    have hs0 : s = 0 := le_antisymm hs zero_le
    subst hs0
    rw [Kallenberg.Internal.Compensator.pathJump_zero]
    exact largeJumpCutoff_eq_zero_of_abs_le_one (by norm_num)
  simp only [jumpSumProcess, h, tsum_zero]

omit [𝓕.IsRightContinuous] in
/-- The decomposition of a real Lévy process for `𝓕`: the process without its cut-off jumps,
centered, is a martingale, and the rest has locally finite variation. -/
private lemma exists_isSemimartingaleDecomposition (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsLevyProcess X P) (hX𝓕 : HasIndepFutureIncrements X 𝓕 P)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    ∃ (T : LevyTriple 1) (β : ℝ), HasCharacteristics ((P.map (X 1)).map toEuclideanOne) T ∧
      (∀ t : ℝ≥0, Integrable (subJumpSumProcess X t) P ∧
        ∫ ω, subJumpSumProcess X t ω ∂P = (t : ℝ) * β) ∧
      IsSemimartingaleDecomposition 𝓕 P X (fun t ω ↦ subJumpSumProcess X t ω - (t : ℝ) * β)
        (fun t ω ↦ jumpSumProcess X t ω + (t : ℝ) * β) ∧
      ∀ ζ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1))), Measurable ζ →
        (∀ᵐ ω ∂P, ζ ω = jumpPointMeasure fun r ↦ toEuclideanOne (X r ω)) →
          P.bind ζ = levyIntensity T.levy := by
  have hXm : ∀ t, Measurable (X t) := fun t ↦ (hX𝓕.adapted t).mono (𝓕.le t) le_rfl
  obtain ⟨hL, hLcad, hLvar, -⟩ := jumpSumProcess_properties h𝓕 hX𝓕.adapted hcad
  obtain ⟨T, β, hT, hmean, hζ⟩ := exists_mean_and_intensity hXm hX hcad fun t ↦ (hL t).mono (𝓕.le t) le_rfl
  have hM : Adapted 𝓕 (subJumpSumProcess X) := fun t ↦ (hX𝓕.adapted t).sub (hL t)
  have hmart := martingale_sub_mul_of_shift hX𝓕 hM (fun t ↦ (hmean t).1) (fun t ↦ (hmean t).2)
    (exists_jumpCompensatedProcess_shift hcad)
  refine ⟨T, β, hT, hmean, ?_, hζ⟩
  refine
    { adapted := hX𝓕.adapted
      isLocalMartingale := (Kallenberg.Internal.Compensator.isLocalMartingale_examples (𝓕 := 𝓕) (P := P)).1 _ hmart
      isCadlag_martingale := ?_
      adapted_variation := fun t ↦ (hL t).add_const _
      isCadlag_variation := ?_
      zero_variation := .of_forall fun ω ↦ by simp [jumpSumProcess_zero]
      hasLocallyFiniteVariation := ?_
      indistinguishable := .of_forall fun ω t ↦ by simp only [subJumpSumProcess]; ring }
  · filter_upwards [hcad, hLcad] with ω h1 h2
    exact (h1.fun_sub h2).fun_sub (continuous_coe_mul β).isCadlag
  · filter_upwards [hLcad] with ω h2
    exact h2.fun_add (continuous_coe_mul β).isCadlag
  · filter_upwards [hLvar] with ω h2
    exact Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_add h2 (locallyBoundedVariationOn_coe_mul β)

omit [𝓕.IsRightContinuous] in
/-- [kallenberg2021], before Theorem 20.4: a real Lévy process for the filtration `𝓕`, with almost
surely right-continuous paths with left limits, is a semi-martingale. It is not enough that `X` is a
Lévy process adapted to `𝓕`: a Brownian motion is not a semi-martingale if all the σ-fields of the
filtration are equal. -/
theorem isSemimartingale_of_isLevyProcess (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsLevyProcess X P)
    (hX𝓕 : HasIndepFutureIncrements X 𝓕 P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) : IsSemimartingale 𝓕 P X := by
  obtain ⟨T, β, -, -, hdec, -⟩ := exists_isSemimartingaleDecomposition h𝓕 hX hX𝓕 hcadlag
  exact ⟨_, _, hdec⟩

/-! ### Integrability of the sum of the cut-off jumps -/

omit [IsProbabilityMeasure P] in
/-- The mean of the sum over the large jumps up to time `t` of a function of the jump. -/
private lemma lintegral_setLIntegral_levyBigSet
    {ζ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))} (hζ : Measurable ζ)
    {ν : Measure (EuclideanSpace ℝ (Fin 1))} [SFinite ν] (hbind : P.bind ζ = levyIntensity ν) (t : ℝ≥0)
    {h : JumpVector (EuclideanSpace ℝ (Fin 1)) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ ω, ∫⁻ p in Set.Ioc 0 t ×ˢ levyBigSet, h p.2 ∂ζ ω ∂P =
      (t : ℝ≥0∞) * ∫⁻ x in levyBigSet, h x ∂(ν.comap JumpVector.val) := by
  have hA : MeasurableSet (Set.Ioc 0 t ×ˢ levyBigSet) := measurableSet_Ioc.prod measurableSet_levyBigSet
  have hhA : Measurable ((Set.Ioc 0 t ×ˢ levyBigSet).indicator
      fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)) ↦ h p.2) := (hh.comp measurable_snd).indicator hA
  have h1 : (Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin 1))))).indicator
      (fun p ↦ levyBigSet.indicator h p.2) = (Set.Ioc 0 t ×ˢ levyBigSet).indicator fun p ↦ h p.2 := by
    funext p
    by_cases h1 : p.1 ∈ Set.Ioc 0 t <;> by_cases h2 : p.2 ∈ levyBigSet <;>
      simp only [Set.indicator, Set.mem_prod, h1, h2, Set.mem_univ, and_true, and_false, ite_true, ite_false]
  simp only [← lintegral_indicator hA]
  rw [← Measure.lintegral_bind hζ.aemeasurable hhA.aemeasurable, hbind, ← h1,
    lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
    setLIntegral_levyIntensity_Ioc_prod_univ t (hh.indicator measurableSet_levyBigSet),
    lintegral_indicator measurableSet_levyBigSet]

omit [IsProbabilityMeasure P] in
/-- If the cutoff is integrable for the Lévy measure, then the sum of the cut-off jumps is
integrable, with a mean linear in time. -/
private lemma exists_mean_jumpSumProcess {X : ℝ≥0 → Ω → ℝ} (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    {ζ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))} (hζ : Measurable ζ)
    (hζX : ∀ᵐ ω ∂P, ζ ω = jumpPointMeasure fun r ↦ toEuclideanOne (X r ω))
    {ν : Measure (EuclideanSpace ℝ (Fin 1))} [SFinite ν] (hbind : P.bind ζ = levyIntensity ν)
    (hν : ∫⁻ x : JumpVector (EuclideanSpace ℝ (Fin 1)), ‖largeJumpCutoff (x.val 0)‖ₑ ∂(ν.comap JumpVector.val) < ∞) :
    ∃ γ : ℝ, ∀ t : ℝ≥0, Integrable (jumpSumProcess X t) P ∧ ∫ ω, jumpSumProcess X t ω ∂P = (t : ℝ) * γ := by
  let g : JumpVector (EuclideanSpace ℝ (Fin 1)) → ℝ := fun x ↦ largeJumpCutoff (x.val 0)
  have hg : Measurable g := measurable_largeJumpCutoff_val.comp (measurable_const (a := (0 : ℝ≥0)) |>.prodMk measurable_id)
  -- the integral of one of the two parts of the cutoff
  have key : ∀ h : JumpVector (EuclideanSpace ℝ (Fin 1)) → ℝ≥0∞, Measurable h → (∀ x, h x ≤ ‖g x‖ₑ) → ∀ t : ℝ≥0,
      Integrable (fun ω ↦ (∫⁻ p in Set.Ioc 0 t ×ˢ levyBigSet, h p.2 ∂ζ ω).toReal) P ∧
        ∫ ω, (∫⁻ p in Set.Ioc 0 t ×ˢ levyBigSet, h p.2 ∂ζ ω).toReal ∂P =
          (t : ℝ) * (∫⁻ x in levyBigSet, h x ∂(ν.comap JumpVector.val)).toReal := by
    intro h hh hle t
    have hA : MeasurableSet (Set.Ioc 0 t ×ˢ levyBigSet) := measurableSet_Ioc.prod measurableSet_levyBigSet
    have hmeas : Measurable fun ω ↦ ∫⁻ p in Set.Ioc 0 t ×ˢ levyBigSet, h p.2 ∂ζ ω := by
      simp only [← lintegral_indicator hA]
      exact (Measure.measurable_lintegral ((hh.comp measurable_snd).indicator hA)).comp hζ
    have hfin : ∫⁻ x in levyBigSet, h x ∂(ν.comap JumpVector.val) ≠ ∞ :=
      ((setLIntegral_le_lintegral _ _).trans (lintegral_mono hle)).trans_lt hν |>.ne
    have hmean := lintegral_setLIntegral_levyBigSet hζ hbind t hh
    have hne : ∫⁻ ω, ∫⁻ p in Set.Ioc 0 t ×ˢ levyBigSet, h p.2 ∂ζ ω ∂P ≠ ∞ := by
      rw [hmean]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top hfin
    refine ⟨integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hne, ?_⟩
    rw [integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hne), hmean, ENNReal.toReal_mul, ENNReal.coe_toReal]
  have hpos := key (fun x ↦ ENNReal.ofReal (g x)) hg.ennreal_ofReal fun x ↦ by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have hneg := key (fun x ↦ ENNReal.ofReal (-g x)) hg.neg.ennreal_ofReal fun x ↦ by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (neg_le_abs _)
  refine ⟨(∫⁻ x in levyBigSet, ENNReal.ofReal (g x) ∂(ν.comap JumpVector.val)).toReal -
    (∫⁻ x in levyBigSet, ENNReal.ofReal (-g x) ∂(ν.comap JumpVector.val)).toReal, fun t ↦ ?_⟩
  have heq : jumpSumProcess X t =ᵐ[P] fun ω ↦
      (∫⁻ p in Set.Ioc 0 t ×ˢ levyBigSet, ENNReal.ofReal (g p.2) ∂ζ ω).toReal -
        (∫⁻ p in Set.Ioc 0 t ×ˢ levyBigSet, ENNReal.ofReal (-g p.2) ∂ζ ω).toReal := by
    filter_upwards [hcad, hζX] with ω h1 h2
    rw [h2]
    exact tsum_largeJumpCutoff_eq_cutoffMass h1 t
  refine ⟨((hpos t).1.sub (hneg t).1).congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, integral_sub (hpos t).1 (hneg t).1, (hpos t).2, (hneg t).2]
  ring

/-- An integrable real Lévy process for `𝓕`, with a mean linear in time, is a special
semi-martingale. -/
private lemma isSpecialSemimartingale_of_integrable (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX𝓕 : HasIndepFutureIncrements X 𝓕 P) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) {κ : ℝ}
    (hint : ∀ t : ℝ≥0, Integrable (X t) P ∧ ∫ ω, X t ω ∂P = (t : ℝ) * κ) :
    IsSpecialSemimartingale 𝓕 P X := by
  have hmart := martingale_sub_mul_of_shift hX𝓕 hX𝓕.adapted (fun t ↦ (hint t).1) (fun t ↦ (hint t).2)
    fun s u ↦ ⟨fun y ↦ y u, measurable_pi_apply u, .of_forall fun ω ↦ rfl⟩
  have hloc := (Kallenberg.Internal.Compensator.isLocalMartingale_examples (𝓕 := 𝓕) (P := P)).1 _ hmart
  have hMcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω - (t : ℝ) * κ := by
    filter_upwards [hcad] with ω h1
    exact h1.fun_sub (continuous_coe_mul κ).isCadlag
  have hAad : Adapted 𝓕 fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ) * κ := fun t ↦ measurable_const
  have hAcad : ∀ᵐ _ω ∂P, IsCadlag fun t : ℝ≥0 ↦ (t : ℝ) * κ := .of_forall fun _ ↦ (continuous_coe_mul κ).isCadlag
  have hAvar : HasLocallyFiniteVariation P fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ) * κ :=
    .of_forall fun _ ↦ locallyBoundedVariationOn_coe_mul κ
  refine (Kallenberg.Internal.Semimartingales.isSpecialSemimartingale_iff_and_unique h𝓕).1.2
    ⟨fun t ω ↦ X t ω - (t : ℝ) * κ, fun t _ ↦ (t : ℝ) * κ, ?_, ?_⟩
  · exact
      { adapted := hX𝓕.adapted
        isLocalMartingale := hloc
        isCadlag_martingale := hMcad
        adapted_variation := hAad
        isCadlag_variation := hAcad
        zero_variation := .of_forall fun ω ↦ by simp
        hasLocallyFiniteVariation := hAvar
        indistinguishable := .of_forall fun ω t ↦ by simp }
  · refine Kallenberg.Internal.Semimartingales.hasLocallyIntegrableVariation_of_abs_pathJump_le h𝓕 hAad hAcad hAvar hloc hMcad
      (Kallenberg.Internal.StochasticCalculus.isLocalizingSequence_natCast 𝓕 P) (C := fun _ ↦ 0) ?_
    refine .of_forall fun ω n t _ _ ↦ ?_
    have h0 : pathJump (fun s : ℝ≥0 ↦ (s : ℝ) * κ) t = 0 := by
      have hl : Function.leftLim (fun s : ℝ≥0 ↦ (s : ℝ) * κ) t = (t : ℝ) * κ :=
        ((continuous_coe_mul κ).continuousAt.continuousWithinAt (s := Set.Iic t)).leftLim_eq
      rw [pathJump, hl, sub_self]
    rw [h0]
    simp

/-! ### The jump measure of a Lévy process for a filtration -/

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The jump measure of a Lévy process for `𝓕` has a version that is a marked random measure,
adapted, and whose part after `t` is independent of `𝓕 t`. -/
private lemma exists_isMarkedRandomMeasure_jump (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX𝓕 : HasIndepFutureIncrements X 𝓕 P) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) :
    ∃ ζ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1))), IsMarkedRandomMeasure ζ ∧
      IsAdaptedMeasure 𝓕 ζ ∧ (∀ᵐ ω ∂P, ζ ω = jumpPointMeasure fun r ↦ toEuclideanOne (X r ω)) ∧
      ∀ t : ℝ≥0, Indep (MeasurableSpace.comap (fun ω ↦ (ζ ω).restrict (Set.Ioi t ×ˢ Set.univ)) inferInstance)
        (𝓕 t) P := by
  obtain ⟨J, hJm, -, hJc, hJp⟩ := exists_measurable_jumpFunctional (EuclideanSpace ℝ (Fin 1))
  have hXm : ∀ t, Measurable (X t) := fun t ↦ (hX𝓕.adapted t).mono (𝓕.le t) le_rfl
  let ζ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1))) := fun ω ↦ J fun r ↦ toEuclideanOne (X r ω)
  have hζ : Measurable ζ := hJm.comp (measurable_pi_iff.2 fun r ↦ measurable_toEuclideanOne.comp (hXm r))
  have hζX : ∀ᵐ ω ∂P, ζ ω = jumpPointMeasure fun r ↦ toEuclideanOne (X r ω) := by
    filter_upwards [hcad] with ω hω
    exact hJc _ (hω.continuous_comp continuous_toEuclideanOne)
  refine ⟨ζ, ⟨hζ, fun ω ↦ (hJp _).2.2.1, fun ω ↦ (hJp _).2.1⟩, ?_, hζX, ?_⟩
  · intro B hB hb t
    have hA : MeasurableSet (Set.Ioc 0 t ×ˢ B) := measurableSet_Ioc.prod hB
    let Y : Ω → ℝ≥0 → EuclideanSpace ℝ (Fin 1) := fun ω u ↦
      toEuclideanOne (X (min (max u 0) t) ω) - toEuclideanOne (X 0 ω)
    have hpi : ∀ (m₀ : MeasurableSpace Ω) (Z : Ω → ℝ≥0 → EuclideanSpace ℝ (Fin 1)),
        (∀ u, Measurable[m₀] fun ω ↦ Z ω u) → Measurable[m₀] Z := fun m₀ Z h ↦ measurable_pi_iff.2 h
    have hYm : Measurable[𝓕 t] Y := hpi (𝓕 t) Y fun u ↦
      (measurable_toEuclideanOne.comp ((hX𝓕.adapted _).mono (𝓕.mono (min_le_right _ _)) le_rfl)).sub
        (measurable_toEuclideanOne.comp ((hX𝓕.adapted 0).mono (𝓕.mono zero_le) le_rfl))
    have hY : Measurable[𝓕 t] fun ω ↦ (J (Y ω) (Set.Ioc 0 t ×ˢ B)).toReal :=
      ((Measure.measurable_coe hA).comp (hJm.comp hYm)).ennreal_toReal
    refine measurable_of_ae_eq_of_isCompleteFor h𝓕 hY ?_
    filter_upwards [hcad, hζX] with ω h1 h2
    have h3 : IsCadlag fun r ↦ toEuclideanOne (X r ω) := h1.continuous_comp continuous_toEuclideanOne
    have h4 : J (Y ω) = jumpPointMeasure (Y ω) := hJc _ (isCadlag_clamp_sub h3 0 t)
    have h5 : (jumpPointMeasure fun r ↦ toEuclideanOne (X r ω)).restrict (Set.Ioc 0 t ×ˢ Set.univ) =
        jumpPointMeasure (Y ω) := jumpPointMeasure_restrict_Ioc h3 0 t
    rw [markProcess, h2, h4, ← h5, Measure.restrict_apply hA,
      Set.inter_eq_left.2 (Set.prod_mono subset_rfl (Set.subset_univ _))]
  · intro t
    let S : Ω → ℝ≥0 → ℝ := fun ω r ↦ X (t + r) ω - X t ω
    let Φ : (ℝ≥0 → ℝ) → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1))) := fun y ↦
      (J fun r ↦ toEuclideanOne (y r)).map fun p ↦ (t + p.1, p.2)
    have hΦ : Measurable Φ :=
      (Measure.measurable_map _ ((measurable_const.add measurable_fst).prodMk measurable_snd)).comp
        (hJm.comp (measurable_pi_iff.2 fun r ↦ measurable_toEuclideanOne.comp (measurable_pi_apply r)))
    have hae : (fun ω ↦ (ζ ω).restrict (Set.Ioi t ×ˢ Set.univ)) =ᵐ[P] fun ω ↦ Φ (S ω) := by
      filter_upwards [hcad, hζX] with ω h1 h2
      have h3 : IsCadlag fun r ↦ toEuclideanOne (X r ω) := h1.continuous_comp continuous_toEuclideanOne
      have h4 : (fun r ↦ toEuclideanOne (S ω r)) =
          fun r ↦ toEuclideanOne (X (t + r) ω) - toEuclideanOne (X t ω) :=
        funext fun r ↦ (toEuclideanOne_sub _ _).symm
      have h5 : J (fun r ↦ toEuclideanOne (S ω r)) = jumpPointMeasure fun r ↦ toEuclideanOne (S ω r) := by
        rw [h4]
        exact hJc _ (isCadlag_shift_sub h3 t)
      simp only [Φ]
      rw [h2, h5, h4, jumpPointMeasure_restrict_Ioi h3 t]
    rw [Indep_iff]
    rintro _ s2 ⟨C, hC, rfl⟩ hs2
    have h1 := (Indep_iff _ _ P).1 (hX𝓕.indep t) (S ⁻¹' (Φ ⁻¹' C)) s2 ⟨Φ ⁻¹' C, hΦ hC, rfl⟩ hs2
    have h2 : (fun ω ↦ (ζ ω).restrict (Set.Ioi t ×ˢ Set.univ)) ⁻¹' C =ᵐ[P] S ⁻¹' (Φ ⁻¹' C) := by
      filter_upwards [hae] with ω hω
      exact propext (by
        change (ζ ω).restrict (Set.Ioi t ×ˢ Set.univ) ∈ C ↔ Φ (S ω) ∈ C
        rw [hω])
    rw [measure_congr (h2.inter (ae_eq_refl s2)), measure_congr h2]
    exact h1

/-! ### The integral of the cutoff for the Lévy measure -/

private lemma measurable_enorm_jumpCutoff_coord :
    Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖largeJumpCutoff (x 0)‖ₑ := by
  have h : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  exact (continuous_largeJumpCutoff.measurable.comp h).enorm

/-- The integral of the cutoff over the nonzero vectors is the integral on the line. -/
private lemma lintegral_jumpCutoff_comap (ν : Measure ℝ) :
    ∫⁻ x : JumpVector (EuclideanSpace ℝ (Fin 1)), ‖largeJumpCutoff (x.val 0)‖ₑ
      ∂((ν.map toEuclideanOne).comap JumpVector.val) = ∫⁻ x, ‖largeJumpCutoff x‖ₑ ∂ν := by
  have hs : MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x ≠ 0} := (measurableSet_singleton 0).compl
  rw [lintegral_comap_jumpVector_val (f := fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖largeJumpCutoff (x 0)‖ₑ) measurable_enorm_jumpCutoff_coord,
    ← lintegral_indicator hs]
  have h1 : {x : EuclideanSpace ℝ (Fin 1) | x ≠ 0}.indicator (fun x ↦ ‖largeJumpCutoff (x 0)‖ₑ) =
      fun x ↦ ‖largeJumpCutoff (x 0)‖ₑ := by
    refine Set.indicator_eq_self.2 fun x hx ↦ ?_
    rintro rfl
    refine hx ?_
    simp [largeJumpCutoff]
  rw [h1, lintegral_map measurable_enorm_jumpCutoff_coord measurable_toEuclideanOne]
  simp only [toEuclideanOne_apply]

/-- For a Lévy measure, the cutoff is integrable iff `|x|` is integrable on `{|x| > 1}`. -/
private lemma lintegral_jumpCutoff_lt_top_iff {ν : Measure ℝ} (hν : ν.IsLevyMeasure) :
    ∫⁻ x, ‖largeJumpCutoff x‖ₑ ∂ν < ∞ ↔ ∫⁻ x in {x | 1 < |x|}, ‖x‖ₑ ∂ν < ∞ := by
  have hA : MeasurableSet {x : ℝ | 1 < |x|} := measurableSet_lt measurable_const (by fun_prop)
  constructor
  · intro h
    have hνA : ν {x : ℝ | 1 < |x|} < ∞ := by
      refine lt_of_le_of_lt ?_ hν.lintegral_lt_top
      rw [← setLIntegral_one]
      refine (setLIntegral_mono' hA fun x hx ↦ ?_).trans (setLIntegral_le_lintegral _ _)
      have h1 : (1 : ℝ≥0∞) ≤ ‖x‖ₑ := by
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
      exact le_min (one_le_pow₀ h1) le_rfl
    have hle : ∀ x : ℝ, ‖x‖ₑ ≤ ‖largeJumpCutoff x‖ₑ + 2 := by
      intro x
      rcases le_total 2 |x| with h2 | h2
      · rw [largeJumpCutoff_eq_self_of_two_le_abs h2]
        exact le_self_add
      · refine le_trans ?_ le_add_self
        rw [Real.enorm_eq_ofReal_abs]
        exact (ENNReal.ofReal_le_ofReal h2).trans (by simp)
    calc ∫⁻ x in {x | 1 < |x|}, ‖x‖ₑ ∂ν ≤ ∫⁻ x in {x | 1 < |x|}, (‖largeJumpCutoff x‖ₑ + 2) ∂ν := lintegral_mono hle
      _ = ∫⁻ x in {x | 1 < |x|}, ‖largeJumpCutoff x‖ₑ ∂ν + 2 * ν {x | 1 < |x|} := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
      _ < ∞ := ENNReal.add_lt_top.2 ⟨(setLIntegral_le_lintegral _ _).trans_lt h,
        ENNReal.mul_lt_top (by simp) hνA⟩
  · intro h
    refine lt_of_le_of_lt ?_ h
    rw [← lintegral_indicator hA]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : 1 < |x|
    · rw [Set.indicator_of_mem (show x ∈ {x : ℝ | 1 < |x|} from hx), Real.enorm_eq_ofReal_abs,
        Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (abs_largeJumpCutoff_le x)
    · rw [largeJumpCutoff_eq_zero_of_abs_le_one (not_lt.1 hx)]
      simp

/-! ### The jumps of the part of finite variation -/

private lemma pathJump_add_coe_mul {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (β : ℝ) (t : ℝ≥0) :
    pathJump (fun s : ℝ≥0 ↦ x s + (s : ℝ) * β) t = pathJump x t := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with rfl | ht
  · rw [Kallenberg.Internal.Compensator.pathJump_zero, Kallenberg.Internal.Compensator.pathJump_zero]
  · have hlim : Tendsto (fun s : ℝ≥0 ↦ x s + (s : ℝ) * β) (𝓝[<] t) (𝓝 (Function.leftLim x t + (t : ℝ) * β)) :=
      (hx.tendsto_nhdsLT_leftLim t).add ((continuous_coe_mul β).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    rw [Kallenberg.Internal.Semimartingales.pathJump_eq_of_tendsto_nhdsLT ht hlim, pathJump]
    ring

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- The integral of the size of the cutoff over the jumps up to `τ` is at most the variation, up to
`τ`, of a process with these cut-off jumps. -/
private lemma lintegral_stopped_jumps_le_eVariationOn {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {V : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hV : IsCadlag fun t ↦ V t ω) (hVx : ∀ t, pathJump (fun r ↦ V r ω) t = largeJumpCutoff (pathJump x t))
    (τ : Ω → WithTop ℝ≥0) :
    ∫⁻ p, {p : ℝ≥0 × Ω | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ τ p.2}.indicator 1 (p.1, ω) *
        ‖largeJumpCutoff (p.2.val 0)‖ₑ ∂(jumpPointMeasure fun r ↦ toEuclideanOne (x r)) ≤
      eVariationOn (fun t ↦ stoppedProcess V τ t ω) Set.univ := by
  classical
  refine le_trans ?_ (tsum_enorm_pathJump_stopped_le hV τ)
  rw [jumpPointMeasure, lintegral_sum_measure]
  refine le_trans (ENNReal.tsum_le_tsum fun s ↦ ?_) (ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun s : {t : ℝ≥0 // 0 < t ∧ pathJump (fun r ↦ toEuclideanOne (x r)) t ≠ 0} ↦ (s : ℝ≥0))
    Subtype.val_injective _)
  rw [lintegral_dirac]
  have h1 : (JumpVector.val (⟨pathJump (fun r ↦ toEuclideanOne (x r)) s, s.2.2⟩ :
      JumpVector (EuclideanSpace ℝ (Fin 1)))) 0 = pathJump x s := by
    change (pathJump (fun r ↦ toEuclideanOne (x r)) (s : ℝ≥0)) 0 = _
    rw [pathJump_toEuclideanOne hx, toEuclideanOne_apply]
  rw [h1, hVx]
  by_cases hs : ((s : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω
  · rw [Set.indicator_of_mem (show ((s : ℝ≥0), ω) ∈ {p : ℝ≥0 × Ω | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ τ p.2} from
      ⟨s.2.1, hs⟩), ite_eq_left_of_eq_true _ _ (eq_true hs)]
    simp
  · rw [Set.indicator_of_notMem (fun h : ((s : ℝ≥0), ω) ∈
      {p : ℝ≥0 × Ω | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ τ p.2} ↦ hs h.2)]
    simp

/-! ### The variation part is locally integrable when the process is special -/

/-- If `X` is special, then the variation part of any of its decompositions has, along a localizing
sequence, a stopped variation with a finite mean. -/
private lemma exists_localizing_of_isSpecialSemimartingale (h𝓕 : 𝓕.IsCompleteFor P) {X N V : ℝ≥0 → Ω → ℝ}
    (hdec : IsSemimartingaleDecomposition 𝓕 P X N V)
    (hX : IsSpecialSemimartingale 𝓕 P X) :
    ∃ ρ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 ρ P ∧
      ∀ n, ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess V (ρ n) t ω) Set.univ ∂P < ∞ := by
  obtain ⟨M', A', hdec', hA'⟩ := (Kallenberg.Internal.Semimartingales.isSpecialSemimartingale_iff_and_unique h𝓕).1.1 hX
  -- the difference of the two variation parts is a local martingale
  have hDloc : IsLocalMartingale 𝓕 P fun t ω ↦ M' t ω - N t ω :=
    Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.sub h𝓕 hdec'.isLocalMartingale hdec.isLocalMartingale
      (hdec'.isCadlag_martingale.mono fun ω h ↦ h.isRightContinuous)
      (hdec.isCadlag_martingale.mono fun ω h ↦ h.isRightContinuous)
  have hDeq : ∀ᵐ ω ∂P, ∀ t, V t ω - A' t ω = M' t ω - N t ω := by
    filter_upwards [hdec.indistinguishable, hdec'.indistinguishable] with ω h1 h2 t
    have h3 : N t ω + V t ω = M' t ω + A' t ω := (h1 t).symm.trans (h2 t)
    linarith
  have hDad : Adapted 𝓕 fun t ω ↦ V t ω - A' t ω := fun t ↦
    (hdec.adapted_variation t).sub (hdec'.adapted_variation t)
  have hDcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ V t ω - A' t ω := by
    filter_upwards [hdec.isCadlag_variation, hdec'.isCadlag_variation] with ω h1 h2
    exact h1.fun_sub h2
  have hDcad' : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M' t ω - N t ω := by
    filter_upwards [hdec'.isCadlag_martingale, hdec.isCadlag_martingale] with ω h1 h2
    exact h1.fun_sub h2
  have hDvar : HasLocallyIntegrableVariation 𝓕 P fun t ω ↦ V t ω - A' t ω := by
    refine Kallenberg.Internal.Semimartingales.hasLocallyIntegrableVariation_of_abs_pathJump_le h𝓕 hDad hDcad
      (Kallenberg.Internal.StochasticCalculus.hasLocallyFiniteVariation_sub hdec.hasLocallyFiniteVariation
        hdec'.hasLocallyFiniteVariation) hDloc hDcad'
      (Kallenberg.Internal.StochasticCalculus.isLocalizingSequence_natCast 𝓕 P) (C := fun _ ↦ 1) ?_
    filter_upwards [hDeq] with ω h1 n t _ _
    rw [show (fun s ↦ V s ω - A' s ω) = fun s ↦ M' s ω - N s ω from funext h1, one_mul]
    linarith
  obtain ⟨σ, hσ, hσint⟩ := hDvar.exists_localizing
  obtain ⟨τ, hτ, hτint⟩ := hA'.exists_localizing
  have hρ : IsLocalizingSequence 𝓕 (min σ τ) P := hσ.min hτ
  refine ⟨min σ τ, hρ, fun n ↦ ?_⟩
  have hmeas := Kallenberg.Internal.Semimartingales.aemeasurable_eVariationOn_stoppedProcess_of_adapted h𝓕 hDad
    (hDcad.mono fun ω h ↦ h.isRightContinuous) (hρ.isStoppingTime n)
  have hpoint : ∀ ω, eVariationOn (fun t ↦ stoppedProcess V ((min σ τ) n) t ω) Set.univ ≤
      eVariationOn (fun t ↦ stoppedProcess (fun t ω ↦ V t ω - A' t ω) ((min σ τ) n) t ω) Set.univ +
        eVariationOn (fun t ↦ stoppedProcess A' ((min σ τ) n) t ω) Set.univ := by
    intro ω
    refine le_trans (le_of_eq ?_) (Kallenberg.Internal.StochasticCalculus.eVariationOn_add_le _ _ _)
    congr 1
    funext t
    simp only [stoppedProcess]
    ring
  refine lt_of_le_of_lt (lintegral_mono hpoint) ?_
  rw [lintegral_add_left' hmeas]
  refine ENNReal.add_lt_top.2 ⟨lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) (hσint n),
    lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_) (hτint n)⟩
  · exact Kallenberg.Internal.Semimartingales.eVariationOn_stoppedProcess_mono (min_le_left _ _)
  · exact Kallenberg.Internal.Semimartingales.eVariationOn_stoppedProcess_mono (min_le_right _ _)

/-- A Lévy process for `𝓕` is a special semi-martingale iff the cutoff is integrable for the Lévy
measure. -/
private lemma isSpecialSemimartingale_iff_lintegral_jumpCutoff (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsLevyProcess X P) (hX𝓕 : HasIndepFutureIncrements X 𝓕 P)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) {T' : LevyTriple 1}
    (hT' : HasCharacteristics ((P.map (X 1)).map toEuclideanOne) T') :
    IsSpecialSemimartingale 𝓕 P X ↔
      ∫⁻ x : JumpVector (EuclideanSpace ℝ (Fin 1)), ‖largeJumpCutoff (x.val 0)‖ₑ ∂(T'.levy.comap JumpVector.val) < ∞ := by
  obtain ⟨T, β, hT, hmean, hdec, hbind⟩ := exists_isSemimartingaleDecomposition h𝓕 hX hX𝓕 hcad
  obtain rfl : T = T' := hT.unique hT'
  obtain ⟨ζ, hζ, hζad, hζX, hζind⟩ := exists_isMarkedRandomMeasure_jump h𝓕 hX𝓕 hcad
  have hζb := hbind ζ hζ.measurable hζX
  have hsf : SFinite T.levy := by
    have := Kallenberg.Internal.InfinitelyDivisible.sigmaFinite_of_isLevyMeasure T.isLevyMeasure
    infer_instance
  have hsf' : SFinite (T.levy.comap (JumpVector.val : JumpVector (EuclideanSpace ℝ (Fin 1)) → _)) :=
    sfinite_comap_jumpVector_val
  constructor
  · intro hspec
    obtain ⟨ρ, hρ, hρint⟩ := exists_localizing_of_isSpecialSemimartingale h𝓕 hdec hspec
    obtain ⟨-, hLcad, -, hLjump⟩ := jumpSumProcess_properties h𝓕 hX𝓕.adapted hcad
    have hf : Measurable fun x : JumpVector (EuclideanSpace ℝ (Fin 1)) ↦ ‖largeJumpCutoff (x.val 0)‖ₑ :=
      measurable_enorm_jumpCutoff_coord.comp JumpVector.measurable_val
    have hfin : ∀ n, (∫⁻ ω, lebesgueNNReal {s | 0 < s ∧ (s : WithTop ℝ≥0) ≤ ρ n ω} ∂P) *
        ∫⁻ x : JumpVector (EuclideanSpace ℝ (Fin 1)), ‖largeJumpCutoff (x.val 0)‖ₑ ∂(T.levy.comap JumpVector.val) < ∞ := by
      intro n
      rw [← lintegral_stopped_marks_eq h𝓕 hζ hζad (isBoundedlyFinite_levyIntensity T.isLevyMeasure) hζb hζind
        (hρ.isStoppingTime n) hf]
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hρint n)
      filter_upwards [hcad, hζX, hLcad, hLjump, hdec.isCadlag_variation] with ω h1 h2 h3 h4 h5
      rw [h2]
      refine lintegral_stopped_jumps_le_eVariationOn h1 h5 (fun t ↦ ?_) (ρ n)
      rw [pathJump_add_coe_mul h3 β t, h4 t]
    -- some stopping time is positive with positive probability
    obtain ⟨n, hn⟩ : ∃ n, ∫⁻ ω, lebesgueNNReal {s | 0 < s ∧ (s : WithTop ℝ≥0) ≤ ρ n ω} ∂P ≠ 0 := by
      by_contra hall
      push Not at hall
      have hzero : ∀ᵐ ω ∂P, ∀ n, lebesgueNNReal {s | 0 < s ∧ (s : WithTop ℝ≥0) ≤ ρ n ω} = 0 :=
        ae_all_iff.2 fun n ↦
          (lintegral_eq_zero_iff (measurable_lebesgueNNReal_stopped (hρ.isStoppingTime n))).1 (hall n)
      obtain ⟨ω, h1, h2⟩ := (hzero.and hρ.tendsto_top).exists
      obtain ⟨n, hn⟩ := (h2.eventually (lt_mem_nhds (WithTop.coe_lt_top (0 : ℝ≥0)))).exists
      exact (lebesgueNNReal_setOf_pos_le_pos hn).ne' (h1 n)
    by_contra hc
    have h1 := hfin n
    rw [not_lt_top_iff.1 hc, ENNReal.mul_top hn] at h1
    exact lt_irrefl _ h1
  · intro hc
    obtain ⟨γ, hγ⟩ := exists_mean_jumpSumProcess hcad hζ.measurable hζX hζb hc
    refine isSpecialSemimartingale_of_integrable h𝓕 hX𝓕 hcad (κ := β + γ) fun t ↦ ?_
    have h1 : X t = fun ω ↦ subJumpSumProcess X t ω + jumpSumProcess X t ω := by
      funext ω
      simp only [subJumpSumProcess]
      ring
    rw [h1]
    refine ⟨(hmean t).1.add (hγ t).1, ?_⟩
    rw [integral_add (hmean t).1 (hγ t).1, (hmean t).2, (hγ t).2]
    ring

/-- [kallenberg2021], before Theorem 20.4: a real Lévy process for the filtration `𝓕`, with almost
surely right-continuous paths with left limits and with Lévy measure `ν`, is a special
semi-martingale iff `∫ (x² ∧ |x|) ν(dx) < ∞`. Since `ν` is a Lévy measure, this means that
`∫_{|x| > 1} |x| ν(dx) < ∞`. -/
theorem isSpecialSemimartingale_iff_of_isLevyProcess (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → ℝ} (hX : IsLevyProcess X P)
    (hX𝓕 : HasIndepFutureIncrements X 𝓕 P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) {a : ℝ≥0} {b : ℝ} {ν : Measure ℝ}
    (hchar : HasRealCharacteristics (P.map (X 1)) a b ν) :
    (IsSpecialSemimartingale 𝓕 P X ↔ ∫⁻ x, min (‖x‖ₑ ^ 2) ‖x‖ₑ ∂ν < ∞) ∧
      (∫⁻ x, min (‖x‖ₑ ^ 2) ‖x‖ₑ ∂ν < ∞ ↔ ∫⁻ x in {x | 1 < |x|}, ‖x‖ₑ ∂ν < ∞) := by
  obtain ⟨T, -, -, hTν, hT⟩ := hchar
  have hν : ν.IsLevyMeasure := isLevyMeasure_of_map_toEuclideanOne (hTν ▸ T.isLevyMeasure)
  have h2 := lintegral_min_sq_enorm_lt_top_iff hν
  refine ⟨?_, h2⟩
  rw [isSpecialSemimartingale_iff_lintegral_jumpCutoff h𝓕 hX hX𝓕 hcadlag hT, hTν, lintegral_jumpCutoff_comap,
    lintegral_jumpCutoff_lt_top_iff hν, h2]

end Main

end Kallenberg.Internal.LevyProcesses
