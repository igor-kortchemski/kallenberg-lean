/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.CompensatorClock
public import Kallenberg.Internal.LevyProcesses.PredictablePoissonMapping
public import Kallenberg.Internal.Compensator.Doleans
public import Kallenberg.Internal.PointProcesses.MarkedSymmetryChecks
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.LevyProcesses.LebesgueTime

/-! # Orthogonal point processes become independent Poisson processes

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.RandomTimeChange`.

* `isCompensator_add`, `isCompensator_finsetSum`: compensators add.
* `sumMarked`: the measure `∑_k μ_k ⊗ δ_k` on `ℝ₊ × ι`, for a finite family of measures `μ_k` on
  `ℝ₊`.
* `isCompensatorMeasure_sumMarked`, `isMarkedPointProcess_sumMarked`: a finite orthogonal family of
  point processes on `(0, ∞)` as one marked point process, with its compensator.
* `isPoissonProcess_and_iIndepFun_map_clock`: the time change of an orthogonal family. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-! ### Compensators add -/

section Compensators

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A nondecreasing process stopped earlier has a smaller terminal value. -/
private lemma terminalValue_stoppedProcess_mono {A : ℝ≥0 → Ω → ℝ} (hA : ∀ ω, Monotone fun t ↦ A t ω)
    {σ τ : Ω → WithTop ℝ≥0} {ω : Ω} (h : σ ω ≤ τ ω) :
    terminalValue (stoppedProcess A σ) ω ≤ terminalValue (stoppedProcess A τ) ω := by
  refine iSup_mono fun t ↦ ENNReal.ofReal_le_ofReal (hA ω ?_)
  exact WithTop.untopA_mono (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _)) (min_le_min le_rfl h)

/-- The terminal value of a stopped, predictable, nondecreasing process is measurable. -/
private lemma measurable_terminalValue_stoppedProcess {A : ℝ≥0 → Ω → ℝ} (hA : ∀ ω, Monotone fun t ↦ A t ω)
    (hp : IsStronglyPredictable 𝓕 A) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    Measurable (terminalValue (stoppedProcess A τ)) := by
  have hmono (ω : Ω) : Monotone fun t ↦ stoppedProcess A τ t ω := fun s t hst ↦
    hA ω (WithTop.untopA_mono (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))
      (min_le_min (WithTop.coe_le_coe.2 hst) le_rfl))
  rw [show terminalValue (stoppedProcess A τ) = fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (stoppedProcess A τ (n : ℝ≥0) ω) from
    funext fun ω ↦ Kallenberg.Internal.Compensator.terminalValue_eq_iSup_natCast hmono ω]
  exact Measurable.iSup fun n ↦
    (((hp.isStronglyProgressive.stronglyAdapted_stoppedProcess hτ) n).measurable.mono (𝓕.le n) le_rfl).ennreal_ofReal

/-- The sum of two predictable, locally integrable increasing processes is locally integrable. -/
private lemma hasLocallyIntegrableLimit_add {A B : ℝ≥0 → Ω → ℝ} (hA : ∀ ω, Monotone fun t ↦ A t ω)
    (hB : ∀ ω, Monotone fun t ↦ B t ω) (hp : IsStronglyPredictable 𝓕 A) (hAi : HasLocallyIntegrableLimit 𝓕 P A)
    (hBi : HasLocallyIntegrableLimit 𝓕 P B) : HasLocallyIntegrableLimit 𝓕 P fun t ω ↦ A t ω + B t ω := by
  obtain ⟨σ, hσ, hs⟩ := hAi
  obtain ⟨τ, hτ, ht⟩ := hBi
  refine ⟨_, hσ.min hτ, fun n ↦ ?_⟩
  have hle (ω : Ω) : terminalValue (stoppedProcess (fun t ω ↦ A t ω + B t ω) ((min σ τ) n)) ω ≤
      terminalValue (stoppedProcess A (σ n)) ω + terminalValue (stoppedProcess B (τ n)) ω := by
    refine iSup_le fun t ↦ ?_
    refine (ENNReal.ofReal_add_le (p := stoppedProcess A ((min σ τ) n) t ω) (q := stoppedProcess B ((min σ τ) n) t ω)).trans ?_
    refine add_le_add ?_ ?_
    · exact (le_iSup (fun t ↦ ENNReal.ofReal (stoppedProcess A ((min σ τ) n) t ω)) t).trans
        (terminalValue_stoppedProcess_mono hA (min_le_left _ _))
    · exact (le_iSup (fun t ↦ ENNReal.ofReal (stoppedProcess B ((min σ τ) n) t ω)) t).trans
        (terminalValue_stoppedProcess_mono hB (min_le_right _ _))
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_add_left (measurable_terminalValue_stoppedProcess hA hp (hσ.isStoppingTime n))]
  exact ENNReal.add_lt_top.2 ⟨hs n, ht n⟩

/-- The process `0` is a compensator of itself. -/
theorem isCompensator_zero : IsCompensator 𝓕 P (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) := by
  refine ⟨⟨fun t ↦ measurable_const, fun ω ↦ rfl, fun ω a b hab ↦ le_rfl, fun ω ↦ continuous_const.isRightContinuous⟩, ?_,
    stronglyMeasurable_const, ⟨fun t ↦ stronglyMeasurable_const, ?_⟩, ae_of_all _ fun ω ↦ continuous_const.isRightContinuous⟩
  · refine ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun n ↦ ?_⟩
    simp [HasIntegrableLimit, terminalValue, stoppedProcess]
  · refine ⟨fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun n ↦ ?_⟩
    convert martingale_zero ℝ 𝓕 P using 1
    funext t ω
    simp [stoppedProcess]

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- Compensators add: if `A` is a compensator of `X` and `B` is a compensator of `Y`, then `A + B`
is a compensator of `X + Y`. -/
theorem isCompensator_add (h𝓕 : 𝓕.IsCompleteFor P) {X Y A B : ℝ≥0 → Ω → ℝ} (hX : IsCompensator 𝓕 P X A)
    (hY : IsCompensator 𝓕 P Y B) : IsCompensator 𝓕 P (fun t ω ↦ X t ω + Y t ω) fun t ω ↦ A t ω + B t ω where
  isIncreasingProcess :=
    { adapted := fun t ↦ (hX.isIncreasingProcess.adapted t).add (hY.isIncreasingProcess.adapted t)
      zero := fun ω ↦ by simp [hX.isIncreasingProcess.zero ω, hY.isIncreasingProcess.zero ω]
      mono := fun ω ↦ (hX.isIncreasingProcess.mono ω).add (hY.isIncreasingProcess.mono ω)
      isRightContinuous := fun ω t ↦
        (hX.isIncreasingProcess.isRightContinuous ω t).add (hY.isIncreasingProcess.isRightContinuous ω t) }
  hasLocallyIntegrableLimit := hasLocallyIntegrableLimit_add hX.isIncreasingProcess.mono hY.isIncreasingProcess.mono
    hX.isPredictable hX.hasLocallyIntegrableLimit hY.hasLocallyIntegrableLimit
  isPredictable := StronglyMeasurable.add hX.isPredictable hY.isPredictable
  isLocalMartingale := by
    have h := Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.add h𝓕 hX.isLocalMartingale hY.isLocalMartingale
      (hX.isRightContinuous.mono fun ω h t ↦ (h t).sub (hX.isIncreasingProcess.isRightContinuous ω t))
      (hY.isRightContinuous.mono fun ω h t ↦ (h t).sub (hY.isIncreasingProcess.isRightContinuous ω t))
    convert h using 1
    funext t ω
    ring
  isRightContinuous := by
    filter_upwards [hX.isRightContinuous, hY.isRightContinuous] with ω h1 h2 t
    exact (h1 t).add (h2 t)

/-- Compensators add, for a finite family. -/
theorem isCompensator_finsetSum {ι : Type*} (h𝓕 : 𝓕.IsCompleteFor P) {X A : ι → ℝ≥0 → Ω → ℝ} (s : Finset ι)
    (h : ∀ k ∈ s, IsCompensator 𝓕 P (X k) (A k)) :
    IsCompensator 𝓕 P (fun t ω ↦ ∑ k ∈ s, X k t ω) fun t ω ↦ ∑ k ∈ s, A k t ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCompensator_zero
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact isCompensator_add h𝓕 (h k (Finset.mem_insert_self k s)) (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end Compensators

/-! ### A finite family of measures on the time axis as one measure with marks -/

section SumMarked

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι]

/-- The measure `∑_k μ_k ⊗ δ_k` on `ℝ₊ × ι`, for a finite family of measures `μ_k` on `ℝ₊`: the mark
of a point tells from which measure it comes. -/
noncomputable def sumMarked (μ : ι → Measure ℝ≥0) : Measure (ℝ≥0 × ι) := ∑ k, (μ k).map fun s ↦ (s, k)

/-- The mass of a set for `∑_k μ_k ⊗ δ_k` is the sum of the masses of its sections. -/
theorem sumMarked_apply (μ : ι → Measure ℝ≥0) {B : Set (ℝ≥0 × ι)} (hB : MeasurableSet B) :
    sumMarked μ B = ∑ k, μ k {s | (s, k) ∈ B} := by
  rw [sumMarked, Measure.finsetSum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ Measure.map_apply measurable_prodMk_right hB

/-- The mass of `C × ι` for `∑_k μ_k ⊗ δ_k`. -/
theorem sumMarked_prod_univ (μ : ι → Measure ℝ≥0) {C : Set ℝ≥0} (hC : MeasurableSet C) :
    sumMarked μ (C ×ˢ Set.univ) = ∑ k, μ k C := by
  rw [sumMarked_apply μ (hC.prod MeasurableSet.univ)]
  simp

variable [Bornology ι] {Ω : Type*} {m : MeasurableSpace Ω}

/-- A finite family of random measures on `(0, ∞)` gives a random measure on `(0, ∞) × ι`. -/
theorem isMarkedRandomMeasure_sumMarked [LocalizedSpace ι] {ξ : ι → Ω → Measure ℝ≥0} (hξ : ∀ k, IsTimeRandomMeasure (ξ k)) :
    IsMarkedRandomMeasure fun ω ↦ sumMarked fun k ↦ ξ k ω where
  measurable := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    simp only [sumMarked_apply _ hB]
    exact Finset.measurable_sum _ fun k _ ↦ (Measure.measurable_coe (measurable_prodMk_right hB)).comp (hξ k).measurable
  measure_zero ω := by
    rw [sumMarked_prod_univ _ (measurableSet_singleton 0)]
    exact Finset.sum_eq_zero fun k _ ↦ (hξ k).measure_zero ω
  isBoundedlyFinite ω := by
    refine Measure.isBoundedlyFinite_iff_measurable.2 fun B hB hb ↦ ?_
    rw [sumMarked_apply _ hB]
    refine ENNReal.sum_lt_top.2 fun k _ ↦ ((hξ k).isBoundedlyFinite ω).measure_lt_top_of_isBounded (hb.image_fst.subset ?_)
    exact fun s hs ↦ ⟨(s, k), hs, rfl⟩

omit [Bornology ι] in
/-- The process of the masses of `(0, t] × B` for `∑_k ξ_k ⊗ δ_k` is the sum over `k ∈ B` of the
mass processes of the `ξ_k`. -/
private lemma markProcess_sumMarked {ξ : ι → Ω → Measure ℝ≥0} (hξ : ∀ k, IsTimeRandomMeasure (ξ k)) {B : Set ι}
    [DecidablePred (· ∈ B)] (hB : MeasurableSet B) :
    markProcess (fun ω ↦ sumMarked fun k ↦ ξ k ω) B = fun t ω ↦ ∑ k with k ∈ B, massProcess (ξ k) t ω := by
  funext t ω
  rw [markProcess, sumMarked_apply _ (measurableSet_Ioc.prod hB), ENNReal.toReal_sum, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∈ B <;> simp [hk, massProcess, Set.Ioc]
  · exact fun k _ ↦ ne_top_of_le_ne_top (measure_Ioc_zero_ne_top ((hξ k).isBoundedlyFinite ω) t) (measure_mono fun s hs ↦ hs.1)

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [LocalizedSpace ι]

/-- If `ξh_k` is a compensator of `ξ_k` for each `k` in a finite set, then `∑_k ξh_k ⊗ δ_k` is a
compensator of `∑_k ξ_k ⊗ δ_k`. -/
theorem isCompensatorMeasure_sumMarked [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {ξ ξh : ι → Ω → Measure ℝ≥0}
    (hξ : ∀ k, IsTimeCompensator 𝓕 P (ξ k) (ξh k)) :
    IsCompensatorMeasure 𝓕 P (fun ω ↦ sumMarked fun k ↦ ξ k ω) fun ω ↦ sumMarked fun k ↦ ξh k ω where
  source := isMarkedRandomMeasure_sumMarked fun k ↦ (hξ k).source
  isMarkedRandomMeasure := isMarkedRandomMeasure_sumMarked fun k ↦ (hξ k).isTimeRandomMeasure
  isCompensator B hB _ := by
    classical
    rw [markProcess_sumMarked (fun k ↦ (hξ k).source) hB, markProcess_sumMarked (fun k ↦ (hξ k).isTimeRandomMeasure) hB]
    exact isCompensator_finsetSum h𝓕 _ fun k _ ↦ (hξ k).isCompensator

omit [IsProbabilityMeasure P] in
/-- A finite family of point processes on `(0, ∞)`, orthogonal in the sense that `∑_k ξ_k {s} ≤ 1`
for all `s`, gives a marked point process. -/
theorem isMarkedPointProcess_sumMarked {ξ : ι → Ω → Measure ℝ≥0} (hξ : ∀ k, IsTimeRandomMeasure (ξ k))
    (hpoint : ∀ k, ∀ᵐ ω ∂P, (ξ k ω).IsPointMeasure) (horth : ∀ᵐ ω ∂P, ∀ s, ∑ k, ξ k ω {s} ≤ 1) :
    IsMarkedPointProcess (fun ω ↦ sumMarked fun k ↦ ξ k ω) P where
  measurable := (isMarkedRandomMeasure_sumMarked hξ).measurable
  ae_isBoundedlyFinite := ae_of_all _ (isMarkedRandomMeasure_sumMarked hξ).isBoundedlyFinite
  ae_isPointMeasure := by
    filter_upwards [ae_all_iff.2 hpoint] with ω hω B hB hb
    have h (k : ι) : ∃ n : ℕ, ξ k ω {s | (s, k) ∈ B} = n :=
      hω k _ (measurable_prodMk_right hB) (hb.image_fst.subset fun s hs ↦ ⟨(s, k), hs, rfl⟩)
    choose n hn using h
    refine ⟨∑ k, n k, ?_⟩
    rw [sumMarked_apply _ hB, Nat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ hn k
  ae_le_one := by
    filter_upwards [horth] with ω hω s
    rw [sumMarked_prod_univ _ (measurableSet_singleton s)]
    exact hω s

omit [Bornology ι] [IsProbabilityMeasure P] [LocalizedSpace ι] in
/-- If the `ξ_k` are quasi-left-continuous, so is the projection of `∑_k ξ_k ⊗ δ_k` on the times. -/
theorem isQuasiLeftContinuousMeasure_fst_sumMarked {ξ : ι → Ω → Measure ℝ≥0}
    (hql : ∀ k, IsQuasiLeftContinuousMeasure 𝓕 P (ξ k)) :
    IsQuasiLeftContinuousMeasure 𝓕 P fun ω ↦ (sumMarked fun k ↦ ξ k ω).fst := by
  intro τ hτ
  filter_upwards [ae_all_iff.2 fun k ↦ hql k τ hτ] with ω hω t ht
  rw [Measure.fst_apply (measurableSet_singleton t), ← Set.prod_univ, sumMarked_prod_univ _ (measurableSet_singleton t)]
  exact Finset.sum_eq_zero fun k _ ↦ hω k t ht

end SumMarked

/-! ### The time change of an orthogonal family -/

section Orthogonal

/-- A finite space of marks is localized, for every bornology. -/
private lemma localizedSpace_of_finite (ι : Type*) [Finite ι] [MeasurableSpace ι] [Bornology ι] : LocalizedSpace ι :=
  ⟨fun _ ↦ Set.univ, monotone_const, fun _ ↦ MeasurableSet.univ, fun _ ↦ Set.finite_univ.isBounded, fun B _ ↦ ⟨0, Set.subset_univ B⟩⟩

variable {Ω ι : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- The independence part, for a finite space of marks where all sets are measurable. The image of
`∑_k ξ_k ⊗ δ_k` under `(s, k) ↦ (k, ξh_k (0, s])` is a Poisson process on `ι × ℝ₊`, and its parts
over the points `k` are the images of the `ξ_k`. -/
private lemma iIndepFun_map_clock_of_discrete [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] [Bornology ι]
    [LocalizedSpace ι] (h𝓕 : 𝓕.IsCompleteFor P) {ξ ξh : ι → Ω → Measure ℝ≥0}
    (hξ : ∀ k, IsTimeCompensator 𝓕 P (ξ k) (ξh k)) (hpoint : ∀ k, ∀ᵐ ω ∂P, (ξ k ω).IsPointMeasure)
    (horth : ∀ᵐ ω ∂P, ∀ s, ∑ k, ξ k ω {s} ≤ 1) (hql : ∀ k, IsQuasiLeftContinuousMeasure 𝓕 P (ξ k))
    (hunbdd : ∀ k, ∀ᵐ ω ∂P, ξh k ω Set.univ = ∞) :
    iIndepFun (fun k ω ↦ (ξ k ω).map (Measure.clock (ξh k ω))) P := by
  classical
  have hcm (k : ι) (ω : Ω) : Measurable (Measure.clock (ξh k ω)) :=
    measurable_clock ((hξ k).isTimeRandomMeasure.isBoundedlyFinite ω)
  let Y : ℝ≥0 → Ω → ι → ι × ℝ≥0 := fun t ω k ↦ (k, Measure.clock (ξh k ω) t)
  have hY : IsPredictableOnMarks 𝓕 Y := by
    refine @measurable_from_prod_countable_left _ _ _ 𝓕.predictable _ _ _ _ _ fun k ↦ ?_
    exact (@measurable_const _ _ _ 𝓕.predictable k).prodMk (measurable_predictable_clock (hξ k))
  have hYω (ω : Ω) : Measurable fun p : ℝ≥0 × ι ↦ Y p.1 ω p.2 :=
    Kallenberg.Internal.Discounted.measurable_prodMk_of_isPredictableOnMarks hY ω
  -- the masses of the image of a sum with marks
  have hmap (μ : ι → Measure ℝ≥0) (ω : Ω) {B : Set (ι × ℝ≥0)} (hB : MeasurableSet B) :
      (sumMarked μ).map (fun p ↦ Y p.1 ω p.2) B = ∑ k, (μ k).map (Measure.clock (ξh k ω)) {t | (k, t) ∈ B} := by
    rw [Measure.map_apply (hYω ω) hB, sumMarked_apply _ (hYω ω hB)]
    exact Finset.sum_congr rfl fun k _ ↦ (Measure.map_apply (hcm k ω) (measurable_prodMk_left hB)).symm
  let μ : Measure (ι × ℝ≥0) := ∑ k, lebesgueNNReal.map (Prod.mk k)
  have hμapp {B : Set (ι × ℝ≥0)} (hB : MeasurableSet B) : μ B = ∑ k, lebesgueNNReal {t | (k, t) ∈ B} := by
    rw [Measure.finsetSum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ Measure.map_apply measurable_prodMk_left hB
  have hμfin : μ.IsBoundedlyFinite := by
    refine Measure.isBoundedlyFinite_iff_measurable.2 fun B hB hb ↦ ?_
    rw [hμapp hB]
    refine ENNReal.sum_lt_top.2 fun k _ ↦ isBoundedlyFinite_lebesgueNNReal.measure_lt_top_of_isBounded (hb.image_snd.subset ?_)
    exact fun t ht ↦ ⟨(k, t), ht, rfl⟩
  have hμσ : SigmaFinite μ := Measure.sigmaFinite_of_isBoundedlyFinite μ
  have hN := isPoissonProcess_map_of_map_compensator_eq h𝓕
    (isMarkedPointProcess_sumMarked (fun k ↦ (hξ k).source) hpoint horth) (isCompensatorMeasure_sumMarked h𝓕 hξ)
    (isQuasiLeftContinuousMeasure_fst_sumMarked hql) hY (μ := μ) (by
      filter_upwards [ae_all_iff.2 fun k ↦ ae_forall_compensator_singleton_eq_zero h𝓕 (hξ k) (hql k), ae_all_iff.2 hunbdd]
        with ω h0 hinf
      refine Measure.ext fun B hB ↦ ?_
      rw [hmap _ ω hB, hμapp hB]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_clock_eq_lebesgue ((hξ k).isTimeRandomMeasure.isBoundedlyFinite ω) (h0 k) (hinf k)])
  have hind := Kallenberg.Internal.PointProcesses.hasIndepMarkedMasses_of_isPoissonProcess hN
  let e := Fintype.equivFin ι
  have h := (hind (Fintype.card ι) (fun i ↦ {e.symm i}) (fun i ↦ MeasurableSet.of_discrete)
    (fun i ↦ (Set.finite_singleton _).isBounded)
    (fun i j hij ↦ Set.disjoint_singleton.2 (e.symm.injective.ne hij))).precomp (g := e) e.injective
  convert h using 1
  funext k ω
  refine Measure.ext fun A hA ↦ ?_
  have hkA : MeasurableSet (({k} : Set ι) ×ˢ A) := MeasurableSet.of_discrete.prod hA
  simp only [Equiv.symm_apply_apply]
  rw [Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable _ hA, hmap _ ω hkA, Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- [kallenberg2021], Corollary 15.16 (Papangelou, Meyer): let `ξ_1, …, ξ_n` be
quasi-left-continuous point processes on `(0, ∞)`, orthogonal in the sense that `∑_k ξ_k {s} ≤ 1`
for all `s`, with compensators `ξh_k` for one filtration, of infinite total mass almost surely. Then
the images of the `ξ_k` under the clocks `t ↦ ξh_k (0, t]` are independent unit rate Poisson
processes on `ℝ₊`. These are the clocks themselves, not the inverse clocks `Y_k`, see
`exists_not_isPoissonProcess_map_inverseClock`. -/
theorem isPoissonProcess_and_iIndepFun_map_clock [Fintype ι] (h𝓕 : 𝓕.IsCompleteFor P) {ξ ξh : ι → Ω → Measure ℝ≥0}
    (hξ : ∀ k, IsTimeCompensator 𝓕 P (ξ k) (ξh k)) (hpoint : ∀ k, ∀ᵐ ω ∂P, (ξ k ω).IsPointMeasure)
    (horth : ∀ᵐ ω ∂P, ∀ s, ∑ k, ξ k ω {s} ≤ 1) (hql : ∀ k, IsQuasiLeftContinuousMeasure 𝓕 P (ξ k))
    (hunbdd : ∀ k, ∀ᵐ ω ∂P, ξh k ω Set.univ = ∞) :
    (∀ k, IsPoissonProcess (fun ω ↦ (ξ k ω).map (Measure.clock (ξh k ω))) lebesgueNNReal P) ∧
      iIndepFun (fun k ω ↦ (ξ k ω).map (Measure.clock (ξh k ω))) P := by
  constructor
  · intro k
    refine isPoissonProcess_map_clock h𝓕 (hξ k) ?_ (hql k) (hunbdd k)
    filter_upwards [hpoint k, horth] with ω h1 h2
    refine ⟨h1, fun s ↦ ?_⟩
    obtain ⟨n, hn⟩ := h1 {s} (measurableSet_singleton s) Bornology.isBounded_singleton
    have hle : ξ k ω {s} ≤ 1 := (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ k)).trans (h2 s)
    rw [hn] at hle ⊢
    have hn1 : n ≤ 1 := by exact_mod_cast hle
    interval_cases n <;> simp
  · let _ : MeasurableSpace ι := ⊤
    have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
    let _ : Bornology ι := { cobounded := ⊥, le_cofinite := bot_le }
    have _ : LocalizedSpace ι := localizedSpace_of_finite ι
    exact iIndepFun_map_clock_of_discrete h𝓕 hξ hpoint horth hql hunbdd

end Orthogonal

end Kallenberg.Internal.LevyProcesses
