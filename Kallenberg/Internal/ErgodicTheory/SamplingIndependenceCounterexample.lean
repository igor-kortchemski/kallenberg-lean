/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.ProductSamplingLaws
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.InfinitePi

/-! # Auxiliary results: Independence from the variables of the process is not enough for sampling

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SamplingLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Classical ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

private noncomputable def unitLaw : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) 1)

private noncomputable def integerLaw (n : ℕ) : Measure ℕ :=
  Measure.uniformOfFinset (Finset.range (n + 1))

private noncomputable def intervalLaw (n : ℕ) : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Icc (0 : ℝ) ((n : ℝ) + 1))

private local instance isProbabilityMeasure_unitLaw : IsProbabilityMeasure unitLaw := by
  simpa [unitLaw] using isProbabilityMeasure_cond_volume_Icc 0

private local instance isProbabilityMeasure_integerLaw (n : ℕ) : IsProbabilityMeasure (integerLaw n) := by
  constructor
  simp [integerLaw, Measure.uniformOfFinset, Measure.finsetSum_apply]
  apply ENNReal.mul_inv_cancel <;> simp

private local instance isProbabilityMeasure_intervalLaw (n : ℕ) : IsProbabilityMeasure (intervalLaw n) := by
  exact isProbabilityMeasure_cond_volume_Icc n

private lemma unitLaw_apply {D : Set ℝ} (hD : MeasurableSet D) :
    unitLaw D = volume (D ∩ Set.Icc (0 : ℝ) 1) := by
  rw [unitLaw, ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply hD,
    smul_eq_mul, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, inv_one, one_mul]

private lemma map_unitLaw_add (k : ℝ) :
    unitLaw.map (fun u ↦ u + k) =
      ProbabilityTheory.cond volume (Set.Icc k (k + 1)) := by
  ext D hD
  rw [Measure.map_apply (measurable_add_const k) hD, unitLaw_apply (hD.preimage (measurable_add_const k)),
    ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply hD, smul_eq_mul,
    Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_one, inv_one, one_mul]
  have hset : (fun u : ℝ ↦ u + k) ⁻¹' D ∩ Set.Icc (0 : ℝ) 1 =
      (fun u : ℝ ↦ u + k) ⁻¹' (D ∩ Set.Icc k (k + 1)) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
    constructor
    · rintro ⟨hD, hu0, hu1⟩
      exact ⟨hD, by linarith, by linarith⟩
    · rintro ⟨hD, hk0, hk1⟩
      exact ⟨hD, by linarith, by linarith⟩
  rw [hset, measure_preimage_add_right]

private lemma map_unitLaw_add_restrict (k : ℝ) :
    unitLaw.map (fun u ↦ u + k) = volume.restrict (Set.Ico k (k + 1)) := by
  rw [map_unitLaw_add, ProbabilityTheory.cond, Real.volume_Icc, add_sub_cancel_left,
    ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ico_ae_eq_Icc.symm

private lemma conv_sum_dirac (s : Finset ℕ) (c : ℝ≥0∞) (hc : c ≠ ∞) :
    unitLaw ∗ (∑ k ∈ s, c • Measure.dirac (k : ℝ)) =
      ∑ k ∈ s, c • unitLaw.map (fun u ↦ u + (k : ℝ)) := by
  let _ (k : ℕ) : IsFiniteMeasure (c • Measure.dirac (k : ℝ)) :=
    Measure.smul_finite _ hc
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [Measure.conv_add, Measure.conv_smul_right, Measure.conv_dirac, ih]

private lemma sum_restrict_unitBlocks (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), volume.restrict (Set.Ico (k : ℝ) ((k : ℝ) + 1))) =
      volume.restrict (Set.Ico (0 : ℝ) ((n : ℝ) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.cast_add, Nat.cast_one]
      have hdisj : Disjoint (Set.Ico (0 : ℝ) ((n : ℝ) + 1))
          (Set.Ico ((n : ℝ) + 1) (((n : ℝ) + 1) + 1)) := by
        rw [Set.disjoint_left]
        intro x hx hx'
        exact (not_le_of_gt hx.2) hx'.1
      have hunion : Set.Ico (0 : ℝ) ((n : ℝ) + 1) ∪
          Set.Ico ((n : ℝ) + 1) (((n : ℝ) + 1) + 1) =
            Set.Ico (0 : ℝ) (((n : ℝ) + 1) + 1) := by
        ext x
        simp only [Set.mem_union, Set.mem_Ico]
        constructor
        · rintro (h | h)
          · exact ⟨h.1, h.2.trans_le (by linarith)⟩
          · exact ⟨(by positivity : (0 : ℝ) ≤ (n : ℝ) + 1).trans h.1, h.2⟩
        · intro h
          by_cases hx : x < (n : ℝ) + 1
          · exact Or.inl ⟨h.1, hx⟩
          · exact Or.inr ⟨le_of_not_gt hx, h.2⟩
      rw [← hunion, Measure.restrict_union hdisj measurableSet_Ico]

private lemma conv_unitLaw_integerLaw (n : ℕ) :
    unitLaw ∗ (integerLaw n).map (fun k : ℕ ↦ (k : ℝ)) = intervalLaw n := by
  rw [integerLaw, Measure.uniformOfFinset]
  have hcast : AEMeasurable (fun k : ℕ ↦ (k : ℝ))
      (∑ k ∈ Finset.range (n + 1),
        (((Finset.range (n + 1)).card : ℝ≥0∞))⁻¹ • Measure.dirac k) :=
    (measurable_of_countable _).aemeasurable
  rw [Measure.map_finset_sum hcast]
  simp_rw [Measure.map_smul _ (measurable_of_countable _).aemeasurable,
    Measure.map_dirac' (measurable_of_countable _)]
  rw [conv_sum_dirac _ _ (by simp), ← Finset.smul_sum]
  simp_rw [map_unitLaw_add_restrict]
  rw [sum_restrict_unitBlocks, intervalLaw, ProbabilityTheory.cond, Real.volume_Icc, sub_zero]
  have hc : (((Finset.range (n + 1)).card : ℝ≥0∞)) = ENNReal.ofReal ((n : ℝ) + 1) := by
    simp only [Finset.card_range, Nat.cast_add, Nat.cast_one]
    norm_cast
  rw [hc, Measure.restrict_congr_set Ico_ae_eq_Icc]

/-- If every time marginal of a real process is almost surely zero, then membership of its path in
any measurable path set is almost surely constant, according to whether the zero path belongs to the
set. -/
theorem ae_path_mem_of_forall_ae_eq_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℝ → Ω → ℝ} (hX : ∀ t, ∀ᵐ ω ∂P, X t ω = 0)
    {D : Set (ℝ → ℝ)} (hD : MeasurableSet D) :
    (fun ω t ↦ X t ω) ⁻¹' D =ᵐ[P]
      if (fun _ : ℝ ↦ (0 : ℝ)) ∈ D then Set.univ else ∅ := by
  obtain ⟨I, T, hI, rfl⟩ := hD.eq_preimage_restrict_countable
  change (fun ω ↦ I.domRestrict fun t ↦ X t ω) ⁻¹' T =ᵐ[P]
    if I.domRestrict (fun _ : ℝ ↦ (0 : ℝ)) ∈ T then Set.univ else ∅
  let _ : Countable I := hI
  have hzero : (fun ω ↦ I.domRestrict fun t ↦ X t ω) =ᵐ[P]
      (fun _ ↦ I.domRestrict fun _ : ℝ ↦ (0 : ℝ)) := by
    have hall : ∀ᵐ ω ∂P, ∀ t : I, X t ω = 0 := by
      rw [ae_all_iff]
      exact fun t ↦ hX t
    filter_upwards [hall] with ω hω
    funext t
    exact hω t
  have hpre := hzero.preimage T
  by_cases hz : I.domRestrict (fun _ : ℝ ↦ (0 : ℝ)) ∈ T <;> simpa [hz] using hpre

private abbrev ProcessSpace := ℕ → ℝ × (ℕ → ℕ)

private noncomputable def baseCoordinateLaw : Measure (ℝ × (ℕ → ℕ)) :=
  unitLaw.prod (Measure.infinitePi fun n ↦ integerLaw n)

private noncomputable def processMeasure : Measure ProcessSpace :=
  Measure.infinitePi fun _ : ℕ ↦ baseCoordinateLaw

private local instance isProbabilityMeasure_baseCoordinateLaw : IsProbabilityMeasure baseCoordinateLaw := by
  unfold baseCoordinateLaw
  infer_instance

private local instance isProbabilityMeasure_processMeasure : IsProbabilityMeasure processMeasure := by
  unfold processMeasure
  infer_instance

private noncomputable def latticeProcess : ℝ → ProcessSpace → ℝ :=
  fun t ω ↦ if ∃ i, ∃ z : ℤ, t - (ω i).1 = (z : ℝ) then 1 else 0

private noncomputable def samplingTime (n i : ℕ) (ω : ProcessSpace) : ℝ :=
  (ω i).1 + ((ω i).2 n : ℝ)

private lemma measurable_latticeProcess :
    Measurable fun q : ℝ × ProcessSpace ↦ latticeProcess q.1 q.2 := by
  have hset : MeasurableSet {q : ℝ × ProcessSpace |
      ∃ i, ∃ z : ℤ, q.1 - (q.2 i).1 = (z : ℝ)} := by
    have heq : {q : ℝ × ProcessSpace | ∃ i, ∃ z : ℤ, q.1 - (q.2 i).1 = (z : ℝ)} =
        ⋃ i, ⋃ z : ℤ, {q : ℝ × ProcessSpace | q.1 - (q.2 i).1 = (z : ℝ)} := by
      ext q
      simp
    rw [heq]
    apply MeasurableSet.iUnion
    intro i
    apply MeasurableSet.iUnion
    intro z
    exact measurableSet_eq_fun
      (measurable_fst.sub (((measurable_pi_apply i).comp measurable_snd).fst)) measurable_const
  exact Measurable.ite hset measurable_const measurable_const

private lemma measurable_samplingTime (n i : ℕ) : Measurable (samplingTime n i) := by
  exact (measurable_pi_apply i).fst.add
    ((measurable_of_countable _).comp ((measurable_pi_apply n).comp (measurable_pi_apply i).snd))

private lemma iIndepFun_samplingTime (n : ℕ) : iIndepFun (samplingTime n) processMeasure := by
  have h := iIndepFun_infinitePi (P := fun _ : ℕ ↦ baseCoordinateLaw)
    (X := fun _ : ℕ ↦ fun p : ℝ × (ℕ → ℕ) ↦ p.1 + (p.2 n : ℝ)) (fun _ ↦ by
      exact measurable_fst.add
        ((measurable_of_countable _).comp ((measurable_pi_apply n).comp measurable_snd)))
  unfold samplingTime
  exact h

private lemma map_process_coordinate (i : ℕ) :
    processMeasure.map (fun ω ↦ (ω i).1) = unitLaw := by
  calc
    processMeasure.map (fun ω ↦ (ω i).1) =
        (processMeasure.map (fun ω ↦ ω i)).map Prod.fst := by
      exact (Measure.map_map (μ := processMeasure) (g := Prod.fst)
        (f := fun ω ↦ ω i) measurable_fst (measurable_pi_apply i)).symm
    _ = unitLaw := by
      rw [processMeasure, Measure.infinitePi_map_eval, baseCoordinateLaw, Measure.map_fst_prod,
        measure_univ, one_smul]

private lemma process_coordinate_null (i : ℕ) (a : ℝ) :
    processMeasure {ω | (ω i).1 = a} = 0 := by
  change processMeasure ((fun ω ↦ (ω i).1) ⁻¹' {a}) = 0
  rw [← Measure.map_apply (measurable_pi_apply i).fst (measurableSet_singleton a),
    map_process_coordinate]
  have hac : unitLaw ≪ volume := by
    rw [unitLaw]
    exact ProbabilityTheory.cond_absolutelyContinuous
  exact hac (by simp)

private lemma ae_latticeProcess_eq_zero (t : ℝ) :
    ∀ᵐ ω ∂processMeasure, latticeProcess t ω = 0 := by
  rw [ae_iff]
  have hB : processMeasure (⋃ i, ⋃ z : ℤ, {ω | (ω i).1 = t - (z : ℝ)}) = 0 := by
    exact measure_iUnion_null fun i ↦ measure_iUnion_null fun z ↦ process_coordinate_null i _
  have hset : {ω | ¬ latticeProcess t ω = 0} =
      ⋃ i, ⋃ z : ℤ, {ω | (ω i).1 = t - (z : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro hω
      have h : ∃ i, ∃ z : ℤ, t - (ω i).1 = (z : ℝ) := by
        by_contra hn
        exact hω (by simp [latticeProcess, hn])
      rcases h with ⟨i, z, hiz⟩
      exact ⟨i, z, by linarith⟩
    · rintro ⟨i, z, hiz⟩ hzero
      have h : ∃ j, ∃ z : ℤ, t - (ω j).1 = (z : ℝ) := ⟨i, z, by linarith⟩
      simp [latticeProcess, h] at hzero
  rw [hset]
  exact hB

private lemma latticeProcess_samplingTime (n i : ℕ) (ω : ProcessSpace) :
    latticeProcess (samplingTime n i ω) ω = 1 := by
  have h : ∃ j, ∃ z : ℤ, samplingTime n i ω - (ω j).1 = (z : ℝ) := by
    refine ⟨i, ((ω i).2 n : ℤ), ?_⟩
    simp [samplingTime]
  simp [latticeProcess, h]

private lemma map_baseCoordinate_sampling (n : ℕ) :
    baseCoordinateLaw.map (fun p : ℝ × (ℕ → ℕ) ↦ p.1 + (p.2 n : ℝ)) = intervalLaw n := by
  have hN : Measurable fun N : ℕ → ℕ ↦ (N n : ℝ) :=
    (measurable_of_countable _).comp (measurable_pi_apply n)
  rw [show (fun p : ℝ × (ℕ → ℕ) ↦ p.1 + (p.2 n : ℝ)) =
      (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ Prod.map id (fun N ↦ (N n : ℝ)) from rfl,
    baseCoordinateLaw, ← Measure.map_map measurable_add (measurable_id.prodMap hN),
    ← Measure.map_prod_map _ _ measurable_id hN, Measure.map_id]
  have hNlaw : (Measure.infinitePi fun m ↦ integerLaw m).map (fun N ↦ (N n : ℝ)) =
      (integerLaw n).map (fun k : ℕ ↦ (k : ℝ)) := by
    calc
      (Measure.infinitePi fun m ↦ integerLaw m).map (fun N ↦ (N n : ℝ)) =
          ((Measure.infinitePi fun m ↦ integerLaw m).map (fun N ↦ N n)).map
            (fun k : ℕ ↦ (k : ℝ)) := by
        exact (Measure.map_map (μ := Measure.infinitePi fun m ↦ integerLaw m)
          (g := fun k : ℕ ↦ (k : ℝ)) (f := fun N ↦ N n)
          (measurable_of_countable _) (measurable_pi_apply n)).symm
      _ = (integerLaw n).map (fun k : ℕ ↦ (k : ℝ)) := by
        rw [Measure.infinitePi_map_eval]
  rw [hNlaw]
  exact conv_unitLaw_integerLaw n

private lemma map_samplingTime (n i : ℕ) : processMeasure.map (samplingTime n i) = intervalLaw n := by
  let g : ℝ × (ℕ → ℕ) → ℝ := fun p ↦ p.1 + (p.2 n : ℝ)
  have hg : Measurable g := measurable_fst.add
    ((measurable_of_countable _).comp ((measurable_pi_apply n).comp measurable_snd))
  calc
    processMeasure.map (samplingTime n i) = (processMeasure.map (fun ω ↦ ω i)).map g := by
      exact (Measure.map_map (μ := processMeasure) (g := g) (f := fun ω ↦ ω i)
        hg (measurable_pi_apply i)).symm
    _ = baseCoordinateLaw.map g := by rw [processMeasure, Measure.infinitePi_map_eval]
    _ = intervalLaw n := map_baseCoordinate_sampling n

private lemma map_samplingTime_sequence (n : ℕ) :
    processMeasure.map (fun ω i ↦ samplingTime n i ω) =
      Measure.infinitePi fun _ : ℕ ↦ intervalLaw n := by
  simpa only [map_samplingTime] using
    (iIndepFun_samplingTime n).map_fun_eq_infinitePi_map (measurable_samplingTime n)

private lemma asymptotic_samplingTime :
    Measure.IsAsymptoticallyInvariantOnSequences
      (fun n ↦ processMeasure.map fun ω i ↦ samplingTime n i ω) atTop := by
  simpa only [map_samplingTime_sequence, intervalLaw] using
    isAsymptoticallyInvariantOnSequences_infinitePi
      (ν := fun n ↦ intervalLaw n) isAsymptoticallyInvariant_cond_volume_Icc

private lemma map_path_eq_dirac_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℝ} (hX : ∀ t, ∀ᵐ ω ∂P, X t ω = 0)
    (hXm : Measurable fun ω t ↦ X t ω) :
    P.map (fun ω t ↦ X t ω) = Measure.dirac (fun _ : ℝ ↦ (0 : ℝ)) := by
  ext D hD
  rw [Measure.map_apply hXm hD, Measure.dirac_apply' _ hD,
    measure_congr (ae_path_mem_of_forall_ae_eq_zero hX hD)]
  by_cases hz : (fun _ : ℝ ↦ (0 : ℝ)) ∈ D <;> simp [hz]

private lemma indepFun_path_of_forall_ae_eq_zero {Ω β : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ}
    (hX : ∀ t, ∀ᵐ ω ∂P, X t ω = 0) (Y : Ω → β) :
    IndepFun (fun ω t ↦ X t ω) Y P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro D E hD _
  have hDae := ae_path_mem_of_forall_ae_eq_zero hX hD
  have hinter : (fun ω t ↦ X t ω) ⁻¹' D ∩ Y ⁻¹' E =ᵐ[P]
      (if (fun _ : ℝ ↦ (0 : ℝ)) ∈ D then Set.univ else ∅) ∩ Y ⁻¹' E :=
    hDae.inter (EventuallyEqSet.refl _ _)
  rw [measure_congr hinter, measure_congr hDae]
  by_cases hz : (fun _ : ℝ ↦ (0 : ℝ)) ∈ D <;> simp [hz]

private lemma measurable_latticePath : Measurable fun ω t ↦ latticeProcess t ω := by
  rw [measurable_pi_iff]
  intro t
  exact measurable_latticeProcess.comp (measurable_const.prodMk measurable_id)

private lemma measurable_shiftedLatticePath (t : ℝ) :
    Measurable fun ω s ↦ latticeProcess (s + t) ω := by
  rw [measurable_pi_iff]
  intro s
  exact measurable_latticeProcess.comp (measurable_const.prodMk measurable_id)

private lemma stationary_latticeProcess : IsStationaryProcess latticeProcess processMeasure := by
  intro t
  refine ⟨(measurable_shiftedLatticePath t).aemeasurable, measurable_latticePath.aemeasurable, ?_⟩
  change processMeasure.map (fun ω s ↦ latticeProcess (s + t) ω) =
    processMeasure.map (fun ω s ↦ latticeProcess s ω)
  rw [map_path_eq_dirac_zero (fun s ↦ ae_latticeProcess_eq_zero (s + t))
      (measurable_shiftedLatticePath t),
    map_path_eq_dirac_zero ae_latticeProcess_eq_zero measurable_latticePath]

/-- On the sampling at independent times of [kallenberg2021], Lemma 27.1, an example of the project:
a stationary, jointly measurable real process which is almost surely zero at each fixed time, and
independent asymptotically invariant times, independent of the path of the process as an element of
the product space, at which the process is almost surely equal to `1`. -/
theorem exists_indepFun_process_forall_ae_eq_zero_and_forall_ae_sample_eq_one :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ → Ω → ℝ) (τ : ℕ → ℕ → Ω → ℝ), IsProbabilityMeasure P ∧
      (Measurable fun q : ℝ × Ω ↦ X q.1 q.2) ∧ IsStationaryProcess X P ∧ (∀ n i, Measurable (τ n i)) ∧
        (∀ n, iIndepFun (τ n) P) ∧ (∀ n, IndepFun (fun ω t ↦ X t ω) (fun ω i ↦ τ n i ω) P) ∧
          Measure.IsAsymptoticallyInvariantOnSequences (fun n ↦ P.map fun ω i ↦ τ n i ω) atTop ∧
            (∀ t, ∀ᵐ ω ∂P, X t ω = 0) ∧ ∀ n i, ∀ᵐ ω ∂P, X (τ n i ω) ω = 1 := by
  refine ⟨ProcessSpace, inferInstance, processMeasure, latticeProcess, samplingTime,
    isProbabilityMeasure_processMeasure, measurable_latticeProcess, stationary_latticeProcess,
    measurable_samplingTime, iIndepFun_samplingTime, ?_, asymptotic_samplingTime,
    ae_latticeProcess_eq_zero, ?_⟩
  · intro n
    exact indepFun_path_of_forall_ae_eq_zero ae_latticeProcess_eq_zero _
  · intro n i
    exact Filter.Eventually.of_forall (latticeProcess_samplingTime n i)

end Kallenberg.Internal.ErgodicTheory
