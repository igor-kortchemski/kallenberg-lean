/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import Kallenberg.Counterexamples.DefinitionsShift
public import Kallenberg.RandomWalk.RenewalBasic
public import Kallenberg.RandomWalk.StationaryRenewal
public import Kallenberg.RandomWalk.RenewalTheorem
public import Kallenberg.ErgodicTheory.DefinitionsFlows

/-! # Proofs of the counterexamples for the right shifts

The statements are in `Kallenberg.Counterexamples.RenewalShifts`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Counterexamples.RenewalShift

/-! ### The shifted measure -/

/-- The right shift by `t`, on `[0, ∞)`, is the measure seen from `-t`. -/
lemma futureFrom_translate (ξ : Measure ℝ) (t : ℝ) : (ξ.translate t).futureFrom 0 = ξ.futureFrom (-t) := by
  rw [(Kallenberg.futureFrom_apply (ξ.translate t) 0 MeasurableSet.univ).2,
    (Kallenberg.futureFrom_apply ξ (-t) MeasurableSet.univ).2, Measure.translate,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 2
  funext x
  simp

lemma futureFrom_zero_Iio (ξ : Measure ℝ) (b : ℝ≥0) : ξ.futureFrom 0 (Set.Iio b) = ξ (Set.Ico 0 (b : ℝ)) := by
  rw [(Kallenberg.futureFrom_apply ξ 0 measurableSet_Iio).1]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨by simp, by simpa using hy⟩
  · rintro ⟨h0, hb⟩
    exact ⟨⟨x, h0⟩, by exact_mod_cast hb, add_zero x⟩

lemma futureFrom_neg_Iio_le (ξ : Measure ℝ) (b : ℝ≥0) (t : ℝ) :
    ξ.futureFrom (-t) (Set.Iio b) ≤ ξ (Set.Iio (b - t)) := by
  rw [(Kallenberg.futureFrom_apply ξ (-t) measurableSet_Iio).1]
  refine measure_mono ?_
  rintro _ ⟨y, hy, rfl⟩
  have : (y : ℝ) < b := by exact_mod_cast hy
  simp only [Set.mem_Iio]
  linarith

/-! ### The general lemma -/

theorem ae_measure_Ici_eq_zero_of_isRightShiftStationaryOnHalfLine {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ} (hfin : ∀ᵐ ω ∂P, ξ ω (Set.Iio 0) < ∞)
    (hξ : IsRightShiftStationaryOnHalfLine ξ P) : ∀ᵐ ω ∂P, ξ ω (Set.Ici 0) = 0 := by
  have key (b : ℕ) : ∀ᵐ ω ∂P, ξ ω (Set.Ico 0 (b : ℝ)) = 0 := by
    let F : Measure ℝ≥0 → ℝ≥0∞ := fun ρ ↦ min (ρ (Set.Iio (b : ℝ≥0))) 1
    have hF : Measurable F := (Measure.measurable_coe measurableSet_Iio).min measurable_const
    have hint (n : ℕ) : ∫⁻ ω, F ((ξ ω).futureFrom (-(n : ℝ))) ∂P = ∫⁻ ω, F ((ξ ω).futureFrom 0) ∂P := by
      have h := ((hξ n).comp hF).lintegral_eq
      simpa [futureFrom_translate, Function.comp_def] using h
    have hmeas (n : ℕ) : AEMeasurable (fun ω ↦ F ((ξ ω).futureFrom (-(n : ℝ)))) P := by
      have h := ((hξ n).comp hF).aemeasurable_fst
      simpa [futureFrom_translate, Function.comp_def] using h
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ F ((ξ ω).futureFrom (-(n : ℝ)))) atTop (𝓝 0) := by
      filter_upwards [hfin] with ω hω
      have h1 : Tendsto (fun n : ℕ ↦ ξ ω (Set.Iio ((b : ℝ) - n))) atTop (𝓝 0) := by
        have hanti : Antitone fun n : ℕ ↦ Set.Iio ((b : ℝ) - n) := by
          intro i j hij
          refine Set.Iio_subset_Iio ?_
          have : (i : ℝ) ≤ j := by exact_mod_cast hij
          linarith
        have hempty : ⋂ n : ℕ, Set.Iio ((b : ℝ) - n) = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
          obtain ⟨n, hn⟩ := exists_nat_ge ((b : ℝ) - x)
          have := Set.mem_iInter.1 hx n
          simp only [Set.mem_Iio] at this
          linarith
        have h := tendsto_measure_iInter_atTop (μ := ξ ω) (fun n : ℕ ↦ measurableSet_Iio.nullMeasurableSet) hanti
          ⟨b, by simpa using hω.ne⟩
        rwa [hempty, measure_empty] at h
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le) fun n ↦ ?_
      exact (min_le_left _ _).trans (by simpa using futureFrom_neg_Iio_le (ξ ω) b n)
    have h0 : Tendsto (fun n : ℕ ↦ ∫⁻ ω, F ((ξ ω).futureFrom (-(n : ℝ))) ∂P) atTop (𝓝 (∫⁻ _, 0 ∂P)) :=
      tendsto_lintegral_of_dominated_convergence' (fun _ ↦ 1) hmeas
        (fun n ↦ Eventually.of_forall fun ω ↦ min_le_right _ _) (by simp) hlim
    simp only [hint, lintegral_zero] at h0
    have hzero : ∫⁻ ω, F ((ξ ω).futureFrom 0) ∂P = 0 := tendsto_nhds_unique tendsto_const_nhds h0
    have hmeas0 : AEMeasurable (fun ω ↦ F ((ξ ω).futureFrom 0)) P := by simpa using hmeas 0
    filter_upwards [(lintegral_eq_zero_iff' hmeas0).1 hzero] with ω hω
    have h2 : (ξ ω).futureFrom 0 (Set.Iio (b : ℝ≥0)) = 0 := by
      rcases min_choice ((ξ ω).futureFrom 0 (Set.Iio (b : ℝ≥0))) 1 with h | h
      · exact h ▸ hω
      · exact absurd (h ▸ hω : (1 : ℝ≥0∞) = 0) one_ne_zero
    simpa [futureFrom_zero_Iio] using h2
  filter_upwards [ae_all_iff.2 key] with ω hω
  refine measure_mono_null (fun x hx ↦ ?_) (measure_iUnion_null hω)
  obtain ⟨n, hn⟩ := exists_nat_gt x
  exact Set.mem_iUnion.2 ⟨n, hx, hn⟩

/-! ### Occupation measures -/

lemma occupationMeasure_Iio_lt_top {Ω : Type*} {X : ℕ → Ω → ℝ} {ω : Ω}
    (h : Tendsto (fun n ↦ X n ω) atTop atTop) : occupationMeasure X ω (Set.Iio 0) < ∞ := by
  rw [Kallenberg.occupationMeasure_apply X ω measurableSet_Iio]
  have hf : {n : ℕ | X n ω ∈ Set.Iio 0}.Finite := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_ge_atTop 0)
    refine (Set.finite_lt_nat N).subset fun n hn ↦ ?_
    by_contra hc
    exact absurd (hN n (not_lt.1 hc)) (not_le.2 hn)
  rw [hf.encard_eq_coe_toFinset_card]
  simp

lemma occupationMeasure_ne_zero {Ω : Type*} {X : ℕ → Ω → ℝ} {ω : Ω} {B : Set ℝ} (hB : MeasurableSet B) {n : ℕ}
    (h : X n ω ∈ B) : occupationMeasure X ω B ≠ 0 := by
  rw [Kallenberg.occupationMeasure_apply X ω hB]
  have : {n : ℕ | X n ω ∈ B} ≠ ∅ := Set.nonempty_iff_ne_empty.1 ⟨n, h⟩
  simpa using this

theorem not_isRightShiftStationaryOnHalfLine_occupationMeasure {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ) :
    ¬ IsRightShiftStationaryOnHalfLine (occupationMeasure X) P := by
  intro h
  have htop := Kallenberg.Internal.Renewal.ae_tendsto_atTop_of_isRandomWalkFrom_of_integral_pos hX hint hpos
  have h0 := ae_measure_Ici_eq_zero_of_isRightShiftStationaryOnHalfLine
    (htop.mono fun ω hω ↦ occupationMeasure_Iio_lt_top hω) h
  obtain ⟨ω, hω, hω0⟩ := (htop.and h0).exists
  obtain ⟨n, hn⟩ := (hω.eventually_ge_atTop 0).exists
  exact occupationMeasure_ne_zero measurableSet_Ici hn hω0

lemma dirac_conv_occupationMeasure {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) (a : ℝ) :
    (Measure.dirac a).conv (occupationMeasure X ω) = occupationMeasure (fun n ω ↦ a + X n ω) ω := by
  have : SFinite (occupationMeasure X ω) := by
    change SFinite (Measure.sum fun n ↦ Measure.dirac (X n ω))
    infer_instance
  rw [Measure.dirac_conv, occupationMeasure, occupationMeasure, Measure.map_sum (measurable_const_add a).aemeasurable]
  congr 1
  funext n
  rw [Measure.map_dirac' (measurable_const_add a)]

theorem not_exists_isRightShiftStationaryOnHalfLine_delay {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P) (hμ : μ (Set.Iio 0) = 0)
    (hν : ν (Set.Iio 0) = 0) :
    ¬ ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (α : Ω' → ℝ),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ AEMeasurable α P' ∧
        (∀ᵐ ω ∂P', 0 ≤ α ω) ∧
        IsRightShiftStationaryOnHalfLine
          (fun ω ↦ (Measure.dirac (α ω)).conv (occupationMeasure X (π ω))) P' := by
  rintro ⟨Ω', m', P', π, α, hP', hπ, -, -, hα, hst⟩
  have hnn : ∀ᵐ ω ∂P', ∀ n, 0 ≤ X n (π ω) :=
    hπ.quasiMeasurePreserving.ae (Kallenberg.Internal.Renewal.ae_nonneg_of_isRandomWalkFrom hX hμ hν)
  have h0 := ae_measure_Ici_eq_zero_of_isRightShiftStationaryOnHalfLine (P := P') ?_ hst
  · obtain ⟨ω, ⟨h1, h2⟩, h3⟩ := ((hnn.and hα).and h0).exists
    rw [dirac_conv_occupationMeasure] at h3
    exact occupationMeasure_ne_zero (n := 0) measurableSet_Ici (add_nonneg h2 (h1 0)) h3
  · filter_upwards [hnn, hα] with ω h1 h2
    rw [dirac_conv_occupationMeasure, Kallenberg.occupationMeasure_apply _ _ measurableSet_Iio]
    have : {n : ℕ | α ω + X n (π ω) ∈ Set.Iio 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun n hn ↦ absurd (add_nonneg h2 (h1 n)) (not_le.2 hn)
    rw [this]
    simp

/-! ### Unit steps -/

lemma iIndepFun_const_dirac (c : ℝ) : iIndepFun (fun (_ : ℕ) (_ : PUnit.{u + 1}) ↦ c) (Measure.dirac PUnit.unit) := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases h : ∀ i ∈ S, c ∈ sets i
  · have h1 : (⋂ i ∈ S, (fun _ : PUnit.{u + 1} ↦ c) ⁻¹' sets i) = Set.univ := by
      ext; simpa using h
    have h2 : ∀ i ∈ S, (Measure.dirac PUnit.unit) ((fun _ : PUnit.{u + 1} ↦ c) ⁻¹' sets i) = 1 := by
      intro i hi
      simp [h i hi]
    rw [h1, Finset.prod_congr rfl h2]
    simp
  · push Not at h
    obtain ⟨i, hi, hc⟩ := h
    have h1 : (⋂ i ∈ S, (fun _ : PUnit.{u + 1} ↦ c) ⁻¹' sets i) = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx ↦ hc ?_
      exact Set.mem_iInter₂.1 hx i hi
    rw [h1, measure_empty, eq_comm]
    refine Finset.prod_eq_zero hi ?_
    have : (fun _ : PUnit.{u + 1} ↦ c) ⁻¹' sets i = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ hc hx
    rw [this, measure_empty]

lemma isRandomWalk_natCast : IsRandomWalk (fun (n : ℕ) (_ : PUnit.{u + 1}) ↦ (n : ℝ)) (Measure.dirac PUnit.unit) := by
  refine ⟨by simp, ?_, fun n ↦ ?_⟩
  · simpa using iIndepFun_const_dirac.{u} 1
  · simpa using IdentDistrib.refl (f := fun _ : PUnit.{u + 1} ↦ (1 : ℝ)) aemeasurable_const

lemma lintegral_ofReal_dirac_one : ∫⁻ x, ENNReal.ofReal x ∂(Measure.dirac (1 : ℝ)) = 1 := by
  rw [lintegral_dirac]
  simp

theorem exists_isRandomWalk_not_exists_isRightShiftStationaryOnHalfLine_delay :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ n, Measurable (X n)) ∧ IsRandomWalk X P ∧ HasLaw (X 1) (Measure.dirac 1) P ∧
        ∫⁻ x, ENNReal.ofReal x ∂(Measure.dirac (1 : ℝ)) = 1 ∧
        ¬ ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (α : Ω' → ℝ),
          IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ AEMeasurable α P' ∧
            (∀ᵐ ω ∂P', 0 ≤ α ω) ∧
            IsRightShiftStationaryOnHalfLine
              (fun ω ↦ (Measure.dirac (α ω)).conv (occupationMeasure X (π ω))) P' := by
  have hlaw : HasLaw (fun _ : PUnit.{u + 1} ↦ ((1 : ℕ) : ℝ)) (Measure.dirac 1) (Measure.dirac PUnit.unit) :=
    ⟨aemeasurable_const, by simp⟩
  refine ⟨PUnit, inferInstance, Measure.dirac PUnit.unit, fun n _ ↦ (n : ℝ), inferInstance, fun n ↦ measurable_const,
    isRandomWalk_natCast, hlaw, lintegral_ofReal_dirac_one, ?_⟩
  have hX := (Kallenberg.isRandomWalk_iff_isRandomWalkFrom_dirac (E := ℝ)).1 isRandomWalk_natCast.{u}
  rw [hlaw.map_eq] at hX
  exact not_exists_isRightShiftStationaryOnHalfLine_delay hX (by simp) (by simp)

lemma equilibriumDelay_dirac_one : (Measure.dirac (1 : ℝ)).equilibriumDelay = volume.restrict (Set.Icc 0 1) := by
  rw [Measure.equilibriumDelay, lintegral_ofReal_dirac_one, inv_one, one_smul]
  have h : (fun s : ℝ ↦ Measure.dirac (1 : ℝ) (Set.Ioi s)) = (Set.Iio 1).indicator 1 := by
    funext s
    rw [Measure.dirac_apply' _ measurableSet_Ioi]
    rfl
  rw [h, withDensity_indicator_one measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio, Set.inter_comm,
    Set.Ici_inter_Iio]
  exact Measure.restrict_congr_set Ico_ae_eq_Icc

theorem exists_isRandomWalkFrom_uniform_not_isRightShiftStationaryOnHalfLine :
    (Measure.dirac (1 : ℝ)).equilibriumDelay = volume.restrict (Set.Icc 0 1) ∧
      (Measure.dirac (1 : ℝ)).ladderHeightLaw.equilibriumDelay = volume.restrict (Set.Icc 0 1) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℝ),
        IsProbabilityMeasure P ∧ (∀ n, Measurable (X n)) ∧
          IsRandomWalkFrom X (Measure.dirac 1) (volume.restrict (Set.Icc 0 1)) P ∧
          (occupationIntensity X P).futureFrom 0 = lebesgueNNReal ∧
          ¬ IsRightShiftStationaryOnHalfLine (occupationMeasure X) P := by
  have h2 : (Measure.dirac (1 : ℝ)).ladderHeightLaw.equilibriumDelay = volume.restrict (Set.Icc 0 1) := by
    rw [Kallenberg.equilibriumDelay_ladderHeightLaw (by simp), equilibriumDelay_dirac_one]
  refine ⟨equilibriumDelay_dirac_one, h2, ?_⟩
  have : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 1)) := ⟨by simp⟩
  obtain ⟨Ω, m, P, X, hP, hXm, hX⟩ :=
    Kallenberg.exists_isRandomWalkFrom (Measure.dirac (1 : ℝ)) ((volume : Measure ℝ).restrict (Set.Icc 0 1))
  have hint : Integrable (fun x : ℝ ↦ x) (Measure.dirac (1 : ℝ)) := integrable_dirac (by simp)
  have hmean : ∫ x, x ∂(Measure.dirac (1 : ℝ)) = 1 := integral_dirac _ _
  refine ⟨Ω, m, P, X, hP, hXm, hX, ?_,
    not_isRightShiftStationaryOnHalfLine_occupationMeasure hX hint (by rw [hmean]; exact one_pos)⟩
  have h := (Kallenberg.isStationaryOnHalfLine_occupationMeasure (h2 ▸ hX) hint (by rw [hmean]; exact one_pos)).2
  simpa [hmean] using h

/-! ### A test function, and the reflection of the line -/

/-- The tent function on `[0, 2]`. It is symmetric around `1`. -/
noncomputable def tent (x : ℝ) : ℝ := max 0 (1 - |x - 1|)

lemma continuous_tent : Continuous tent := by unfold tent; fun_prop

lemma tent_nonneg (x : ℝ) : 0 ≤ tent x := le_max_left _ _

lemma tent_le_one (x : ℝ) : tent x ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg (x - 1)])

lemma tent_two_sub (x : ℝ) : tent (2 - x) = tent x := by
  unfold tent
  rw [show (2 - x - 1 : ℝ) = -(x - 1) by ring, abs_neg]

lemma tent_of_nonpos {x : ℝ} (hx : x ≤ 0) : tent x = 0 :=
  max_eq_left (by rw [abs_of_nonpos (by linarith)]; linarith)

lemma tent_of_two_le {x : ℝ} (hx : 2 ≤ x) : tent x = 0 := by
  rw [← tent_two_sub]
  exact tent_of_nonpos (by linarith)

lemma continuous_tent_coe : Continuous fun x : ℝ≥0 ↦ tent x := continuous_tent.comp NNReal.continuous_coe

lemma hasCompactSupport_tent_coe : HasCompactSupport fun x : ℝ≥0 ↦ tent x :=
  HasCompactSupport.intro (K := Set.Icc 0 2) isCompact_Icc fun x hx ↦ by
    refine tent_of_two_le ?_
    have : ¬ x ≤ 2 := fun h ↦ hx ⟨zero_le, h⟩
    exact_mod_cast (not_le.1 this).le

lemma lintegral_tent_futureFrom (ξ : Measure ℝ) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (tent x) ∂(ξ.futureFrom t) = ∫⁻ y, ENNReal.ofReal (tent (y - t)) ∂ξ := by
  have he := Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_add_const t
  have h1 := he.lintegral_map (μ := ξ.futureFrom t) (fun y ↦ ENNReal.ofReal (tent (y - t)))
  simp only [add_sub_cancel_right] at h1
  rw [← h1, Measure.futureFrom, he.map_comap, ← lintegral_indicator he.measurableSet_range]
  congr 1
  funext y
  by_cases hy : y ∈ Set.range fun x : ℝ≥0 ↦ (x : ℝ) + t
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy, tent_of_nonpos, ENNReal.ofReal_zero]
    by_contra hc
    exact hy ⟨⟨y - t, (not_le.1 hc).le⟩, sub_add_cancel y t⟩

/-- Reflection: for the test function, the right shift of `ξ` by `t` is the image of `ξ` under
`x ↦ -x`, seen from `t - 2`. -/
lemma lintegral_tent_translate (ξ : Measure ℝ) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (tent x) ∂((ξ.translate t).futureFrom 0) =
      ∫⁻ x, ENNReal.ofReal (tent x) ∂((ξ.map fun x ↦ -x).futureFrom (t - 2)) := by
  have hm : Measurable fun y : ℝ ↦ ENNReal.ofReal (tent (y - (t - 2))) :=
    ENNReal.measurable_ofReal.comp (continuous_tent.measurable.comp (measurable_id.sub_const _))
  rw [futureFrom_translate, lintegral_tent_futureFrom, lintegral_tent_futureFrom, lintegral_map hm measurable_neg]
  refine lintegral_congr fun y ↦ ?_
  rw [← tent_two_sub (y - -t)]
  ring_nf

lemma integral_tent_eq (ρ : Measure ℝ≥0) : ∫ x, tent x ∂ρ = (∫⁻ x, ENNReal.ofReal (tent x) ∂ρ).toReal :=
  integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ tent_nonneg x)
    continuous_tent_coe.aestronglyMeasurable

lemma lintegral_tent_lebesgue_pos : 0 < ∫⁻ x, ENNReal.ofReal (tent x) ∂lebesgueNNReal := by
  have hm : Measurable fun x : ℝ≥0 ↦ ENNReal.ofReal (tent x) :=
    ENNReal.measurable_ofReal.comp continuous_tent_coe.measurable
  rw [lintegral_pos_iff_support hm]
  have h : Set.Ico (1 : ℝ≥0) 2 ⊆ Function.support fun x : ℝ≥0 ↦ ENNReal.ofReal (tent x) := by
    intro x hx
    have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx.1
    have h2 : (x : ℝ) < 2 := by exact_mod_cast hx.2
    simp only [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    refine lt_max_of_lt_right ?_
    rw [abs_of_nonneg (by linarith)]
    linarith
  refine lt_of_lt_of_le ?_ (measure_mono h)
  rw [Kallenberg.Internal.Renewal.lebesgueNNReal_apply_Ico]
  have : (2 - 1 : ℝ≥0) = 1 := by
    rw [tsub_eq_iff_eq_add_of_le one_le_two]; norm_num
  rw [this]
  simp

lemma lintegral_tent_lt_top {ρ : Measure ℝ} (hρ : ρ.IsBoundedlyFinite) :
    ∫⁻ x, ENNReal.ofReal (tent x) ∂(ρ.futureFrom 0) < ∞ := by
  rw [lintegral_tent_futureFrom]
  calc ∫⁻ y, ENNReal.ofReal (tent (y - 0)) ∂ρ
      ≤ ∫⁻ y, (Set.Icc (0 : ℝ) 2).indicator 1 y ∂ρ := by
        refine lintegral_mono fun y ↦ ?_
        rw [sub_zero]
        by_cases hy : y ∈ Set.Icc (0 : ℝ) 2
        · rw [Set.indicator_of_mem hy]
          exact ENNReal.ofReal_le_one.2 (tent_le_one y)
        · rw [Set.indicator_of_notMem hy, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
          rcases lt_or_ge y 0 with h | h
          · exact (tent_of_nonpos h.le).le
          · exact (tent_of_two_le (not_le.1 fun h' ↦ hy ⟨h, h'⟩).le).le
    _ = ρ (Set.Icc 0 2) := lintegral_indicator_one measurableSet_Icc
    _ < ∞ := hρ.measure_lt_top_of_isBounded (Metric.isBounded_Icc 0 2)

lemma lintegral_tent_lebesgue_ne_top : ∫⁻ x, ENNReal.ofReal (tent x) ∂lebesgueNNReal ≠ ∞ := by
  rw [← Kallenberg.futureFrom_volume 0]
  exact (lintegral_tent_lt_top ⟨fun _ hB ↦ hB.measure_lt_top⟩).ne

/-! ### The reflected walk -/

lemma isRandomWalkFrom_neg {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ}
    (hX : IsRandomWalkFrom X μ ν P) :
    IsRandomWalkFrom (fun n ω ↦ -X n ω) (μ.map fun x ↦ -x) (ν.map fun x ↦ -x) P := by
  have hsub (n : ℕ) (ω : Ω) : -X n ω - -X 0 ω = -(X n ω - X 0 ω) := by ring
  refine ⟨(hasLaw_map measurable_neg.aemeasurable).comp hX.hasLaw_zero, ?_, ?_, ?_⟩
  · simp only [hsub]
    exact Kallenberg.Internal.Renewal.isRandomWalk_neg hX.isRandomWalk_sub
  · simp only [hsub]
    exact (hasLaw_map measurable_neg.aemeasurable).comp hX.hasLaw_step
  · simp only [hsub]
    exact hX.indepFun.comp (φ := fun x : ℝ ↦ -x) (ψ := fun (w : ℕ → ℝ) n ↦ -w n) measurable_neg
      (Measurable.of_eval fun n ↦ (measurable_pi_apply n).neg)

lemma isNonArithmetic_neg {μ : Measure ℝ} [IsProbabilityMeasure μ] (hna : μ.IsNonArithmetic) :
    (μ.map fun x ↦ -x).IsNonArithmetic := by
  have : IsProbabilityMeasure (μ.map fun x ↦ -x) := (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 inferInstance
  rw [Kallenberg.isNonArithmetic_iff] at hna ⊢
  intro a
  have h : (μ.map fun x ↦ -x) (AddSubgroup.zmultiples a : Set ℝ) = μ (AddSubgroup.zmultiples a : Set ℝ) := by
    rw [show (fun x : ℝ ↦ -x) = MeasurableEquiv.neg ℝ from rfl, MeasurableEquiv.map_apply]
    congr 1
    ext x
    simp
  rw [h]
  exact hna a

lemma occupationMeasure_neg {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    occupationMeasure (fun n ω ↦ -X n ω) ω = (occupationMeasure X ω).map fun x ↦ -x := by
  rw [occupationMeasure, occupationMeasure, Measure.map_sum measurable_neg.aemeasurable]
  congr 1
  funext n
  rw [Measure.map_dirac' measurable_neg]

lemma occupationIntensity_neg {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hX : ∀ n, AEMeasurable (X n) P) :
    occupationIntensity (fun n ω ↦ -X n ω) P = (occupationIntensity X P).map fun x ↦ -x := by
  rw [(Kallenberg.lintegral_occupationIntensity (X := fun n ω ↦ -X n ω) fun n ↦ (hX n).neg).2, (Kallenberg.lintegral_occupationIntensity hX).2,
    Measure.map_sum measurable_neg.aemeasurable]
  congr 1
  funext n
  rw [AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable (hX n)]
  rfl

lemma integrable_neg_law {μ : Measure ℝ} (hint : Integrable (fun x : ℝ ↦ x) μ) :
    Integrable (fun x : ℝ ↦ x) (μ.map fun x ↦ -x) :=
  (integrable_map_measure measurable_id.aestronglyMeasurable measurable_neg.aemeasurable).2 hint.neg

lemma integral_neg_law (μ : Measure ℝ) : ∫ x, x ∂(μ.map fun x ↦ -x) = -∫ x, x ∂μ := by
  rw [integral_map (φ := fun x : ℝ ↦ -x) (f := fun x : ℝ ↦ x) measurable_neg.aemeasurable
    measurable_id.aestronglyMeasurable, integral_neg]

/-! ### The constants of 12.21 -/

lemma limitConst_of_pos {μ : Measure ℝ} (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ) :
    (max μ.extMean⁻¹ 0).toENNReal = (ENNReal.ofReal (∫ x, x ∂μ))⁻¹ := by
  rw [(Kallenberg.extMean_spec μ).1 hint, ← EReal.coe_inv,
    max_eq_left (EReal.coe_nonneg.mpr (inv_nonneg.mpr hpos.le)), EReal.real_coe_toENNReal,
    ENNReal.ofReal_inv_of_pos hpos]

lemma limitConst_of_neg {μ : Measure ℝ} (hint : Integrable (fun x : ℝ ↦ x) μ) (hneg : ∫ x, x ∂μ < 0) :
    (max μ.extMean⁻¹ 0).toENNReal = 0 := by
  rw [(Kallenberg.extMean_spec μ).1 hint, ← EReal.coe_inv, max_eq_right]
  · simp
  · exact_mod_cast (inv_lt_zero.2 hneg).le

/-! ### 12.21 (ii) -/

theorem not_tendstoVaguely_translate_occupationIntensity {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P) (hna : μ.IsNonArithmetic)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hne : ∫ x, x ∂μ ≠ 0) :
    ¬ Measure.TendstoVaguely (fun t : ℝ ↦ ((occupationIntensity X P).translate t).futureFrom 0) atTop
      ((max μ.extMean⁻¹ 0).toENNReal • lebesgueNNReal) := by
  intro h
  have : IsProbabilityMeasure μ := hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  have hXm := Kallenberg.Internal.Renewal.aemeasurable_of_isRandomWalkFrom hX
  have hint' := integrable_neg_law hint
  have hmean' := integral_neg_law μ
  have hext : (μ.map fun x ↦ -x).extMean ≠ 0 := by
    rw [(Kallenberg.extMean_spec _).1 hint', hmean']
    exact_mod_cast neg_ne_zero.2 hne
  have h1 := h _ continuous_tent_coe hasCompactSupport_tent_coe fun x ↦ tent_nonneg x
  have h2 := (Kallenberg.tendstoVaguely_occupationIntensity (isRandomWalkFrom_neg hX) (isNonArithmetic_neg hna)
    (Or.inl hint'.lintegral_lt_top.ne) hext _ continuous_tent_coe hasCompactSupport_tent_coe
    fun x ↦ tent_nonneg x).comp (tendsto_atTop_add_const_right atTop (-2 : ℝ) tendsto_id)
  have h3 : (fun t : ℝ ↦ ∫⁻ x, ENNReal.ofReal (tent x) ∂(((occupationIntensity X P).translate t).futureFrom 0)) =
      (fun t : ℝ ↦ ∫⁻ x, ENNReal.ofReal (tent x) ∂((occupationIntensity (fun n ω ↦ -X n ω) P).futureFrom t)) ∘
        fun t ↦ id t + -2 := by
    funext t
    rw [lintegral_tent_translate, ← occupationIntensity_neg hXm]
    rfl
  rw [h3] at h1
  have h4 := tendsto_nhds_unique h1 h2
  rw [lintegral_smul_measure, lintegral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.mul_left_inj lintegral_tent_lebesgue_pos.ne' lintegral_tent_lebesgue_ne_top] at h4
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [limitConst_of_neg hint hneg, limitConst_of_pos hint' (by rw [hmean']; linarith)] at h4
    exact ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top h4.symm
  · rw [limitConst_of_pos hint hpos, limitConst_of_neg hint' (by rw [hmean']; linarith)] at h4
    exact ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top h4

/-! ### 12.21 (i) -/

lemma aemeasurable_integral_tent {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : ∀ n, AEMeasurable (X n) P) (t : ℝ) :
    AEMeasurable (fun ω ↦ ∫ x, tent x ∂((occupationMeasure X ω).futureFrom t)) P := by
  simp only [integral_tent_eq]
  exact ENNReal.measurable_toReal.comp_aemeasurable
    ((Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp continuous_tent_coe.measurable)).comp_aemeasurable
      (Kallenberg.Internal.Renewal.aemeasurable_occupationMeasure_futureFrom hX t))

/-- The stationary occupation measure of 12.20 charges the test function. -/
lemma not_ae_integral_tent_eq_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ)
    (hY : IsRandomWalkFrom Y μ μ.ladderHeightLaw.equilibriumDelay P) :
    ¬ ∀ᵐ ω ∂P, ∫ x, tent x ∂((occupationMeasure Y ω).futureFrom 0) = 0 := by
  intro h
  have hYm := Kallenberg.Internal.Renewal.aemeasurable_of_isRandomWalkFrom hY
  have htr : IsTransientWalk Y P := Kallenberg.Internal.Renewal.isTransientWalk_of_ae_tendsto_atTop
    (Kallenberg.Internal.Renewal.ae_tendsto_atTop_of_isRandomWalkFrom_of_integral_pos hY hint hpos)
  have h0 : ∀ᵐ ω ∂P, ∫⁻ x, ENNReal.ofReal (tent x) ∂((occupationMeasure Y ω).futureFrom 0) = 0 := by
    filter_upwards [h, Kallenberg.isTransientWalk_iff_ae_isBoundedlyFinite.1 htr] with ω h1 h2
    rw [integral_tent_eq, ENNReal.toReal_eq_zero_iff] at h1
    exact h1.resolve_right (lintegral_tent_lt_top h2).ne
  have h1 : ∫⁻ x, ENNReal.ofReal (tent x) ∂((occupationIntensity Y P).futureFrom 0) = 0 := by
    have hm : Measurable fun y : ℝ ↦ ENNReal.ofReal (tent (y - 0)) :=
      ENNReal.measurable_ofReal.comp (continuous_tent.measurable.comp (measurable_id.sub_const _))
    rw [lintegral_tent_futureFrom, (Kallenberg.lintegral_occupationIntensity hYm).1 _ hm]
    simp only [← lintegral_tent_futureFrom]
    rw [lintegral_congr_ae h0, lintegral_zero]
  rw [(Kallenberg.isStationaryOnHalfLine_occupationMeasure hY hint hpos).2, lintegral_smul_measure, smul_eq_mul,
    mul_eq_zero] at h1
  exact h1.elim (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) lintegral_tent_lebesgue_pos.ne'

lemma ae_eq_zero_of_map_eq {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    (h : P.map Z = P'.map fun _ ↦ (0 : ℝ)) : ∀ᵐ ω ∂P, Z ω = 0 := by
  rw [Measure.map_const, measure_univ, one_smul] at h
  exact ((⟨hZ, h⟩ : HasLaw Z (Measure.dirac 0) P).ae_iff (p := fun x ↦ x = 0)
    (measurableSet_setOfPred.1 (measurableSet_singleton 0))).2 (by simp)

/-- For a walk that tends to `∞`, the integral of the test function against `θ_t ξ` tends to `0` in
distribution. In particular all the variables are measurable, and the failure in 12.21 (i) is not
one of measurability. -/
lemma tendstoInDistribution_integral_tent_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hXm : ∀ n, AEMeasurable (X n) P)
    (htop : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atTop) :
    TendstoInDistribution (fun (t : ℝ) ω ↦ ∫ x, tent x ∂(((occupationMeasure X ω).translate t).futureFrom 0)) atTop
      (fun _ : Ω ↦ (0 : ℝ)) (fun _ ↦ P) P := by
  refine tendstoInDistribution_of_ae_tendsto (fun t ↦ ?_) aemeasurable_const ?_
  · simp only [futureFrom_translate]
    exact aemeasurable_integral_tent hXm _
  · filter_upwards [htop] with ω hω
    obtain ⟨S, hS⟩ := bddBelow_range_of_tendsto_atTop_atTop hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (2 - S)] with t ht
    have hm : Measurable fun y : ℝ ↦ ENNReal.ofReal (tent (y - -t)) :=
      ENNReal.measurable_ofReal.comp (continuous_tent.measurable.comp (measurable_id.sub_const _))
    rw [futureFrom_translate, integral_tent_eq, lintegral_tent_futureFrom, occupationMeasure, lintegral_sum_measure]
    have h0 (n : ℕ) : ∫⁻ y, ENNReal.ofReal (tent (y - -t)) ∂(Measure.dirac (X n ω)) = 0 := by
      rw [lintegral_dirac' _ hm, tent_of_two_le, ENNReal.ofReal_zero]
      have : S ≤ X n ω := hS ⟨n, rfl⟩
      linarith
    simp only [h0, tsum_zero, ENNReal.toReal_zero]

theorem not_tendstoVaguelyInDistribution_translate_occupationMeasure {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P)
    (hint : Integrable (fun x : ℝ ↦ x) μ) (hpos : 0 < ∫ x, x ∂μ) {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : ℕ → Ω' → ℝ}
    (hY : IsRandomWalkFrom Y μ μ.ladderHeightLaw.equilibriumDelay P') :
    ¬ TendstoVaguelyInDistribution (fun (t : ℝ) ω ↦ ((occupationMeasure X ω).translate t).futureFrom 0) atTop
      (fun ω ↦ (occupationMeasure Y ω).futureFrom 0) P P' := by
  intro h
  have h1 := h _ continuous_tent_coe hasCompactSupport_tent_coe fun x ↦ tent_nonneg x
  have h2 := tendstoInDistribution_integral_tent_zero (Kallenberg.Internal.Renewal.aemeasurable_of_isRandomWalkFrom hX)
    (Kallenberg.Internal.Renewal.ae_tendsto_atTop_of_isRandomWalkFrom_of_integral_pos hX hint hpos)
  exact not_ae_integral_tent_eq_zero hint hpos hY
    (ae_eq_zero_of_map_eq h1.aemeasurable_limit (tendstoInDistribution_unique _ h1 h2))

theorem not_tendstoVaguelyInDistribution_translate_occupationMeasure_zero {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {μ ν : Measure ℝ} (hX : IsRandomWalkFrom X μ ν P)
    (hna : μ.IsNonArithmetic) (hint : Integrable (fun x : ℝ ↦ x) μ) (hneg : ∫ x, x ∂μ < 0) :
    ¬ TendstoVaguelyInDistribution (fun (t : ℝ) ω ↦ ((occupationMeasure X ω).translate t).futureFrom 0) atTop
      (fun _ : Ω ↦ (0 : Measure ℝ≥0)) P P := by
  intro h
  have : IsProbabilityMeasure μ := hX.hasLaw_step.isProbabilityMeasure_iff.1 inferInstance
  have hμ' : IsProbabilityMeasure (μ.map fun x ↦ -x) := (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).2 inferInstance
  have hint' := integrable_neg_law hint
  have hpos' : 0 < ∫ x, x ∂(μ.map fun x ↦ -x) := by rw [integral_neg_law]; linarith
  have := (Kallenberg.ladderHeightLaw_spec hint' hpos').2.2.2.2.1
  obtain ⟨Ω', m', P', Y, hP', hYm, hY⟩ :=
    Kallenberg.exists_isRandomWalkFrom (μ.map fun x ↦ -x) (μ.map fun x ↦ -x).ladderHeightLaw.equilibriumDelay
  have h1 := h _ continuous_tent_coe hasCompactSupport_tent_coe fun x ↦ tent_nonneg x
  have h2 := Kallenberg.tendstoVaguelyInDistribution_occupationMeasure (isRandomWalkFrom_neg hX)
    (isNonArithmetic_neg hna) hint' hpos' hY _ continuous_tent_coe hasCompactSupport_tent_coe fun x ↦ tent_nonneg x
  have h3 : TendstoInDistribution
      (fun (t : ℝ) ω ↦ ∫ x, tent x ∂(((occupationMeasure X ω).translate t).futureFrom 0)) atTop
      (fun ω ↦ ∫ x, tent x ∂((occupationMeasure Y ω).futureFrom 0)) (fun _ ↦ P) P' := by
    refine ⟨h1.forall_aemeasurable, h2.aemeasurable_limit, ?_⟩
    have h4 := h2.tendsto.comp (tendsto_atTop_add_const_right atTop (-2 : ℝ) tendsto_id)
    refine h4.congr fun t ↦ ?_
    refine Subtype.ext ?_
    change P.map _ = P.map _
    congr 1
    funext ω
    rw [integral_tent_eq, integral_tent_eq, lintegral_tent_translate, ← occupationMeasure_neg]
    rfl
  have h5 := tendstoInDistribution_unique _ h3 h1
  simp only [integral_zero_measure] at h5
  exact not_ae_integral_tent_eq_zero hint' hpos' hY (ae_eq_zero_of_map_eq h3.aemeasurable_limit h5)

/-! ### Explicit walks -/

lemma isProbabilityMeasure_half (a b : ℝ) :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) :=
  ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

lemma integrable_half (a b : ℝ) :
    Integrable (fun x : ℝ ↦ x) ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) :=
  ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by simp))

lemma integral_half (a b : ℝ) :
    ∫ x, x ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b) = (a + b) / 2 := by
  rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by simp))
    ((integrable_dirac (by simp)).smul_measure (by simp)), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp
  ring

lemma map_neg_half (a b : ℝ) :
    ((2⁻¹ : ℝ≥0∞) • Measure.dirac a + (2⁻¹ : ℝ≥0∞) • Measure.dirac b).map (fun x ↦ -x) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (-a) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-b) := by
  rw [Measure.map_add _ _ measurable_neg, Measure.map_smul, Measure.map_smul, Measure.map_dirac' measurable_neg,
    Measure.map_dirac' measurable_neg]
  all_goals exact measurable_neg.aemeasurable

theorem exists_mean_pos_not_tendstoVaguely_translate :
    ∃ μ : Measure ℝ, μ = (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac √2 ∧
      μ.IsNonArithmetic ∧ Integrable (fun x : ℝ ↦ x) μ ∧ ∫ x, x ∂μ = (1 + √2) / 2 ∧
      ∃ (Ω Ω' : Type) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω') (P : Measure Ω) (P' : Measure Ω')
        (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure P') (X : ℕ → Ω → ℝ) (Y : ℕ → Ω' → ℝ),
        (∀ n, Measurable (X n)) ∧ (∀ n, Measurable (Y n)) ∧ IsRandomWalkFrom X μ (Measure.dirac 0) P ∧
          IsRandomWalkFrom Y μ μ.ladderHeightLaw.equilibriumDelay P' ∧
          ¬ TendstoVaguelyInDistribution (fun (t : ℝ) ω ↦ ((occupationMeasure X ω).translate t).futureFrom 0) atTop
            (fun ω ↦ (occupationMeasure Y ω).futureFrom 0) P P' ∧
          ¬ Measure.TendstoVaguely (fun t : ℝ ↦ ((occupationIntensity X P).translate t).futureFrom 0) atTop
            ((ENNReal.ofReal ((1 + √2) / 2))⁻¹ • lebesgueNNReal) := by
  have hna := Kallenberg.isNonArithmetic_one_sqrt_two.1
  have hprob := isProbabilityMeasure_half 1 √2
  have hint := integrable_half 1 √2
  have hmean := integral_half 1 √2
  refine ⟨_, rfl, hna, hint, hmean, ?_⟩
  set μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac √2
  have hpos : 0 < ∫ x, x ∂μ := by rw [hmean]; positivity
  have := (Kallenberg.ladderHeightLaw_spec hint hpos).2.2.2.2.1
  obtain ⟨Ω, m, P, X, hP, hXm, hX⟩ := Kallenberg.exists_isRandomWalkFrom μ (Measure.dirac 0)
  obtain ⟨Ω', m', P', Y, hP', hYm, hY⟩ := Kallenberg.exists_isRandomWalkFrom μ μ.ladderHeightLaw.equilibriumDelay
  refine ⟨Ω, Ω', m, m', P, P', hP, hP', X, Y, hXm, hYm, hX, hY,
    not_tendstoVaguelyInDistribution_translate_occupationMeasure hX hint hpos hY, ?_⟩
  have h := not_tendstoVaguely_translate_occupationIntensity hX hna hint hpos.ne'
  rwa [limitConst_of_pos hint hpos, hmean] at h

theorem exists_mean_neg_not_tendstoVaguely_translate :
    ∃ μ : Measure ℝ, μ = (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-√2) ∧
      μ.IsNonArithmetic ∧ Integrable (fun x : ℝ ↦ x) μ ∧ ∫ x, x ∂μ = -((1 + √2) / 2) ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X : ℕ → Ω → ℝ),
        (∀ n, Measurable (X n)) ∧ IsRandomWalkFrom X μ (Measure.dirac 0) P ∧
          ¬ TendstoVaguelyInDistribution (fun (t : ℝ) ω ↦ ((occupationMeasure X ω).translate t).futureFrom 0) atTop
            (fun _ : Ω ↦ (0 : Measure ℝ≥0)) P P ∧
          ¬ Measure.TendstoVaguely (fun t : ℝ ↦ ((occupationIntensity X P).translate t).futureFrom 0) atTop
            (0 : Measure ℝ≥0) := by
  have hprob' := isProbabilityMeasure_half 1 √2
  have hna : ((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-√2)).IsNonArithmetic := by
    rw [← map_neg_half]
    exact isNonArithmetic_neg Kallenberg.isNonArithmetic_one_sqrt_two.1
  have hprob := isProbabilityMeasure_half (-1) (-√2)
  have hint := integrable_half (-1) (-√2)
  have hmean : ∫ x, x ∂((2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-√2)) =
      -((1 + √2) / 2) := by rw [integral_half]; ring
  refine ⟨_, rfl, hna, hint, hmean, ?_⟩
  set μ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-√2)
  have hneg : ∫ x, x ∂μ < 0 := by
    rw [hmean]
    have : 0 < (1 + √2) / 2 := by positivity
    linarith
  obtain ⟨Ω, m, P, X, hP, hXm, hX⟩ := Kallenberg.exists_isRandomWalkFrom μ (Measure.dirac 0)
  refine ⟨Ω, m, P, hP, X, hXm, hX,
    not_tendstoVaguelyInDistribution_translate_occupationMeasure_zero hX hna hint hneg, ?_⟩
  have h := not_tendstoVaguely_translate_occupationIntensity hX hna hint hneg.ne
  rwa [limitConst_of_neg hint hneg, zero_smul] at h

/-! ### 12.19 (iii) -/

lemma expMeasure_Iio_zero (a : ℝ) : expMeasure a (Set.Iio 0) = 0 := by
  change (volume.withDensity (exponentialPDF a)) (Set.Iio 0) = 0
  rw [withDensity_apply _ measurableSet_Iio, setLIntegral_congr_fun measurableSet_Iio (g := fun _ ↦ 0)]
  · simp
  · intro x hx
    exact exponentialPDF_of_neg hx

lemma expMeasure_Ioi {a : ℝ} (ha : 0 < a) {t : ℝ} (ht : 0 ≤ t) :
    expMeasure a (Set.Ioi t) = ENNReal.ofReal (Real.exp (-(a * t))) := by
  have : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  have hle : Real.exp (-(a * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf, cdf_expMeasure_eq ha, ite_eq_left ht,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
  congr 1
  ring

lemma lintegral_ofReal_expMeasure {a : ℝ} (ha : 0 < a) :
    ∫⁻ x, ENNReal.ofReal x ∂(expMeasure a) = ENNReal.ofReal a⁻¹ := by
  have : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  rw [← Kallenberg.Internal.Renewal.lintegral_Ici_measure_Ioi_eq_lintegral_ofReal (expMeasure_Iio_zero a),
    setLIntegral_congr_fun measurableSet_Ici (g := fun t ↦ ENNReal.ofReal (Real.exp (-a * t)))
      (fun t ht ↦ by simp only [expMeasure_Ioi ha ht, neg_mul]),
    setLIntegral_congr Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by linarith) 0)
      (ae_of_all _ fun t ↦ (Real.exp_pos _).le), integral_exp_mul_Ioi (by linarith) 0]
  simp

lemma equilibriumDelay_expMeasure {a : ℝ} (ha : 0 < a) : (expMeasure a).equilibriumDelay = expMeasure a := by
  have hm : Measurable fun s : ℝ ↦ expMeasure a (Set.Ioi s) := Kallenberg.Internal.Renewal.measurable_measure_Ioi _
  rw [Measure.equilibriumDelay, lintegral_ofReal_expMeasure ha, ENNReal.ofReal_inv_of_pos ha, inv_inv,
    ← withDensity_smul _ hm, ← withDensity_indicator measurableSet_Ici]
  change _ = volume.withDensity (exponentialPDF a)
  congr 1
  funext x
  by_cases hx : 0 ≤ x
  · rw [Set.indicator_of_mem (show x ∈ Set.Ici 0 from hx), exponentialPDF_of_nonneg hx, Pi.smul_apply, smul_eq_mul,
      expMeasure_Ioi ha hx, ENNReal.ofReal_mul ha.le]
  · rw [Set.indicator_of_notMem (show x ∉ Set.Ici 0 from hx), exponentialPDF_of_neg (not_le.1 hx)]

theorem exists_isRandomWalk_equilibriumDelay_eq_not_isPoissonProcess {a : ℝ} (ha : 0 < a) :
    ∫⁻ x, ENNReal.ofReal x ∂(expMeasure a) = ENNReal.ofReal a⁻¹ ∧
      (expMeasure a).equilibriumDelay = expMeasure a ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℝ),
        IsProbabilityMeasure P ∧ (∀ n, Measurable (X n)) ∧ IsRandomWalk X P ∧ HasLaw (X 1) (expMeasure a) P ∧
          ¬ ∃ c : ℝ≥0, IsPoissonProcess (fun ω ↦ (occupationMeasure X ω).futureFrom 0) (c • lebesgueNNReal) P := by
  refine ⟨lintegral_ofReal_expMeasure ha, equilibriumDelay_expMeasure ha, ?_⟩
  have : IsProbabilityMeasure (expMeasure a) := isProbabilityMeasure_expMeasure ha
  obtain ⟨Ω, m, P, X, hP, hXm, hX⟩ := Kallenberg.exists_isRandomWalkFrom (expMeasure a) (Measure.dirac (0 : ℝ))
  have h0 : ∀ᵐ ω ∂P, X 0 ω = 0 := hasLaw_dirac_iff.1 hX.hasLaw_zero
  have hlaw : HasLaw (X 1) (expMeasure a) P := hX.hasLaw_step.congr (by filter_upwards [h0] with ω hω; simp [hω])
  have hwalk : IsRandomWalk X P := by
    refine (Kallenberg.isRandomWalk_iff_isRandomWalkFrom_dirac (E := ℝ)).2 ?_
    rwa [hlaw.map_eq]
  refine ⟨Ω, m, P, X, hP, hXm, hwalk, hlaw, ?_⟩
  rintro ⟨c, hc⟩
  have hnull : (c • lebesgueNNReal) {0} = 0 := by
    have := Kallenberg.Internal.Renewal.lebesgueNNReal_apply_Icc 0 0
    rw [Set.Icc_self, tsub_self, ENNReal.coe_zero] at this
    rw [Measure.smul_apply, this, smul_zero]
  have hl := hc.hasLaw_apply {0} (measurableSet_singleton 0) (by rw [hnull]; exact ENNReal.zero_ne_top)
  have hz : ∀ᵐ ω ∂P, (occupationMeasure X ω).futureFrom 0 {0} = 0 := by
    refine (hl.ae_iff (p := fun x ↦ x = 0) (measurableSet_setOfPred.1 (measurableSet_singleton 0))).2 ?_
    rw [hnull]
    refine (ae_map_iff (p := fun x ↦ x = 0) Measurable.of_discrete.aemeasurable (measurableSet_singleton 0)).2 ?_
    have h1 : poissonMeasure 0 ({0} : Set ℕ)ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff (measurableSet_singleton 0), poissonMeasure_singleton]
      simp
    have h2 : ∀ᵐ n : ℕ ∂(poissonMeasure 0), (n : ℝ≥0∞) = 0 := by
      filter_upwards [compl_mem_ae_iff.2 h1] with n hn
      simpa using hn
    simpa using h2
  obtain ⟨ω, h1, h2⟩ := (h0.and hz).exists
  rw [(Kallenberg.futureFrom_apply _ 0 (measurableSet_singleton 0)).1, Set.image_singleton] at h2
  exact occupationMeasure_ne_zero (n := 0) (measurableSet_singleton _) (by simp [h1]) h2

end Kallenberg.Internal.Counterexamples.RenewalShift
