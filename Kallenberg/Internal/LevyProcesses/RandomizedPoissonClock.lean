/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.JumpProcess.Bateman
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.Compensator.RandomMeasures
public import Kallenberg.Compensator.Discounted
public import Kallenberg.Internal.PointProcesses.Laplace
public import Kallenberg.Internal.PointProcesses.RandomMeasureDefinitions
public import Kallenberg.LevyProcesses.Definitions
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Independence.InfinitePi
public import Kallenberg.Internal.BrownianCalculus.MarkedCompensators

/-! # The randomized clock maps a point process to a unit rate Poisson process

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.RandomTimeChange`.

The uniform variables are integrated out first: they are independent of the filtration, so that only
the unmarked times `τ_j`, with their compensators and discounted compensators for the given
filtration, are needed. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-! ### The randomized survival function of a measure on the times -/

section RandomizedSurvival

/-- The randomized survival function of a measure `ν` on the times: it interpolates linearly between
the values `1 - ν [0, r)` and `1 - ν [0, r]`. -/
noncomputable def randomizedSurvival (ν : Measure ℝ≥0) (r : ℝ≥0) (x : unitInterval) : ℝ :=
  1 - ν.real (Set.Iio r) - (1 - (x : ℝ)) * ν.real {r}

variable {ν : Measure ℝ≥0} [IsFiniteMeasure ν]

private lemma measurable_real_Iio : Measurable fun r : ℝ≥0 ↦ ν.real (Set.Iio r) :=
  Monotone.measurable fun _ _ h ↦ measureReal_mono (Set.Iio_subset_Iio h)

private lemma real_Iic_eq (r : ℝ≥0) : ν.real (Set.Iic r) = ν.real (Set.Iio r) + ν.real {r} := by
  rw [← Set.Iio_union_right, measureReal_union (by simp) (measurableSet_singleton r)]

private lemma measurable_real_singleton : Measurable fun r : ℝ≥0 ↦ ν.real {r} := by
  have h : (fun r : ℝ≥0 ↦ ν.real {r}) = fun r ↦ ν.real (Set.Iic r) - ν.real (Set.Iio r) := by
    funext r
    rw [real_Iic_eq]
    ring
  rw [h]
  exact (Monotone.measurable fun _ _ h ↦ measureReal_mono (Set.Iic_subset_Iic.2 h)).sub measurable_real_Iio

/-- The randomized survival function is measurable in the time and the uniform variable. -/
lemma measurable_randomizedSurvival :
    Measurable fun p : ℝ≥0 × unitInterval ↦ randomizedSurvival ν p.1 p.2 := by
  unfold randomizedSurvival
  exact (measurable_const.sub (measurable_real_Iio.comp measurable_fst)).sub
    ((measurable_const.sub (measurable_subtype_coe.comp measurable_snd)).mul (measurable_real_singleton.comp measurable_fst))

/-- The quantile `t` of level `a` of a finite measure, with `ν [0, t) ≤ a ≤ ν [0, t]`. -/
private lemma exists_quantile {a : ℝ} (ha : 0 ≤ a) (haM : a < ν.real Set.univ) :
    ∃ t : ℝ≥0, (∀ s < t, ν.real (Set.Iic s) ≤ a) ∧ (∀ s, t < s → a < ν.real (Set.Iio s)) ∧
      ν.real (Set.Iio t) ≤ a ∧ a ≤ ν.real (Set.Iic t) := by
  let T : Set ℝ≥0 := {t | a < ν.real (Set.Iic t)}
  have hne : T.Nonempty := by
    have h : Tendsto (fun n : ℕ ↦ ν.real (Set.Iic (n : ℝ≥0))) atTop (𝓝 (ν.real Set.univ)) := by
      have hU : (⋃ n : ℕ, Set.Iic (n : ℝ≥0)) = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 (exists_nat_ge x)
      rw [← hU]
      exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
        (tendsto_measure_iUnion_atTop fun m n hmn ↦ Set.Iic_subset_Iic.2 (Nat.cast_le.2 hmn))
    obtain ⟨n, hn⟩ := (h.eventually (lt_mem_nhds haM)).exists
    exact ⟨n, hn⟩
  let t : ℝ≥0 := sInf T
  have h1 : ∀ s < t, ν.real (Set.Iic s) ≤ a := fun s hs ↦ not_lt.1 fun h ↦ not_le.2 hs (csInf_le (OrderBot.bddBelow _) h)
  have h2 : ∀ s, t < s → a < ν.real (Set.Iio s) := by
    intro s hs
    obtain ⟨u, hu, hus⟩ := exists_lt_of_csInf_lt hne hs
    exact lt_of_lt_of_le hu (measureReal_mono fun x hx ↦ lt_of_le_of_lt hx hus)
  refine ⟨t, h1, h2, ?_, ?_⟩
  · rcases eq_or_ne t 0 with h0 | h0
    · rw [h0]
      have : Set.Iio (0 : ℝ≥0) = ∅ := by simp
      rw [this]
      simpa using ha
    · obtain ⟨v, hv, hvt, hvl⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 h0)
      have hset : Set.Iio t = ⋃ n, Set.Iic (v n) := by
        ext x
        simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
        refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_lt (hvt n).2⟩
        obtain ⟨n, hn⟩ := (hvl.eventually (lt_mem_nhds h)).exists
        exact ⟨n, hn.le⟩
      have h : Tendsto (fun n ↦ ν.real (Set.Iic (v n))) atTop (𝓝 (ν.real (Set.Iio t))) := by
        rw [hset]
        exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
          (tendsto_measure_iUnion_atTop fun m n hmn ↦ Set.Iic_subset_Iic.2 (hv.monotone hmn))
      exact le_of_tendsto' h fun n ↦ h1 _ (hvt n).2
  · obtain ⟨v, hv, hvt, hvl⟩ := exists_seq_strictAnti_tendsto t
    have hset : Set.Iic t = ⋂ n, Set.Iio (v n) := by
      ext x
      simp only [Set.mem_Iic, Set.mem_iInter, Set.mem_Iio]
      refine ⟨fun h n ↦ h.trans_lt (hvt n), fun h ↦ ge_of_tendsto' hvl fun n ↦ (h n).le⟩
    have h : Tendsto (fun n ↦ ν.real (Set.Iio (v n))) atTop (𝓝 (ν.real (Set.Iic t))) := by
      rw [hset]
      exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
        (tendsto_measure_iInter_atTop (fun n ↦ measurableSet_Iio.nullMeasurableSet)
          (fun m n hmn ↦ Set.Iio_subset_Iio (hv.antitone hmn)) ⟨0, measure_ne_top ν _⟩)
    exact ge_of_tendsto' h fun n ↦ (h2 _ (hvt n)).le

/-- The mass of the pairs where the randomized survival function is at least `1 - a`. -/
private lemma prod_randomizedSurvival_ge {a : ℝ} (ha : 0 ≤ a) (haM : a < ν.real Set.univ) :
    (ν.prod (volume : Measure unitInterval)) {p | 1 - a ≤ randomizedSurvival ν p.1 p.2} = ENNReal.ofReal a := by
  obtain ⟨t, h1, h2, h3, h4⟩ := exists_quantile ha haM
  have hms : MeasurableSet {p : ℝ≥0 × unitInterval | 1 - a ≤ randomizedSurvival ν p.1 p.2} :=
    measurableSet_le measurable_const measurable_randomizedSurvival
  rw [Measure.prod_apply hms]
  have hsec : ∀ r : ℝ≥0, (volume : Measure unitInterval)
      (Prod.mk r ⁻¹' {p : ℝ≥0 × unitInterval | 1 - a ≤ randomizedSurvival ν p.1 p.2}) =
      (Set.Iio t).indicator (fun _ ↦ (1 : ℝ≥0∞)) r + ({t} : Set ℝ≥0).indicator (fun _ ↦ volume
        {x : unitInterval | 1 - a ≤ randomizedSurvival ν t x}) r := by
    intro r
    rcases lt_trichotomy r t with hr | hr | hr
    · have hall : Prod.mk r ⁻¹' {p : ℝ≥0 × unitInterval | 1 - a ≤ randomizedSurvival ν p.1 p.2} = Set.univ := by
        refine Set.eq_univ_of_forall fun x ↦ ?_
        change 1 - a ≤ randomizedSurvival ν r x
        have := h1 r hr
        rw [real_Iic_eq] at this
        have h5 : (0 : ℝ) ≤ ν.real {r} := measureReal_nonneg
        have h6 := x.2.1
        unfold randomizedSurvival
        nlinarith
      rw [hall, Set.indicator_of_mem (Set.mem_Iio.2 hr), Set.indicator_of_notMem (by simpa using hr.ne)]
      simp
    · subst hr
      simp [Set.preimage]
    · have hnone : Prod.mk r ⁻¹' {p : ℝ≥0 × unitInterval | 1 - a ≤ randomizedSurvival ν p.1 p.2} = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
        change 1 - a ≤ randomizedSurvival ν r x at hx
        have := h2 r hr
        have h5 : (0 : ℝ) ≤ ν.real {r} := measureReal_nonneg
        have h6 := x.2.2
        unfold randomizedSurvival at hx
        nlinarith
      rw [hnone, Set.indicator_of_notMem (by simpa using hr.le), Set.indicator_of_notMem (by simpa using hr.ne')]
      simp
  rw [lintegral_congr hsec, lintegral_add_left (measurable_const.indicator measurableSet_Iio),
    lintegral_indicator_const measurableSet_Iio, lintegral_indicator_const (measurableSet_singleton t), one_mul]
  have hat : volume {x : unitInterval | 1 - a ≤ randomizedSurvival ν t x} * ν {t} =
      ENNReal.ofReal (a - ν.real (Set.Iio t)) := by
    rw [real_Iic_eq] at h4
    have hp0 : (0 : ℝ) ≤ ν.real {t} := measureReal_nonneg
    rcases hp0.eq_or_lt with hp | hp
    · have h5 : ν {t} = 0 := by
        have := hp.symm
        rwa [measureReal_eq_zero_iff] at this
      rw [h5, mul_zero, eq_comm, ENNReal.ofReal_eq_zero]
      linarith
    · let q : ℝ := (a - ν.real (Set.Iio t)) / ν.real {t}
      have hq0 : 0 ≤ q := div_nonneg (by linarith) hp0
      have hq1 : q ≤ 1 := (div_le_one hp).2 (by linarith)
      have hq : q * ν.real {t} = a - ν.real (Set.Iio t) := div_mul_cancel₀ _ hp.ne'
      let y : unitInterval := ⟨1 - q, by linarith, by linarith⟩
      have hset : {x : unitInterval | 1 - a ≤ randomizedSurvival ν t x} = Set.Ici y := by
        ext x
        change 1 - a ≤ randomizedSurvival ν t x ↔ (y : ℝ) ≤ x
        change _ ↔ 1 - q ≤ (x : ℝ)
        unfold randomizedSurvival
        constructor
        · intro h
          by_contra hlt
          push Not at hlt
          nlinarith
        · intro h
          nlinarith
      rw [hset, unitInterval.volume_Ici, ← ofReal_measureReal (μ := ν) (s := {t}), ← ENNReal.ofReal_mul (by
        change 0 ≤ 1 - (1 - q); linarith)]
      congr 1
      change (1 - (1 - q)) * _ = _
      rw [← hq]
      ring
  rw [hat, ← ofReal_measureReal (μ := ν) (s := Set.Iio t), ← ENNReal.ofReal_add measureReal_nonneg (by linarith)]
  congr 1
  ring

/-- The image of `ν ⊗ λ` under the randomized survival function is Lebesgue measure on
`[1 - ν 1, 1]`. So the image is at most Lebesgue measure on `[0, 1]` if `ν` has total mass at most
`1`. -/
theorem map_randomizedSurvival :
    (ν.prod (volume : Measure unitInterval)).map (fun p ↦ randomizedSurvival ν p.1 p.2) =
      volume.restrict (Set.Icc (1 - ν.real Set.univ) 1) := by
  refine Measure.ext_of_Ici _ _ fun b ↦ ?_
  rw [Measure.map_apply measurable_randomizedSurvival measurableSet_Ici, Measure.restrict_apply measurableSet_Ici]
  have hM : (0 : ℝ) ≤ ν.real Set.univ := measureReal_nonneg
  rcases lt_or_ge 1 b with hb | hb
  · have h1 : (fun p : ℝ≥0 × unitInterval ↦ randomizedSurvival ν p.1 p.2) ⁻¹' Set.Ici b = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
      change b ≤ randomizedSurvival ν p.1 p.2 at hp
      unfold randomizedSurvival at hp
      have h5 : (0 : ℝ) ≤ ν.real {p.1} := measureReal_nonneg
      have h7 : (0 : ℝ) ≤ ν.real (Set.Iio p.1) := measureReal_nonneg
      have h6 := p.2.2.2
      nlinarith
    have h2 : Set.Ici b ∩ Set.Icc (1 - ν.real Set.univ) 1 = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h, -, h'⟩
      linarith
    rw [h1, h2]
    simp
  · rcases le_or_gt b (1 - ν.real Set.univ) with hb' | hb'
    · have h1 : (fun p : ℝ≥0 × unitInterval ↦ randomizedSurvival ν p.1 p.2) ⁻¹' Set.Ici b = Set.univ := by
        refine Set.eq_univ_of_forall fun p ↦ ?_
        change b ≤ randomizedSurvival ν p.1 p.2
        have h3 : ν.real (Set.Iic p.1) ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ _)
        rw [real_Iic_eq] at h3
        have h5 : (0 : ℝ) ≤ ν.real {p.1} := measureReal_nonneg
        have h6 := p.2.2.1
        unfold randomizedSurvival
        nlinarith
      have h2 : Set.Ici b ∩ Set.Icc (1 - ν.real Set.univ) 1 = Set.Icc (1 - ν.real Set.univ) 1 :=
        Set.inter_eq_right.2 fun x hx ↦ hb'.trans hx.1
      rw [h1, h2, Real.volume_Icc, ← Set.univ_prod_univ, Measure.prod_prod,
        measure_univ (μ := (volume : Measure unitInterval)), mul_one, sub_sub_cancel, ofReal_measureReal]
    · have h1 : (fun p : ℝ≥0 × unitInterval ↦ randomizedSurvival ν p.1 p.2) ⁻¹' Set.Ici b =
          {p | 1 - (1 - b) ≤ randomizedSurvival ν p.1 p.2} := by
        ext p
        simp
      have h2 : Set.Ici b ∩ Set.Icc (1 - ν.real Set.univ) 1 = Set.Icc b 1 := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
        exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hb'.le.trans h.1, h.2⟩⟩
      rw [h1, h2, prod_randomizedSurvival_ge (by linarith) (by linarith), Real.volume_Icc]

/-- The mean over the uniform variable `x` of `1 {randomizedSurvival ν r x ∈ B}`. -/
noncomputable def randomizedMean (ν : Measure ℝ≥0) (B : Set ℝ) (r : ℝ≥0) : ℝ :=
  (volume : Measure unitInterval).real {x | randomizedSurvival ν r x ∈ B}

private lemma setIntegral_randomizedMean {B : Set ℝ} (hB : MeasurableSet B) (A : Set ℝ≥0) :
    ∫ r in A, randomizedMean ν B r ∂ν =
      ((ν.restrict A).prod (volume : Measure unitInterval)).real {p | randomizedSurvival ν p.1 p.2 ∈ B} := by
  have hms : MeasurableSet {p : ℝ≥0 × unitInterval | randomizedSurvival ν p.1 p.2 ∈ B} := measurable_randomizedSurvival hB
  have h := integral_toReal (μ := ν.restrict A)
    (measurable_measure_prodMk_left (ν := (volume : Measure unitInterval)) hms).aemeasurable
    (ae_of_all _ fun r ↦ measure_lt_top _ _)
  rw [← Measure.prod_apply hms] at h
  exact h

/-- The pathwise bound behind the time change: centered, the mean of the indicator of the randomized
survival function has an integral over a set `A` of times which is at most `1 - ν A`. -/
lemma abs_setIntegral_randomizedMean_sub_le (hν : ν Set.univ ≤ 1) {B : Set ℝ} (hB : MeasurableSet B) (A : Set ℝ≥0) :
    |∫ r in A, (randomizedMean ν B r - (volume.restrict (Set.Icc (0 : ℝ) 1)).real B) ∂ν| ≤ 1 - ν.real A := by
  have hle : (ν.prod (volume : Measure unitInterval)).map (fun p ↦ randomizedSurvival ν p.1 p.2) ≤
      volume.restrict (Set.Icc (0 : ℝ) 1) := by
    rw [map_randomizedSurvival]
    refine Measure.restrict_mono (Set.Icc_subset_Icc_left ?_) le_rfl
    have : ν.real Set.univ ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hν)
    linarith
  have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := inferInstance
  have hone : (volume.restrict (Set.Icc (0 : ℝ) 1)).real Set.univ = 1 := by
    simp [Measure.real]
  have hmeas : Measurable (randomizedMean ν B) :=
    (measurable_measure_prodMk_left (measurable_randomizedSurvival (ν := ν) hB)).ennreal_toReal
  have hint : Integrable (randomizedMean ν B) (ν.restrict A) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun r ↦ ?_)
    change ‖(volume : Measure unitInterval).real _‖ ≤ 1
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have key : ∀ C, MeasurableSet C → ((ν.restrict A).prod (volume : Measure unitInterval)).real
      {p | randomizedSurvival ν p.1 p.2 ∈ C} ≤ (volume.restrict (Set.Icc (0 : ℝ) 1)).real C := by
    intro C hC
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    refine (Measure.prod_mono Measure.restrict_le_self le_rfl _).trans ?_
    have := hle C
    rwa [Measure.map_apply measurable_randomizedSurvival hC] at this
  have h1 := key B hB
  have h2 := key Bᶜ hB.compl
  have h3 : ((ν.restrict A).prod (volume : Measure unitInterval)).real {p | randomizedSurvival ν p.1 p.2 ∈ Bᶜ} =
      ν.real A - ((ν.restrict A).prod (volume : Measure unitInterval)).real {p | randomizedSurvival ν p.1 p.2 ∈ B} := by
    have h := measureReal_compl (μ := (ν.restrict A).prod (volume : Measure unitInterval))
      (measurable_randomizedSurvival (ν := ν) hB)
    have hu : ((ν.restrict A).prod (volume : Measure unitInterval)).real Set.univ = ν.real A := by
      rw [Measure.real, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := (volume : Measure unitInterval)),
        mul_one, Measure.restrict_apply_univ, Measure.real]
    rw [hu] at h
    exact h
  have h4 : (volume.restrict (Set.Icc (0 : ℝ) 1)).real Bᶜ = 1 - (volume.restrict (Set.Icc (0 : ℝ) 1)).real B := by
    rw [measureReal_compl hB, hone]
  rw [integral_sub hint (integrable_const _), setIntegral_randomizedMean hB, setIntegral_const, smul_eq_mul]
  have h5 : 0 ≤ (volume.restrict (Set.Icc (0 : ℝ) 1)).real B := measureReal_nonneg
  have h6 : (volume.restrict (Set.Icc (0 : ℝ) 1)).real B ≤ 1 :=
    (measureReal_mono (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.subset_univ B) (measure_ne_top _ _)).trans hone.le
  have h7 : ν.real A ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (measure_mono (Set.subset_univ A)).trans hν)
  rw [h3, h4] at h2
  rw [abs_le]
  constructor <;> nlinarith

end RandomizedSurvival

/-! ### Independence of the randomized survival values at orthogonal times -/

section Independence

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- The linear interpolation between `z` at `x = 0` and `l` at `x = 1`. -/
private noncomputable def interp (l z : ℝ) (x : unitInterval) : ℝ := l - (1 - (x : ℝ)) * (l - z)

private lemma measurable_interp {α : Type*} [MeasurableSpace α] {L Z : α → ℝ} {X : α → unitInterval} (hL : Measurable L)
    (hZ : Measurable Z) (hX : Measurable X) : Measurable fun a ↦ interp (L a) (Z a) (X a) := by
  unfold interp
  exact hL.sub ((measurable_const.sub (measurable_subtype_coe.comp hX)).mul (hL.sub hZ))

private lemma measurable_mean_interp {α : Type*} [MeasurableSpace α] {L Z : α → ℝ} (hL : Measurable L) (hZ : Measurable Z)
    {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable fun a ↦ (volume : Measure unitInterval) {x | interp (L a) (Z a) x ∈ B} := by
  have h : Measurable fun p : α × unitInterval ↦ interp (L p.1) (Z p.1) p.2 :=
    measurable_interp (hL.comp measurable_fst) (hZ.comp measurable_fst) measurable_snd
  exact measurable_measure_prodMk_left (h hB)

private lemma randomizedSurvival_fst {ζ : Ω → Measure (ℝ≥0 × Unit)} (hm : IsMarkedRandomMeasure ζ) (h1 : ∀ ω, ζ ω Set.univ ≤ 1)
    (t : ℝ≥0) (ω : Ω) (x : unitInterval) :
    randomizedSurvival (ζ ω).fst t x = interp (leftSurvival ζ t ω) (survivalProcess ζ t ω) x := by
  have hfin : IsFiniteMeasure (ζ ω) := ⟨(h1 ω).trans_lt ENNReal.one_lt_top⟩
  have h2 : ∀ A : Set ℝ≥0, MeasurableSet A → (ζ ω).fst.real A = (ζ ω (A ×ˢ Set.univ)).toReal := by
    intro A hA
    rw [Measure.real, Measure.fst_apply hA, Set.prod_univ]
  have h3 : (ζ ω).fst.real (Set.Ioc 0 t) = (ζ ω).fst.real (Set.Iio t) + (ζ ω).fst.real {t} := by
    rw [← measureReal_union (by simp) (measurableSet_singleton t), Set.Iio_union_right]
    have h4 : Set.Iic t = {0} ∪ Set.Ioc 0 t := by
      ext r
      simp only [Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
      constructor
      · intro h
        rcases eq_or_ne r 0 with h0 | h0
        · exact Or.inl h0
        · exact Or.inr ⟨pos_iff_ne_zero.2 h0, h⟩
      · rintro (rfl | h)
        · exact zero_le
        · exact h.2
    rw [h4, measureReal_union (by simp) measurableSet_Ioc, h2 {0} (measurableSet_singleton 0), hm.measure_zero ω]
    simp
  unfold interp leftSurvival survivalProcess markProcess randomizedSurvival
  rw [← h2 _ measurableSet_Iio, ← h2 _ measurableSet_Ioc, h3]
  ring

variable {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

private lemma measurable_survival {ζ : Ω → Measure (ℝ≥0 × Unit)} (hp : IsPredictableMeasure 𝓕 ζ) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ survivalProcess ζ p.1 p.2 := by
  have h := (hp Set.univ MeasurableSet.univ (Bornology.IsBounded.all _)).measurable
  exact measurable_const.sub h

private lemma measurable_leftSurvival {ζ : Ω → Measure (ℝ≥0 × Unit)} (hm : IsMarkedRandomMeasure ζ)
    (hp : IsPredictableMeasure 𝓕 ζ) (h1 : ∀ ω, ζ ω Set.univ ≤ 1) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ leftSurvival ζ p.1 p.2 := by
  have h2 := fun ω ↦ Kallenberg.Internal.Discounted.isCadlag_survivalProcess (ζ := ζ) (τ := fun _ ↦ ⊤) (ω := ω)
    ((h1 ω).trans_lt ENNReal.one_lt_top) (hm.measure_zero ω)
  have h3 := Kallenberg.Internal.Discounted.measurable_leftLim_of_isStronglyPredictable (𝓕 := 𝓕) (X := survivalProcess ζ)
    (measurable_survival hp).stronglyMeasurable fun ω ↦ (h2 ω).1
  have h4 : (fun p : ℝ≥0 × Ω ↦ leftSurvival ζ p.1 p.2) =
      Function.uncurry fun t ω ↦ Function.leftLim (fun s ↦ survivalProcess ζ s ω) t := by
    funext p
    exact ((h2 p.2).2.1 p.1).symm
  rw [h4]
  exact h3

private lemma measurable_randomizedMean {ζ : Ω → Measure (ℝ≥0 × Unit)} (hm : IsMarkedRandomMeasure ζ)
    (hp : IsPredictableMeasure 𝓕 ζ) (h1 : ∀ ω, ζ ω Set.univ ≤ 1) {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ randomizedMean (ζ p.2).fst B p.1 := by
  have h := (@measurable_mean_interp (ℝ≥0 × Ω) 𝓕.predictable _ _ (measurable_leftSurvival hm hp h1)
    (measurable_survival hp) B hB).ennreal_toReal
  have h2 : (fun p : ℝ≥0 × Ω ↦ randomizedMean (ζ p.2).fst B p.1) = fun p ↦ ((volume : Measure unitInterval)
      {x | interp (leftSurvival ζ p.1 p.2) (survivalProcess ζ p.1 p.2) x ∈ B}).toReal := by
    funext p
    unfold randomizedMean Measure.real
    simp only [randomizedSurvival_fst hm h1]
  rw [h2]
  exact h

private lemma markedIntegral_const_mark {ζ : Ω → Measure (ℝ≥0 × Unit)} {f : ℝ≥0 → Ω → ℝ} {ω : Ω} (hf : Measurable fun t ↦ f t ω)
    {A : Set ℝ≥0} (hA : MeasurableSet A) :
    ∫ p in A ×ˢ (Set.univ : Set Unit), f p.1 ω ∂ζ ω = ∫ r in A, f r ω ∂(ζ ω).fst := by
  rw [Measure.fst, setIntegral_map hA hf.aestronglyMeasurable measurable_fst.aemeasurable, Set.prod_univ]

variable [𝓕.IsRightContinuous]

/-- The centered variables `randomizedMean ζ_j B_j τ_j - λ B_j` at orthogonal times have products of
mean `0`. -/
private lemma integral_prod_centered (h𝓕 : 𝓕.IsCompleteFor P) {τ : ℕ → Ω → ℝ≥0} {η ζ : ℕ → Ω → Measure (ℝ≥0 × Unit)}
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (fun ω ↦ (τ j ω : WithTop ℝ≥0)) fun _ ↦ ()) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (fun ω ↦ (τ j ω : WithTop ℝ≥0)) (η j) (ζ j)) (hζ1 : ∀ j ω, ζ j ω Set.univ ≤ 1)
    (horth : IsOrthogonalTimes P (fun j ω ↦ (τ j ω : WithTop ℝ≥0)) fun j ω ↦ (η j ω).fst)
    {B : ℕ → Set ℝ} (hB : ∀ j, MeasurableSet (B j)) (s : Finset ℕ) (hs : s.Nonempty) :
    ∫ ω, ∏ j ∈ s, (randomizedMean (ζ j ω).fst (B j) (τ j ω) - (volume.restrict (Set.Icc (0 : ℝ) 1)).real (B j)) ∂P = 0 := by
  have hne : Nonempty s := hs.to_subtype
  let c : ℕ → ℝ := fun j ↦ (volume.restrict (Set.Icc (0 : ℝ) 1)).real (B j)
  let f : ℕ → ℝ≥0 → Ω → ℝ := fun j t ω ↦ randomizedMean (ζ j ω).fst (B j) t - c j
  let V : ℕ → ℝ≥0 → Ω → Unit → ℝ := fun j t ω _ ↦ f j t ω
  have hm := fun j ↦ (hζ j).isMarkedRandomMeasure
  have hp := fun j ↦ (hζ j).isPredictableMeasure
  have hf : ∀ j, Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ f j p.1 p.2 := fun j ↦
    (measurable_randomizedMean (hm j) (hp j) (hζ1 j) (hB j)).sub measurable_const
  have hV : ∀ j, IsPredictableOnMarks 𝓕 (V j) := fun j ↦ Kallenberg.Internal.BrownianCalculus.isPredictableOnMarks_of_measurable (hf j)
  have hfω : ∀ j ω, Measurable fun t ↦ f j t ω := fun j ω ↦
    Kallenberg.Internal.Discounted.measurable_apply_of_measurable_predictable (hf j) ω
  have hc0 : ∀ j, 0 ≤ c j := fun j ↦ measureReal_nonneg
  have hc1 : ∀ j, c j ≤ 1 := by
    intro j
    refine (measureReal_mono (μ := volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.subset_univ (B j)) (measure_ne_top _ _)).trans ?_
    simp [Measure.real]
  have hf1 : ∀ j t ω, |f j t ω| ≤ 1 := by
    intro j t ω
    have h1 : 0 ≤ randomizedMean (ζ j ω).fst (B j) t := measureReal_nonneg
    have h2 : randomizedMean (ζ j ω).fst (B j) t ≤ 1 := measureReal_le_one
    have h3 := hc0 j
    have h4 := hc1 j
    rw [abs_le]
    constructor <;> simp only [f] <;> linarith
  have hfin : ∀ j ω, IsFiniteMeasure (ζ j ω) := fun j ω ↦ ⟨(hζ1 j ω).trans_lt ENNReal.one_lt_top⟩
  have hfst : ∀ j ω, (ζ j ω).fst Set.univ ≤ 1 := by
    intro j ω
    rw [Measure.fst_univ]
    exact hζ1 j ω
  have hbound : ∀ j ω t, |markedIntegral (V j) (ζ j) t ω| ≤ survivalProcess (ζ j) t ω := by
    intro j ω t
    have := hfin j ω
    have h1 := abs_setIntegral_randomizedMean_sub_le (hfst j ω) (hB j) (Set.Ioc 0 t)
    have h2 : markedIntegral (V j) (ζ j) t ω = ∫ r in Set.Ioc 0 t, f j r ω ∂(ζ j ω).fst :=
      markedIntegral_const_mark (hfω j ω) measurableSet_Ioc
    have h3 : survivalProcess (ζ j) t ω = 1 - (ζ j ω).fst.real (Set.Ioc 0 t) := by
      unfold survivalProcess markProcess
      rw [Measure.real, Measure.fst_apply measurableSet_Ioc, Set.prod_univ]
    rw [h2, h3]
    exact h1
  have hint : ∀ j ω, Integrable (fun q : ℝ≥0 × Unit ↦ V j q.1 ω q.2) (ζ j ω) := by
    intro j ω
    have := hfin j ω
    exact Integrable.of_bound ((hfω j ω).comp measurable_fst).aestronglyMeasurable 1 (ae_of_all _ fun q ↦ hf1 j q.1 ω)
  have hU : ∀ j, Integrable (valueAtPair (discountedIntegrand (V j) (ζ j)) (fun ω ↦ (τ j ω : WithTop ℝ≥0)) fun _ ↦ ()) P := by
    intro j
    have h1 : Measurable (valueAtPair (Kallenberg.Internal.Discounted.predictableDiscountedIntegrand (V j) (ζ j))
        (fun ω ↦ (τ j ω : WithTop ℝ≥0)) fun _ ↦ ()) :=
      Kallenberg.Internal.Discounted.measurable_valueAtPair_of_isPredictableOnMarks h𝓕 (hη j)
        (Kallenberg.Internal.Discounted.isPredictableOnMarks_predictableDiscountedIntegrand (𝓕 := 𝓕) (hζ j) (hV j))
        (ae_of_all _ fun ω ↦ WithTop.coe_lt_top _)
    have h2 : valueAtPair (Kallenberg.Internal.Discounted.predictableDiscountedIntegrand (V j) (ζ j))
        (fun ω ↦ (τ j ω : WithTop ℝ≥0)) (fun _ ↦ ()) =
        valueAtPair (discountedIntegrand (V j) (ζ j)) (fun ω ↦ (τ j ω : WithTop ℝ≥0)) fun _ ↦ () := by
      funext ω
      exact Kallenberg.Internal.Discounted.predictableDiscountedIntegrand_eq_discountedIntegrand (hV j) (hint j ω) _ _
    rw [h2] at h1
    refine Integrable.of_bound h1.aestronglyMeasurable 2 (ae_of_all _ fun ω ↦ ?_)
    have h3 := hbound j ω (τ j ω)
    have h4 := hf1 j (τ j ω) ω
    change |f j (τ j ω) ω + (survivalProcess (ζ j) (τ j ω) ω)⁻¹ * markedIntegral (V j) (ζ j) (τ j ω) ω| ≤ 2
    have h5 : |(survivalProcess (ζ j) (τ j ω) ω)⁻¹ * markedIntegral (V j) (ζ j) (τ j ω) ω| ≤ 1 := by
      have h6 : 0 ≤ survivalProcess (ζ j) (τ j ω) ω := (abs_nonneg _).trans h3
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 h6)]
      exact (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 h6)).trans inv_mul_le_one
    exact (abs_add_le _ _).trans (by linarith)
  have hcard : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hs
  have key := Kallenberg.integral_prod_valueAtPair_eq_zero (J := s) (S := fun _ ↦ Unit) (𝓕 := 𝓕) (P := P)
    (τ := fun j ω ↦ (τ j ω : WithTop ℝ≥0)) (χ := fun _ _ ↦ ()) (η := fun j ↦ η j) (ζ := fun j ↦ ζ j) (V := fun j ↦ V j)
    (p := fun _ ↦ (s.card : ℝ)) h𝓕 (fun j ↦ hη j) (fun j ↦ hζ j) (fun j ↦ ae_of_all _ fun ω ↦ WithTop.coe_lt_top _)
    ⟨fun i j hij ↦ horth.ae_ne fun h ↦ hij (Subtype.ext h), fun i j hij ↦ horth.ae_disjoint_atoms fun h ↦ hij (Subtype.ext h)⟩
    (fun j ↦ hV j) (fun j ↦ ae_of_all _ (hint j)) (fun j ↦ ae_of_all _ fun ω h0 ↦ ?_) (fun j ↦ hU j) (fun _ ↦ hcard) ?_
    (fun j ↦ ?_)
  · refine Eq.trans (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)) key.2
    exact (Finset.prod_coe_sort s fun j ↦ f j (τ j ω) ω).symm
  · have := hfin j ω
    have h1 := abs_setIntegral_randomizedMean_sub_le (hfst j ω) (hB j) Set.univ
    have h2 : ∫ q, V j q.1 ω q.2 ∂ζ (j : ℕ) ω = ∫ r in Set.univ, f j r ω ∂(ζ j ω).fst := by
      rw [← markedIntegral_const_mark (hfω j ω) MeasurableSet.univ, Set.univ_prod_univ, Measure.restrict_univ]
    have h3 : (ζ j ω).fst.real Set.univ = 1 := by
      rw [Measure.real, Measure.fst_univ]
      unfold terminalSurvival at h0
      linarith
    rw [h2]
    rw [h3, sub_self] at h1
    exact abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact (mul_inv_cancel₀ hcard.ne').le
  · refine (lintegral_mono fun ω ↦ ENNReal.rpow_le_one (?_ : _ ≤ (1 : ℝ≥0∞)) hcard.le).trans_lt (?_ : ∫⁻ _, 1 ∂P < ∞)
    · rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hf1 j (τ j ω) ω)
    · simp

/-- The variables `randomizedMean ζ_j B_j τ_j` at orthogonal times have products of mean `∏ λ B_j`.
-/
private lemma integral_prod_randomizedMean (h𝓕 : 𝓕.IsCompleteFor P) {τ : ℕ → Ω → ℝ≥0} {η ζ : ℕ → Ω → Measure (ℝ≥0 × Unit)}
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (fun ω ↦ (τ j ω : WithTop ℝ≥0)) fun _ ↦ ()) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (fun ω ↦ (τ j ω : WithTop ℝ≥0)) (η j) (ζ j)) (hζ1 : ∀ j ω, ζ j ω Set.univ ≤ 1)
    (horth : IsOrthogonalTimes P (fun j ω ↦ (τ j ω : WithTop ℝ≥0)) fun j ω ↦ (η j ω).fst)
    {B : ℕ → Set ℝ} (hB : ∀ j, MeasurableSet (B j)) (s : Finset ℕ) :
    ∫ ω, ∏ j ∈ s, randomizedMean (ζ j ω).fst (B j) (τ j ω) ∂P = ∏ j ∈ s, (volume.restrict (Set.Icc (0 : ℝ) 1)).real (B j) := by
  classical
  let c : ℕ → ℝ := fun j ↦ (volume.restrict (Set.Icc (0 : ℝ) 1)).real (B j)
  let W : ℕ → Ω → ℝ := fun j ω ↦ randomizedMean (ζ j ω).fst (B j) (τ j ω)
  have hW : ∀ j, Measurable (W j) := fun j ↦
    Kallenberg.Internal.Discounted.measurable_valueAtPair_of_isPredictableOnMarks h𝓕 (hη j)
      (Kallenberg.Internal.BrownianCalculus.isPredictableOnMarks_of_measurable (H := fun t ω ↦ randomizedMean (ζ j ω).fst (B j) t)
        (measurable_randomizedMean (hζ j).isMarkedRandomMeasure (hζ j).isPredictableMeasure (hζ1 j) (hB j)))
      (ae_of_all _ fun ω ↦ WithTop.coe_lt_top _)
  have hW1 : ∀ j ω, ‖W j ω‖ ≤ 1 := fun j ω ↦ by
    change ‖(volume : Measure unitInterval).real _‖ ≤ 1
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hc1 : ∀ j ω, ‖W j ω - c j‖ ≤ 1 + ‖c j‖ := fun j ω ↦ (norm_sub_le _ _).trans (by linarith [hW1 j ω])
  have hint : ∀ s t : Finset ℕ, Integrable (fun ω ↦ (∏ j ∈ s, W j ω) * ∏ j ∈ t, (W j ω - c j)) P := by
    intro s t
    refine Integrable.of_bound ((Finset.measurable_prod s fun j _ ↦ hW j).mul
      (Finset.measurable_prod t fun j _ ↦ (hW j).sub_const _)).aestronglyMeasurable (1 * ∏ j ∈ t, (1 + ‖c j‖))
      (ae_of_all _ fun ω ↦ ?_)
    rw [norm_mul, norm_prod, norm_prod]
    refine mul_le_mul (Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ hW1 j ω)
      (Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ hc1 j ω) (Finset.prod_nonneg fun j _ ↦ norm_nonneg _) zero_le_one
  have key : ∀ s t : Finset ℕ, Disjoint s t →
      ∫ ω, (∏ j ∈ s, W j ω) * ∏ j ∈ t, (W j ω - c j) ∂P = if t = ∅ then ∏ j ∈ s, c j else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro t _
      simp only [Finset.prod_empty, one_mul]
      split_ifs with ht
      · simp [ht]
      · exact integral_prod_centered h𝓕 hη hζ hζ1 horth hB t (Finset.nonempty_iff_ne_empty.2 ht)
    | insert a s ha ih =>
      intro t hst
      rw [Finset.disjoint_insert_left] at hst
      have h1 : ∀ ω, (∏ j ∈ insert a s, W j ω) * ∏ j ∈ t, (W j ω - c j) =
          (∏ j ∈ s, W j ω) * ∏ j ∈ insert a t, (W j ω - c j) + c a * ((∏ j ∈ s, W j ω) * ∏ j ∈ t, (W j ω - c j)) := by
        intro ω
        rw [Finset.prod_insert ha, Finset.prod_insert hst.1]
        ring
      simp only [h1]
      rw [integral_add (hint _ _) ((hint _ _).const_mul _), integral_const_mul, ih t hst.2,
        ih (insert a t) (Finset.disjoint_insert_right.2 ⟨ha, hst.2⟩), ite_eq_right (Finset.insert_ne_empty a t), zero_add]
      split_ifs with ht
      · rw [Finset.prod_insert ha]
      · simp
  have h := key s ∅ (Finset.disjoint_empty_right s)
  simp only [Finset.prod_empty, mul_one, ite_true] at h
  exact h

/-- Step for [kallenberg2021], Theorem 15.18, a form of Theorem 10.27 with uniform marks: let `τ_j`
be orthogonal times with discounted compensators `ζ_j`, and let `ϑ_j` be i.i.d. uniform variables,
independent of the filtration. Then the values of the randomized survival functions of `ζ_j` at
`(τ_j, ϑ_j)` are independent and uniform on `[0, 1]`. -/
theorem iIndepFun_and_hasLaw_randomizedSurvival (h𝓕 : 𝓕.IsCompleteFor P) {τ : ℕ → Ω → ℝ≥0}
    {η ζ : ℕ → Ω → Measure (ℝ≥0 × Unit)}
    (hη : ∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (fun ω ↦ (τ j ω : WithTop ℝ≥0)) fun _ ↦ ()) (η j))
    (hζ : ∀ j, IsDiscountedCompensator 𝓕 P (fun ω ↦ (τ j ω : WithTop ℝ≥0)) (η j) (ζ j)) (hζ1 : ∀ j ω, ζ j ω Set.univ ≤ 1)
    (horth : IsOrthogonalTimes P (fun j ω ↦ (τ j ω : WithTop ℝ≥0)) fun j ω ↦ (η j ω).fst)
    {ϑ : ℕ → Ω → unitInterval} (hϑ : ∀ j, Measurable (ϑ j)) (hunif : ∀ j, HasLaw (ϑ j) volume P) (hiid : iIndepFun ϑ P)
    (hindep : Indep (MeasurableSpace.comap (fun ω j ↦ ϑ j ω) inferInstance) (⨆ t, 𝓕 t) P) :
    (∀ j, Measurable fun ω ↦ randomizedSurvival (ζ j ω).fst (τ j ω) (ϑ j ω)) ∧
      iIndepFun (fun j ω ↦ randomizedSurvival (ζ j ω).fst (τ j ω) (ϑ j ω)) P ∧
        ∀ j, HasLaw (fun ω ↦ randomizedSurvival (ζ j ω).fst (τ j ω) (ϑ j ω)) (volume.restrict (Set.Icc (0 : ℝ) 1)) P := by
  have hm := fun j ↦ (hζ j).isMarkedRandomMeasure
  have hp := fun j ↦ (hζ j).isPredictableMeasure
  -- the values of a predictable process at `τ_j` are measurable for the terminal σ-field
  have hG : ∀ (j : ℕ) (f : ℝ≥0 → Ω → ℝ), Measurable[𝓕.predictable] (fun p : ℝ≥0 × Ω ↦ f p.1 p.2) →
      Measurable[⨆ t, 𝓕 t] fun ω ↦ f (τ j ω) ω := by
    intro j f hf C hC
    have h1 : (fun ω ↦ f (τ j ω) ω) ⁻¹' C = ⋃ n : ℕ, {ω | (τ j ω : WithTop ℝ≥0) ≤ ((n : ℝ≥0) : WithTop ℝ≥0) ∧
        valueAtPair (fun t ω (_ : Unit) ↦ f t ω) (fun ω ↦ (τ j ω : WithTop ℝ≥0)) (fun _ ↦ ()) ω ∈ C} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_ge (τ j ω)
        exact ⟨n, WithTop.coe_le_coe.2 hn, h⟩
      · rintro ⟨n, -, h⟩
        exact h
    rw [h1]
    exact MeasurableSet.iUnion fun n ↦ le_iSup (fun t ↦ 𝓕 t) (n : ℝ≥0) _
      (Kallenberg.Internal.Discounted.measurableSet_time_le_and_valueAtPair_mem (hη j) (Kallenberg.Internal.BrownianCalculus.isPredictableOnMarks_of_measurable hf) _ hC)
  let X : Ω → ℕ → ℝ × ℝ := fun ω j ↦ (leftSurvival (ζ j) (τ j ω) ω, survivalProcess (ζ j) (τ j ω) ω)
  have hXG : Measurable[⨆ t, 𝓕 t] X := by
    refine @Measurable.of_eval _ _ _ (⨆ t, 𝓕 t) _ _ fun j ↦ ?_
    exact (hG j _ (measurable_leftSurvival (hm j) (hp j) (hζ1 j))).prodMk (hG j _ (measurable_survival (hp j)))
  have hGle : (⨆ t, 𝓕 t) ≤ m := iSup_le 𝓕.le
  have hX : Measurable X := hXG.mono hGle le_rfl
  let Θ : Ω → ℕ → unitInterval := fun ω j ↦ ϑ j ω
  have hΘ : Measurable Θ := Measurable.of_eval hϑ
  have hXΘ : IndepFun X Θ P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hindep.symm hXG.comap_le
  have hΘlaw : HasLaw Θ (Measure.infinitePi fun _ : ℕ ↦ (volume : Measure unitInterval)) P :=
    hiid.hasLaw_infinitePi hunif hΘ.aemeasurable
  have hUeq : ∀ j ω, randomizedSurvival (ζ j ω).fst (τ j ω) (ϑ j ω) = interp (X ω j).1 (X ω j).2 (Θ ω j) := fun j ω ↦
    randomizedSurvival_fst (hm j) (hζ1 j) _ _ _
  have hUm : ∀ j, Measurable fun ω ↦ randomizedSurvival (ζ j ω).fst (τ j ω) (ϑ j ω) := by
    intro j
    simp only [hUeq]
    exact measurable_interp ((measurable_pi_apply j).comp hX).fst ((measurable_pi_apply j).comp hX).snd (hϑ j)
  have hrect : ∀ (s : Finset ℕ) (B : ℕ → Set ℝ), (∀ j, MeasurableSet (B j)) →
      P (⋂ j ∈ s, (fun ω ↦ randomizedSurvival (ζ j ω).fst (τ j ω) (ϑ j ω)) ⁻¹' B j) =
        ∏ j ∈ s, volume.restrict (Set.Icc (0 : ℝ) 1) (B j) := by
    intro s B hB
    let D : Set ((ℕ → ℝ × ℝ) × (ℕ → unitInterval)) := {q | ∀ j ∈ s, interp (q.1 j).1 (q.1 j).2 (q.2 j) ∈ B j}
    have hD : MeasurableSet D := by
      have : D = ⋂ j ∈ s, {q | interp (q.1 j).1 (q.1 j).2 (q.2 j) ∈ B j} := by
        ext q
        simp [D]
      rw [this]
      refine Finset.measurableSet_biInter s fun j _ ↦ ?_
      exact measurable_interp ((measurable_pi_apply j).comp measurable_fst).fst ((measurable_pi_apply j).comp measurable_fst).snd
        ((measurable_pi_apply j).comp measurable_snd) (hB j)
    have h1 : (⋂ j ∈ s, (fun ω ↦ randomizedSurvival (ζ j ω).fst (τ j ω) (ϑ j ω)) ⁻¹' B j) = (fun ω ↦ (X ω, Θ ω)) ⁻¹' D := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_preimage, hUeq]
      rfl
    have h2 : ∀ x : ℕ → ℝ × ℝ, Measure.infinitePi (fun _ : ℕ ↦ (volume : Measure unitInterval)) (Prod.mk x ⁻¹' D) =
        ∏ j ∈ s, volume {u : unitInterval | interp (x j).1 (x j).2 u ∈ B j} := by
      intro x
      have h3 : Prod.mk x ⁻¹' D = Set.pi s fun j ↦ {u : unitInterval | interp (x j).1 (x j).2 u ∈ B j} := by
        ext u
        simp [D, Set.mem_pi]
      rw [h3, Measure.infinitePi_pi]
      intro j _
      exact measurable_interp measurable_const measurable_const measurable_id (hB j)
    have h4 : Measurable fun x : ℕ → ℝ × ℝ ↦ ∏ j ∈ s, (volume : Measure unitInterval) {u | interp (x j).1 (x j).2 u ∈ B j} :=
      Finset.measurable_prod s fun j _ ↦ measurable_mean_interp (measurable_pi_apply j).fst (measurable_pi_apply j).snd (hB j)
    rw [h1, ← Measure.map_apply (hX.prodMk hΘ) hD, hXΘ.map_prod_eq_prod_map_map hX.aemeasurable hΘ.aemeasurable, hΘlaw.map_eq,
      Measure.prod_apply hD, lintegral_congr h2, lintegral_map h4 hX]
    have h5 : ∀ ω, ∏ j ∈ s, (volume : Measure unitInterval) {u | interp (X ω j).1 (X ω j).2 u ∈ B j} =
        ENNReal.ofReal (∏ j ∈ s, randomizedMean (ζ j ω).fst (B j) (τ j ω)) := by
      intro ω
      rw [ENNReal.ofReal_prod_of_nonneg (f := fun j ↦ randomizedMean (ζ j ω).fst (B j) (τ j ω)) fun j _ ↦ measureReal_nonneg]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      unfold randomizedMean
      rw [ofReal_measureReal]
      simp only [randomizedSurvival_fst (hm j) (hζ1 j)]
      rfl
    have h6 : Integrable (fun ω ↦ ∏ j ∈ s, randomizedMean (ζ j ω).fst (B j) (τ j ω)) P := by
      refine Integrable.of_bound (Finset.measurable_prod s fun j _ ↦ (hG j (fun t ω ↦ randomizedMean (ζ j ω).fst (B j) t)
        (measurable_randomizedMean (hm j) (hp j) (hζ1 j) (hB j))).mono hGle le_rfl).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ ?_)
      rw [norm_prod]
      refine Finset.prod_le_one₀ (fun j _ ↦ norm_nonneg _) fun j _ ↦ ?_
      change ‖(volume : Measure unitInterval).real _‖ ≤ 1
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    rw [lintegral_congr h5, ← ofReal_integral_eq_lintegral_ofReal h6 (ae_of_all _ fun ω ↦ Finset.prod_nonneg fun j _ ↦
      measureReal_nonneg), integral_prod_randomizedMean h𝓕 hη hζ hζ1 horth hB,
      ENNReal.ofReal_prod_of_nonneg fun j _ ↦ measureReal_nonneg]
    exact Finset.prod_congr rfl fun j _ ↦ ofReal_measureReal
  have hone : ∀ (j : ℕ) (C : Set ℝ), MeasurableSet C →
      P ((fun ω ↦ randomizedSurvival (ζ j ω).fst (τ j ω) (ϑ j ω)) ⁻¹' C) = volume.restrict (Set.Icc (0 : ℝ) 1) C := by
    intro j C hC
    simpa using hrect {j} (fun _ ↦ C) fun _ ↦ hC
  refine ⟨hUm, ?_, fun j ↦ ⟨(hUm j).aemeasurable, Measure.ext fun C hC ↦ by rw [Measure.map_apply (hUm j) hC, hone j C hC]⟩⟩
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s B hB
  classical
  let B' : ℕ → Set ℝ := fun j ↦ if j ∈ s then B j else Set.univ
  have hB' : ∀ j, MeasurableSet (B' j) := by
    intro j
    by_cases hj : j ∈ s
    · simpa [B', hj] using hB j hj
    · simp [B', hj]
  have h := hrect s B' hB'
  have h1 : ∀ j ∈ s, B' j = B j := fun j hj ↦ by simp [B', hj]
  rw [Finset.prod_congr rfl fun j hj ↦ by rw [h1 j hj, ← hone j _ (hB j hj)]] at h
  rw [← h]
  congr 1
  exact Set.iInter₂_congr fun j hj ↦ by rw [h1 j hj]

end Independence

/-! ### The compensators of the successive points of a point process -/

section SuccessivePoints

/-- The time before the `j`-th time of a sequence, with `0` before the first one. -/
def previousTime (f : ℕ → ℝ≥0) : ℕ → ℝ≥0
  | 0 => 0
  | j + 1 => f j

/-- A strictly increasing sequence of positive times that tends to infinity. -/
structure IsPointSequence (f : ℕ → ℝ≥0) : Prop where
  strictMono : StrictMono f
  pos : 0 < f 0
  tendsto : Tendsto f atTop atTop

variable {f : ℕ → ℝ≥0}

/-- In a point sequence, the previous time is smaller. -/
lemma IsPointSequence.previousTime_lt (hf : IsPointSequence f) (j : ℕ) : previousTime f j < f j := by
  cases j with
  | zero => exact hf.pos
  | succ j => exact hf.strictMono (Nat.lt_succ_self j)

/-- In a point sequence, the time before the `j`-th one is at least each of the earlier times. -/
lemma IsPointSequence.le_previousTime (hf : IsPointSequence f) {i j : ℕ} (hij : i < j) : f i ≤ previousTime f j := by
  cases j with
  | zero => exact absurd hij (Nat.not_lt_zero i)
  | succ j => exact hf.strictMono.monotone (Nat.lt_succ_iff.1 hij)

/-- The interval from the previous time to the `j`-th time contains only the `j`-th time of a point
sequence. -/
lemma IsPointSequence.mem_Ioc_iff (hf : IsPointSequence f) (j k : ℕ) : f k ∈ Set.Ioc (previousTime f j) (f j) ↔ k = j := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy k j with h | h | h
    · exact absurd h1 (not_lt.2 (hf.le_previousTime h))
    · exact h
    · exact absurd h2 (not_le.2 (hf.strictMono h))
  · rintro rfl
    exact ⟨hf.previousTime_lt k, le_rfl⟩

/-- The number of terms in `(0, t]` of a point sequence. -/
lemma IsPointSequence.exists_count (hf : IsPointSequence f) (t : ℝ≥0) :
    ∃ N : ℕ, (∀ j, f j ≤ t ↔ j < N) ∧ (Measure.sum fun k ↦ Measure.dirac (f k)) (Set.Ioc 0 t) = N := by
  classical
  have hex : ∃ n, t < f n := (hf.tendsto.eventually (eventually_gt_atTop t)).exists
  have hiff : ∀ j, f j ≤ t ↔ j < Nat.find hex := by
    intro j
    constructor
    · intro h
      by_contra hn
      exact absurd (Nat.find_spec hex) (not_lt.2 ((hf.strictMono.monotone (not_lt.1 hn)).trans h))
    · intro h
      exact not_lt.1 (Nat.find_min hex h)
  refine ⟨Nat.find hex, hiff, ?_⟩
  have h0 : ∀ j, 0 < f j := fun j ↦ hf.pos.trans_le (hf.strictMono.monotone (Nat.zero_le j))
  rw [Measure.sum_apply _ measurableSet_Ioc, tsum_eq_sum (s := Finset.range (Nat.find hex))]
  · rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℝ≥0∞))]
    · simp
    · intro j hj
      rw [Measure.dirac_apply' _ measurableSet_Ioc]
      have hmem : f j ∈ Set.Ioc 0 t := ⟨h0 j, (hiff j).2 (Finset.mem_range.1 hj)⟩
      simp [hmem]
  · intro j hj
    rw [Measure.dirac_apply' _ measurableSet_Ioc]
    exact Set.indicator_of_notMem (fun h ↦ hj (Finset.mem_range.2 ((hiff j).1 h.2))) _

/-- The points of a sum of unit masses which is finite on bounded sets and has no mass at `0`, if
they are enumerated in increasing order, form a point sequence. -/
lemma isPointSequence_of_sum_dirac (hf : StrictMono f) (h0 : (Measure.sum fun k ↦ Measure.dirac (f k)) {0} = 0)
    (hfin : (Measure.sum fun k ↦ Measure.dirac (f k)).IsBoundedlyFinite) : IsPointSequence f := by
  refine ⟨hf, ?_, tendsto_atTop_atTop_of_monotone hf.monotone fun b ↦ ?_⟩
  · rw [pos_iff_ne_zero]
    intro h
    rw [Measure.sum_apply _ (measurableSet_singleton 0), ENNReal.tsum_eq_zero] at h0
    have h1 := h0 0
    rw [h] at h1
    simp at h1
  · by_contra! h
    have h1 : (Measure.sum fun k ↦ Measure.dirac (f k)) (Set.Icc 0 b) < ∞ :=
      hfin.measure_lt_top_of_isBounded (Metric.isBounded_Icc 0 b)
    rw [Measure.sum_apply _ measurableSet_Icc] at h1
    have h2 : ∀ k, Measure.dirac (f k) (Set.Icc 0 b) = 1 := by
      intro k
      rw [Measure.dirac_apply' _ measurableSet_Icc]
      have hmem : f k ∈ Set.Icc 0 b := ⟨zero_le, (h k).le⟩
      simp [hmem]
    simp only [h2] at h1
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at h1
    exact lt_irrefl _ h1

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

private lemma measurableSet_of_ae_iff (h𝓕 : 𝓕.IsCompleteFor P) {t : ℝ≥0} {A B : Set Ω} (hB : MeasurableSet[𝓕 t] B)
    (h : ∀ᵐ ω ∂P, ω ∈ A ↔ ω ∈ B) : MeasurableSet[𝓕 t] A := by
  have h0 : P {ω | ¬ (ω ∈ A ↔ ω ∈ B)} = 0 := ae_iff.1 h
  have h1 : P (B \ A) = 0 := measure_mono_null (fun ω hω (hiff : ω ∈ A ↔ ω ∈ B) ↦ hω.2 (hiff.2 hω.1)) h0
  have h2 : P (A \ B) = 0 := measure_mono_null (fun ω hω (hiff : ω ∈ A ↔ ω ∈ B) ↦ hω.2 (hiff.1 hω.1)) h0
  have h3 : A = (B \ (B \ A)) ∪ (A \ B) := by
    ext ω
    by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha, hb]
  rw [h3]
  exact (hB.diff (h𝓕.measurableSet_of_null t _ h1)).union (h𝓕.measurableSet_of_null t _ h2)

private lemma isStoppingTime_of_sum_dirac (h𝓕 : 𝓕.IsCompleteFor P) {ξ : Ω → Measure ℝ≥0} (hξ : Adapted 𝓕 (massProcess ξ))
    {τ : ℕ → Ω → ℝ≥0} (hτ : ∀ ω, IsPointSequence fun j ↦ τ j ω)
    (hsum : ∀ᵐ ω ∂P, ξ ω = Measure.sum fun j ↦ Measure.dirac (τ j ω)) (j : ℕ) :
    IsStoppingTime 𝓕 fun ω ↦ (τ j ω : WithTop ℝ≥0) := by
  intro t
  refine measurableSet_of_ae_iff h𝓕 (B := massProcess ξ t ⁻¹' Set.Ici ((j : ℝ) + 1)) (hξ t measurableSet_Ici) ?_
  filter_upwards [hsum] with ω hω
  obtain ⟨N, hN, hN'⟩ := (hτ ω).exists_count t
  change (τ j ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ↔ (j : ℝ) + 1 ≤ (ξ ω (Set.Ioc 0 t)).toReal
  rw [WithTop.coe_le_coe, hN j, hω, hN', ENNReal.toReal_natCast]
  exact_mod_cast Nat.lt_iff_add_one_le

variable [IsProbabilityMeasure P]

private lemma isLocallyIntegrable_of_sum_dirac {ξ : Ω → Measure ℝ≥0} {τ : ℕ → Ω → ℝ≥0}
    (hτ : ∀ ω, IsPointSequence fun j ↦ τ j ω) (hst : ∀ j, IsStoppingTime 𝓕 fun ω ↦ (τ j ω : WithTop ℝ≥0))
    (hsum : ∀ᵐ ω ∂P, ξ ω = Measure.sum fun j ↦ Measure.dirac (τ j ω)) :
    IsLocallyIntegrableMeasure 𝓕 P fun ω ↦ (ξ ω).map fun t ↦ (t, ()) := by
  intro B hB _
  refine ⟨fun n ω ↦ (τ n ω : WithTop ℝ≥0), ⟨⟨hst, ae_of_all _ fun ω ↦ ?_⟩, ae_of_all _ fun ω i j hij ↦
    WithTop.coe_le_coe.2 ((hτ ω).strictMono.monotone hij)⟩, fun n ↦ ?_⟩
  · exact WithTop.tendsto_coe_atTop.comp (hτ ω).tendsto
  · refine lt_of_le_of_lt (lintegral_mono_ae (g := fun _ ↦ ((n + 1 : ℕ) : ℝ≥0∞)) ?_) (by simp)
    filter_upwards [hsum] with ω hω
    refine iSup_le fun t ↦ ?_
    obtain ⟨N, hN, hN'⟩ := (hτ ω).exists_count (τ n ω)
    have hNn : N ≤ n + 1 := by
      by_contra! h
      exact absurd ((hN (n + 1)).2 h) (not_le.2 ((hτ ω).strictMono (Nat.lt_succ_self n)))
    have h1 : (min (t : WithTop ℝ≥0) (τ n ω)).untopA = min t (τ n ω) := by
      rw [← WithTop.coe_min]
      rfl
    change ENNReal.ofReal (markProcess _ B (min (t : WithTop ℝ≥0) (τ n ω)).untopA ω) ≤ _
    rw [h1]
    refine ENNReal.ofReal_toReal_le.trans ?_
    rw [Measure.map_apply (by fun_prop) (measurableSet_Ioc.prod hB), hω]
    refine (measure_mono (t := Set.Ioc 0 (τ n ω)) fun s hs ↦ ⟨hs.1.1, hs.1.2.trans (min_le_right _ _)⟩).trans ?_
    rw [hN']
    exact_mod_cast hNn

variable [𝓕.IsRightContinuous]

/-- The compensators of the successive points of a point process: the point `τ_j` has the
compensator `1 (τ_{j-1}, τ_j] · η`, where `η` is the compensator of the point process. In
particular, the points are orthogonal times. -/
theorem exists_isCompensatorMeasure_successive_points (h𝓕 : 𝓕.IsCompleteFor P) {ξ η : Ω → Measure ℝ≥0}
    (hη : IsTimeCompensator 𝓕 P ξ η) {τ : ℕ → Ω → ℝ≥0} (hτ : ∀ ω, IsPointSequence fun j ↦ τ j ω)
    (hsum : ∀ᵐ ω ∂P, ξ ω = Measure.sum fun j ↦ Measure.dirac (τ j ω)) :
    ∃ η' : ℕ → Ω → Measure (ℝ≥0 × Unit),
      (∀ j, IsCompensatorMeasure 𝓕 P (singlePointMeasure (fun ω ↦ (τ j ω : WithTop ℝ≥0)) fun _ ↦ ()) (η' j)) ∧
        (∀ j ω, (η' j ω).fst = (η ω).restrict (Set.Ioc (previousTime (fun i ↦ τ i ω) j) (τ j ω))) ∧
          IsOrthogonalTimes P (fun j ω ↦ (τ j ω : WithTop ℝ≥0)) fun j ω ↦ (η' j ω).fst := by
  obtain ⟨-, hmass, hunit⟩ := Kallenberg.isTimeRandomMeasure_iff_unit (𝓕 := 𝓕) (P := P) ξ η
  have hcomp := hunit.1 ⟨hη.source, hη.isTimeRandomMeasure, hη.isCompensator⟩
  have hadapt := Kallenberg.Internal.Discounted.isAdaptedMeasure_of_isCompensatorMeasure hcomp
  have hst : ∀ j, IsStoppingTime 𝓕 fun ω ↦ (τ j ω : WithTop ℝ≥0) := by
    refine isStoppingTime_of_sum_dirac h𝓕 ?_ hτ hsum
    rw [hmass]
    exact hadapt Set.univ MeasurableSet.univ (Bornology.IsBounded.all _)
  have hpred := Kallenberg.Internal.Discounted.isPredictableMeasure_of_isCompensatorMeasure hcomp
  have hdual := (Kallenberg.isCompensatorMeasure_iff_lintegral_eq h𝓕 hcomp.source hadapt
    (isLocallyIntegrable_of_sum_dirac hτ hst hsum) hcomp.isMarkedRandomMeasure hpred).1 hcomp
  let V : ℕ → ℝ≥0 → Ω → Unit → ℝ≥0∞ := fun j t ω _ ↦
    (Set.Ioc (previousTime (fun i ↦ τ i ω) j) (τ j ω)).indicator 1 t
  have hIoi : ∀ {σ : Ω → ℝ≥0}, IsStoppingTime 𝓕 (fun ω ↦ (σ ω : WithTop ℝ≥0)) →
      MeasurableSet[𝓕.predictable] {p : ℝ≥0 × Ω | σ p.2 < p.1} := by
    intro σ hσ
    rw [Kallenberg.predictable_eq_generateFrom_Ioi_time]
    refine MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hσ, ?_⟩)
    ext p
    exact (WithTop.coe_lt_coe (a := p.1) (b := σ p.2)).symm
  have hprev : ∀ j, IsStoppingTime 𝓕 fun ω ↦ (previousTime (fun i ↦ τ i ω) j : WithTop ℝ≥0) := by
    intro j
    cases j with
    | zero => exact isStoppingTime_const 𝓕 0
    | succ j => exact hst j
  have hV : ∀ j, IsPredictableOnMarks 𝓕 (V j) := by
    intro j
    have h1 : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦
        ({p : ℝ≥0 × Ω | previousTime (fun i ↦ τ i p.2) j < p.1} \ {p | τ j p.2 < p.1}).indicator (1 : ℝ≥0 × Ω → ℝ≥0∞) p :=
      Measurable.indicator (@measurable_const _ _ _ 𝓕.predictable _) ((hIoi (hprev j)).diff (hIoi (hst j)))
    have h2 : (fun p : ℝ≥0 × Ω ↦ V j p.1 p.2 ()) = fun p : ℝ≥0 × Ω ↦
        ({p : ℝ≥0 × Ω | previousTime (fun i ↦ τ i p.2) j < p.1} \ {p | τ j p.2 < p.1}).indicator (1 : ℝ≥0 × Ω → ℝ≥0∞) p := by
      funext p
      simp only [V, Set.indicator_apply, Set.mem_Ioc, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt, Pi.one_apply]
    rw [← h2] at h1
    exact Kallenberg.Internal.BrownianCalculus.isPredictableOnMarks_of_measurable (H := fun t ω ↦ V j t ω ()) h1
  have hres : ∀ j ω, weightedMeasure (V j) (fun ω ↦ (η ω).map fun t ↦ (t, ())) ω = ((η ω).map fun t ↦ (t, ())).restrict
      (Prod.fst ⁻¹' Set.Ioc (previousTime (fun i ↦ τ i ω) j) (τ j ω)) := by
    intro j ω
    rw [← withDensity_indicator_one (measurable_fst measurableSet_Ioc)]
    rfl
  have hweight : ∀ j, IsMarkedRandomMeasure (weightedMeasure (V j) fun ω ↦ (η ω).map fun t ↦ (t, ())) ∧
      IsPredictableMeasure 𝓕 (weightedMeasure (V j) fun ω ↦ (η ω).map fun t ↦ (t, ())) := by
    intro j
    refine Kallenberg.isPredictableMeasure_weightedMeasure hcomp.isMarkedRandomMeasure hpred (hV j) fun ω t B hB hb ↦ ?_
    rw [hres]
    exact (Measure.restrict_apply_le _ _).trans_lt ((hcomp.isMarkedRandomMeasure.isBoundedlyFinite ω).measure_lt_top_of_isBounded
      ((Metric.isBounded_Ioc 0 t).prod hb))
  have hfst : ∀ j ω, (weightedMeasure (V j) (fun ω ↦ (η ω).map fun t ↦ (t, ())) ω).fst =
      (η ω).restrict (Set.Ioc (previousTime (fun i ↦ τ i ω) j) (τ j ω)) := by
    intro j ω
    rw [hres]
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.fst_apply hA, Measure.restrict_apply (measurable_fst hA), Measure.map_apply (by fun_prop)
      ((measurable_fst hA).inter (measurable_fst measurableSet_Ioc)), Measure.restrict_apply hA]
    rfl
  have hpos : ∀ j ω, (0 : WithTop ℝ≥0) < τ j ω := fun j ω ↦
    WithTop.coe_lt_coe.2 ((hτ ω).pos.trans_le ((hτ ω).strictMono.monotone (Nat.zero_le j)))
  refine ⟨fun j ↦ weightedMeasure (V j) fun ω ↦ (η ω).map fun t ↦ (t, ()), fun j ↦ ?_, hfst, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · have hmeas : Measurable fun ω ↦ (τ j ω : WithTop ℝ≥0) := (hst j).measurable'
    refine (Kallenberg.isCompensatorMeasure_iff_lintegral_eq h𝓕
      (Kallenberg.Internal.Discounted.isMarkedRandomMeasure_singlePointMeasure (hpos j) (measurable_singlePointMeasure hmeas measurable_const))
      (fun B hB _ t ↦ ?_) Kallenberg.Internal.Discounted.isLocallyIntegrableMeasure_singlePointMeasure (hweight j).1 (hweight j).2).2
      fun W hW ↦ ?_
    · have h1 : markProcess (singlePointMeasure (fun ω ↦ (τ j ω : WithTop ℝ≥0)) fun _ ↦ ()) B t =
          ({ω' | (τ j ω' : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧ () ∈ B}).indicator (1 : Ω → ℝ) := by
        funext ω
        exact Kallenberg.Internal.Discounted.markProcess_singlePointMeasure_eq_indicator (hpos j) hB t ω
      rw [h1]
      refine Measurable.indicator (@measurable_const _ _ _ (𝓕 t) _) ?_
      by_cases hu : () ∈ B
      · simpa [hu] using hst j t
      · simp [hu]
    · have hVW : IsPredictableOnMarks 𝓕 fun t ω s ↦ V j t ω s * W t ω s := (hV j).mul hW
      have h1 : ∀ ω, markedLIntegral W (weightedMeasure (V j) fun ω ↦ (η ω).map fun t ↦ (t, ())) ω =
          markedLIntegral (fun t ω s ↦ V j t ω s * W t ω s) (fun ω ↦ (η ω).map fun t ↦ (t, ())) ω := fun ω ↦
        lintegral_withDensity_eq_lintegral_mul _ (Kallenberg.Internal.Discounted.measurable_prodMk_of_isPredictableOnMarks (hV j) ω)
          (Kallenberg.Internal.Discounted.measurable_prodMk_of_isPredictableOnMarks hW ω)
      rw [lintegral_congr h1, ← hdual _ hVW]
      refine lintegral_congr_ae ?_
      filter_upwards [hsum] with ω hω
      have hm1 := Kallenberg.Internal.Discounted.measurable_prodMk_of_isPredictableOnMarks hW ω
      have hm2 := Kallenberg.Internal.Discounted.measurable_prodMk_of_isPredictableOnMarks hVW ω
      have hm3 : Measurable fun a : ℝ≥0 ↦ V j a ω () * W a ω () :=
        hm2.comp (by fun_prop : Measurable fun a : ℝ≥0 ↦ (a, ()))
      have h2 : markedLIntegral W (singlePointMeasure (fun ω ↦ (τ j ω : WithTop ℝ≥0)) fun _ ↦ ()) ω = W (τ j ω) ω () := by
        unfold markedLIntegral singlePointMeasure
        rw [ite_eq_right (WithTop.coe_ne_top), lintegral_dirac' _ hm1]
        rfl
      rw [h2]
      unfold markedLIntegral
      rw [lintegral_map hm2 (by fun_prop), hω, lintegral_sum_measure, tsum_eq_single j]
      · refine Eq.trans ?_ (lintegral_dirac' _ hm3).symm
        simp only [V]
        rw [Set.indicator_of_mem (((hτ ω).mem_Ioc_iff j j).2 rfl), Pi.one_apply, one_mul]
      · intro k hk
        refine (lintegral_dirac' _ hm3).trans ?_
        simp only [V]
        rw [Set.indicator_of_notMem (fun h ↦ hk (((hτ ω).mem_Ioc_iff j k).1 h)), zero_mul]
  · exact ae_of_all _ fun ω _ h ↦ hij ((hτ ω).strictMono.injective (WithTop.coe_injective h))
  · refine ae_of_all _ fun ω ↦ Set.disjoint_left.2 fun s hs hs' ↦ ?_
    have key : ∀ k, s ∈ Measure.atoms ((η ω).restrict (Set.Ioc (previousTime (fun i ↦ τ i ω) k) (τ k ω))) →
        s ∈ Set.Ioc (previousTime (fun i ↦ τ i ω) k) (τ k ω) := by
      intro k hk
      by_contra hn
      change 0 < (η ω).restrict _ {s} at hk
      rw [Measure.restrict_apply (measurableSet_singleton s), Set.singleton_inter_eq_empty.2 hn, measure_empty] at hk
      exact lt_irrefl _ hk
    rw [hfst] at hs hs'
    have h1 := key i hs
    have h2 := key j hs'
    rcases lt_or_gt_of_ne hij with h | h
    · exact absurd h2.1 (not_lt.2 (h1.2.trans ((hτ ω).le_previousTime h)))
    · exact absurd h1.1 (not_lt.2 (h2.2.trans ((hτ ω).le_previousTime h)))

end SuccessivePoints

/-! ### The randomized clock along a path -/

section Clock

/-- The measure whose distribution function is the randomized clock of `μ` with weights `ρ`: the
diffuse part of `μ`, and an atom of mass `-log (1 - ρ_s μ {s})` at each time `s`. -/
noncomputable def clockMeasure (μ : Measure ℝ≥0) (ρ : ℝ≥0 → ℝ) : Measure ℝ≥0 :=
  μ.restrict μ.atomsᶜ + Measure.sum fun s : ℝ≥0 ↦ ENNReal.negLog (1 - ρ s * (μ {s}).toReal) • Measure.dirac s

/-- The mass of a measurable set for `clockMeasure`. -/
lemma clockMeasure_apply (μ : Measure ℝ≥0) (ρ : ℝ≥0 → ℝ) {A : Set ℝ≥0} (hA : MeasurableSet A) :
    clockMeasure μ ρ A = μ (A \ μ.atoms) + ∑' s, A.indicator (fun s ↦ ENNReal.negLog (1 - ρ s * (μ {s}).toReal)) s := by
  rw [clockMeasure, Measure.add_apply, Measure.restrict_apply hA, Measure.sum_apply _ hA]
  congr 1
  refine tsum_congr fun s ↦ ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  by_cases hs : s ∈ A <;> simp [hs]

/-- The randomized clock is the distribution function of `clockMeasure`. -/
lemma randomizedClock_eq_clockMeasure (μ : Measure ℝ≥0) (ρ : ℝ≥0 → ℝ) (t : ℝ≥0) :
    Measure.randomizedClock μ ρ t = clockMeasure μ ρ (Set.Ioc 0 t) := by
  rw [clockMeasure_apply _ _ measurableSet_Ioc, ← tsum_subtype]
  rfl

private lemma negLog_one : ENNReal.negLog 1 = 0 := by
  simp [ENNReal.negLog]

private lemma expNeg_negLog {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : ENNReal.expNeg (ENNReal.negLog y) = y :=
  Kallenberg.Internal.PointProcesses.negLog_expNeg_and_expNeg_negLog.2 y ⟨h0, h1⟩

private lemma clockMeasure_singleton (μ : Measure ℝ≥0) (ρ : ℝ≥0 → ℝ) (b : ℝ≥0) :
    clockMeasure μ ρ {b} = ENNReal.negLog (1 - ρ b * (μ {b}).toReal) := by
  rw [clockMeasure_apply _ _ (measurableSet_singleton b), tsum_eq_single b fun s hs ↦ Set.indicator_of_notMem (by simpa using hs) _,
    Set.indicator_of_mem (Set.mem_singleton b)]
  have h : μ ({b} \ μ.atoms) = 0 := by
    by_cases hb : b ∈ μ.atoms
    · rw [Set.sdiff_eq_empty.2 (Set.singleton_subset_iff.2 hb), measure_empty]
    · have h1 : μ {b} = 0 := by
        by_contra hne
        exact hb (pos_iff_ne_zero.2 hne)
      exact measure_mono_null Set.sdiff_subset h1
  rw [h, zero_add]

/-- The increment of the randomized clock over the interval `(a, b]` between two successive points,
with weights `1` inside and `1 - x` at `b`, in terms of the discounted compensator `ζ` of the point
`b`: the exponential of minus the increment is the randomized survival function of `ζ` at `(b, x)`.
-/
lemma expNeg_clockMeasure_Ioc {μ ν ζ : Measure ℝ≥0} [IsFiniteMeasure ζ] (hμ : ∀ t, μ (Set.Ioc 0 t) ≠ ∞) {a b : ℝ≥0} (hab : a < b)
    (hν : ν = μ.restrict (Set.Ioc a b)) (hζ0 : ζ {0} = 0)
    (hsurv : ∀ t < b, 1 - ζ.real (Set.Ioc 0 t) =
      Real.exp (-(ν (Set.Ioc 0 t \ ν.atoms)).toReal) * ∏' s : Set.Ioc (0 : ℝ≥0) t, (1 - (ν {(s : ℝ≥0)}).toReal))
    (hle : ∀ s ≤ b, ν {s} ≤ 1) (hjump : ζ.real {b} = (1 - ζ.real (Set.Iio b)) * ν.real {b})
    {ρ : ℝ≥0 → ℝ} (hρ : ∀ s ∈ Set.Ioo a b, ρ s = 1) (x : unitInterval) (hρb : ρ b = 1 - x) :
    ENNReal.expNeg (clockMeasure μ ρ (Set.Ioc a b)) = randomizedSurvival ζ b x := by
  have hle' : ∀ s ≤ b, (ν {s}).toReal ≤ 1 := fun s hs ↦
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle s hs)
  have hin : ∀ s ∈ Set.Ioc a b, ν {s} = μ {s} := by
    intro s hs
    rw [hν, Measure.restrict_apply (measurableSet_singleton s), Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hs)]
  have hout : ∀ s ∉ Set.Ioc a b, ν {s} = 0 := by
    intro s hs
    rw [hν, Measure.restrict_apply (measurableSet_singleton s), Set.singleton_inter_eq_empty.2 hs, measure_empty]
  -- the survival process before `b`
  have h1 : ∀ t < b, 1 - ζ.real (Set.Ioc 0 t) = ENNReal.expNeg (clockMeasure ν (fun _ ↦ 1) (Set.Ioc 0 t)) := by
    intro t ht
    rw [clockMeasure_apply _ _ measurableSet_Ioc, ← tsum_subtype, Kallenberg.Internal.PointProcesses.expNeg_add,
      Kallenberg.Internal.PointProcesses.expNeg_tsum_eq_tprod, hsurv t ht]
    congr 1
    · have hfin : ν (Set.Ioc 0 t \ ν.atoms) ≠ ∞ := by
        refine ne_top_of_le_ne_top (hμ t) ((measure_mono Set.sdiff_subset).trans ?_)
        rw [hν]
        exact Measure.restrict_apply_le _ _
      rw [ENNReal.expNeg, ite_eq_right hfin]
    · refine tprod_congr fun s ↦ ?_
      have h2 := hle' s (s.2.2.trans ht.le)
      rw [one_mul, expNeg_negLog (by linarith) (by linarith [ENNReal.toReal_nonneg (a := ν {(s : ℝ≥0)})])]
  -- its left limit at `b`
  have h2 : 1 - ζ.real (Set.Iio b) = ENNReal.expNeg (clockMeasure ν (fun _ ↦ 1) (Set.Ioo 0 b)) := by
    obtain ⟨v, hv, hvt, hvl⟩ := exists_seq_strictMono_tendsto' (zero_le.trans_lt hab)
    have hU : Set.Ioo 0 b = ⋃ n, Set.Ioc 0 (v n) := by
      ext s
      simp only [Set.mem_Ioo, Set.mem_iUnion, Set.mem_Ioc]
      refine ⟨fun h ↦ ?_, fun ⟨n, hn⟩ ↦ ⟨hn.1, hn.2.trans_lt (hvt n).2⟩⟩
      obtain ⟨n, hn⟩ := (hvl.eventually (lt_mem_nhds h.2)).exists
      exact ⟨n, h.1, hn.le⟩
    have hmono : Monotone fun n ↦ Set.Ioc 0 (v n) := fun m n hmn ↦ Set.Ioc_subset_Ioc_right (hv.monotone hmn)
    have h3 : ζ.real (Set.Iio b) = ζ.real (Set.Ioo 0 b) := by
      have h4 : Set.Iio b = {0} ∪ Set.Ioo 0 b := by
        ext s
        simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo]
        constructor
        · intro h
          rcases eq_or_ne s 0 with h0 | h0
          · exact Or.inl h0
          · exact Or.inr ⟨pos_iff_ne_zero.2 h0, h⟩
        · rintro (rfl | h)
          · exact zero_le.trans_lt hab
          · exact h.2
      rw [h4, measureReal_union (by simp) measurableSet_Ioo, Measure.real, hζ0]
      simp
    have h4 : Tendsto (fun n ↦ 1 - ζ.real (Set.Ioc 0 (v n))) atTop (𝓝 (1 - ζ.real (Set.Ioo 0 b))) := by
      rw [hU]
      exact tendsto_const_nhds.sub ((ENNReal.tendsto_toReal (measure_ne_top ζ _)).comp (tendsto_measure_iUnion_atTop hmono))
    have h5 : Tendsto (fun n ↦ ENNReal.expNeg (clockMeasure ν (fun _ ↦ 1) (Set.Ioc 0 (v n)))) atTop
        (𝓝 (ENNReal.expNeg (clockMeasure ν (fun _ ↦ 1) (Set.Ioo 0 b)))) := by
      rw [hU]
      exact (Kallenberg.Internal.PointProcesses.continuous_expNeg.tendsto _).comp (tendsto_measure_iUnion_atTop hmono)
    rw [h3]
    refine tendsto_nhds_unique h4 (h5.congr fun n ↦ (h1 _ (hvt n).2).symm)
  -- before `b` the two clocks have the same mass
  have h3 : clockMeasure ν (fun _ ↦ 1) (Set.Ioo 0 b) = clockMeasure μ ρ (Set.Ioo a b) := by
    rw [clockMeasure_apply _ _ measurableSet_Ioo, clockMeasure_apply _ _ measurableSet_Ioo]
    congr 1
    · have h4 : ν (Set.Ioo 0 b \ ν.atoms) = μ (Set.Ioo 0 b \ ν.atoms ∩ Set.Ioc a b) := by
        nth_rewrite 1 [hν]
        exact Measure.restrict_apply' measurableSet_Ioc
      rw [h4]
      congr 1
      ext s
      by_cases hs : s ∈ Set.Ioc a b
      · have h5 : s ∈ ν.atoms ↔ s ∈ μ.atoms := by
          change 0 < ν {s} ↔ 0 < μ {s}
          rw [hin s hs]
        have h6 : 0 < s := zero_le.trans_lt hs.1
        simp only [Set.mem_inter_iff, Set.mem_sdiff, h5, Set.mem_Ioo, hs, h6, hs.1, true_and, and_true]
      · have h5 : s ∉ Set.Ioo a b := fun h ↦ hs ⟨h.1, h.2.le⟩
        simp only [Set.mem_inter_iff, Set.mem_sdiff, hs, h5, and_false, false_and]
    · refine tsum_congr fun s ↦ ?_
      by_cases hs : s ∈ Set.Ioo a b
      · have h6 : s ∈ Set.Ioo 0 b := ⟨zero_le.trans_lt hs.1, hs.2⟩
        rw [Set.indicator_of_mem hs, Set.indicator_of_mem h6, hin s ⟨hs.1, hs.2.le⟩, hρ s hs]
      · rw [Set.indicator_of_notMem hs]
        by_cases h6 : s ∈ Set.Ioo 0 b
        · have h7 : s ∉ Set.Ioc a b := fun h ↦ hs ⟨h.1, h6.2⟩
          rw [Set.indicator_of_mem h6, hout s h7]
          simp [negLog_one]
        · rw [Set.indicator_of_notMem h6]
  have hb : b ∈ Set.Ioc a b := ⟨hab, le_rfl⟩
  have h4 := hle' b le_rfl
  have h5 : 0 ≤ (ν {b}).toReal := ENNReal.toReal_nonneg
  have h6 := x.2.1
  have h7 := x.2.2
  rw [← Set.Ioo_union_right hab, measure_union (by simp) (measurableSet_singleton b), ← h3, clockMeasure_singleton, ← hin b hb, hρb,
    Kallenberg.Internal.PointProcesses.expNeg_add, ← h2, expNeg_negLog (by nlinarith) (by nlinarith)]
  have h8 : ν.real {b} = (ν {b}).toReal := rfl
  unfold randomizedSurvival
  rw [hjump, h8]
  ring

end Clock

/-! ### Point sequences with independent exponential spacings -/

section Spacings

/-- The sum of the unit masses along a point sequence is a simple point measure. -/
lemma IsPointSequence.isSimplePointMeasure {f : ℕ → ℝ≥0} (hf : IsPointSequence f) :
    (Measure.sum fun k ↦ Measure.dirac (f k)).IsSimplePointMeasure := by
  classical
  refine ⟨fun B hB hb ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨R, hR⟩ := hb.bddAbove
    obtain ⟨N, hN, -⟩ := hf.exists_count R
    refine ⟨((Finset.range N).filter fun k ↦ f k ∈ B).card, ?_⟩
    rw [Measure.sum_apply _ hB, tsum_eq_sum (s := Finset.range N)]
    · rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Measure.dirac_apply' _ hB]
      by_cases hk : f k ∈ B <;> simp [hk]
    · intro k hk
      rw [Measure.dirac_apply' _ hB]
      exact Set.indicator_of_notMem (fun h ↦ hk (Finset.mem_range.2 ((hN k).1 (hR h)))) _
  · rw [Measure.sum_apply _ (measurableSet_singleton s)]
    by_cases h : ∃ k, f k = s
    · obtain ⟨k, rfl⟩ := h
      right
      rw [tsum_eq_single k]
      · simp
      · intro n hn
        have hne : f n ∉ ({f k} : Set ℝ≥0) := fun h ↦ hn (hf.strictMono.injective h)
        rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem hne]
    · left
      rw [ENNReal.tsum_eq_zero]
      intro k
      have hne : f k ∉ ({s} : Set ℝ≥0) := fun hk ↦ h ⟨k, hk⟩
      rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem hne]

/-- The point times of the sum of the unit masses along a point sequence are the terms of the
sequence. -/
lemma IsPointSequence.pointTime_succ {f : ℕ → ℝ≥0} (hf : IsPointSequence f) (n : ℕ) :
    pointTime (Measure.sum fun k ↦ Measure.dirac (f k)) (n + 1) = (f n : WithTop ℝ≥0) := by
  have hs := hf.isSimplePointMeasure
  have hiff : ∀ t : ℝ≥0, pointTime (Measure.sum fun k ↦ Measure.dirac (f k)) (n + 1) ≤ (t : WithTop ℝ≥0) ↔ f n ≤ t := by
    intro t
    obtain ⟨N, hN, hN'⟩ := hf.exists_count t
    have h0 : (Measure.sum fun k ↦ Measure.dirac (f k)) {0} = 0 := by
      rw [Measure.sum_apply _ (measurableSet_singleton 0), ENNReal.tsum_eq_zero]
      intro k
      have hne : f k ∉ ({0} : Set ℝ≥0) := (hf.pos.trans_le (hf.strictMono.monotone (Nat.zero_le k))).ne'
      rw [Measure.dirac_apply' _ (measurableSet_singleton 0), Set.indicator_of_notMem hne]
    have h1 : (Measure.sum fun k ↦ Measure.dirac (f k)) (Set.Iic t) = N := by
      refine le_antisymm ?_ (hN' ▸ measure_mono fun s hs ↦ hs.2)
      have h2 : Set.Iic t ⊆ {0} ∪ Set.Ioc 0 t := by
        intro s hs
        rcases eq_or_ne s 0 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨pos_iff_ne_zero.2 h, hs⟩
      refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
      rw [h0, hN', zero_add]
    have h2 := Kallenberg.Internal.JumpProcess.isSimplePointMeasure_coe_pointCount hs t
    rw [h1] at h2
    have h3 : Kallenberg.Internal.JumpProcess.pointCount (Measure.sum fun k ↦ Measure.dirac (f k)) t = N := by exact_mod_cast h2
    rw [Kallenberg.Internal.JumpProcess.pointTime_le_iff_of_simple hs, h3, hN n]
    exact Nat.succ_le_iff
  have hle := (hiff (f n)).2 le_rfl
  obtain ⟨s, hs'⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
  rw [← hs'] at hle ⊢
  exact congrArg _ (le_antisymm (WithTop.coe_le_coe.1 hle) ((hiff s).1 hs'.symm.le))

/-- The spacings of the sum of the unit masses along the partial sums of a sequence are the terms of
the sequence. -/
lemma pointSpacing_sum_dirac {e : ℕ → ℝ≥0} (hf : IsPointSequence fun n ↦ ∑ i ∈ Finset.range (n + 1), e i) (n : ℕ) :
    pointSpacing (Measure.sum fun k ↦ Measure.dirac (∑ i ∈ Finset.range (k + 1), e i)) n = e n := by
  have h := hf.pointTime_succ
  cases n with
  | zero =>
    unfold pointSpacing
    rw [h 0, Kallenberg.Internal.JumpProcess.pointTime_zero]
    simp
    rfl
  | succ n =>
    unfold pointSpacing
    rw [h (n + 1), h n, WithTop.untopD_coe, WithTop.untopD_coe, Finset.sum_range_succ _ (n + 1)]
    push_cast
    ring

/-- The partial sums of positive numbers, of which infinitely many are at least some `c > 0`, form a
point sequence. -/
lemma isPointSequence_sum {e : ℕ → ℝ≥0} (he : ∀ n, 0 < e n) {c : ℝ≥0} (hc : 0 < c) (hfreq : ∃ᶠ n in atTop, c ≤ e n) :
    IsPointSequence fun n ↦ ∑ i ∈ Finset.range (n + 1), e i := by
  refine ⟨strictMono_nat_of_lt_succ fun n ↦ ?_, by simpa using he 0, ?_⟩
  · rw [Finset.sum_range_succ _ (n + 1)]
    exact lt_add_of_pos_right _ (he (n + 1))
  · have h : ¬ Summable e := fun hs ↦
      hfreq ((NNReal.tendsto_atTop_zero_of_summable hs).eventually (gt_mem_nhds hc) |>.mono fun n hn ↦ not_le.2 hn)
    exact (NNReal.not_summable_iff_tendsto_nat_atTop.1 h).comp (tendsto_add_atTop_nat 1)

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- The variable `-log U`, for `U` uniform on `[0, 1]`, is exponential with parameter `1`. -/
lemma hasLaw_neg_log {U : Ω → ℝ} (hU : HasLaw U (volume.restrict (Set.Icc (0 : ℝ) 1)) P) :
    HasLaw (fun ω ↦ -Real.log (U ω)) (expMeasure 1) P := by
  have hm : Measurable fun u : ℝ ↦ -Real.log u := Real.measurable_log.neg
  have h : HasLaw (fun u : ℝ ↦ -Real.log u) (expMeasure 1) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    refine ⟨hm.aemeasurable, ?_⟩
    have hf : IsFiniteMeasure ((volume.restrict (Set.Icc (0 : ℝ) 1)).map fun u : ℝ ↦ -Real.log u) :=
      Measure.isFiniteMeasure_map _ _
    refine Measure.ext_of_Iic _ _ fun x ↦ ?_
    rw [← ofReal_cdf (expMeasure 1) x, cdf_expMeasure_eq one_pos x, Measure.map_apply hm measurableSet_Iic,
      ← restrict_Ioc_eq_restrict_Icc, Measure.restrict_apply (hm measurableSet_Iic), one_mul]
    split_ifs with hx
    · have h1 : (fun u : ℝ ↦ -Real.log u) ⁻¹' Set.Iic x ∩ Set.Ioc 0 1 = Set.Icc (Real.exp (-x)) 1 := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc, Set.mem_Icc]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨(Real.le_log_iff_exp_le h2).1 (by linarith), h3⟩
        · rintro ⟨h1, h2⟩
          have h3 : 0 < u := (Real.exp_pos _).trans_le h1
          exact ⟨by linarith [(Real.le_log_iff_exp_le h3).2 h1], h3, h2⟩
      rw [h1, Real.volume_Icc]
    · have h1 : (fun u : ℝ ↦ -Real.log u) ⁻¹' Set.Iic x ∩ Set.Ioc 0 1 = ∅ := by
        ext u
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, h3⟩
        linarith [Real.log_nonpos h2.le h3]
      rw [h1]
      simp
  exact h.comp hU

/-- Independent uniform variables on `[0, 1]` are infinitely often at most `1/2`. -/
lemma ae_frequently_le_half {U : ℕ → Ω → ℝ} (hU : ∀ j, Measurable (U j)) (hind : iIndepFun U P)
    (hlaw : ∀ j, HasLaw (U j) (volume.restrict (Set.Icc (0 : ℝ) 1)) P) : ∀ᵐ ω ∂P, ∃ᶠ n in atTop, U n ω ≤ 1 / 2 := by
  have hP := hind.isProbabilityMeasure
  have hms : ∀ j, MeasurableSet (U j ⁻¹' Set.Iic (1 / 2)) := fun j ↦ hU j measurableSet_Iic
  have hI : iIndepSet (fun j ↦ U j ⁻¹' Set.Iic (1 / 2)) P :=
    (iIndepSet_iff_meas_biInter hms).2 fun s ↦ hind.measure_inter_preimage_eq_mul s fun _ _ ↦ measurableSet_Iic
  have hp : ∀ j, P (U j ⁻¹' Set.Iic (1 / 2)) = ENNReal.ofReal (1 / 2) := by
    intro j
    rw [← Measure.map_apply (hU j) measurableSet_Iic, (hlaw j).map_eq, Measure.restrict_apply measurableSet_Iic]
    have h : Set.Iic (1 / 2 : ℝ) ∩ Set.Icc 0 1 = Set.Icc 0 (1 / 2) := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2, -⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1, by linarith⟩
    rw [h, Real.volume_Icc, sub_zero]
  have h1 := measure_limsup_eq_one hms hI (by
    simp only [hp]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp))
  have h2 : MeasurableSet (limsup (fun j ↦ U j ⁻¹' Set.Iic (1 / 2)) atTop) := MeasurableSet.measurableSet_limsup hms
  filter_upwards [(mem_ae_iff_prob_eq_one h2).2 h1] with ω hω
  have h3 : ∃ᶠ n in atTop, ω ∈ U n ⁻¹' Set.Iic (1 / 2) := mem_limsup_iff_frequently_mem.1 hω
  exact h3

end Spacings

/-! ### The time change -/

section TimeChange

/-- The weight at the `j`-th of distinct times is `1 - ϑ_j`. -/
lemma clockWeight_apply {f : ℕ → ℝ≥0} (hf : Function.Injective f) (ϑ : ℕ → unitInterval) (j : ℕ) :
    clockWeight f ϑ (f j) = 1 - ϑ j := by
  unfold clockWeight
  rw [tsum_eq_single j, Set.indicator_of_mem (Set.mem_singleton _)]
  intro i hi
  have hne : f j ∉ ({f i} : Set ℝ≥0) := fun h ↦ hi (hf h).symm
  exact Set.indicator_of_notMem hne _

/-- The weight is `1` outside the times. -/
lemma clockWeight_of_ne {f : ℕ → ℝ≥0} {s : ℝ≥0} (hs : ∀ j, f j ≠ s) (ϑ : ℕ → unitInterval) : clockWeight f ϑ s = 1 := by
  unfold clockWeight
  have h : ∀ j, ({f j} : Set ℝ≥0).indicator (fun _ ↦ (ϑ j : ℝ)) s = 0 := by
    intro j
    have hne : s ∉ ({f j} : Set ℝ≥0) := fun h ↦ hs j h.symm
    exact Set.indicator_of_notMem hne _
  simp [h]

/-- A measure whose masses of the successive intervals between the times of a point sequence are
`-log u_j`, with `u_j > 0`, is finite on the intervals `(0, t]`, and its distribution function at
the times is given by the partial sums. -/
lemma measure_Ioc_of_expNeg_eq {κ : Measure ℝ≥0} {f : ℕ → ℝ≥0} (hf : IsPointSequence f) {u : ℕ → ℝ} (h0 : ∀ j, 0 < u j)
    (h : ∀ j, ENNReal.expNeg (κ (Set.Ioc (previousTime f j) (f j))) = u j) :
    (∀ t, κ (Set.Ioc 0 t) < ∞) ∧
      ∀ j, (κ (Set.Ioc 0 (f j))).toNNReal = ∑ i ∈ Finset.range (j + 1), (-Real.log (u i)).toNNReal := by
  have hD : ∀ j, κ (Set.Ioc (previousTime f j) (f j)) = ((-Real.log (u j)).toNNReal : ℝ≥0∞) := by
    intro j
    rw [← Kallenberg.Internal.PointProcesses.negLog_expNeg_and_expNeg_negLog.1 (κ (Set.Ioc (previousTime f j) (f j))), h j, ENNReal.negLog,
      ite_eq_right (not_le.2 (h0 j))]
    rfl
  have hS : ∀ j, κ (Set.Ioc 0 (f j)) = ((∑ i ∈ Finset.range (j + 1), (-Real.log (u i)).toNNReal : ℝ≥0) : ℝ≥0∞) := by
    intro j
    induction j with
    | zero =>
      simp only [zero_add, Finset.sum_range_one]
      exact hD 0
    | succ j ih =>
      rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le (hf.strictMono (Nat.lt_succ_self j)).le,
        measure_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc, ih, Finset.sum_range_succ _ (j + 1), ENNReal.coe_add]
      congr 1
      exact hD (j + 1)
  refine ⟨fun t ↦ ?_, fun j ↦ by rw [hS j, ENNReal.toNNReal_coe]⟩
  obtain ⟨n, hn⟩ := (hf.tendsto.eventually (eventually_ge_atTop t)).exists
  refine (measure_mono (Set.Ioc_subset_Ioc_right hn)).trans_lt ?_
  rw [hS n]
  exact ENNReal.coe_lt_top

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Along the paths, the increments of the randomized clock between the successive points are given
by the randomized survival functions of the discounted compensators of the points. -/
private lemma ae_expNeg_clockMeasure_eq (h𝓕 : 𝓕.IsCompleteFor P) {η : Ω → Measure ℝ≥0} (hη : IsTimeRandomMeasure η)
    {σ : ℕ → Ω → ℝ≥0} (hσ : ∀ ω, IsPointSequence fun j ↦ σ j ω) {η' ζ : ℕ → Ω → Measure (ℝ≥0 × Unit)} (j : ℕ)
    (hη' : IsCompensatorMeasure 𝓕 P (singlePointMeasure (fun ω ↦ (σ j ω : WithTop ℝ≥0)) fun _ ↦ ()) (η' j))
    (hfst : ∀ ω, (η' j ω).fst = (η ω).restrict (Set.Ioc (previousTime (fun i ↦ σ i ω) j) (σ j ω)))
    (hζ : IsDiscountedCompensator 𝓕 P (fun ω ↦ (σ j ω : WithTop ℝ≥0)) (η' j) (ζ j)) (hζ1 : ∀ ω, ζ j ω Set.univ ≤ 1)
    (ϑ : ℕ → Ω → unitInterval) :
    ∀ᵐ ω ∂P, ENNReal.expNeg (clockMeasure (η ω) (clockWeight (fun i ↦ σ i ω) fun i ↦ ϑ i ω)
      (Set.Ioc (previousTime (fun i ↦ σ i ω) j) (σ j ω))) = randomizedSurvival (ζ j ω).fst (σ j ω) (ϑ j ω) := by
  filter_upwards [Kallenberg.ae_eq_weightedMeasure_and_unique hη' hζ, Kallenberg.ae_survivalProcess_eq_exp_mul_tprod hη' hζ,
    Kallenberg.ae_measure_singleton_lt_one h𝓕 hη'] with ω h1 h2 h3
  have hfin : IsFiniteMeasure (ζ j ω) := ⟨(hζ1 ω).trans_lt ENNReal.one_lt_top⟩
  have hreal : ∀ A : Set ℝ≥0, MeasurableSet A → (ζ j ω).fst.real A = (ζ j ω (A ×ˢ Set.univ)).toReal := by
    intro A hA
    rw [Measure.real, Measure.fst_apply hA, Set.prod_univ]
  refine expNeg_clockMeasure_Ioc (ν := (η' j ω).fst) (ζ := (ζ j ω).fst)
    (fun t ↦ ((hη.isBoundedlyFinite ω).measure_lt_top_of_isBounded (Metric.isBounded_Ioc 0 t)).ne) ((hσ ω).previousTime_lt j)
    (hfst ω) ?_ (fun t _ ↦ ?_) (fun s hs ↦ ?_) ?_ (fun s hs ↦ ?_) (ϑ j ω) (clockWeight_apply (hσ ω).strictMono.injective _ j)
  · rw [Measure.fst_apply (measurableSet_singleton 0), ← Set.prod_univ]
    exact hζ.isMarkedRandomMeasure.measure_zero ω
  · rw [hreal _ measurableSet_Ioc]
    exact (h2 t).2
  · rcases hs.lt_or_eq with h | h
    · exact ((h3 s).1 (WithTop.coe_lt_coe.2 h)).le
    · exact (h3 s).2 (congrArg _ h.symm)
  · have h4 := congrArg (fun μ : Measure (ℝ≥0 × Unit) ↦ (μ ({σ j ω} ×ˢ Set.univ)).toReal) h1.1
    have h5 : weightedMeasure (fun t ω _ ↦ ENNReal.ofReal (leftSurvival (ζ j) t ω)) (η' j) ω ({σ j ω} ×ˢ Set.univ) =
        ENNReal.ofReal (leftSurvival (ζ j) (σ j ω) ω) * η' j ω ({σ j ω} ×ˢ Set.univ) := by
      have hms : MeasurableSet (({σ j ω} : Set ℝ≥0) ×ˢ (Set.univ : Set Unit)) := (measurableSet_singleton _).prod MeasurableSet.univ
      unfold weightedMeasure
      rw [withDensity_apply _ hms, ← setLIntegral_const]
      refine setLIntegral_congr_fun hms fun p hp ↦ ?_
      have hp1 : p.1 = σ j ω := hp.1
      simp only [hp1]
    have h6 : 0 ≤ leftSurvival (ζ j) (σ j ω) ω := by
      have h7 : (ζ j ω (Set.Iio (σ j ω) ×ˢ Set.univ)).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using (measure_mono (Set.subset_univ _)).trans (hζ1 ω))
      unfold leftSurvival
      linarith
    simp only [h5, ENNReal.toReal_mul, ENNReal.toReal_ofReal h6] at h4
    rw [hreal _ (measurableSet_singleton _), h4, hreal _ measurableSet_Iio, Measure.real,
      Measure.fst_apply (measurableSet_singleton _), ← Set.prod_univ]
    rfl
  · refine clockWeight_of_ne (fun i hi ↦ ?_) _
    have h4 : σ i ω ∈ Set.Ioc (previousTime (fun i ↦ σ i ω) j) (σ j ω) := by
      rw [hi]
      exact ⟨hs.1, hs.2.le⟩
    have h5 : i = j := ((hσ ω).mem_Ioc_iff j i).1 h4
    rw [h5] at hi
    exact hs.2.ne hi.symm

universe u

/-- [kallenberg2021], Theorem 15.18: let `ξ = ∑_j δ_{τ_j}` be a point process on `(0, ∞)` with
infinitely many points `τ_0 < τ_1 < …`, adapted to `𝓕`, with compensator `η`. Let `ϑ_0, ϑ_1, …` be
i.i.d. uniform on `[0, 1]`, independent of the σ-field `⋁_t 𝓕 t`. Then the randomized clock
`Y_t = η^c (0, t] - ∑_{s ≤ t} log (1 - ρ_s η {s})`, with `ρ_t = 1 - ∑_j ϑ_j 1 {t = τ_j}`, is almost
surely finite for all `t`, and the image of `ξ` under `Y` is a unit rate Poisson process on `ℝ₊`.
The points tend to infinity because `ξ` is finite on bounded sets. -/
theorem isPoissonProcess_map_randomizedClock {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {ξ η : Ω → Measure ℝ≥0}
    (hη : IsTimeCompensator 𝓕 P ξ η) {τ : ℕ → Ω → ℝ≥0}
    (hmono : ∀ᵐ ω ∂P, StrictMono fun j ↦ τ j ω) (hsum : ∀ᵐ ω ∂P, ξ ω = Measure.sum fun j ↦ Measure.dirac (τ j ω))
    {ϑ : ℕ → Ω → unitInterval} (hϑ : ∀ j, Measurable (ϑ j)) (hunif : ∀ j, HasLaw (ϑ j) volume P) (hiid : iIndepFun ϑ P)
    (hindep : Indep (MeasurableSpace.comap (fun ω j ↦ ϑ j ω) inferInstance) (⨆ t, 𝓕 t) P) :
    (∀ᵐ ω ∂P, ∀ t, Measure.randomizedClock (η ω) (clockWeight (fun j ↦ τ j ω) fun j ↦ ϑ j ω) t < ∞) ∧
      IsPoissonProcess (fun ω ↦ (ξ ω).map fun t ↦
        (Measure.randomizedClock (η ω) (clockWeight (fun j ↦ τ j ω) fun j ↦ ϑ j ω) t).toNNReal) lebesgueNNReal P := by
  classical
  -- a version of the points for which every path is a point sequence
  have hseq : ∀ᵐ ω ∂P, IsPointSequence fun j ↦ τ j ω := by
    filter_upwards [hmono, hsum] with ω h1 h2
    exact isPointSequence_of_sum_dirac h1 (h2 ▸ hη.source.measure_zero ω) (h2 ▸ hη.source.isBoundedlyFinite ω)
  let σ : ℕ → Ω → ℝ≥0 := fun j ω ↦ if IsPointSequence (fun i ↦ τ i ω) then τ j ω else (j : ℝ≥0) + 1
  have hστ : ∀ ω, IsPointSequence (fun i ↦ τ i ω) → (fun j ↦ σ j ω) = fun j ↦ τ j ω := by
    intro ω h
    funext j
    exact ite_eq_left h
  have hσ : ∀ ω, IsPointSequence fun j ↦ σ j ω := by
    intro ω
    by_cases h : IsPointSequence fun i ↦ τ i ω
    · rw [hστ ω h]
      exact h
    · have h1 : (fun j ↦ σ j ω) = fun j : ℕ ↦ (j : ℝ≥0) + 1 := by
        funext j
        exact ite_eq_right h
      rw [h1]
      refine ⟨fun i j hij ↦ by simpa using hij, by simp, ?_⟩
      exact tendsto_atTop_mono (fun n ↦ le_self_add) tendsto_natCast_atTop_atTop
  have hσsum : ∀ᵐ ω ∂P, ξ ω = Measure.sum fun j ↦ Measure.dirac (σ j ω) := by
    filter_upwards [hsum, hseq] with ω h1 h2
    rw [h1]
    exact congrArg (fun f : ℕ → ℝ≥0 ↦ Measure.sum fun j ↦ Measure.dirac (f j)) (hστ ω h2).symm
  -- the compensators and the uniform variables
  obtain ⟨η', hη', hfst, horth⟩ := exists_isCompensatorMeasure_successive_points h𝓕 hη hσ hσsum
  choose ζ hζ hζ1 _ using fun j ↦ (Kallenberg.exists_isDiscountedCompensator_and_unique h𝓕 (hη' j)).1
  obtain ⟨hUm, hUind, hUlaw⟩ := iIndepFun_and_hasLaw_randomizedSurvival h𝓕 hη' hζ hζ1 horth hϑ hunif hiid hindep
  let U : ℕ → Ω → ℝ := fun j ω ↦ randomizedSurvival (ζ j ω).fst (σ j ω) (ϑ j ω)
  have hU01 : ∀ᵐ ω ∂P, ∀ j, U j ω ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ae_all_iff.2 fun j ↦ ae_of_ae_map (hUm j).aemeasurable (p := fun u ↦ u ∈ Set.Ioo (0 : ℝ) 1) ?_
    rw [(hUlaw j).map_eq, ← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hfreq : ∀ᵐ ω ∂P, ∃ᶠ n in atTop, U n ω ≤ 1 / 2 := ae_frequently_le_half hUm hUind hUlaw
  have hkey := ae_all_iff.2 fun j ↦ ae_expNeg_clockMeasure_eq h𝓕 hη.isTimeRandomMeasure hσ j (hη' j) (hfst j) (hζ j) (hζ1 j) ϑ
  -- the image of the points
  let E : Ω → ℕ → ℝ≥0 := fun ω i ↦ (-Real.log (U i ω)).toNNReal
  have hall : ∀ᵐ ω ∂P, (∀ t, Measure.randomizedClock (η ω) (clockWeight (fun j ↦ τ j ω) fun j ↦ ϑ j ω) t < ∞) ∧
      (IsPointSequence fun n ↦ ∑ i ∈ Finset.range (n + 1), E ω i) ∧
        ((ξ ω).map fun t ↦ (Measure.randomizedClock (η ω) (clockWeight (fun j ↦ τ j ω) fun j ↦ ϑ j ω) t).toNNReal) =
          Measure.sum fun k ↦ Measure.dirac (∑ i ∈ Finset.range (k + 1), E ω i) := by
    filter_upwards [hseq, hσsum, hU01, hfreq, hkey] with ω h1 h2 h3 h4 h5
    simp only [randomizedClock_eq_clockMeasure, ← hστ ω h1]
    obtain ⟨h6, h7⟩ := measure_Ioc_of_expNeg_eq (hσ ω) (fun j ↦ (h3 j).1) h5
    have hEpos : ∀ i, 0 < E ω i := fun i ↦ Real.toNNReal_pos.2 (neg_pos.2 (Real.log_neg (h3 i).1 (h3 i).2))
    have hlog2 : 0 < (Real.log 2).toNNReal := Real.toNNReal_pos.2 (Real.log_pos one_lt_two)
    refine ⟨h6, isPointSequence_sum hEpos hlog2 (h4.mono fun n hn ↦ Real.toNNReal_le_toNNReal ?_), ?_⟩
    · have h8 := Real.log_le_log (h3 n).1 hn
      rw [one_div, Real.log_inv] at h8
      linarith
    · have hm : Measurable fun t ↦ (clockMeasure (η ω) (clockWeight (fun j ↦ σ j ω) fun j ↦ ϑ j ω) (Set.Ioc 0 t)).toNNReal :=
        Monotone.measurable fun s t hst ↦ ENNReal.toNNReal_mono (h6 t).ne (measure_mono (Set.Ioc_subset_Ioc_right hst))
      rw [h2, Measure.map_sum hm.aemeasurable]
      congr 1
      funext j
      exact (Measure.map_dirac' hm _).trans (congrArg _ (h7 j))
  refine ⟨hall.mono fun ω h ↦ h.1, ?_⟩
  have hE : ∀ i, Measurable fun ω ↦ E ω i := fun i ↦ (Real.measurable_log.comp (hUm i)).neg.real_toNNReal
  have hmeas : Measurable fun ω ↦ (ξ ω).map fun t ↦
      (Measure.randomizedClock (η ω) (clockWeight (fun j ↦ τ j ω) fun j ↦ ϑ j ω) t).toNNReal := by
    have hcomplete : P.IsComplete := h𝓕.isComplete
    refine (aemeasurable_iff_measurable (μ := P)).1 ⟨fun ω ↦ Measure.sum fun k ↦ Measure.dirac (∑ i ∈ Finset.range (k + 1), E ω i),
      Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_, hall.mono fun ω h ↦ h.2.2⟩
    simp only [Measure.sum_apply _ hA]
    exact Measurable.tsum fun k ↦ (Measure.measurable_coe hA).comp
      (Measure.measurable_dirac.comp (Finset.measurable_sum _ fun i _ ↦ hE i))
  have hspacing : ∀ n, (fun ω ↦ -Real.log (U n ω)) =ᵐ[P] fun ω ↦ pointSpacing ((ξ ω).map fun t ↦
      (Measure.randomizedClock (η ω) (clockWeight (fun j ↦ τ j ω) fun j ↦ ϑ j ω) t).toNNReal) n := by
    intro n
    filter_upwards [hall, hU01] with ω h1 h2
    rw [h1.2.2, pointSpacing_sum_dirac h1.2.1]
    exact (Real.coe_toNNReal _ (neg_nonneg.2 (Real.log_nonpos (h2 n).1.le (h2 n).2.le))).symm
  have h := Kallenberg.Internal.JumpProcess.isPoissonProcess_of_iid_pointSpacing (c := 1) hmeas
    (hall.mono fun ω h ↦ by rw [h.2.2]; exact h.2.1.isSimplePointMeasure)
    (hall.mono fun ω h n ↦ by
      rw [h.2.2]
      cases n with
      | zero => rw [Kallenberg.Internal.JumpProcess.pointTime_zero]; exact WithTop.coe_ne_top
      | succ n => rw [h.2.1.pointTime_succ]; exact WithTop.coe_ne_top) one_pos
    (fun n ↦ (hasLaw_neg_log (hUlaw n)).congr (hspacing n).symm)
    (iIndepFun.congr hspacing (hUind.comp (fun _ u ↦ -Real.log u) fun _ ↦ Real.measurable_log.neg))
  rwa [one_smul] at h

end TimeChange

end Kallenberg.Internal.LevyProcesses
