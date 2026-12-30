/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
import Kallenberg.Internal.OneDimensionalDiffusions.RatioLimitLaw
import Kallenberg.Internal.OneDimensionalDiffusions.EdgeBehavior
import Kallenberg.Internal.OneDimensionalDiffusions.NaturalClock
import Kallenberg.Internal.OneDimensionalDiffusions.NaturalReturn
import Kallenberg.Internal.OneDimensionalDiffusions.NoHolding
import Kallenberg.Internal.OneDimensionalDiffusions.SpeedSupport
import Kallenberg.Internal.OneDimensionalDiffusions.TraceContinuity
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Kallenberg.Internal.JumpProcess.Points
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Kernel.Invariance

/-! # Auxiliary results: Stationary probabilities by averaging

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Recurrence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

local instance stationarySpeedSigmaFiniteLebesgueNNReal : SigmaFinite lebesgueNNReal :=
  Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)} {ν π : Measure ℝ}

/-- A regular, recurrent diffusion which is a time-changed Brownian motion lives on a closed
interval. -/
private lemma isClosed_I (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P) (hν : IsTimeChangeMeasure I P ν) :
    IsClosed I :=
  ((NaturalReturn.classify hP (isOnNaturalScale_of_isTimeChangeMeasure hP hν)).mp hr).1

/-- The closure of the interval of a regular, recurrent diffusion which is a time-changed Brownian
motion is that interval itself. -/
private lemma closure_eq_I (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P) (hν : IsTimeChangeMeasure I P ν) :
    closure I = I :=
  (isClosed_I hP hr hν).closure_eq

/-- The time-change measure gives measure `0` to the complement of the interval of a regular,
recurrent diffusion. -/
private lemma nu_compl_I (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P) (hν : IsTimeChangeMeasure I P ν) :
    ν Iᶜ = 0 := by
  rw [← closure_eq_I hP hr hν]
  exact hν.measure_compl_closure

/-- The total mass of the time-change measure is the mass of the interval. -/
private lemma nu_univ_eq_nu_I (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P) (hν : IsTimeChangeMeasure I P ν) :
    ν Set.univ = ν I := by
  have hmeas : MeasurableSet I := (isClosed_I hP hr hν).measurableSet
  have h0 : ν Iᶜ = 0 := nu_compl_I hP hr hν
  calc ν Set.univ = ν (I ∪ Iᶜ) := by rw [Set.union_compl_self]
    _ = ν I + ν Iᶜ := measure_union disjoint_compl_right hmeas.compl
    _ = ν I := by rw [h0, add_zero]

/-- The time-change measure has positive mass on the interval of a regular diffusion. -/
private lemma nu_I_ne_zero (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν) :
    ν I ≠ 0 := by
  obtain ⟨x, hx⟩ := hP.nonempty_interior
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  let a : ℝ := x - ε / 2
  let b : ℝ := x + ε / 2
  have ha_ball : a ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hsub : a - x = -(ε / 2) := by dsimp [a]; ring
    rw [hsub, abs_neg, abs_of_pos (by linarith)]
    linarith
  have hb_ball : b ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Real.dist_eq]
    have hsub : b - x = ε / 2 := by dsimp [b]; ring
    rw [hsub, abs_of_pos (by linarith)]
    linarith
  have ha : a ∈ interior I := hball ha_ball
  have hb : b ∈ interior I := hball hb_ball
  have hab : a < b := by
    dsimp [a, b]
    linarith
  have hpos : 0 < ν (Set.Icc a b) := (hν.measure_Icc a ha b hb hab).1
  have hsub : Set.Icc a b ⊆ I := by
    intro y hy
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq]
    have hyabs : |y - x| ≤ ε / 2 := by
      rw [abs_le]
      constructor
      · have h1 : x - ε / 2 ≤ y := hy.1
        linarith
      · have h2 : y ≤ x + ε / 2 := hy.2
        linarith
    linarith
  exact (lt_of_lt_of_le hpos (measure_mono hsub)).ne'

/-- An invariant diffusion law on `ℝ` is a probability measure. -/
private lemma isProbabilityMeasure_of_isInvariantDiffusionLaw (hπ : IsInvariantDiffusionLaw I P π) :
    IsProbabilityMeasure π := by
  have hμ : IsProbabilityMeasure (π.map fun y : ℝ ↦ (y : EReal)) := hπ.isInvariantLaw.isProbabilityMeasure
  have hf : AEMeasurable (fun y : ℝ ↦ (y : EReal)) π := measurable_coe_real_ereal.aemeasurable
  exact (Measure.isProbabilityMeasure_map_iff hf).mp hμ

/-- An invariant diffusion law gives mass `1` to the interval. -/
private lemma pi_I_eq_one (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    (hπ : IsInvariantDiffusionLaw I P π) :
    π I = 1 := by
  have : IsProbabilityMeasure π := isProbabilityMeasure_of_isInvariantDiffusionLaw hπ
  have hmeas : MeasurableSet I := (isClosed_I hP hr hν).measurableSet
  exact (prob_compl_eq_zero_iff hmeas).mp hπ.measure_compl

/-- Every point of the interval of a regular, recurrent diffusion which is a time-changed Brownian
motion has a neighborhood of finite time-change measure. -/
private lemma exists_nhds_lt_top_of_mem_I (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P)
    (hν : IsTimeChangeMeasure I P ν) {x : ℝ} (hx : x ∈ I) :
    ∃ U ∈ 𝓝 x, ν U < ∞ := by
  have hbase : SpeedSupport.Base I ν :=
    ⟨hP.ordConnected, hP.nonempty_interior, hν.measure_compl_closure, hν.measure_Icc⟩
  have hns : x ∉ ν.singularitySet := by
    by_cases hxint : x ∈ interior I
    · exact Set.disjoint_left.1 (SpeedSupport.facts hbase).2.2.1 hxint
    · have he : x ∈ closure I \ interior I := ⟨subset_closure hx, hxint⟩
      have hscale := isOnNaturalScale_of_isTimeChangeMeasure hP hν
      have hrefl : IsReflectingPoint P (x : EReal) :=
        ((NaturalReturn.classify hP hscale).mp hr).2 x he
      have hnotabs : ¬ IsAbsorbingPoint P (x : EReal) :=
        (isReflectingPoint_iff_not_isAbsorbingPoint hP (x : EReal)).1.mp hrefl
      intro hxsing
      exact hnotabs ((EdgeBehavior.behavior hP hν he).1.mpr hxsing)
  rw [Measure.singularitySet, Set.mem_ofPred_eq] at hns
  push Not at hns
  obtain ⟨U, hU, hUne⟩ := hns
  exact ⟨U, hU, lt_top_iff_ne_top.2 hUne⟩

/-- On each piece of the compact exhaustion of the interval, the time-change measure is finite. -/
private lemma measure_piece_lt_top (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P)
    (hν : IsTimeChangeMeasure I P ν) (n : ℕ) :
    ν (I ∩ Set.Icc (-(n : ℝ)) (n : ℝ)) < ∞ := by
  have hclosed : IsClosed I := isClosed_I hP hr hν
  have hcompact : IsCompact (I ∩ Set.Icc (-(n : ℝ)) (n : ℝ)) :=
    (isCompact_Icc).inter_left hclosed
  refine hcompact.measure_lt_top_of_nhdsWithin fun x hx => ?_
  obtain ⟨U, hU, hlt⟩ := exists_nhds_lt_top_of_mem_I hP hr hν hx.1
  exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hlt⟩

/-- Invariance of a measure under the evaluation kernels gives the law of `X_t` under the mixture of
the laws `P_x`. -/
private lemma measure_bind_eval_eq {μ : Measure EReal} (hμ : ∀ t : ℝ≥0, (P.map fun ω : ContinuousPath EReal ↦ ω.1 t).Invariant μ)
    (t : ℝ≥0) {A : Set EReal} (hA : MeasurableSet A) :
    (μ.bind P) {ω : ContinuousPath EReal | ω.1 t ∈ A} = μ A := by
  have heval : Measurable fun ω : ContinuousPath EReal ↦ ω.1 t :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  have hset : {ω : ContinuousPath EReal | ω.1 t ∈ A} =
      (fun ω : ContinuousPath EReal ↦ ω.1 t) ⁻¹' A := rfl
  have h1 : (μ.bind P) {ω : ContinuousPath EReal | ω.1 t ∈ A} =
      (μ.bind (P.map fun ω : ContinuousPath EReal ↦ ω.1 t)) A := by
    rw [hset, Measure.bind_apply (heval hA) (Kernel.measurable P).aemeasurable]
    rw [Measure.bind_apply hA (Kernel.measurable (P.map fun ω : ContinuousPath EReal ↦ ω.1 t)).aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [Kernel.map_apply P heval x, Measure.map_apply heval hA]
  rw [h1, (hμ t).def]

/-- If a set is almost surely satisfied by the kernels over a measure carried by a measurable set,
then it is almost surely satisfied under the mixture. -/
private lemma ae_of_bind_of_support {E : Set (ContinuousPath EReal)} (hE : MeasurableSet E)
    {I : Set ℝ} (hI : MeasurableSet I) {μ : Measure EReal} (hμ : μ ((↑) '' I)ᶜ = 0)
    (hP : ∀ x ∈ I, P (x : EReal) Eᶜ = 0) :
    ∀ᵐ ω ∂(μ.bind P), ω ∈ E := by
  rw [ae_iff]
  change (μ.bind P) Eᶜ = 0
  have hbind : (μ.bind P) Eᶜ = ∫⁻ x, P x Eᶜ ∂μ :=
    Measure.bind_apply hE.compl (Kernel.measurable P).aemeasurable
  rw [hbind]
  have hmeas : MeasurableSet ((↑) '' I : Set EReal) :=
    EReal.measurableEmbedding_coe.measurableSet_image.2 hI
  have hsplit := lintegral_add_compl (μ := μ) (fun x => P x Eᶜ) hmeas
  have hzero : ∫⁻ x in ((↑) '' I : Set EReal)ᶜ, P x Eᶜ ∂μ = 0 :=
    setLIntegral_measure_zero _ _ hμ
  rw [hzero, add_zero] at hsplit
  rw [← hsplit]
  have hcongr : ∀ x ∈ ((↑) '' I : Set EReal), P x Eᶜ = 0 := by
    rintro _ ⟨y, hy, rfl⟩
    exact hP y hy
  rw [setLIntegral_congr_fun hmeas hcongr]
  simp

/-- For a finite point of the interval, the paths of the time-changed Brownian motion avoid both
infinities almost surely at every fixed time. -/
private lemma ae_eval_ne_top_bot (hP : IsRegularDiffusion I P) (hν : IsTimeChangeMeasure I P ν)
    {x : ℝ} (hx : x ∈ I) (s : ℝ≥0) :
    ∀ᵐ ω ∂P (x : EReal), ω.1 s ≠ ⊥ ∧ ω.1 s ≠ ⊤ := by
  let hbase : SpeedSupport.Base I ν :=
    ⟨hP.ordConnected, hP.nonempty_interior, hν.measure_compl_closure, hν.measure_Icc⟩
  obtain ⟨W, hW⟩ := Internal.LocalTime.exists_isRealBrownianFamily
  have hlaw := NaturalClock.law hν hbase hW (subset_closure hx)
  have hmeasSet : MeasurableSet {ω : ContinuousPath EReal | ω.1 s ≠ ⊥ ∧ ω.1 s ≠ ⊤} := by
    have hev : Measurable fun ω : ContinuousPath EReal ↦ ω.1 s :=
      (measurable_pi_apply s).comp measurable_subtype_coe
    exact (hev (measurableSet_singleton ⊥).compl).inter (hev (measurableSet_singleton ⊤).compl)
  have hae : ∀ᵐ ω ∂(W x).map (TraceContinuity.changed ν), ω.1 s ≠ ⊥ ∧ ω.1 s ≠ ⊤ := by
    rw [ae_map_iff (TraceContinuity.meas ν).aemeasurable hmeasSet]
    filter_upwards [TraceContinuity.paths hbase hW (subset_closure hx)] with w hw
    rw [hw.2.1 s]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  rwa [← hlaw] at hae

/-- The integral of the constant `1` against Lebesgue measure on `[0, t]`. -/
private lemma lintegral_one_Iic (t : ℝ≥0) :
    ∫⁻ _ in Set.Iic t, (1 : ℝ≥0∞) ∂lebesgueNNReal = (t : ℝ≥0∞) := by
  rw [setLIntegral_one, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]

/-- Under an invariant distribution, the ratio of the mean occupation time of a measurable set of
finite time-change mass is equal to its time-change measure divided by the total time-change mass.
-/
private lemma measure_eq_div_nu (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P)
    (hν : IsTimeChangeMeasure I P ν) (hπ : IsInvariantDiffusionLaw I P π)
    {B : Set ℝ} (hB : MeasurableSet B) (hνB : ν B < ∞) :
    π B = ν B / ν I := by
  classical
  have : IsMarkovKernel P := hP.isMarkovKernel
  have hIclosed : IsClosed I := isClosed_I hP hr hν
  have hImeas : MeasurableSet I := hIclosed.measurableSet
  have hπI : π I = 1 := pi_I_eq_one hP hr hν hπ
  have hνI0 : ν I ≠ 0 := nu_I_ne_zero hP hν
  have hνuniv : ν Set.univ = ν I := nu_univ_eq_nu_I hP hr hν
  let μ : Measure EReal := π.map fun y : ℝ ↦ (y : EReal)
  have : IsProbabilityMeasure μ := hπ.isInvariantLaw.isProbabilityMeasure
  have hcoeI_meas : MeasurableSet ((↑) '' I : Set EReal) :=
    EReal.measurableEmbedding_coe.measurableSet_image.2 hImeas
  have hcoeB_meas : MeasurableSet ((↑) '' B : Set EReal) :=
    EReal.measurableEmbedding_coe.measurableSet_image.2 hB
  have hμ_coeI : μ ((↑) '' I) = 1 := by
    have hmap : μ ((↑) '' I) = π ((↑) ⁻¹' ((↑) '' I : Set EReal)) :=
      Measure.map_apply measurable_coe_real_ereal hcoeI_meas
    have hpre : ((↑) ⁻¹' ((↑) '' I : Set EReal)) = I := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        exact EReal.coe_injective hyx ▸ hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    rw [hmap, hpre]
    exact hπI
  have hμcompl : μ ((↑) '' I)ᶜ = 0 :=
    (prob_compl_eq_zero_iff hcoeI_meas).mpr hμ_coeI
  let f : ℝ → ℝ≥0∞ := B.indicator (1 : ℝ → ℝ≥0∞)
  let g : ℝ → ℝ≥0∞ := fun _ ↦ 1
  have hf : Measurable f := measurable_const.indicator hB
  have hg : Measurable g := measurable_const
  have hνf_eq : ∫⁻ y, f y ∂ν = ν B := by
    simpa [f] using lintegral_indicator_one (μ := ν) hB
  have hνg_eq : ∫⁻ y, g y ∂ν = ν I := by
    calc ∫⁻ y, g y ∂ν = ν Set.univ := by simp [g]
      _ = ν I := hνuniv
  have hνf_ne : ∫⁻ y, f y ∂ν ≠ ∞ := by
    rw [hνf_eq]
    exact hνB.ne
  have hνg_ne : ∫⁻ y, g y ∂ν ≠ 0 := by
    rw [hνg_eq]
    exact hνI0
  let L : ℝ≥0∞ := ν B / ν I
  have hae_path : ∀ x ∈ I, ∀ᵐ ω ∂P (x : EReal), Tendsto (fun m : ℕ ↦
      (∫⁻ s in Set.Iic (m : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal) / (m : ℝ≥0∞)) atTop (𝓝 L) := by
    intro x hx
    have hratio := ae_tendsto_lintegral_div_lintegral hP hr hν hf hg hνf_ne hνg_ne hx
    have hratio' : ∀ᵐ ω ∂P (x : EReal), Tendsto (fun t : ℝ≥0 ↦
        (∫⁻ s in Set.Iic t, f (ω.1 s).toReal ∂lebesgueNNReal) / (t : ℝ≥0∞)) atTop (𝓝 L) := by
      filter_upwards [hratio] with ω hω
      simpa [g, L, hνf_eq, hνg_eq, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic] using hω
    filter_upwards [hratio'] with ω hω
    exact hω.comp tendsto_natCast_atTop_atTop
  let H : ℝ≥0 → ContinuousPath EReal → ℝ≥0∞ := fun s ω ↦ f (ω.1 s).toReal
  have hH : Measurable (Function.uncurry H) := by
    have heval : Measurable fun p : ℝ≥0 × ContinuousPath EReal ↦ p.2.1 p.1 :=
      measurable_uncurry_of_continuous_of_measurable
        (u := fun (t : ℝ≥0) (ω : ContinuousPath EReal) ↦ ω.1 t)
        (fun ω ↦ ω.2) (fun t ↦ (measurable_pi_apply t).comp measurable_subtype_coe)
    exact hf.comp (measurable_ereal_toReal.comp heval)
  have hSmeas : ∀ m : ℕ, Measurable fun ω : ContinuousPath EReal ↦
      ∫⁻ s in Set.Iic (m : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal := by
    intro m
    have h := Measurable.lintegral_prod_left (f := H)
      (μ := lebesgueNNReal.restrict (Set.Iic (m : ℝ≥0))) hH
    simpa [H] using h
  let F : ℕ → ContinuousPath EReal → ℝ≥0∞ := fun n ω ↦
    (∫⁻ s in Set.Iic ((n + 1 : ℕ) : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal) /
      ((n + 1 : ℕ) : ℝ≥0∞)
  have hFmeas : ∀ n : ℕ, Measurable (F n) := by
    intro n
    exact (hSmeas (n + 1)).div_const ((n + 1 : ℕ) : ℝ≥0∞)
  let E : Set (ContinuousPath EReal) := {ω | Tendsto (fun n : ℕ ↦ F n ω) atTop (𝓝 L)}
  have hEmeas : MeasurableSet E :=
    measurableSet_tendsto_fun (l := atTop) (g := fun _ : ContinuousPath EReal ↦ L) hFmeas measurable_const
  have hP_E : ∀ x ∈ I, P (x : EReal) Eᶜ = 0 := by
    intro x hx
    have hseq : ∀ᵐ ω ∂P (x : EReal), Tendsto (fun n : ℕ ↦ F n ω) atTop (𝓝 L) := by
      have hcomp : Tendsto (fun n : ℕ ↦ n + 1) atTop atTop := tendsto_add_atTop_nat 1
      filter_upwards [hae_path x hx] with ω hω
      exact hω.comp hcomp
    rw [ae_iff] at hseq
    simpa [E, Set.compl_ofPred] using hseq
  have hμP_E : ∀ᵐ ω ∂(μ.bind P), ω ∈ E :=
    ae_of_bind_of_support hEmeas hImeas hμcompl hP_E
  have hinner : ∀ s : ℝ≥0, ∫⁻ ω, f (ω.1 s).toReal ∂(μ.bind P) = π B := by
    intro s
    have hev_s : Measurable fun ω : ContinuousPath EReal ↦ ω.1 s :=
      (measurable_pi_apply s).comp measurable_subtype_coe
    have hfin_meas : MeasurableSet {ω : ContinuousPath EReal | ω.1 s ≠ ⊥ ∧ ω.1 s ≠ ⊤} :=
      (hev_s (measurableSet_singleton ⊥).compl).inter (hev_s (measurableSet_singleton ⊤).compl)
    have hP_fin : ∀ x ∈ I, P (x : EReal) {ω : ContinuousPath EReal | ω.1 s ≠ ⊥ ∧ ω.1 s ≠ ⊤}ᶜ = 0 := by
      intro x hx
      exact ae_iff.mp (ae_eval_ne_top_bot hP hν hx s)
    have hμP_fin : ∀ᵐ ω ∂(μ.bind P), ω.1 s ≠ ⊥ ∧ ω.1 s ≠ ⊤ :=
      ae_of_bind_of_support hfin_meas hImeas hμcompl hP_fin
    have hcongr : (fun ω : ContinuousPath EReal ↦ f (ω.1 s).toReal) =ᵐ[μ.bind P]
        (fun ω : ContinuousPath EReal ↦
          (fun x : EReal ↦ if x ∈ ((↑) '' B : Set EReal) then (1 : ℝ≥0∞) else 0) (ω.1 s)) := by
      filter_upwards [hμP_fin] with ω hω
      obtain ⟨hbot, htop⟩ := hω
      have hcoe : ((ω.1 s).toReal : EReal) = ω.1 s := EReal.coe_toReal htop hbot
      have hmem : ((ω.1 s).toReal) ∈ B ↔ ω.1 s ∈ ((↑) '' B : Set EReal) := by
        constructor
        · intro hy
          exact ⟨(ω.1 s).toReal, hy, hcoe⟩
        · rintro ⟨y, hy, hyeq⟩
          have : y = (ω.1 s).toReal := by
            rw [← hcoe] at hyeq
            exact EReal.coe_injective hyeq
          exact this ▸ hy
      have hL : f ((ω.1 s).toReal) = if ((ω.1 s).toReal) ∈ B then (1 : ℝ≥0∞) else 0 := by
        simp [f, Set.indicator]
      have hR : (if ω.1 s ∈ ((↑) '' B : Set EReal) then (1 : ℝ≥0∞) else 0) =
          if ((ω.1 s).toReal) ∈ B then (1 : ℝ≥0∞) else 0 := by
        by_cases h : ((ω.1 s).toReal) ∈ B
        · have h' : ω.1 s ∈ ((↑) '' B : Set EReal) := hmem.mp h
          simp [h, h']
        · have h' : ω.1 s ∉ ((↑) '' B : Set EReal) := fun h'' ↦ h (hmem.mpr h'')
          simp [h, h']
      rw [hL, hR]
    have hind : (∫⁻ ω, (fun x : EReal ↦ if x ∈ ((↑) '' B : Set EReal) then (1 : ℝ≥0∞) else 0) (ω.1 s)
        ∂(μ.bind P)) = (μ.bind P) {ω : ContinuousPath EReal | ω.1 s ∈ ((↑) '' B : Set EReal)} := by
      have hpre_meas : MeasurableSet {ω : ContinuousPath EReal | ω.1 s ∈ ((↑) '' B : Set EReal)} :=
        hev_s hcoeB_meas
      have hrewrite : (fun ω : ContinuousPath EReal ↦
          (fun x : EReal ↦ if x ∈ ((↑) '' B : Set EReal) then (1 : ℝ≥0∞) else 0) (ω.1 s)) =
          {ω : ContinuousPath EReal | ω.1 s ∈ ((↑) '' B : Set EReal)}.indicator (1 : ContinuousPath EReal → ℝ≥0∞) := by
        funext ω
        simp [Set.indicator]
      rw [hrewrite, lintegral_indicator_one hpre_meas]
    rw [lintegral_congr_ae hcongr, hind]
    rw [measure_bind_eval_eq (hμ := hπ.isInvariantLaw.invariant) s hcoeB_meas]
    have hmap : μ ((↑) '' B) = π ((↑) ⁻¹' ((↑) '' B : Set EReal)) :=
      Measure.map_apply measurable_coe_real_ereal hcoeB_meas
    have hpre : ((↑) ⁻¹' ((↑) '' B : Set EReal)) = B := by
      ext y
      constructor
      · rintro ⟨z, hz, hzy⟩
        exact EReal.coe_injective hzy ▸ hz
      · intro hy
        exact ⟨y, hy, rfl⟩
    rw [hmap, hpre]
  have h_integral_eq : ∀ m : ℕ, 1 ≤ m →
      ∫⁻ ω, (∫⁻ s in Set.Iic (m : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal) / (m : ℝ≥0∞)
        ∂(μ.bind P) = π B := by
    intro m _hm
    have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
    have hmtop : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
    have hfun : (fun ω : ContinuousPath EReal ↦
        (∫⁻ s in Set.Iic (m : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal) / (m : ℝ≥0∞)) =
        fun ω : ContinuousPath EReal ↦
          (∫⁻ s in Set.Iic (m : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal) * (m : ℝ≥0∞)⁻¹ := by
      funext ω
      rw [ENNReal.div_eq_inv_mul, mul_comm]
    calc
      ∫⁻ ω, (∫⁻ s in Set.Iic (m : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal) / (m : ℝ≥0∞) ∂(μ.bind P)
          = ∫⁻ ω, (∫⁻ s in Set.Iic (m : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal) * (m : ℝ≥0∞)⁻¹ ∂(μ.bind P) := by
              rw [hfun]
      _ = (∫⁻ ω, ∫⁻ s in Set.Iic (m : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal ∂(μ.bind P)) * (m : ℝ≥0∞)⁻¹ := by
              rw [lintegral_mul_const _ (hSmeas m)]
      _ = (∫⁻ s in Set.Iic (m : ℝ≥0), ∫⁻ ω, f (ω.1 s).toReal ∂(μ.bind P) ∂lebesgueNNReal) * (m : ℝ≥0∞)⁻¹ := by
              congr 1
              exact (lintegral_lintegral_swap (μ := lebesgueNNReal.restrict (Set.Iic (m : ℝ≥0)))
                (ν := μ.bind P) (f := H) hH.aemeasurable).symm
      _ = (∫⁻ s in Set.Iic (m : ℝ≥0), (π B : ℝ≥0∞) ∂lebesgueNNReal) * (m : ℝ≥0∞)⁻¹ := by
              congr 1
              exact lintegral_congr hinner
      _ = (π B * (m : ℝ≥0∞)) * (m : ℝ≥0∞)⁻¹ := by
              rw [setLIntegral_const, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
              norm_cast
      _ = π B := by
              exact ENNReal.mul_inv_cancel_right hm0 hmtop
  have hbdd : ∀ n : ℕ, F n ≤ᵐ[μ.bind P] fun _ ↦ (1 : ℝ≥0∞) := by
    intro n
    refine ae_of_all _ fun ω ↦ ?_
    have hle : ∫⁻ s in Set.Iic ((n + 1 : ℕ) : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal ≤
        ((n + 1 : ℕ) : ℝ≥0∞) := by
      calc
        ∫⁻ s in Set.Iic ((n + 1 : ℕ) : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal
            ≤ ∫⁻ s in Set.Iic ((n + 1 : ℕ) : ℝ≥0), (1 : ℝ≥0∞) ∂lebesgueNNReal := by
              refine setLIntegral_mono measurable_const (fun s _ ↦ ?_)
              by_cases hmem : (ω.1 s).toReal ∈ B <;> simp [f, hmem]
        _ = ((n + 1 : ℕ) : ℝ≥0∞) := by
              rw [lintegral_one_Iic]
              norm_cast
    have hm0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (show n + 1 ≠ 0 by omega)
    have hmtop : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
    calc
      F n ω = (∫⁻ s in Set.Iic ((n + 1 : ℕ) : ℝ≥0), f (ω.1 s).toReal ∂lebesgueNNReal) /
          ((n + 1 : ℕ) : ℝ≥0∞) := rfl
      _ ≤ ((n + 1 : ℕ) : ℝ≥0∞) / ((n + 1 : ℕ) : ℝ≥0∞) :=
            ENNReal.div_le_div_right hle _
      _ = 1 := ENNReal.div_self hm0 hmtop
  have h_lim : Tendsto (fun n : ℕ ↦ ∫⁻ ω, F n ω ∂(μ.bind P)) atTop (𝓝 (π B)) := by
    have hconst : ∀ n : ℕ, ∫⁻ ω, F n ω ∂(μ.bind P) = π B := by
      intro n
      exact h_integral_eq (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ (hconst n).symm)
  have hDCT := tendsto_lintegral_of_dominated_convergence
    (F := fun n ω ↦ F n ω) (f := fun _ ↦ L) (bound := fun _ ↦ (1 : ℝ≥0∞))
    hFmeas hbdd (by rw [lintegral_one, measure_univ]; simp)
    (by
      filter_upwards [hμP_E] with ω hω
      exact hω)
  have hLint : ∫⁻ _ : ContinuousPath EReal, L ∂(μ.bind P) = L := by
    rw [lintegral_const, measure_univ, mul_one]
  rw [hLint] at hDCT
  exact tendsto_nhds_unique h_lim hDCT

/-- Under a regular, recurrent diffusion which is a time-changed Brownian motion, the existence of
an invariant distribution forces the time-change measure of the whole interval to be finite. -/
theorem StationarySpeed.finite (hp : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P)
    (hv : IsTimeChangeMeasure I P ν) (hi : IsInvariantDiffusionLaw I P π) : ν I < ∞ := by
  classical
  by_contra hinf
  have hνI_top : ν I = ∞ := not_lt_top_iff.mp hinf
  have hIclosed : IsClosed I := isClosed_I hp hr hv
  have hImeas : MeasurableSet I := hIclosed.measurableSet
  have hπI : π I = 1 := pi_I_eq_one hp hr hv hi
  let B : ℕ → Set ℝ := fun n ↦ I ∩ Set.Icc (-(n : ℝ)) (n : ℝ)
  have hBmeas : ∀ n, MeasurableSet (B n) := fun n ↦ hImeas.inter measurableSet_Icc
  have hBfin : ∀ n, ν (B n) < ∞ := fun n ↦ measure_piece_lt_top hp hr hv n
  have hBzero : ∀ n, π (B n) = 0 := by
    intro n
    have h := measure_eq_div_nu hp hr hv hi (hBmeas n) (hBfin n)
    rw [hνI_top] at h
    simpa using h
  have hcover : I ⊆ ⋃ n : ℕ, B n := by
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_ge (|x|)
    refine Set.mem_iUnion.2 ⟨n, hx, ?_⟩
    rw [Set.mem_Icc]
    constructor
    · have : -x ≤ |x| := neg_le_abs x
      linarith [hn]
    · exact le_trans (le_abs_self x) hn
  have hsub : π I ≤ π (⋃ n : ℕ, B n) := measure_mono hcover
  have hle : π (⋃ n : ℕ, B n) ≤ ∑' n, π (B n) := measure_iUnion_le (μ := π) B
  have hsum : ∑' n, π (B n) = 0 := by simp [hBzero]
  have h1le0 : (1 : ℝ≥0∞) ≤ 0 := by
    calc (1 : ℝ≥0∞) = π I := hπI.symm
      _ ≤ π (⋃ n : ℕ, B n) := hsub
      _ ≤ ∑' n, π (B n) := hle
      _ = 0 := hsum
  exact (not_lt_of_ge h1le0) zero_lt_one

/-- [kallenberg2021], Lemma 33.19: an invariant distribution of a regular, recurrent diffusion in
`I`, on a natural scale, with speed measure `ν`, is equal to `ν / ν I`. -/
theorem eq_smul_of_isInvariantDiffusionLaw (hP : IsRegularDiffusion I P) (hr : IsRecurrentDiffusion I P)
    (hν : IsTimeChangeMeasure I P ν) {π : Measure ℝ} (hπ : IsInvariantDiffusionLaw I P π) :
    π = (ν I)⁻¹ • ν := by
  classical
  have hνfin : ν I < ∞ := StationarySpeed.finite hP hr hν hπ
  have hIclosed : IsClosed I := isClosed_I hP hr hν
  have hImeas : MeasurableSet I := hIclosed.measurableSet
  have hπcompl : π Iᶜ = 0 := hπ.measure_compl
  have hνcompl : ν Iᶜ = 0 := nu_compl_I hP hr hν
  apply Measure.ext
  intro B hB
  rw [Measure.smul_apply, smul_eq_mul]
  have hdisj : Disjoint (B ∩ I) (B \ I) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hx2.2 hx1.2
  have hdiff_meas : MeasurableSet (B \ I) := hB.diff hImeas
  have hB_eq : B = (B ∩ I) ∪ (B \ I) := by
    ext x
    constructor
    · intro hx
      by_cases hxI : x ∈ I
      · exact Or.inl ⟨hx, hxI⟩
      · exact Or.inr ⟨hx, hxI⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hπ_inter : π B = π (B ∩ I) := by
    have h0 : π (B \ I) = 0 := measure_mono_null (fun x hx => hx.2) hπcompl
    calc π B = π ((B ∩ I) ∪ (B \ I)) := congrArg π hB_eq
      _ = π (B ∩ I) + π (B \ I) := measure_union hdisj hdiff_meas
      _ = π (B ∩ I) := by rw [h0, add_zero]
  have hν_inter : ν B = ν (B ∩ I) := by
    have h0 : ν (B \ I) = 0 := measure_mono_null (fun x hx => hx.2) hνcompl
    calc ν B = ν ((B ∩ I) ∪ (B \ I)) := congrArg ν hB_eq
      _ = ν (B ∩ I) + ν (B \ I) := measure_union hdisj hdiff_meas
      _ = ν (B ∩ I) := by rw [h0, add_zero]
  have hBint_meas : MeasurableSet (B ∩ I) := hB.inter hImeas
  have hBint_fin : ν (B ∩ I) < ∞ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_right) hνfin
  have hkey := measure_eq_div_nu hP hr hν hπ hBint_meas hBint_fin
  rw [ENNReal.div_eq_inv_mul] at hkey
  rw [hπ_inter, hν_inter, hkey]

end Kallenberg.Internal.OneDimensionalDiffusions
