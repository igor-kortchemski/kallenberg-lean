/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.ContinuousRatePotentials
public import Kallenberg.Internal.ErgodicTheory.HarrisRecurrenceErgodicity
public import Kallenberg.Internal.ErgodicTheory.HarrisInvariantMeasure
public import Kallenberg.Internal.ErgodicTheory.FellerKernelMeasurability
public import Kallenberg.Internal.ErgodicTheory.ConservativeFellerMarkov
public import Kallenberg.Internal.ErgodicTheory.ResolventEquation
public import Kallenberg.Internal.Measure.TotalVariation

/-! # Auxiliary results: escape to infinity in probability

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.RecurrentLimits`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty Real

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ : Measure S}

/-! ### Elementary helpers -/

/-- A supporting measure which is open-positive and locally finite has a compact set of positive
measure when `S` is nonempty. -/
private lemma exists_compact_measure_pos (hP : IsFellerTransitionSemigroup κ) (hρ : HasContinuousPositiveDensity κ ρ)
    (hS : Nonempty S) : ∃ K : Set S, IsCompact K ∧ 0 < ρ K := by
  have hρpos : ρ.IsOpenPosMeasure := isOpenPosMeasure_of_hasContinuousPositiveDensity hP hρ
  obtain ⟨x₀⟩ := hS
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x₀
  have hKne : (interior K).Nonempty := ⟨x₀, mem_interior_iff_mem_nhds.mpr hxK⟩
  refine ⟨K, hK, ?_⟩
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr (hρpos.open_pos (interior K) isOpen_interior hKne))
    (measure_mono interior_subset)

omit [LocallyCompactSpace S] [SecondCountableTopology S] in
/-- A transition kernel with continuous positive density gives positive mass to a compact set of
positive supporting measure. -/
private lemma measure_apply_pos_of_hasContinuousPositiveDensity (hρ : HasContinuousPositiveDensity κ ρ)
    {K : Set S} (hK : IsCompact K) (hρK : 0 < ρ K) {t : ℝ≥0} (ht : 0 < t) (x : S) :
    0 < κ t x K := by
  obtain ⟨p, hp_cont, hp_pos, hp_eq⟩ := hρ.exists_density
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hKne : K.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne] at hρK
  have hcont : Continuous (fun y : S ↦ (p t x y : ℝ≥0)) :=
    continuous_density_apply hp_cont ht x
  obtain ⟨y₀, hy₀K, hmin⟩ := hK.exists_isMinOn hKne hcont.continuousOn
  have hle : (∫⁻ y in K, (p t x y₀ : ℝ≥0∞) ∂ρ) ≤ ∫⁻ y in K, (p t x y : ℝ≥0∞) ∂ρ := by
    refine setLIntegral_mono' hKmeas fun y hy ↦ ?_
    exact_mod_cast hmin hy
  have hconst : (∫⁻ y in K, (p t x y₀ : ℝ≥0∞) ∂ρ) = (p t x y₀ : ℝ≥0∞) * ρ K :=
    setLIntegral_const K _
  have hpos : 0 < (p t x y₀ : ℝ≥0∞) * ρ K :=
    ENNReal.mul_pos (by exact_mod_cast (hp_pos t x y₀ ht).ne') hρK.ne'
  rw [hp_eq t x ht, withDensity_apply _ hKmeas]
  exact lt_of_lt_of_le (hconst ▸ hpos) hle

/-- Step for [kallenberg2021], Theorem 26.20 (ii), transient case: under uniform transience there is
a compact set `K` of positive supporting measure whose occupation potential
`V x = E_x ∫⁻ 1_K(X_t) dt` is continuous, positive everywhere and bounded. -/
theorem exists_occupation_potential (hP : IsConservativeFellerFamily κ P)
    (hρ : HasContinuousPositiveDensity κ ρ) (h : IsUniformlyTransient P) (hS : Nonempty S) :
    ∃ (K : Set S) (V : S → ℝ≥0∞), IsCompact K ∧ 0 < ρ K ∧
      (∀ x, V x = ∫⁻ ω, ∫⁻ t, K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ω.1 t) ∂lebesgueNNReal ∂P x) ∧
      (∀ x, V x = ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P (fun _ ↦ (0 : ℝ≥0∞))
        (K.indicator (fun _ ↦ (1 : ℝ≥0∞))) x) ∧
      Measurable V ∧ Continuous V ∧ (∀ x, 0 < V x) ∧ ∃ C : ℝ≥0, ∀ x, V x ≤ C := by
  obtain ⟨K, hK, hρK⟩ := exists_compact_measure_pos hP.isFellerTransitionSemigroup hρ hS
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  let f : S → ℝ≥0∞ := K.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hf_meas : Measurable f := measurable_const.indicator hKmeas
  have hf_bound : ∃ C : ℝ≥0, ∀ x, f x ≤ C := by
    refine ⟨1, fun x => ?_⟩
    by_cases hx : x ∈ K <;> simp [f, hx]
  let X : ℝ≥0 → CadlagPath S → S := fun t ω => ω.1 t
  let U : S → ℝ≥0∞ := ratePotential X P (fun _ ↦ (0 : ℝ≥0∞)) f
  have hMarkov : IsMarkovFamily X (Filtration.pathRightCont IsCadlag) CadlagPath.shift P :=
    (isMarkovFamily_of_isConservativeFellerFamily hP).1
  have hPM : IsMarkovKernel P := hMarkov.isMarkovKernel
  have hκeq : ∀ t, κ t = P.map (X t) :=
    (isMarkovFamily_of_isConservativeFellerFamily hP).2
  have hU_eq (x : S) : U x = ∫⁻ ω, ∫⁻ t, f (ω.1 t) ∂lebesgueNNReal ∂P x :=
    ratePotential_zero f x
  have hsup_eq : (⨆ x, ∫⁻ ω, ∫⁻ t, f (ω.1 t) ∂lebesgueNNReal ∂P x) < ∞ := by
    simpa only [f] using h hK
  have hsup_U : (⨆ x, U x) < ∞ := by
    simpa only [hU_eq] using hsup_eq
  let C : ℝ≥0 := (⨆ x, U x).toNNReal
  have hCeq : (C : ℝ≥0∞) = ⨆ x, U x :=
    ENNReal.coe_toNNReal (ne_top_of_lt hsup_U)
  have hU_bound : ∀ x, U x ≤ C := fun x => by
    rw [hCeq]
    exact le_iSup (fun x => U x) x
  have hU_meas : Measurable U :=
    measurable_ratePotential measurable_eval_and_shift_cadlagPath.1 measurable_const hf_meas
  have hU_cont : Continuous U :=
    continuous_ratePotential hP hρ hf_meas hf_bound measurable_const ⟨0, fun _ => le_rfl⟩ ⟨C, hU_bound⟩
  have hU_pos : ∀ x, 0 < U x := by
    intro x
    rw [hU_eq x]
    have hXmeas : Measurable fun p : CadlagPath S × ℝ≥0 ↦ f (p.1.1 p.2) :=
      hf_meas.comp (measurable_eval_and_shift_cadlagPath.1.comp measurable_swap)
    have hswap : ∫⁻ ω, ∫⁻ t, f (ω.1 t) ∂lebesgueNNReal ∂P x =
        ∫⁻ t, ∫⁻ ω, f (ω.1 t) ∂P x ∂lebesgueNNReal :=
      lintegral_lintegral_swap hXmeas.aemeasurable
    rw [hswap]
    have hinner (t : ℝ≥0) : ∫⁻ ω, f (ω.1 t) ∂P x = κ t x K := by
      let e : CadlagPath S → S := fun ω => ω.1 t
      have heval : Measurable e := (measurable_pi_apply t).comp measurable_subtype_coe
      have hfun : (fun ω : CadlagPath S => f (ω.1 t)) =
          (e ⁻¹' K).indicator (1 : CadlagPath S → ℝ≥0∞) := by
        funext ω
        by_cases hω : ω.1 t ∈ K <;> simp [f, e, hω]
      calc
        ∫⁻ ω, f (ω.1 t) ∂P x = ∫⁻ ω, (e ⁻¹' K).indicator (1 : CadlagPath S → ℝ≥0∞) ω ∂P x := by rw [hfun]
        _ = P x (e ⁻¹' K) := lintegral_indicator_one (heval hKmeas)
        _ = ((P.map e) x) K := by rw [Kernel.map_apply P heval x, Measure.map_apply heval hKmeas]
        _ = κ t x K := by rw [← hκeq t]
    rw [lintegral_congr hinner]
    have hκ_meas : Measurable fun t : ℝ≥0 => κ t x K :=
      (measurable_uncurry_of_isFellerTransitionSemigroup hP.isFellerTransitionSemigroup hKmeas).comp
        (measurable_id.prodMk measurable_const)
    have hpos_Ioc : 0 < ∫⁻ t in Set.Ioc 1 2, κ t x K ∂lebesgueNNReal := by
      rw [setLIntegral_pos_iff hκ_meas]
      have hsubset : Set.Ioc (1 : ℝ≥0) 2 ⊆
          Function.support (fun t : ℝ≥0 => κ t x K) ∩ Set.Ioc 1 2 := by
        intro t ht
        exact ⟨(measure_apply_pos_of_hasContinuousPositiveDensity hρ hK hρK
          (zero_lt_one.trans ht.1) x).ne', ht⟩
      have hvol : 0 < lebesgueNNReal (Set.Ioc (1 : ℝ≥0) 2) := by
        rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
        norm_num
      exact lt_of_lt_of_le hvol (measure_mono hsubset)
    exact lt_of_lt_of_le hpos_Ioc (setLIntegral_le_lintegral _ _)
  refine ⟨K, U, hK, hρK, fun x => hU_eq x, fun _ => rfl, hU_meas, hU_cont, hU_pos, ⟨C, hU_bound⟩⟩

/-- Step for [kallenberg2021], Theorem 26.20 (ii), transient case: uniform transience implies escape
to infinity in probability under every initial distribution. -/
private lemma tendstoInfinityInProbability_of_isUniformlyTransient
    (hP : IsConservativeFellerFamily κ P) (hρ : HasContinuousPositiveDensity κ ρ)
    (hUT : IsUniformlyTransient P) (μ : Measure S) [IsProbabilityMeasure μ] :
    TendstoInfinityInProbability (fun t (ω : CadlagPath S) ↦ ω.1 t) (μ.bind P) := by
  have hS : Nonempty S := nonempty_of_isProbabilityMeasure μ
  obtain ⟨K, V, hK, hρK, hVeq, hVrate, hVmeas, hVcont, hVpos, ⟨C, hVC⟩⟩ :=
    exists_occupation_potential hP hρ hUT hS
  let f : S → ℝ≥0∞ := K.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hf_meas : Measurable f := measurable_const.indicator hKmeas
  let X : ℝ≥0 → CadlagPath S → S := fun t ω => ω.1 t
  let G : CadlagPath S → ℝ≥0∞ := fun ω => ∫⁻ t, f (ω.1 t) ∂lebesgueNNReal
  have hMarkov : IsMarkovFamily X (Filtration.pathRightCont IsCadlag) CadlagPath.shift P :=
    (isMarkovFamily_of_isConservativeFellerFamily hP).1
  have hGmeas : Measurable G := by
    have hpair : Measurable fun p : ℝ≥0 × CadlagPath S => f (p.2.1 p.1) :=
      hf_meas.comp measurable_eval_and_shift_cadlagPath.1
    simpa only [G] using hpair.lintegral_prod_left' (μ := lebesgueNNReal)
  have hVeq_G (x : S) : V x = ∫⁻ ω, G ω ∂P x := by
    simpa only [G, f] using hVeq x
  have hG_int_fin : ∫⁻ ω, G ω ∂(μ.bind P) ≠ ∞ := by
    rw [Measure.lintegral_bind P.aemeasurable hGmeas.aemeasurable]
    have hle : ∫⁻ x, (∫⁻ ω, G ω ∂P x) ∂μ ≤ (C : ℝ≥0∞) := by
      calc
        ∫⁻ x, (∫⁻ ω, G ω ∂P x) ∂μ = ∫⁻ x, V x ∂μ := by
          refine lintegral_congr fun x => ?_
          exact (hVeq_G x).symm
        _ ≤ ∫⁻ x, (C : ℝ≥0∞) ∂μ := lintegral_mono fun x => hVC x
        _ = (C : ℝ≥0∞) := by simp
    exact ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  have hG_shift (t : ℝ≥0) (ω : CadlagPath S) :
      G (CadlagPath.shift t ω) = ∫⁻ u in Set.Ici t, f (ω.1 u) ∂lebesgueNNReal := by
    have hpath : Measurable fun u : ℝ≥0 => ω.1 u := measurable_cadlagPath_apply ω
    have hF : Measurable fun u : ℝ≥0 => f (ω.1 u) := hf_meas.comp hpath
    have h1 : G (CadlagPath.shift t ω) = ∫⁻ r, f (ω.1 (r + t)) ∂lebesgueNNReal := by
      change ∫⁻ r, f ((CadlagPath.shift t ω).1 r) ∂lebesgueNNReal = _
      rfl
    rw [h1]
    exact lintegral_lebesgueNNReal_add_right hF t
  have hV_shift (t : ℝ≥0) :
      ∫⁻ ω, V (ω.1 t) ∂(μ.bind P) =
        ∫⁻ ω, ∫⁻ u in Set.Ici t, f (ω.1 u) ∂lebesgueNNReal ∂(μ.bind P) := by
    calc
      ∫⁻ ω, V (ω.1 t) ∂(μ.bind P)
          = ∫⁻ ω, ∫⁻ ω', G ω' ∂P (X t ω) ∂(μ.bind P) := by
              refine lintegral_congr fun ω => ?_
              exact hVeq_G (X t ω)
      _ = ∫⁻ ω, (1 : ℝ≥0∞) * ∫⁻ ω', G ω' ∂P (X t ω) ∂(μ.bind P) := by simp
      _ = ∫⁻ ω, (1 : ℝ≥0∞) * G (CadlagPath.shift t ω) ∂(μ.bind P) :=
              (lintegral_mul_comp_shift_bind hMarkov t measurable_const hGmeas μ).symm
      _ = ∫⁻ ω, G (CadlagPath.shift t ω) ∂(μ.bind P) := by simp
      _ = ∫⁻ ω, ∫⁻ u in Set.Ici t, f (ω.1 u) ∂lebesgueNNReal ∂(μ.bind P) := by
              refine lintegral_congr fun ω => ?_
              exact hG_shift t ω
  let H : ℝ≥0 → CadlagPath S → ℝ≥0∞ := fun t ω => ∫⁻ u in Set.Ici t, f (ω.1 u) ∂lebesgueNNReal
  have hHmeas (t : ℝ≥0) : Measurable (H t) := by
    have hsetIci : MeasurableSet {p : ℝ≥0 × CadlagPath S | p.1 ∈ Set.Ici t} :=
      (measurableSet_Ici (a := t)).preimage measurable_fst
    have hpair : Measurable fun p : ℝ≥0 × CadlagPath S =>
        ({p : ℝ≥0 × CadlagPath S | p.1 ∈ Set.Ici t}).indicator (fun p => f (p.2.1 p.1)) p :=
      (hf_meas.comp measurable_eval_and_shift_cadlagPath.1).indicator hsetIci
    have h := hpair.lintegral_prod_left' (μ := lebesgueNNReal)
    have hfun : (fun ω : CadlagPath S => ∫⁻ x : ℝ≥0,
        ({p : ℝ≥0 × CadlagPath S | p.1 ∈ Set.Ici t}).indicator (fun p => f (p.2.1 p.1)) (x, ω)
        ∂lebesgueNNReal) = H t := by
      funext ω
      simp only [H]
      have h1 : (fun x : ℝ≥0 =>
          ({p : ℝ≥0 × CadlagPath S | p.1 ∈ Set.Ici t}).indicator (fun p => f (p.2.1 p.1)) (x, ω)) =
          (Set.Ici t).indicator (fun x : ℝ≥0 => f (ω.1 x)) := by
        funext x
        by_cases hx : t ≤ x <;> simp [hx, Set.mem_Ici]
      rw [h1, lintegral_indicator measurableSet_Ici]
    rw [hfun] at h
    exact h
  have hH_lim : ∀ᵐ ω ∂(μ.bind P), Tendsto (fun t : ℝ≥0 => H t ω) atTop (𝓝 0) := by
    have hfin_ae : ∀ᵐ ω ∂(μ.bind P), G ω ≠ ∞ :=
      (ae_lt_top hGmeas hG_int_fin).mono fun ω hω => hω.ne
    filter_upwards [hfin_ae] with ω hGfin
    have hpath : Measurable fun u : ℝ≥0 => ω.1 u := measurable_cadlagPath_apply ω
    have hfω : Measurable fun u : ℝ≥0 => f (ω.1 u) := hf_meas.comp hpath
    let ν : Measure ℝ≥0 := lebesgueNNReal.withDensity (fun u => f (ω.1 u))
    have hν_fin : ν Set.univ ≠ ∞ := by
      rw [withDensity_apply _ MeasurableSet.univ]
      simpa only [Measure.restrict_univ, G] using hGfin
    have hanti : Antitone (fun t : ℝ≥0 => Set.Ici t) := fun a b hab => Set.Ici_subset_Ici.mpr hab
    have hinter : (⋂ t : ℝ≥0, Set.Ici t) = ∅ := by
      ext u
      simp only [Set.mem_iInter, Set.mem_Ici, Set.mem_empty_iff_false, iff_false]
      intro h
      exact not_le_of_gt (lt_add_one u) (h (u + 1))
    have hlim_measure : Tendsto (fun t : ℝ≥0 => ν (Set.Ici t)) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := ν) (s := fun t : ℝ≥0 => Set.Ici t)
        (fun t => measurableSet_Ici.nullMeasurableSet) hanti
        ⟨1, measure_ne_top_of_subset (Set.subset_univ _) hν_fin⟩
      have h' : Tendsto (fun t : ℝ≥0 => ν (Set.Ici t)) atTop
          (𝓝 (ν (⋂ t : ℝ≥0, Set.Ici t))) := h
      rwa [hinter, measure_empty] at h'
    refine hlim_measure.congr fun t => ?_
    rw [withDensity_apply _ measurableSet_Ici]
  have hH_bounded : ∀ᶠ t : ℝ≥0 in atTop, ∀ᵐ ω ∂(μ.bind P), H t ω ≤ G ω :=
    Eventually.of_forall fun t => Eventually.of_forall fun ω => setLIntegral_le_lintegral _ _
  have hH_meas_ev : ∀ᶠ t : ℝ≥0 in atTop, Measurable (H t) :=
    Eventually.of_forall hHmeas
  have hH_int_tendsto : Tendsto (fun t : ℝ≥0 => ∫⁻ ω, H t ω ∂(μ.bind P)) atTop (𝓝 0) := by
    have h := tendsto_lintegral_filter_of_dominated_convergence (μ := μ.bind P) (l := atTop)
      (F := H) (f := fun _ => (0 : ℝ≥0∞)) G hH_meas_ev hH_bounded hG_int_fin hH_lim
    simpa using h
  have hEV_tendsto : Tendsto (fun t : ℝ≥0 => ∫⁻ ω, V (ω.1 t) ∂(μ.bind P)) atTop (𝓝 0) := by
    have hfun : (fun t : ℝ≥0 => ∫⁻ ω, V (ω.1 t) ∂(μ.bind P)) =
        (fun t : ℝ≥0 => ∫⁻ ω, H t ω ∂(μ.bind P)) := by
      funext t
      exact hV_shift t
    rw [hfun]
    exact hH_int_tendsto
  intro L hL
  by_cases hLne : L.Nonempty
  · obtain ⟨x₀, hx₀L, hmin⟩ := hL.exists_isMinOn hLne hVcont.continuousOn
    have hvpos : 0 < V x₀ := hVpos x₀
    have hv_fin : V x₀ ≠ ∞ := by
      exact ne_top_of_le_ne_top ENNReal.coe_ne_top (hVC x₀)
    have hle_measure (t : ℝ≥0) : (μ.bind P) {ω : CadlagPath S | ω.1 t ∈ L} ≤
        (V x₀)⁻¹ * ∫⁻ ω, V (ω.1 t) ∂(μ.bind P) := by
      have hLmeas : MeasurableSet L := hL.isClosed.measurableSet
      have heval : Measurable fun ω : CadlagPath S => ω.1 t :=
        (measurable_pi_apply t).comp measurable_subtype_coe
      have hset : MeasurableSet {ω : CadlagPath S | ω.1 t ∈ L} := heval hLmeas
      have hpoint (ω : CadlagPath S) :
          V x₀ * ((({ω : CadlagPath S | ω.1 t ∈ L}).indicator (1 : CadlagPath S → ℝ≥0∞)) ω) ≤ V (ω.1 t) := by
        by_cases hω : ω.1 t ∈ L
        · have hω' : ω ∈ {ω : CadlagPath S | ω.1 t ∈ L} := by simpa using hω
          rw [Set.indicator_of_mem hω', Pi.one_apply, mul_one]
          exact hmin hω
        · have hω' : ω ∉ {ω : CadlagPath S | ω.1 t ∈ L} := by simpa using hω
          rw [Set.indicator_of_notMem hω']
          simp
      have hintegral_le : V x₀ * (μ.bind P) {ω : CadlagPath S | ω.1 t ∈ L} ≤
          ∫⁻ ω, V (ω.1 t) ∂(μ.bind P) := by
        have hind : ∫⁻ ω, ((({ω : CadlagPath S | ω.1 t ∈ L}).indicator (1 : CadlagPath S → ℝ≥0∞)) ω) ∂(μ.bind P)
            = (μ.bind P) {ω : CadlagPath S | ω.1 t ∈ L} := lintegral_indicator_one hset
        calc
          V x₀ * (μ.bind P) {ω : CadlagPath S | ω.1 t ∈ L}
              = V x₀ * ∫⁻ ω, ((({ω : CadlagPath S | ω.1 t ∈ L}).indicator (1 : CadlagPath S → ℝ≥0∞)) ω) ∂(μ.bind P) := by
                  rw [hind]
          _ = ∫⁻ ω, V x₀ * ((({ω : CadlagPath S | ω.1 t ∈ L}).indicator (1 : CadlagPath S → ℝ≥0∞)) ω) ∂(μ.bind P) :=
                  (lintegral_const_mul (V x₀) (measurable_const.indicator hset)).symm
          _ ≤ ∫⁻ ω, V (ω.1 t) ∂(μ.bind P) := lintegral_mono hpoint
      calc
        (μ.bind P) {ω : CadlagPath S | ω.1 t ∈ L}
            = (V x₀)⁻¹ * (V x₀ * (μ.bind P) {ω : CadlagPath S | ω.1 t ∈ L}) := by
                rw [← mul_assoc, ENNReal.inv_mul_cancel hvpos.ne' hv_fin, one_mul]
        _ ≤ (V x₀)⁻¹ * ∫⁻ ω, V (ω.1 t) ∂(μ.bind P) :=
                mul_le_mul_of_nonneg_left hintegral_le (zero_le : (0 : ℝ≥0∞) ≤ (V x₀)⁻¹)
    have hupper : Tendsto (fun t : ℝ≥0 =>
        (V x₀)⁻¹ * ∫⁻ ω, V (ω.1 t) ∂(μ.bind P)) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul hEV_tendsto
        (Or.inr (ENNReal.inv_ne_top.mpr hvpos.ne'))
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) hle_measure
  · have hLempty : L = ∅ := Set.not_nonempty_iff_eq_empty.mp hLne
    rw [hLempty]
    simp

/-- Step for [kallenberg2021], Theorem 26.20 (ii), null-recurrent case: a null-recurrent regular
Feller process escapes to infinity in probability under every initial distribution. -/
private lemma tendstoInfinityInProbability_of_isNullRecurrent
    (hP : IsConservativeFellerFamily κ P)
    (hNR : IsNullRecurrent κ P ρ) (μ : Measure S) [IsProbabilityMeasure μ] :
    TendstoInfinityInProbability (fun t (ω : CadlagPath S) ↦ ω.1 t) (μ.bind P) := by
  have hHR : IsHarrisRecurrent κ P ρ := hNR.isHarrisRecurrent
  obtain ⟨lam, hlam_loc, hlam_inv, hlam_ac, hρ_ac_lam, hlam_unique⟩ :=
    exists_invariant_of_isHarrisRecurrent hHR
  have hlam_univ_top : lam Set.univ = ∞ := by
    by_contra hfin
    have hfin_lt : lam Set.univ < ∞ := lt_top_iff_ne_top.mpr hfin
    have hposRec : IsPositiveRecurrent κ P ρ :=
      ⟨hHR, lam, ⟨hfin_lt⟩, hlam_ac, hρ_ac_lam, hlam_inv⟩
    exact hNR.not_isPositiveRecurrent hposRec
  have hStrong : IsStronglyErgodic CadlagPath.shift P :=
    (isStronglyErgodic_of_isHarrisRecurrent hHR).1
  have hMarkov : IsMarkovFamily (fun t (ω : CadlagPath S) => ω.1 t)
      (Filtration.pathRightCont IsCadlag) CadlagPath.shift P :=
    (isMarkovFamily_of_isConservativeFellerFamily hP).1
  have hPM : IsMarkovKernel P := hMarkov.isMarkovKernel
  have hProbBind : IsProbabilityMeasure (μ.bind P) :=
    isProbabilityMeasure_bind P.aemeasurable (Eventually.of_forall fun x => hPM.isProbabilityMeasure x)
  have hκeq : ∀ t, κ t = P.map (fun (ω : CadlagPath S) => ω.1 t) :=
    (isMarkovFamily_of_isConservativeFellerFamily hP).2
  intro K hK
  by_contra hnot
  let a : ℝ≥0 → ℝ≥0∞ := fun t => (μ.bind P) {ω : CadlagPath S | ω.1 t ∈ K}
  change ¬ Tendsto a atTop (𝓝 0) at hnot
  have hfreq_pos : ∃ ε : ℝ≥0∞, 0 < ε ∧ ∃ᶠ t in atTop, ε ≤ a t := by
    by_contra hzero
    push Not at hzero
    apply hnot
    rw [tendsto_order]
    refine ⟨fun b hb => (not_lt_of_ge zero_le hb).elim, fun b hb => ?_⟩
    filter_upwards [hzero b hb] with t ht
    exact ht
  obtain ⟨ε, hεpos, hfreqε⟩ := hfreq_pos
  let δ : ℝ≥0∞ := min (ε / 2) 1
  have hδpos : 0 < δ := lt_min (ENNReal.half_pos hεpos.ne') zero_lt_one
  have hδle1 : δ ≤ 1 := min_le_right _ _
  have hδ_fin : δ ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hδle1
  have htwoδ_le_eps : 2 * δ ≤ ε := by
    calc
      2 * δ ≤ 2 * (ε / 2) := by
        gcongr
        exact min_le_left _ _
      _ = ε := ENNReal.mul_div_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have hfreq : ∃ᶠ t in atTop, 2 * δ ≤ a t := hfreqε.mono fun t ht => htwoδ_le_eps.trans ht
  obtain ⟨tseq, htseq_tendsto, htseq_ge⟩ := Filter.exists_seq_forall_of_frequently hfreq
  let B : ℕ → Set S := fun n => {x : S | δ ≤ κ (tseq n) x K}
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hBmeas (n : ℕ) : MeasurableSet (B n) := by
    have hmeas : Measurable fun x : S => κ (tseq n) x K :=
      (measurable_uncurry_of_isFellerTransitionSemigroup hP.isFellerTransitionSemigroup hKmeas).comp
        (measurable_const.prodMk measurable_id)
    exact measurableSet_le measurable_const hmeas
  have hmem_B (x : S) : ∀ᶠ n : ℕ in atTop, x ∈ B n := by
    have hstrong_x := hStrong (Measure.dirac x) μ
    rw [Measure.dirac_bind (Kernel.measurable P) x] at hstrong_x
    let ed : ℝ≥0 → ℝ≥0∞ := fun t =>
      etvDist ((μ.bind P).map (CadlagPath.shift t)) ((P x).map (CadlagPath.shift t))
    have hstrong_symm : Tendsto ed atTop (𝓝 0) := hstrong_x.congr fun t => etvDist_comm _ _
    let A0 : Set (CadlagPath S) := {η : CadlagPath S | η.1 0 ∈ K}
    have hA0meas : MeasurableSet A0 := by
      have heval0 : Measurable fun η : CadlagPath S => η.1 0 :=
        (measurable_pi_apply (0 : ℝ≥0)).comp measurable_subtype_coe
      exact heval0 hKmeas
    have hQ (t : ℝ≥0) : ((μ.bind P).map (CadlagPath.shift t)) A0 = a t := by
      rw [Measure.map_apply (hMarkov.measurable_shift t) hA0meas]
      congr 1
      ext ω
      simp [A0, CadlagPath.shift, shiftPath]
    have hR (t : ℝ≥0) : ((P x).map (CadlagPath.shift t)) A0 = κ t x K := by
      rw [Measure.map_apply (hMarkov.measurable_shift t) hA0meas]
      have hpre : CadlagPath.shift t ⁻¹' A0 = {ω : CadlagPath S | ω.1 t ∈ K} := by
        ext ω
        simp [A0, CadlagPath.shift, shiftPath]
      rw [hpre]
      let e : CadlagPath S → S := fun ω => ω.1 t
      have heval : Measurable e := (measurable_pi_apply t).comp measurable_subtype_coe
      rw [hκeq t, Kernel.map_apply P heval x, Measure.map_apply heval hKmeas]
      rfl
    have hle_t (t : ℝ≥0) : a t ≤ κ t x K + ed t := by
      have h := Kallenberg.Internal.Measure.apply_le_add_etvDist
        (μ := (μ.bind P).map (CadlagPath.shift t)) (ν := (P x).map (CadlagPath.shift t)) hA0meas
      simpa only [hQ t, hR t, ed] using h
    have hlt_t : ∀ᶠ t : ℝ≥0 in atTop, ed t < δ :=
      hstrong_symm.eventually (Iio_mem_nhds hδpos)
    have hlt_seq : ∀ᶠ n : ℕ in atTop, ed (tseq n) < δ :=
      htseq_tendsto.eventually hlt_t
    filter_upwards [hlt_seq] with n hn
    have hle := hle_t (tseq n)
    have hmarkov_t : IsMarkovKernel (κ (tseq n)) :=
      hP.isFellerTransitionSemigroup.isTransitionSemigroup.isMarkovKernel (tseq n)
    have hκ_fin : κ (tseq n) x K ≠ ∞ := by
      have hle1 : κ (tseq n) x K ≤ 1 := by
        calc
          κ (tseq n) x K ≤ κ (tseq n) x Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := by rw [measure_univ]
      exact ne_top_of_le_ne_top ENNReal.one_ne_top hle1
    have h2 : δ + δ ≤ κ (tseq n) x K + ed (tseq n) := by
      have hge : 2 * δ ≤ a (tseq n) := htseq_ge n
      simpa [two_mul] using hge.trans hle
    have h3 : κ (tseq n) x K + ed (tseq n) < κ (tseq n) x K + δ :=
      ENNReal.add_lt_add_left hκ_fin hn
    have h4 : δ + δ < κ (tseq n) x K + δ := lt_of_le_of_lt h2 h3
    have h5 : δ < κ (tseq n) x K := (ENNReal.add_lt_add_iff_right hδ_fin).mp h4
    exact le_of_lt h5
  let fB : ℕ → S → ℝ≥0∞ := fun n => (B n).indicator (1 : S → ℝ≥0∞)
  have hfBmeas (n : ℕ) : Measurable (fB n) := measurable_const.indicator (hBmeas n)
  have hliminf_one (x : S) : liminf (fun n : ℕ => fB n x) atTop = 1 := by
    have hconst : (fun n : ℕ => fB n x) =ᶠ[atTop] fun _ => (1 : ℝ≥0∞) := by
      filter_upwards [hmem_B x] with n hn
      exact Set.indicator_of_mem hn 1
    have htend : Tendsto (fun n : ℕ => fB n x) atTop (𝓝 (1 : ℝ≥0∞)) :=
      (tendsto_congr' hconst).mpr (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ≥0∞)) atTop (𝓝 1))
    exact htend.liminf_eq
  have hFatou := lintegral_liminf_le (μ := lam) (u := atTop) (f := fun n : ℕ => fB n) hfBmeas
  have hleft : ∫⁻ x, liminf (fun n : ℕ => fB n x) atTop ∂lam = lam Set.univ := by
    calc
      ∫⁻ x, liminf (fun n : ℕ => fB n x) atTop ∂lam = ∫⁻ x, (1 : ℝ≥0∞) ∂lam := by
        refine lintegral_congr fun x => ?_
        exact hliminf_one x
      _ = lam Set.univ := by simp
  have hind (n : ℕ) : ∫⁻ x, fB n x ∂lam = lam (B n) := by
    simpa only [fB] using lintegral_indicator_one (hBmeas n)
  have hlamK_ne_top : lam K ≠ ∞ := by
    have hlt : lam K < ∞ := hK.measure_lt_top_of_nhdsWithin (fun x _ => Measure.finiteAt_nhdsWithin lam x K)
    exact hlt.ne
  have hMarkov_le (n : ℕ) : lam (B n) ≤ lam K / δ := by
    have hmeas : Measurable fun x : S => κ (tseq n) x K :=
      (measurable_uncurry_of_isFellerTransitionSemigroup hP.isFellerTransitionSemigroup hKmeas).comp
        (measurable_const.prodMk measurable_id)
    have hmark := mul_meas_ge_le_lintegral (μ := lam) hmeas δ
    have hB_eq : {x : S | δ ≤ κ (tseq n) x K} = B n := rfl
    have hInv : ∫⁻ x, κ (tseq n) x K ∂lam = lam K := by
      have h := (invariant_iff_lintegral_transitionOpENNReal.mp (hlam_inv (tseq n)))
        (K.indicator (1 : S → ℝ≥0∞)) (measurable_const.indicator hKmeas)
      have htrans (x : S) :
          (κ (tseq n)).transitionOpENNReal (K.indicator (1 : S → ℝ≥0∞)) x = κ (tseq n) x K := by
        rw [Kernel.transitionOpENNReal, lintegral_indicator_one hKmeas]
      simp_rw [htrans] at h
      simpa only [lintegral_indicator_one hKmeas] using h
    have hMarkov_ineq : δ * lam (B n) ≤ lam K := by
      simpa only [hB_eq, hInv] using hmark
    exact (ENNReal.le_div_iff_mul_le (Or.inl hδpos.ne') (Or.inr hlamK_ne_top)).2 (by
      simpa only [mul_comm] using hMarkov_ineq)
  have hupper : liminf (fun n : ℕ => lam (B n)) atTop ≤ lam K / δ :=
    liminf_le_of_frequently_le' (Frequently.of_forall hMarkov_le)
  have hle_fin : lam Set.univ ≤ lam K / δ := by
    calc
      lam Set.univ = ∫⁻ x, liminf (fun n : ℕ => fB n x) atTop ∂lam := hleft.symm
      _ ≤ liminf (fun n : ℕ => ∫⁻ x, fB n x ∂lam) atTop := hFatou
      _ = liminf (fun n : ℕ => lam (B n)) atTop := by
            simp only [hind]
      _ ≤ lam K / δ := hupper
  have htop_le : (∞ : ℝ≥0∞) ≤ lam K / δ := by
    rwa [hlam_univ_top] at hle_fin
  exact (not_le_of_gt (ENNReal.div_lt_top hlamK_ne_top hδpos.ne')) htop_le

/-- [kallenberg2021], Theorem 26.20 (ii): if the regular Feller process is null-recurrent or
transient, then `X_t → ∞` in probability under `P_μ`, for every initial distribution `μ`.
"Transient" means uniformly transient, the only other case by Theorem 26.17. -/
theorem tendstoInfinityInProbability_of_isNullRecurrent_or_isUniformlyTransient (hP : IsConservativeFellerFamily κ P)
    (hρ : HasContinuousPositiveDensity κ ρ) (h : IsNullRecurrent κ P ρ ∨ IsUniformlyTransient P) (μ : Measure S) [IsProbabilityMeasure μ] :
    TendstoInfinityInProbability (fun t (ω : CadlagPath S) ↦ ω.1 t) (μ.bind P) := by
  rcases h with hNR | hUT
  · exact tendstoInfinityInProbability_of_isNullRecurrent hP hNR μ
  · exact tendstoInfinityInProbability_of_isUniformlyTransient hP hρ hUT μ

end Kallenberg.Internal.ErgodicTheory
