/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.InvariantSigmaFields
public import Kallenberg.Internal.Renewal.FutureMeasures
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Kallenberg.Internal.VagueConvergence.MeasureVersion
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Kernel.Composition.MapComap

/-! # Auxiliary results: Shifts of measures on the half-line, their flow, and the sample intensity

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ShiftInvariance`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

namespace Kallenberg.Internal.ErgodicTheory

local instance sigmaFinite_lebesgueNNReal_halfLineShift : SigmaFinite lebesgueNNReal :=
  Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- The map `x ↦ x + t` on `[0, ∞)` is a measurable embedding. -/
private lemma measurableEmbedding_nnreal_add_const (t : ℝ≥0) :
    MeasurableEmbedding (fun x : ℝ≥0 ↦ x + t) := by
  refine ⟨fun x y hxy ↦ add_right_cancel hxy, measurable_id.add_const t, fun s hs ↦ ?_⟩
  have himg : (fun x : ℝ≥0 ↦ x + t) '' s =
      (fun y : ℝ≥0 ↦ y - t) ⁻¹' s ∩ Set.Ici t := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simpa [add_tsub_cancel_right] using hx, by simp⟩
    · rintro ⟨hy, hyt⟩
      refine ⟨y - t, hy, ?_⟩
      exact tsub_add_cancel_of_le hyt
  rw [himg]
  exact (measurable_id.sub measurable_const hs).inter measurableSet_Ici

/-- The value of a half-line shift at a measurable set: `(θ_t μ) B = μ ((· + t) '' B)`. -/
theorem halfLineShift_apply (t : ℝ≥0) (μ : Measure ℝ≥0) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    μ.halfLineShift t B = μ ((fun x : ℝ≥0 ↦ x + t) '' B) :=
  Measure.comap_apply _ (measurableEmbedding_nnreal_add_const t).injective
    (fun _ hs ↦ (measurableEmbedding_nnreal_add_const t).measurableSet_image.mpr hs) μ hB

/-- For each fixed `t`, the shift `μ ↦ θ_t μ` on measures on `[0, ∞)` is measurable. -/
theorem measurable_halfLineShift (t : ℝ≥0) :
    Measurable fun μ : Measure ℝ≥0 ↦ μ.halfLineShift t := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  simp_rw [halfLineShift_apply t _ hB]
  exact Measure.measurable_coe ((measurableEmbedding_nnreal_add_const t).measurableSet_image.mpr hB)

/-- Check of `Measure.halfLineShift`: it is the existing `Measure.futureFrom`, for measures carried
by `[0, ∞)`. -/
theorem futureFrom_map_coe (μ : Measure ℝ≥0) (t : ℝ≥0) :
    (μ.map ((↑) : ℝ≥0 → ℝ)).futureFrom t = μ.halfLineShift t := by
  ext B hB
  have hmeas : MeasurableSet ((fun x : ℝ≥0 ↦ (x : ℝ) + (t : ℝ)) '' B) :=
    (Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_add_const (t : ℝ)).measurableSet_image.mpr hB
  rw [Kallenberg.Internal.Renewal.futureFrom_apply_eq_image, Measure.map_apply measurable_coe_nnreal_real hmeas,
    halfLineShift_apply t μ hB]
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, hx, ?_⟩
    exact NNReal.coe_injective (by simpa [NNReal.coe_add] using hxy)
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    simp

/-- The zero shift leaves measures on `[0, ∞)` unchanged. -/
theorem halfLineShift_zero (μ : Measure ℝ≥0) : μ.halfLineShift 0 = μ := by
  unfold Measure.halfLineShift
  have h : (fun x : ℝ≥0 ↦ x + 0) = id := by
    funext x
    simp
  rw [h]
  exact Measure.comap_id μ

/-- Check of `Measure.halfLineShift`: a random measure on `[0, ∞)` is stationary, in the sense of
Chapter 12, iff `θ_t ξ` has the law of `ξ` for every `t ≥ 0`. -/
theorem isStationaryOnHalfLine_map_coe_iff_identDistrib_halfLineShift {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : Ω → Measure ℝ≥0} :
    IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P ↔
      ∀ t, IdentDistrib (fun ω ↦ (ξ ω).halfLineShift t) ξ P P := by
  constructor
  · intro hst t
    have h := hst t
    have hfun₁ : (fun ω ↦ ((ξ ω).map ((↑) : ℝ≥0 → ℝ)).futureFrom t) =
        fun ω ↦ (ξ ω).halfLineShift t := by
      funext ω
      exact futureFrom_map_coe (ξ ω) t
    have hfun₀ : (fun ω ↦ ((ξ ω).map ((↑) : ℝ≥0 → ℝ)).futureFrom 0) = ξ := by
      funext ω
      simpa using (futureFrom_map_coe (ξ ω) 0).trans (halfLineShift_zero (ξ ω))
    rw [hfun₁, hfun₀] at h
    exact h
  · intro h t
    have h' := h t
    have hfun₁ : (fun ω ↦ ((ξ ω).map ((↑) : ℝ≥0 → ℝ)).futureFrom t) =
        fun ω ↦ (ξ ω).halfLineShift t := by
      funext ω
      exact futureFrom_map_coe (ξ ω) t
    have hfun₀ : (fun ω ↦ ((ξ ω).map ((↑) : ℝ≥0 → ℝ)).futureFrom 0) = ξ := by
      funext ω
      simpa using (futureFrom_map_coe (ξ ω) 0).trans (halfLineShift_zero (ξ ω))
    rw [hfun₁, hfun₀]
    exact h'

/-- The image of a measurable subset of `[0, ∞)` under the coercion to `ℝ` is measurable. -/
private lemma measurableSet_image_coe_nnreal {B : Set ℝ≥0} (hB : MeasurableSet B) :
    MeasurableSet (((↑) : ℝ≥0 → ℝ) '' B) :=
  Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_real.measurableSet_image.mpr hB

/-- The image of `[0, 1] ⊆ [0, ∞)` under the coercion to `ℝ` is `[0, 1]`. -/
private lemma image_coe_Icc_zero_one :
    ((↑) : ℝ≥0 → ℝ) '' (Set.Icc (0 : ℝ≥0) 1) = Set.Icc (0 : ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨NNReal.coe_nonneg y, NNReal.coe_le_coe.mpr hy.2⟩
  · rintro ⟨hx0, hx1⟩
    refine ⟨⟨x, hx0⟩, ⟨hx0, ?_⟩, rfl⟩
    exact_mod_cast hx1

/-- A half-line shift seen on `ℝ`, with a measurable set on `[0, ∞)`. -/
private lemma halfLineShift_apply_eq_map_coe_image (μ : Measure ℝ≥0) (t : ℝ≥0)
    (B : Set ℝ≥0) :
    μ.halfLineShift t B =
      (μ.map ((↑) : ℝ≥0 → ℝ)) ((fun x : ℝ ↦ x + (t : ℝ)) '' ((↑) '' B)) := by
  rw [← futureFrom_map_coe μ t, Kallenberg.Internal.Renewal.futureFrom_apply_eq_image]
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨(x : ℝ), ⟨x, hx, rfl⟩, ?_⟩
    simp
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, by simp⟩

/-- The measure of the translate of a measurable set in `ℝ` as an integral of an indicator. -/
private lemma measure_image_add_eq_lintegral_indicator (ν : Measure ℝ) {B : Set ℝ}
    (hB : MeasurableSet B) (c : ℝ) :
    ν ((fun x : ℝ ↦ x + c) '' B) =
      ∫⁻ x, B.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (x - c) ∂ν := by
  have hBimg : MeasurableSet ((fun x : ℝ ↦ x + c) '' B) := by
    simpa only [Homeomorph.coe_addRight] using
      ((Homeomorph.addRight c).measurableEmbedding.measurableSet_image).mpr hB
  rw [← setLIntegral_one (μ := ν), ← lintegral_indicator hBimg]
  refine lintegral_congr fun x ↦ ?_
  have hiff : x ∈ (fun y : ℝ ↦ y + c) '' B ↔ x - c ∈ B := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨x - c, hx, by ring⟩
  by_cases h : x - c ∈ B
  · have hx : x ∈ (fun y : ℝ ↦ y + c) '' B := hiff.mpr h
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem h]
  · have hx : x ∉ (fun y : ℝ ↦ y + c) '' B := fun hx ↦ h (hiff.mp hx)
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem h]

/-- For a measure on `[0, ∞)`, integrating the shift by `t ∈ [0, 1]` of `B` equals integrating
the shift by `y ∈ B` of `[0, 1]`. -/
private lemma lintegral_Icc_halfLineShift_apply_eq (μ : Measure ℝ≥0) [SigmaFinite μ]
    {B : Set ℝ≥0} (hB : MeasurableSet B) :
    (∫⁻ t in Set.Icc (0 : ℝ≥0) 1, μ.halfLineShift t B ∂lebesgueNNReal) =
      ∫⁻ y in B, μ.halfLineShift y (Set.Icc (0 : ℝ≥0) 1) ∂lebesgueNNReal := by
  let ν : Measure ℝ := μ.map ((↑) : ℝ≥0 → ℝ)
  let Bℝ : Set ℝ := ((↑) : ℝ≥0 → ℝ) '' B
  let Iℝ : Set ℝ := Set.Icc (0 : ℝ) 1
  have hBℝ : MeasurableSet Bℝ := measurableSet_image_coe_nnreal hB
  have hIℝ : MeasurableSet Iℝ := measurableSet_Icc
  have hBℝ_subset : Bℝ ⊆ Set.Ici (0 : ℝ) := by
    rintro x ⟨y, -, rfl⟩
    exact y.coe_nonneg
  have hcoeI : ((↑) : ℝ≥0 → ℝ) '' (Set.Icc (0 : ℝ≥0) 1) = Iℝ := image_coe_Icc_zero_one
  have hμt (t : ℝ≥0) : μ.halfLineShift t B = ν ((fun x : ℝ ↦ x + (t : ℝ)) '' Bℝ) :=
    halfLineShift_apply_eq_map_coe_image μ t B
  have hμI (y : ℝ≥0) :
      μ.halfLineShift y (Set.Icc (0 : ℝ≥0) 1) = ν ((fun x : ℝ ↦ x + (y : ℝ)) '' Iℝ) := by
    rw [halfLineShift_apply_eq_map_coe_image μ y (Set.Icc (0 : ℝ≥0) 1), hcoeI]
  have hσL : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hL1 : (∫⁻ t in Set.Icc (0 : ℝ≥0) 1, μ.halfLineShift t B ∂lebesgueNNReal) =
      ∫⁻ t in Set.Ioc (0 : ℝ≥0) 1, μ.halfLineShift t B ∂lebesgueNNReal :=
    setLIntegral_congr (Ioc_ae_eq_Icc' (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)).symm
  have hL2 : (∫⁻ t in Set.Ioc (0 : ℝ≥0) 1, μ.halfLineShift t B ∂lebesgueNNReal) =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, ν ((fun x : ℝ ↦ x + t) '' Bℝ) ∂volume := by
    have hEq : (∫⁻ t in Set.Ioc (0 : ℝ≥0) 1,
          ν ((fun x : ℝ ↦ x + (t : ℝ)) '' Bℝ) ∂lebesgueNNReal) =
        ∫⁻ t in Set.Ioc (0 : ℝ) 1, ν ((fun x : ℝ ↦ x + t) '' Bℝ) ∂volume := by
      simpa using Kallenberg.Internal.BrownianCalculus.lintegral_Ioc_lebesgueNNReal_eq
        (F := fun t : ℝ ↦ ν ((fun x : ℝ ↦ x + t) '' Bℝ)) (a := 0) (b := 1)
    rw [← hEq]
    refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    exact hμt t
  have hL3 : (∫⁻ t in Set.Ioc (0 : ℝ) 1, ν ((fun x : ℝ ↦ x + t) '' Bℝ) ∂volume) =
      ∫⁻ t in Set.Ioc (0 : ℝ) 1,
        ∫⁻ x, Bℝ.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (x - t) ∂ν ∂volume := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    exact measure_image_add_eq_lintegral_indicator ν hBℝ t
  have hL4 : (∫⁻ t in Set.Ioc (0 : ℝ) 1,
        ∫⁻ x, Bℝ.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (x - t) ∂ν ∂volume) =
      ∫⁻ x, ∫⁻ t in Set.Ioc (0 : ℝ) 1,
        Bℝ.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (x - t) ∂volume ∂ν := by
    have hmeas : Measurable (Function.uncurry fun (t x : ℝ) ↦
        Bℝ.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (x - t)) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 ∈ Bℝ} :=
        hBℝ.preimage (measurable_snd.sub measurable_fst)
      exact measurable_const.indicator hset
    exact lintegral_lintegral_swap hmeas.aemeasurable
  have hR1 : (∫⁻ y in B, μ.halfLineShift y (Set.Icc (0 : ℝ≥0) 1) ∂lebesgueNNReal) =
      ∫⁻ r in Bℝ, ν ((fun x : ℝ ↦ x + r) '' Iℝ) ∂volume := by
    let G : ℝ → ℝ≥0∞ := fun r ↦ ν ((fun x : ℝ ↦ x + r) '' Iℝ)
    have hmp : MeasurePreserving ((↑) : ℝ≥0 → ℝ) lebesgueNNReal
        (volume.restrict (Set.Ici (0 : ℝ))) :=
      ⟨measurable_coe_nnreal_real, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_map_coe⟩
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Bℝ = B := by
      ext y
      simp only [Set.mem_preimage, Bℝ, Set.mem_image]
      constructor
      · rintro ⟨x, hx, hxy⟩
        exact NNReal.coe_injective hxy ▸ hx
      · intro hy
        exact ⟨y, hy, rfl⟩
    have hcongr : (∫⁻ y in B, μ.halfLineShift y (Set.Icc (0 : ℝ≥0) 1) ∂lebesgueNNReal) =
        ∫⁻ y in B, G (y : ℝ) ∂lebesgueNNReal := by
      refine setLIntegral_congr_fun hB fun y _ ↦ ?_
      exact hμI y
    calc
      (∫⁻ y in B, μ.halfLineShift y (Set.Icc (0 : ℝ≥0) 1) ∂lebesgueNNReal)
          = ∫⁻ y in B, G (y : ℝ) ∂lebesgueNNReal := hcongr
      _ = ∫⁻ y in ((↑) : ℝ≥0 → ℝ) ⁻¹' Bℝ, G (y : ℝ) ∂lebesgueNNReal := by rw [hpre]
      _ = ∫⁻ r in Bℝ, G r ∂(volume.restrict (Set.Ici (0 : ℝ))) :=
          hmp.setLIntegral_comp_preimage_emb Kallenberg.Internal.Renewal.measurableEmbedding_coe_nnreal_real G Bℝ
      _ = ∫⁻ r in Bℝ, G r ∂volume := by
          rw [Measure.restrict_restrict_of_subset hBℝ_subset]
  have hR2 : (∫⁻ r in Bℝ, ν ((fun x : ℝ ↦ x + r) '' Iℝ) ∂volume) =
      ∫⁻ r in Bℝ, ∫⁻ x, Iℝ.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (x - r) ∂ν ∂volume := by
    refine setLIntegral_congr_fun hBℝ fun r _ ↦ ?_
    exact measure_image_add_eq_lintegral_indicator ν hIℝ r
  have hR3 : (∫⁻ r in Bℝ, ∫⁻ x, Iℝ.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (x - r) ∂ν ∂volume) =
      ∫⁻ x, ∫⁻ r in Bℝ, Iℝ.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (x - r) ∂volume ∂ν := by
    have hmeas : Measurable (Function.uncurry fun (r x : ℝ) ↦
        Iℝ.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (x - r)) := by
      have hset : MeasurableSet {p : ℝ × ℝ | p.2 - p.1 ∈ Iℝ} :=
        hIℝ.preimage (measurable_snd.sub measurable_fst)
      exact measurable_const.indicator hset
    exact lintegral_lintegral_swap hmeas.aemeasurable
  have hinner (x : ℝ) :
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, Bℝ.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (x - t) ∂volume) =
        ∫⁻ r in Bℝ, Iℝ.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (x - r) ∂volume := by
    let e : ℝ → ℝ := fun t ↦ x - t
    have he_emb : MeasurableEmbedding e :=
      (Homeomorph.subLeft x).measurableEmbedding
    have he_mp : MeasurePreserving e volume volume := by
      have hneg : MeasurePreserving (fun t : ℝ ↦ -t) volume volume :=
        Measure.measurePreserving_neg volume
      have hadd : MeasurePreserving (fun t : ℝ ↦ x + t) volume volume :=
        measurePreserving_add_left volume x
      simpa only [e, Function.comp_def, sub_eq_add_neg] using hadd.comp hneg
    have himg : e '' Set.Ioc (0 : ℝ) 1 = Set.Ico (x - 1) x := by
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · rintro ⟨hz1, hzx⟩
        refine ⟨x - z, ⟨?_, ?_⟩, by ring⟩
        · linarith
        · linarith
    have hpre : (fun r : ℝ ↦ x - r) ⁻¹' Iℝ = Set.Icc (x - 1) x := by
      ext r
      simp only [Set.mem_preimage, Iℝ, Set.mem_Icc]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    calc
      (∫⁻ t in Set.Ioc (0 : ℝ) 1, Bℝ.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (x - t) ∂volume)
          = ∫⁻ z in e '' Set.Ioc (0 : ℝ) 1,
              Bℝ.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) z ∂volume :=
            he_mp.setLIntegral_comp_emb he_emb _ _
      _ = ∫⁻ z in Set.Ico (x - 1) x,
              Bℝ.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) z ∂volume := by rw [himg]
      _ = volume (Bℝ ∩ Set.Ico (x - 1) x) := by
            rw [setLIntegral_indicator hBℝ, setLIntegral_one]
      _ = volume (Bℝ ∩ Set.Icc (x - 1) x) := by
            apply le_antisymm
            · apply measure_mono
              exact Set.inter_subset_inter_right Bℝ Set.Ico_subset_Icc_self
            · have hsub : Bℝ ∩ Set.Icc (x - 1) x ⊆
                  (Bℝ ∩ Set.Ico (x - 1) x) ∪ ({x} : Set ℝ) := by
                intro z hz
                by_cases hzi : z ∈ Set.Ico (x - 1) x
                · exact Or.inl ⟨hz.1, hzi⟩
                · refine Or.inr ?_
                  have hzIcc := hz.2
                  simp only [Set.mem_Icc] at hzIcc
                  simp only [Set.mem_Ico] at hzi
                  have hzge : x - 1 ≤ z := hzIcc.1
                  have hzle : z ≤ x := hzIcc.2
                  have : z = x := by
                    by_contra hne
                    exact hzi ⟨hzge, lt_of_le_of_ne hzle hne⟩
                  simp [this]
              calc
                volume (Bℝ ∩ Set.Icc (x - 1) x)
                    ≤ volume ((Bℝ ∩ Set.Ico (x - 1) x) ∪ ({x} : Set ℝ)) := measure_mono hsub
                _ ≤ volume (Bℝ ∩ Set.Ico (x - 1) x) + volume ({x} : Set ℝ) :=
                    measure_union_le _ _
                _ = volume (Bℝ ∩ Set.Ico (x - 1) x) := by simp
      _ = ∫⁻ r in Bℝ, Iℝ.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (x - r) ∂volume := by
            symm
            have hsetpre : MeasurableSet ((fun r : ℝ ↦ x - r) ⁻¹' Iℝ) :=
              hIℝ.preimage (measurable_const.sub measurable_id)
            calc
              (∫⁻ r in Bℝ, Iℝ.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (x - r) ∂volume)
                  = ∫⁻ r in Bℝ,
                      ((fun r : ℝ ↦ x - r) ⁻¹' Iℝ).indicator
                        (fun _ : ℝ ↦ (1 : ℝ≥0∞)) r ∂volume := by
                    refine setLIntegral_congr_fun hBℝ fun r _ ↦ ?_
                    by_cases h : x - r ∈ Iℝ
                    · rw [Set.indicator_of_mem h,
                        Set.indicator_of_mem (show r ∈ (fun r : ℝ ↦ x - r) ⁻¹' Iℝ from h)]
                    · rw [Set.indicator_of_notMem h,
                        Set.indicator_of_notMem (show r ∉ (fun r : ℝ ↦ x - r) ⁻¹' Iℝ from h)]
              _ = volume (((fun r : ℝ ↦ x - r) ⁻¹' Iℝ) ∩ Bℝ) := by
                    rw [setLIntegral_indicator hsetpre, setLIntegral_one]
              _ = volume (Bℝ ∩ Set.Icc (x - 1) x) := by
                    rw [Set.inter_comm, hpre]
  calc
    (∫⁻ t in Set.Icc (0 : ℝ≥0) 1, μ.halfLineShift t B ∂lebesgueNNReal)
        = ∫⁻ x, ∫⁻ t in Set.Ioc (0 : ℝ) 1,
            Bℝ.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (x - t) ∂volume ∂ν :=
          hL1.trans (hL2.trans (hL3.trans hL4))
    _ = ∫⁻ x, ∫⁻ r in Bℝ,
            Iℝ.indicator (fun _ : ℝ ↦ (1 : ℝ≥0∞)) (x - r) ∂volume ∂ν :=
          lintegral_congr hinner
    _ = (∫⁻ y in B, μ.halfLineShift y (Set.Icc (0 : ℝ≥0) 1) ∂lebesgueNNReal) :=
          (hR1.trans (hR2.trans hR3)).symm

/-- A half-line shift sends a measure finite on bounded sets to another such measure. -/
theorem isBoundedlyFinite_halfLineShift (t : ℝ≥0) (μ : BoundedlyFiniteMeasure ℝ≥0) :
    ((μ : Measure ℝ≥0).halfLineShift t).IsBoundedlyFinite := by
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro B hB hBb
  rw [halfLineShift_apply t (μ : Measure ℝ≥0) hB]
  apply Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded
  rcases Metric.isBounded_iff_subset_ball (0 : ℝ≥0) |>.mp hBb with ⟨r, hr⟩
  refine Metric.isBounded_iff_subset_ball t |>.mpr ⟨r, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  rw [Metric.mem_ball]
  have hdist : dist (x + t) t = dist x (0 : ℝ≥0) := by
    simp [NNReal.dist_eq, NNReal.coe_add, abs_of_nonneg x.coe_nonneg]
  rw [hdist]
  simpa [Metric.mem_ball] using hr hx

/-- The half-line shift on measures finite on bounded sets. -/
noncomputable def halfLineShiftBFM (t : ℝ≥0) (μ : BoundedlyFiniteMeasure ℝ≥0) :
    BoundedlyFiniteMeasure ℝ≥0 :=
  ⟨(μ : Measure ℝ≥0).halfLineShift t, isBoundedlyFinite_halfLineShift t μ⟩

/-- The underlying measure of `halfLineShiftBFM` is the half-line shift. -/
@[local simp]
theorem coe_halfLineShiftBFM (t : ℝ≥0) (μ : BoundedlyFiniteMeasure ℝ≥0) :
    ((halfLineShiftBFM t μ : BoundedlyFiniteMeasure ℝ≥0) : Measure ℝ≥0) =
      (μ : Measure ℝ≥0).halfLineShift t :=
  rfl

/-- Two half-line shifts combine. -/
private lemma halfLineShift_halfLineShift (μ : Measure ℝ≥0) (s t : ℝ≥0) :
    (μ.halfLineShift t).halfLineShift s = μ.halfLineShift (s + t) := by
  ext B hB
  have hsB : MeasurableSet ((fun x : ℝ≥0 ↦ x + s) '' B) :=
    (measurableEmbedding_nnreal_add_const s).measurableSet_image.mpr hB
  rw [halfLineShift_apply s (μ.halfLineShift t) hB, halfLineShift_apply t μ hsB,
    halfLineShift_apply (s + t) μ hB]
  congr 1
  ext y
  constructor
  · rintro ⟨x, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨b, hb, ?_⟩
    change b + (s + t) = (b + s) + t
    exact (add_assoc b s t).symm
  · rintro ⟨b, hb, rfl⟩
    refine ⟨b + s, ⟨b, hb, rfl⟩, ?_⟩
    change (b + s) + t = b + (s + t)
    exact add_assoc b s t

/-- The half-line shifts on measures finite on bounded sets form a measurable flow with times in
`[0, ∞)`. -/
theorem isMeasurableFlow_halfLineShiftBFM :
    IsMeasurableFlow (fun (t : ℝ≥0) (μ : BoundedlyFiniteMeasure ℝ≥0) ↦ halfLineShiftBFM t μ) := by
  constructor
  · intro s t
    funext μ
    apply Subtype.ext
    change (μ : Measure ℝ≥0).halfLineShift (s + t) =
      ((μ : Measure ℝ≥0).halfLineShift t).halfLineShift s
    exact (halfLineShift_halfLineShift (μ : Measure ℝ≥0) s t).symm
  · rw [BoundedlyFiniteMeasure.measurable_iff]
    intro B hB _
    let κ : Kernel (BoundedlyFiniteMeasure ℝ≥0) ℝ≥0 := BoundedlyFiniteMeasure.evalKernel
    have hκ : IsSFiniteKernel κ := BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel
    let κ' : Kernel (BoundedlyFiniteMeasure ℝ≥0 × ℝ≥0) ℝ≥0 := Kernel.prodMkRight ℝ≥0 κ
    have hκ' : IsSFiniteKernel κ' := inferInstance
    let tset : Set ((BoundedlyFiniteMeasure ℝ≥0 × ℝ≥0) × ℝ≥0) :=
      {p | p.1.2 ≤ p.2 ∧ p.2 - p.1.2 ∈ B}
    have hle : MeasurableSet {q : ℝ≥0 × ℝ≥0 | q.1 ≤ q.2} :=
      (isClosed_le continuous_fst continuous_snd).measurableSet
    have hsub : MeasurableSet {q : ℝ≥0 × ℝ≥0 | q.2 - q.1 ∈ B} :=
      hB.preimage (measurable_snd.sub measurable_fst)
    have hpair : Measurable fun p : (BoundedlyFiniteMeasure ℝ≥0 × ℝ≥0) × ℝ≥0 ↦
        (p.1.2, p.2) := measurable_fst.snd.prodMk measurable_snd
    have htset : MeasurableSet tset :=
      (hle.inter hsub).preimage hpair
    have hkernel := Kernel.measurable_kernel_prodMk_left (κ := κ') htset
    have hfun : (fun p : BoundedlyFiniteMeasure ℝ≥0 × ℝ≥0 ↦
        ((halfLineShiftBFM p.2 p.1).1) B) =
        fun p ↦ κ' p (Prod.mk p ⁻¹' tset) := by
      funext p
      change ((p.1 : Measure ℝ≥0).halfLineShift p.2) B = κ' p (Prod.mk p ⁻¹' tset)
      rw [halfLineShift_apply p.2 (p.1 : Measure ℝ≥0) hB]
      change (p.1 : Measure ℝ≥0) ((fun x : ℝ≥0 ↦ x + p.2) '' B) =
        (p.1 : Measure ℝ≥0) (Prod.mk p ⁻¹' tset)
      have hset_eq : Prod.mk p ⁻¹' tset = (fun x : ℝ≥0 ↦ x + p.2) '' B := by
        ext x
        constructor
        · rintro ⟨htx, hsubx⟩
          exact ⟨x - p.2, hsubx, tsub_add_cancel_of_le htx⟩
        · rintro ⟨b, hb, rfl⟩
          refine ⟨by simp, ?_⟩
          rwa [add_tsub_cancel_right]
      rw [hset_eq]
    exact hfun ▸ hkernel

/-- On the preimage of an invariant measurable set, the integral of the mass of a shifted
measurable set equals the integral of the mass of the original set. -/
private lemma setLIntegral_halfLineShift_eq_of_invariant {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : Ω → Measure ℝ≥0} (hξ : Measurable ξ)
    (hstat : ∀ t, IdentDistrib (fun ω ↦ (ξ ω).halfLineShift t) ξ P P)
    {I : Set (Measure ℝ≥0)} (hI : MeasurableSet I)
    (hIinv : ∀ t, Measure.halfLineShift t ⁻¹' I = I)
    {C : Set ℝ≥0} (hC : MeasurableSet C) (t : ℝ≥0) :
    (∫⁻ ω in ξ ⁻¹' I, (ξ ω).halfLineShift t C ∂P) =
      ∫⁻ ω in ξ ⁻¹' I, ξ ω C ∂P := by
  let φ : Ω → Measure ℝ≥0 := fun ω ↦ (ξ ω).halfLineShift t
  have hφ : Measurable φ := (measurable_halfLineShift t).comp hξ
  have hψ : Measurable fun μ : Measure ℝ≥0 ↦ μ C := Measure.measurable_coe hC
  have hpre : φ ⁻¹' I = ξ ⁻¹' I := by
    change ξ ⁻¹' (Measure.halfLineShift t ⁻¹' I) = ξ ⁻¹' I
    rw [hIinv t]
  have hmap : P.map φ = P.map ξ := (hstat t).map_eq
  calc
    (∫⁻ ω in ξ ⁻¹' I, (ξ ω).halfLineShift t C ∂P)
        = ∫⁻ ω in φ ⁻¹' I, (φ ω) C ∂P := by rw [hpre]
    _ = ∫⁻ μ in I, μ C ∂(P.map φ) := (setLIntegral_map hI hψ hφ).symm
    _ = ∫⁻ μ in I, μ C ∂(P.map ξ) := by rw [hmap]
    _ = ∫⁻ ω in ξ ⁻¹' I, ξ ω C ∂P := setLIntegral_map hI hψ hξ

/-- The exactly invariant σ-field of the half-line shifts. -/
private noncomputable abbrev halfLineInvariants : MeasurableSpace (Measure ℝ≥0) :=
  MeasurableSpace.jointInvariants Measure.halfLineShift

/-- If `I` is an invariant measurable set of measures, then for a stationary random measure
on `[0, ∞)`, the integral over `ξ⁻¹'I` of `ξ B` is `λ B` times that of `ξ [0, 1]`. -/
private lemma setLIntegral_measure_eq_mul_lebesgueNNReal_of_isStationaryOnHalfLine
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P)
    {B : Set ℝ≥0} (hB : MeasurableSet B)
    {I : Set (Measure ℝ≥0)} (hImeas : MeasurableSet I)
    (hIinv : ∀ t, Measure.halfLineShift t ⁻¹' I = I) :
    (∫⁻ ω in ξ ⁻¹' I, ξ ω B ∂P) =
      lebesgueNNReal B * ∫⁻ ω in ξ ⁻¹' I, ξ ω (Set.Icc (0 : ℝ≥0) 1) ∂P := by
  have hstat : ∀ t : ℝ≥0, IdentDistrib (fun ω ↦ (ξ ω).halfLineShift t) ξ P P :=
    (isStationaryOnHalfLine_map_coe_iff_identDistrib_halfLineShift).mp hst
  let mB : ℝ≥0∞ := lebesgueNNReal B
  let fB : Ω → ℝ≥0∞ := fun ω ↦ ξ ω B
  let fI : Ω → ℝ≥0∞ := fun ω ↦ ξ ω (Set.Icc (0 : ℝ≥0) 1)
  have hAmeas : MeasurableSet (ξ ⁻¹' I) := hξ.measurable hImeas
  have hshift_int : ∀ (C : Set ℝ≥0), MeasurableSet C → ∀ t : ℝ≥0,
      (∫⁻ ω in ξ ⁻¹' I, (ξ ω).halfLineShift t C ∂P) =
        ∫⁻ ω in ξ ⁻¹' I, ξ ω C ∂P :=
    fun C hC t ↦
      setLIntegral_halfLineShift_eq_of_invariant hξ.measurable hstat hImeas hIinv hC t
  let F : Ω → ℝ≥0 → ℝ≥0∞ := fun ω t ↦ ξ ω ((fun x : ℝ≥0 ↦ x + t) '' B)
  let Forig : ℝ≥0 × Ω → ℝ≥0∞ := fun p ↦ F p.2 p.1
  let ξ' : Ω → BoundedlyFiniteMeasure ℝ≥0 := fun ω ↦ (ξ ω).boundedlyFiniteVersion
  have hξ'_meas : Measurable ξ' :=
    (Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion (S := ℝ≥0)).comp hξ.measurable
  have hξ'_ae : ∀ᵐ ω ∂P, (ξ' ω : Measure ℝ≥0) = ξ ω := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    exact Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω
  let N : Set Ω := {ω : Ω | (ξ' ω : Measure ℝ≥0) ≠ ξ ω}
  have hN₀ : P N = 0 := by
    simpa [N] using (ae_iff.mp hξ'_ae)
  have hflow := isMeasurableFlow_halfLineShiftBFM
  have hevalB : Measurable fun q : BoundedlyFiniteMeasure ℝ≥0 × ℝ≥0 ↦
      ((halfLineShiftBFM q.2 q.1 : BoundedlyFiniteMeasure ℝ≥0) : Measure ℝ≥0) B :=
    (Measure.measurable_coe hB).comp
      (BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp hflow.measurable_uncurry)
  let G : ℝ≥0 × Ω → ℝ≥0∞ := fun p ↦
    ((halfLineShiftBFM p.1 (ξ' p.2) : BoundedlyFiniteMeasure ℝ≥0) : Measure ℝ≥0) B
  have hG_meas : Measurable G :=
    hevalB.comp ((hξ'_meas.comp measurable_snd).prodMk measurable_fst)
  have hG_ae : G =ᵐ[lebesgueNNReal.prod P] Forig := by
    have hprod0 : (lebesgueNNReal.prod P) (Set.univ ×ˢ N) = 0 := by
      rw [Measure.prod_prod]
      simp [hN₀]
    change ∀ᵐ p ∂(lebesgueNNReal.prod P), G p = Forig p
    rw [ae_iff]
    refine measure_mono_null ?_ hprod0
    intro p hp
    by_contra hnot
    have hω : (ξ' p.2 : Measure ℝ≥0) = ξ p.2 := by
      by_contra hne
      exact hnot (Set.mem_prod.mpr ⟨Set.mem_univ _, hne⟩)
    apply hp
    change ((ξ' p.2 : Measure ℝ≥0).halfLineShift p.1) B = F p.2 p.1
    rw [halfLineShift_apply p.1 (ξ' p.2 : Measure ℝ≥0) hB, hω]
  have hForig_aem : AEMeasurable Forig (lebesgueNNReal.prod P) :=
    (aemeasurable_congr hG_ae).mp hG_meas.aemeasurable
  have hForig_aem_res : AEMeasurable Forig
      ((lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)).prod (P.restrict (ξ ⁻¹' I))) := by
    have hle : (lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)).prod (P.restrict (ξ ⁻¹' I)) ≤
        lebesgueNNReal.prod P :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    exact hForig_aem.mono_ac hle.absolutelyContinuous
  have hconst : (∫⁻ t in Set.Ioc (0 : ℝ≥0) 1,
        ∫⁻ ω in ξ ⁻¹' I, fB ω ∂P ∂lebesgueNNReal) =
      ∫⁻ ω in ξ ⁻¹' I, fB ω ∂P := by
    rw [setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simp
  have hLstep : (∫⁻ t in Set.Ioc (0 : ℝ≥0) 1,
        ∫⁻ ω in ξ ⁻¹' I, fB ω ∂P ∂lebesgueNNReal) =
      ∫⁻ t in Set.Ioc (0 : ℝ≥0) 1,
        ∫⁻ ω in ξ ⁻¹' I, F ω t ∂P ∂lebesgueNNReal := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    rw [← hshift_int B hB t]
    refine setLIntegral_congr_fun hAmeas fun ω _ ↦ ?_
    exact (halfLineShift_apply t (ξ ω) hB)
  have hswap : (∫⁻ t in Set.Ioc (0 : ℝ≥0) 1,
        ∫⁻ ω in ξ ⁻¹' I, F ω t ∂P ∂lebesgueNNReal) =
      ∫⁻ ω in ξ ⁻¹' I,
        ∫⁻ t in Set.Ioc (0 : ℝ≥0) 1, F ω t ∂lebesgueNNReal ∂P := by
    have hAEM : AEMeasurable (Function.uncurry fun (t : ℝ≥0) (ω : Ω) ↦ F ω t)
        ((lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1)).prod (P.restrict (ξ ⁻¹' I))) := by
      rw [show (Function.uncurry fun (t : ℝ≥0) (ω : Ω) ↦ F ω t) = Forig from rfl]
      exact hForig_aem_res
    have h := lintegral_lintegral_swap (μ := lebesgueNNReal.restrict (Set.Ioc (0 : ℝ≥0) 1))
      (ν := P.restrict (ξ ⁻¹' I)) (f := fun t ω ↦ F ω t) hAEM
    simpa [F, Forig, Function.uncurry] using h
  have hpoint_ae : ∀ᵐ ω ∂P,
      (∫⁻ t in Set.Ioc (0 : ℝ≥0) 1, F ω t ∂lebesgueNNReal) =
        ∫⁻ y in B, (ξ ω).halfLineShift y (Set.Icc (0 : ℝ≥0) 1) ∂lebesgueNNReal := by
    filter_upwards [hξ'_ae] with ω hω
    rw [setLIntegral_congr (Ioc_ae_eq_Icc' (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0))]
    have hσ : SigmaFinite (ξ' ω : Measure ℝ≥0) :=
      Measure.sigmaFinite_of_isBoundedlyFinite (ξ' ω : Measure ℝ≥0)
    have h := lintegral_Icc_halfLineShift_apply_eq (ξ' ω : Measure ℝ≥0) hB
    calc
      (∫⁻ t in Set.Icc (0 : ℝ≥0) 1, F ω t ∂lebesgueNNReal)
          = ∫⁻ t in Set.Icc (0 : ℝ≥0) 1,
              (ξ' ω : Measure ℝ≥0).halfLineShift t B ∂lebesgueNNReal := by
            refine setLIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
            rw [hω]
            exact (halfLineShift_apply t (ξ ω) hB).symm
      _ = ∫⁻ y in B,
            (ξ' ω : Measure ℝ≥0).halfLineShift y (Set.Icc (0 : ℝ≥0) 1) ∂lebesgueNNReal := h
      _ = ∫⁻ y in B,
            (ξ ω).halfLineShift y (Set.Icc (0 : ℝ≥0) 1) ∂lebesgueNNReal := by rw [hω]
  have hmid : (∫⁻ ω in ξ ⁻¹' I,
        ∫⁻ t in Set.Ioc (0 : ℝ≥0) 1, F ω t ∂lebesgueNNReal ∂P) =
      ∫⁻ ω in ξ ⁻¹' I,
        ∫⁻ y in B, (ξ ω).halfLineShift y (Set.Icc (0 : ℝ≥0) 1)
          ∂lebesgueNNReal ∂P := by
    refine setLIntegral_congr_fun_ae hAmeas ?_
    filter_upwards [hpoint_ae] with ω hω _
    exact hω
  let Hc : Ω → ℝ≥0 → ℝ≥0∞ := fun ω y ↦
    (ξ ω).halfLineShift y (Set.Icc (0 : ℝ≥0) 1)
  let Hc' : Ω → ℝ≥0 → ℝ≥0∞ := fun ω y ↦
    ((halfLineShiftBFM y (ξ' ω) : BoundedlyFiniteMeasure ℝ≥0) : Measure ℝ≥0)
      (Set.Icc (0 : ℝ≥0) 1)
  have hH'_meas : Measurable (Function.uncurry Hc') := by
    have hevalI : Measurable fun q : BoundedlyFiniteMeasure ℝ≥0 × ℝ≥0 ↦
        ((halfLineShiftBFM q.2 q.1 : BoundedlyFiniteMeasure ℝ≥0) : Measure ℝ≥0)
          (Set.Icc (0 : ℝ≥0) 1) :=
      (Measure.measurable_coe measurableSet_Icc).comp
        (BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.comp hflow.measurable_uncurry)
    have hpair : Measurable fun p : Ω × ℝ≥0 ↦ (ξ' p.1, p.2) :=
      (hξ'_meas.comp measurable_fst).prodMk measurable_snd
    exact hevalI.comp hpair
  have hH'_ae : Function.uncurry Hc' =ᵐ[P.prod lebesgueNNReal] Function.uncurry Hc := by
    have hprod0 : (P.prod lebesgueNNReal) (N ×ˢ Set.univ) = 0 := by
      rw [Measure.prod_prod]
      simp [hN₀]
    change ∀ᵐ p ∂(P.prod lebesgueNNReal), Function.uncurry Hc' p = Function.uncurry Hc p
    rw [ae_iff]
    refine measure_mono_null ?_ hprod0
    intro p hp
    by_contra hnot
    have hω : (ξ' p.1 : Measure ℝ≥0) = ξ p.1 := by
      by_contra hne
      exact hnot (Set.mem_prod.mpr ⟨hne, Set.mem_univ _⟩)
    apply hp
    change ((ξ' p.1 : Measure ℝ≥0).halfLineShift p.2) (Set.Icc (0 : ℝ≥0) 1) =
      (ξ p.1).halfLineShift p.2 (Set.Icc (0 : ℝ≥0) 1)
    rw [hω]
  have hH_aem : AEMeasurable (Function.uncurry Hc) (P.prod lebesgueNNReal) :=
    (aemeasurable_congr hH'_ae).mp hH'_meas.aemeasurable
  have hH_aem_res : AEMeasurable (Function.uncurry Hc)
      ((P.restrict (ξ ⁻¹' I)).prod (lebesgueNNReal.restrict B)) := by
    have hle : (P.restrict (ξ ⁻¹' I)).prod (lebesgueNNReal.restrict B) ≤
        P.prod lebesgueNNReal :=
      Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
    exact hH_aem.mono_ac hle.absolutelyContinuous
  have hswap2 : (∫⁻ ω in ξ ⁻¹' I,
        ∫⁻ y in B, (ξ ω).halfLineShift y (Set.Icc (0 : ℝ≥0) 1)
          ∂lebesgueNNReal ∂P) =
      ∫⁻ y in B, ∫⁻ ω in ξ ⁻¹' I,
        (ξ ω).halfLineShift y (Set.Icc (0 : ℝ≥0) 1)
          ∂P ∂lebesgueNNReal := by
    have h := lintegral_lintegral_swap (μ := P.restrict (ξ ⁻¹' I))
      (ν := lebesgueNNReal.restrict B)
      (f := Hc) hH_aem_res
    simpa [Hc] using h
  have hshiftI : (∫⁻ y in B, ∫⁻ ω in ξ ⁻¹' I,
        (ξ ω).halfLineShift y (Set.Icc (0 : ℝ≥0) 1) ∂P ∂lebesgueNNReal) =
      ∫⁻ y in B, ∫⁻ ω in ξ ⁻¹' I, fI ω ∂P ∂lebesgueNNReal := by
    refine setLIntegral_congr_fun hB fun y _ ↦ ?_
    exact hshift_int (Set.Icc (0 : ℝ≥0) 1) measurableSet_Icc y
  have hconstB : (∫⁻ y in B, ∫⁻ ω in ξ ⁻¹' I, fI ω ∂P ∂lebesgueNNReal) =
      (∫⁻ ω in ξ ⁻¹' I, fI ω ∂P) * mB :=
    setLIntegral_const (μ := lebesgueNNReal) B (∫⁻ ω in ξ ⁻¹' I, fI ω ∂P)
  calc
    (∫⁻ ω in ξ ⁻¹' I, fB ω ∂P)
        = ∫⁻ t in Set.Ioc (0 : ℝ≥0) 1,
            ∫⁻ ω in ξ ⁻¹' I, fB ω ∂P ∂lebesgueNNReal := hconst.symm
    _ = ∫⁻ t in Set.Ioc (0 : ℝ≥0) 1,
          ∫⁻ ω in ξ ⁻¹' I, F ω t ∂P ∂lebesgueNNReal := hLstep
    _ = ∫⁻ ω in ξ ⁻¹' I,
          ∫⁻ t in Set.Ioc (0 : ℝ≥0) 1, F ω t ∂lebesgueNNReal ∂P := hswap
    _ = ∫⁻ ω in ξ ⁻¹' I,
          ∫⁻ y in B, (ξ ω).halfLineShift y (Set.Icc (0 : ℝ≥0) 1)
            ∂lebesgueNNReal ∂P := hmid
    _ = ∫⁻ y in B, ∫⁻ ω in ξ ⁻¹' I,
          (ξ ω).halfLineShift y (Set.Icc (0 : ℝ≥0) 1)
            ∂P ∂lebesgueNNReal := hswap2
    _ = ∫⁻ y in B, ∫⁻ ω in ξ ⁻¹' I, fI ω ∂P ∂lebesgueNNReal := hshiftI
    _ = (∫⁻ ω in ξ ⁻¹' I, fI ω ∂P) * mB := hconstB
    _ = mB * ∫⁻ ω in ξ ⁻¹' I, fI ω ∂P := mul_comm _ _

/-- Check of `halfLineSampleIntensity`: `[0, 1]` can be replaced by any measurable `B` with
`0 < λ B < ∞`. -/
theorem halfLineSampleIntensity_ae_eq_condLExp_div {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P) {B : Set ℝ≥0}
    (hB : MeasurableSet B) (hB₀ : lebesgueNNReal B ≠ 0) (hB₁ : lebesgueNNReal B ≠ ∞) :
    halfLineSampleIntensity ξ P =ᵐ[P] fun ω ↦
      P⁻[fun ω ↦ ξ ω B | (MeasurableSpace.jointInvariants Measure.halfLineShift).comap ξ] ω /
        lebesgueNNReal B := by
  let mB : ℝ≥0∞ := lebesgueNNReal B
  let fB : Ω → ℝ≥0∞ := fun ω ↦ ξ ω B
  let fI : Ω → ℝ≥0∞ := fun ω ↦ ξ ω (Set.Icc (0 : ℝ≥0) 1)
  have hset_eq : ∀ s, MeasurableSet[(halfLineInvariants.comap ξ)] s →
      (∫⁻ ω in s, fB ω ∂P) = mB * ∫⁻ ω in s, fI ω ∂P := by
    intro s hs
    obtain ⟨I, hI, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    obtain ⟨hImeas, hIinv⟩ := measurableSet_jointInvariants_iff.mp hI
    exact setLIntegral_measure_eq_mul_lebesgueNNReal_of_isStationaryOnHalfLine hξ hst hB hImeas hIinv
  have hle : (halfLineInvariants.comap ξ) ≤ m := by
    intro s hs
    obtain ⟨I, hI, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    exact hξ.measurable (measurableSet_jointInvariants_iff.mp hI).1
  have hYmeas : Measurable[(halfLineInvariants.comap ξ)] fun ω ↦ P⁻[fB | (halfLineInvariants.comap ξ)] ω / mB := by
    have hcomm : (fun ω ↦ P⁻[fB | (halfLineInvariants.comap ξ)] ω / mB) =
        fun ω ↦ mB⁻¹ * P⁻[fB | (halfLineInvariants.comap ξ)] ω := by
      funext ω
      rw [div_eq_mul_inv, mul_comm]
    rw [hcomm]
    exact measurable_const.mul (measurable_condLExp (halfLineInvariants.comap ξ) P fB)
  have hY_eq : (fun ω ↦ P⁻[fB | (halfLineInvariants.comap ξ)] ω / mB) =ᵐ[P] P⁻[fI | (halfLineInvariants.comap ξ)] := by
    refine ae_eq_condLExp (mΩ := (halfLineInvariants.comap ξ)) (hm := hle) P fI hYmeas ?_
    intro s hs
    have hcondInt := setLIntegral_condLExp hle P fB hs
    have hcond_meas : Measurable fun ω ↦ P⁻[fB | (halfLineInvariants.comap ξ)] ω :=
      measurable_condLExp' (halfLineInvariants.comap ξ) P fB
    have hcomm : (fun ω ↦ P⁻[fB | (halfLineInvariants.comap ξ)] ω / mB) =
        fun ω ↦ mB⁻¹ * P⁻[fB | (halfLineInvariants.comap ξ)] ω := by
      funext ω
      rw [div_eq_mul_inv, mul_comm]
    rw [hcomm]
    calc
      (∫⁻ ω in s, mB⁻¹ * P⁻[fB | (halfLineInvariants.comap ξ)] ω ∂P)
          = mB⁻¹ * ∫⁻ ω in s, P⁻[fB | (halfLineInvariants.comap ξ)] ω ∂P :=
            lintegral_const_mul mB⁻¹ hcond_meas
      _ = mB⁻¹ * ∫⁻ ω in s, fB ω ∂P := by rw [hcondInt]
      _ = mB⁻¹ * (mB * ∫⁻ ω in s, fI ω ∂P) := by rw [hset_eq s hs]
      _ = ∫⁻ ω in s, fI ω ∂P := ENNReal.inv_mul_cancel_left hB₀ hB₁
  change P⁻[fI | (halfLineInvariants.comap ξ)] =ᵐ[P] fun ω ↦ P⁻[fB | (halfLineInvariants.comap ξ)] ω / mB
  exact hY_eq.symm

/-- A stationary random measure on `[0, ∞)` has zero expected mass at `0`. -/
theorem lintegral_measure_singleton_zero_of_isStationaryOnHalfLine {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P) :
    ∫⁻ ω, ξ ω {0} ∂P = 0 := by
  let f0 : Ω → ℝ≥0∞ := fun ω ↦ ξ ω {0}
  have hf0_meas : Measurable f0 :=
    (Measure.measurable_coe (measurableSet_singleton (0 : ℝ≥0))).comp hξ.measurable
  have hle : (halfLineInvariants.comap ξ) ≤ m := by
    intro s hs
    obtain ⟨I, hI, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    exact hξ.measurable (measurableSet_jointInvariants_iff.mp hI).1
  have hzero_sets : ∀ s, MeasurableSet[(halfLineInvariants.comap ξ)] s →
      (∫⁻ ω in s, f0 ω ∂P) = 0 := by
    intro s hs
    obtain ⟨I, hI, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hs
    obtain ⟨hImeas, hIinv⟩ := measurableSet_jointInvariants_iff.mp hI
    have h := setLIntegral_measure_eq_mul_lebesgueNNReal_of_isStationaryOnHalfLine hξ hst
      (B := {0}) (measurableSet_singleton (0 : ℝ≥0)) hImeas hIinv
    rw [show (∫⁻ ω in ξ ⁻¹' I, f0 ω ∂P) = ∫⁻ ω in ξ ⁻¹' I, ξ ω {0} ∂P from rfl, h,
      Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton]
    simp
  have hcond_zero : P⁻[f0 | (halfLineInvariants.comap ξ)] =ᵐ[P] 0 := by
    have hzero_meas : Measurable[halfLineInvariants.comap ξ] (fun _ : Ω ↦ (0 : ℝ≥0∞)) :=
      measurable_const
    refine (ae_eq_condLExp (mΩ := halfLineInvariants.comap ξ) (hm := hle) P f0 hzero_meas ?_).symm
    intro s hs
    simpa using (hzero_sets s hs).symm
  rw [← lintegral_condLExp hle P f0]
  calc
    (∫⁻ ω, P⁻[f0 | (halfLineInvariants.comap ξ)] ω ∂P)
        = ∫⁻ ω, (0 : ℝ≥0∞) ∂P := lintegral_congr_ae hcond_zero
    _ = 0 := lintegral_zero

/-- A stationary random measure on `[0, ∞)` has no atom at `0` almost surely. -/
theorem ae_measure_singleton_zero_of_isStationaryOnHalfLine {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P)
    (hst : IsStationaryOnHalfLine (fun ω ↦ (ξ ω).map ((↑) : ℝ≥0 → ℝ)) P) :
    ∀ᵐ ω ∂P, ξ ω {0} = 0 := by
  have hlin := lintegral_measure_singleton_zero_of_isStationaryOnHalfLine hξ hst
  have hf0_meas : Measurable fun ω ↦ ξ ω {0} :=
    (Measure.measurable_coe (measurableSet_singleton (0 : ℝ≥0))).comp hξ.measurable
  exact (lintegral_eq_zero_iff hf0_meas).mp hlin

/-- The lift of a set `J` of measures finite on bounded sets to all measures on `[0, ∞)`:
`μ` is in the lift if an integer half-line shift of `μ` is finite on bounded sets and its
boundedly finite version lies in `J`. -/
noncomputable def halfLineInvariantLift (J : Set (BoundedlyFiniteMeasure ℝ≥0)) : Set (Measure ℝ≥0) :=
  {μ | ∃ n : ℕ, (μ.halfLineShift (n : ℝ≥0)).IsBoundedlyFinite ∧
    (μ.halfLineShift (n : ℝ≥0)).boundedlyFiniteVersion ∈ J}

/-- The lift of a measurable set of measures finite on bounded sets is measurable among all
measures. -/
theorem measurableSet_halfLineInvariantLift {J : Set (BoundedlyFiniteMeasure ℝ≥0)}
    (hJ : MeasurableSet J) : MeasurableSet (halfLineInvariantLift J) := by
  have hset : halfLineInvariantLift J = ⋃ n : ℕ, {μ : Measure ℝ≥0 |
      (μ.halfLineShift (n : ℝ≥0)).IsBoundedlyFinite ∧
        (μ.halfLineShift (n : ℝ≥0)).boundedlyFiniteVersion ∈ J} := by
    ext μ
    simp [halfLineInvariantLift]
  rw [hset]
  refine MeasurableSet.iUnion fun n ↦ ?_
  have hbf : MeasurableSet {μ : Measure ℝ≥0 |
      (μ.halfLineShift (n : ℝ≥0)).IsBoundedlyFinite} :=
    BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.preimage (measurable_halfLineShift (n : ℝ≥0))
  have hver : MeasurableSet {μ : Measure ℝ≥0 |
      (μ.halfLineShift (n : ℝ≥0)).boundedlyFiniteVersion ∈ J} :=
    hJ.preimage ((Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion (S := ℝ≥0)).comp
      (measurable_halfLineShift (n : ℝ≥0)))
  exact hbf.inter hver

/-- The lift of an exactly invariant set of measures finite on bounded sets is exactly invariant
for all half-line shifts. -/
theorem preimage_halfLineInvariantLift_eq {J : Set (BoundedlyFiniteMeasure ℝ≥0)}
    (hJinv : ∀ t : ℝ≥0, halfLineShiftBFM t ⁻¹' J = J) :
    ∀ t : ℝ≥0, Measure.halfLineShift t ⁻¹' halfLineInvariantLift J = halfLineInvariantLift J := by
  intro t
  ext μ
  constructor
  · rintro ⟨n, hbf, hmem⟩
    have hshift_eq : (μ.halfLineShift t).halfLineShift (n : ℝ≥0) =
        μ.halfLineShift ((n : ℝ≥0) + t) :=
      halfLineShift_halfLineShift μ n t
    have hbf' : (μ.halfLineShift ((n : ℝ≥0) + t)).IsBoundedlyFinite := by
      rwa [← hshift_eq]
    let η : BoundedlyFiniteMeasure ℝ≥0 :=
      ⟨μ.halfLineShift ((n : ℝ≥0) + t), hbf'⟩
    have hη_mem : η ∈ J := by
      have hver : ((μ.halfLineShift t).halfLineShift (n : ℝ≥0)).boundedlyFiniteVersion = η := by
        apply Subtype.ext
        change (((μ.halfLineShift t).halfLineShift (n : ℝ≥0)).boundedlyFiniteVersion :
            Measure ℝ≥0) = μ.halfLineShift ((n : ℝ≥0) + t)
        rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hbf,
          hshift_eq]
      rwa [hver] at hmem
    obtain ⟨m, hm⟩ := exists_nat_ge ((n : ℝ≥0) + t)
    let r : ℝ≥0 := (m : ℝ≥0) - ((n : ℝ≥0) + t)
    have hrm : r + ((n : ℝ≥0) + t) = (m : ℝ≥0) := tsub_add_cancel_of_le hm
    have hθηmem : halfLineShiftBFM r η ∈ J := by
      change η ∈ halfLineShiftBFM r ⁻¹' J
      rw [hJinv r]
      exact hη_mem
    have hunder : ((halfLineShiftBFM r η : BoundedlyFiniteMeasure ℝ≥0) : Measure ℝ≥0) =
        μ.halfLineShift (m : ℝ≥0) := by
      change (η : Measure ℝ≥0).halfLineShift r = μ.halfLineShift (m : ℝ≥0)
      change (μ.halfLineShift ((n : ℝ≥0) + t)).halfLineShift r = μ.halfLineShift (m : ℝ≥0)
      rw [halfLineShift_halfLineShift μ r ((n : ℝ≥0) + t), hrm]
    have hbfm : (μ.halfLineShift (m : ℝ≥0)).IsBoundedlyFinite := by
      have hbf0 : (((halfLineShiftBFM r η : BoundedlyFiniteMeasure ℝ≥0) : Measure ℝ≥0)).IsBoundedlyFinite :=
        (halfLineShiftBFM r η).2
      exact (congrArg (fun ν : Measure ℝ≥0 ↦ ν.IsBoundedlyFinite) hunder).mp hbf0
    refine ⟨m, hbfm, ?_⟩
    have hver_m : (μ.halfLineShift (m : ℝ≥0)).boundedlyFiniteVersion =
        halfLineShiftBFM r η := by
      apply Subtype.ext
      exact (Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hbfm).trans
        hunder.symm
    rw [hver_m]
    exact hθηmem
  · rintro ⟨n, hbf, hmem⟩
    let η : BoundedlyFiniteMeasure ℝ≥0 := (μ.halfLineShift (n : ℝ≥0)).boundedlyFiniteVersion
    have hη₀ : (η : Measure ℝ≥0) = μ.halfLineShift (n : ℝ≥0) :=
      Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hbf
    have hηJ : η ∈ J := hmem
    have hθηJ : halfLineShiftBFM t η ∈ J := by
      change η ∈ halfLineShiftBFM t ⁻¹' J
      rw [hJinv t]
      exact hηJ
    have htarget_bf : ((Measure.halfLineShift t μ).halfLineShift (n : ℝ≥0)).IsBoundedlyFinite := by
      have h := (halfLineShiftBFM t η).2
      change ((η : Measure ℝ≥0).halfLineShift t).IsBoundedlyFinite at h
      rw [hη₀] at h
      have heq : (μ.halfLineShift t).halfLineShift (n : ℝ≥0) =
          (μ.halfLineShift (n : ℝ≥0)).halfLineShift t := by
        rw [halfLineShift_halfLineShift μ n t, halfLineShift_halfLineShift μ t n]
        congr 1
        exact add_comm _ _
      rwa [heq]
    refine ⟨n, htarget_bf, ?_⟩
    have hver : ((Measure.halfLineShift t μ).halfLineShift (n : ℝ≥0)).boundedlyFiniteVersion =
        halfLineShiftBFM t η := by
      apply Subtype.ext
      change (((Measure.halfLineShift t μ).halfLineShift (n : ℝ≥0)).boundedlyFiniteVersion :
          Measure ℝ≥0) = (halfLineShiftBFM t η : Measure ℝ≥0)
      rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite htarget_bf]
      change (μ.halfLineShift t).halfLineShift (n : ℝ≥0) =
        (η : Measure ℝ≥0).halfLineShift t
      rw [hη₀, halfLineShift_halfLineShift μ n t, halfLineShift_halfLineShift μ t n]
      congr 1
      exact add_comm _ _
    rw [hver]
    exact hθηJ

/-- On measures finite on bounded sets, the lift of an exactly invariant set agrees with the
original set. -/
theorem mem_halfLineInvariantLift_iff {J : Set (BoundedlyFiniteMeasure ℝ≥0)}
    (hJinv : ∀ t : ℝ≥0, halfLineShiftBFM t ⁻¹' J = J) (μ : BoundedlyFiniteMeasure ℝ≥0) :
    (μ : Measure ℝ≥0) ∈ halfLineInvariantLift J ↔ μ ∈ J := by
  constructor
  · rintro ⟨n, hbf, hmem⟩
    have hver : ((μ : Measure ℝ≥0).halfLineShift (n : ℝ≥0)).boundedlyFiniteVersion =
        halfLineShiftBFM n μ := by
      apply Subtype.ext
      change (((μ : Measure ℝ≥0).halfLineShift (n : ℝ≥0)).boundedlyFiniteVersion :
          Measure ℝ≥0) = (μ : Measure ℝ≥0).halfLineShift (n : ℝ≥0)
      exact Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hbf
    have hmem' : halfLineShiftBFM n μ ∈ J := by rwa [hver] at hmem
    exact (Set.ext_iff.mp (hJinv n) μ).mp hmem'
  · intro hμ
    refine ⟨0, ?_, ?_⟩
    · simp only [Nat.cast_zero]
      rw [halfLineShift_zero]
      exact μ.2
    · have hver : ((μ : Measure ℝ≥0).halfLineShift (0 : ℝ≥0)).boundedlyFiniteVersion = μ := by
        apply Subtype.ext
        change (((μ : Measure ℝ≥0).halfLineShift (0 : ℝ≥0)).boundedlyFiniteVersion :
            Measure ℝ≥0) = (μ : Measure ℝ≥0)
        rw [halfLineShift_zero]
        exact Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite μ.2
      simpa only [Nat.cast_zero, hver] using hμ

/-- Pulling back a set of measures through a random measure `ξ` agrees almost surely with pulling
back its restriction to the measures finite on bounded sets through the boundedly finite version
of `ξ`. -/
theorem preimage_ae_eq_preimage_boundedlyFiniteVersion {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P)
    (I : Set (Measure ℝ≥0)) :
    ξ ⁻¹' I =ᵐ[P] (fun ω ↦ (ξ ω).boundedlyFiniteVersion) ⁻¹'
      {μ : BoundedlyFiniteMeasure ℝ≥0 | (μ : Measure ℝ≥0) ∈ I} := by
  have hξ'_ae : ∀ᵐ ω ∂P, ((ξ ω).boundedlyFiniteVersion : Measure ℝ≥0) = ξ ω := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    exact Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω
  filter_upwards [hξ'_ae] with ω hω
  apply propext
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [hω]

/-- Pulling back an exactly invariant measurable set of measures finite on bounded sets through
the boundedly finite version of `ξ` agrees almost surely with pulling back its lift through `ξ`. -/
theorem preimage_halfLineInvariantLift_ae_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : Ω → Measure ℝ≥0} (hξ : IsRandomMeasure ξ P) {J : Set (BoundedlyFiniteMeasure ℝ≥0)}
    (hJinv : ∀ t : ℝ≥0, halfLineShiftBFM t ⁻¹' J = J) :
    (fun ω ↦ (ξ ω).boundedlyFiniteVersion) ⁻¹' J =ᵐ[P]
      ξ ⁻¹' halfLineInvariantLift J := by
  have hξ'_ae : ∀ᵐ ω ∂P, ((ξ ω).boundedlyFiniteVersion : Measure ℝ≥0) = ξ ω := by
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    exact Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω
  filter_upwards [hξ'_ae] with ω hω
  apply propext
  simp only [Set.mem_preimage]
  rw [← mem_halfLineInvariantLift_iff hJinv (ξ ω).boundedlyFiniteVersion, hω]

end Kallenberg.Internal.ErgodicTheory
