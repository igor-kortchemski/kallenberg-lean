/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PalmMeasures.OrderedPointsVoronoiAtoms
public import Kallenberg.Internal.PalmMeasures.RefinedCampbellFormula
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Auxiliary results: The stationary lattice, and the map from cycles to time

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmInversion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

section Lattice

/-- The unit lattice shifted by `u`: `∑_{k ∈ ℤ} δ_{k + u}`. -/
private noncomputable def latticeMeasure (u : ℝ) : Measure ℝ :=
  Measure.sum fun k : ℤ ↦ Measure.dirac ((k : ℝ) + u)

private lemma measurable_latticeMeasure : Measurable latticeMeasure := by
  have h : Measurable (fun u : ℝ ↦ (fun k : ℤ ↦ (k : ℝ) + u)) :=
    measurable_pi_iff.2 fun k ↦ measurable_const.add measurable_id
  exact Kallenberg.Internal.PointProcesses.measurable_sum_dirac.comp h

private lemma latticeMeasure_add_one (u : ℝ) : latticeMeasure (u + 1) = latticeMeasure u := by
  unfold latticeMeasure
  rw [show (fun k : ℤ ↦ Measure.dirac ((k : ℝ) + (u + 1))) =
      (fun j : ℤ ↦ Measure.dirac ((j : ℝ) + u)) ∘ Equiv.addRight (1 : ℤ) by
    funext k
    simp only [Function.comp_apply, Equiv.coe_addRight]
    congr 1
    push_cast
    ring]
  rw [Measure.sum_comp_equiv]

private lemma latticeMeasure_map_add (u r : ℝ) :
    (latticeMeasure u).map (fun x : ℝ ↦ r + x) = latticeMeasure (u + r) := by
  unfold latticeMeasure
  have hmeas : Measurable (fun x : ℝ ↦ r + x) := measurable_const.add measurable_id
  rw [Measure.map_sum hmeas.aemeasurable]
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  apply tsum_congr
  intro k
  rw [Measure.map_dirac]
  congr 2
  ring

private lemma latticeMeasure_isBoundedlyFinite (u : ℝ) :
    (latticeMeasure u).IsBoundedlyFinite := by
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro B hB hBd
  obtain ⟨R, hBR⟩ := Metric.isBounded_iff_subset_closedBall (0 : ℝ) |>.1 hBd
  rw [Real.closedBall_zero_eq_Icc] at hBR
  refine (measure_mono hBR).trans_lt ?_
  unfold latticeMeasure
  rw [Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard (fun k : ℤ ↦ (k : ℝ) + u)
    measurableSet_Icc]
  have hfin : ({k : ℤ | (k : ℝ) + u ∈ Set.Icc (-R) R}).Finite := by
    let n : ℤ := ⌈-R - u⌉
    let m : ℤ := ⌊R - u⌋
    refine (Set.finite_Icc n m).subset ?_
    intro k hk
    rw [Set.mem_ofPred_eq, Set.mem_Icc] at hk
    rw [Set.mem_Icc]
    constructor
    · exact Int.ceil_le.2 (by linarith [hk.1])
    · exact Int.le_floor.2 (by linarith [hk.2])
  exact ENat.toENNReal_lt_top.2 (Set.encard_lt_top_iff.2 hfin)

private lemma latticeMeasure_isPointMeasure (u : ℝ) : (latticeMeasure u).IsPointMeasure :=
  Kallenberg.Internal.PointProcesses.isPointMeasure_sum_dirac (fun k : ℤ ↦ (k : ℝ) + u)
    (latticeMeasure_isBoundedlyFinite u)

private lemma latticeMeasure_singleton (u s : ℝ) :
    latticeMeasure u {s} = 0 ∨ latticeMeasure u {s} = 1 := by
  unfold latticeMeasure
  rw [Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard (fun k : ℤ ↦ (k : ℝ) + u)
    (measurableSet_singleton s)]
  by_cases h : ∃ k : ℤ, (k : ℝ) + u = s
  · obtain ⟨k, hk⟩ := h
    have hset : {j : ℤ | (j : ℝ) + u ∈ ({s} : Set ℝ)} = {k} := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro hj
        have : (j : ℝ) = (k : ℝ) := by linarith
        exact_mod_cast this
      · intro hj
        rw [hj]
        exact hk
    rw [hset]
    simp
  · have hset : {j : ℤ | (j : ℝ) + u ∈ ({s} : Set ℝ)} = ∅ := by
      ext j
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hj
      exact h ⟨j, hj⟩
    rw [hset]
    simp

private lemma latticeMeasure_isSimplePointMeasure (u : ℝ) :
    (latticeMeasure u).IsSimplePointMeasure :=
  ⟨latticeMeasure_isPointMeasure u, latticeMeasure_singleton u⟩

private lemma latticeMeasure_singleton_self (u : ℝ) : latticeMeasure u {u} = 1 := by
  unfold latticeMeasure
  rw [Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard (fun k : ℤ ↦ (k : ℝ) + u)
    (measurableSet_singleton u)]
  have hset : {k : ℤ | (k : ℝ) + u ∈ ({u} : Set ℝ)} = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hk
      have : (k : ℝ) = 0 := by linarith
      exact_mod_cast this
    · intro hk
      rw [hk]
      simp
  rw [hset]
  simp

private lemma latticeMeasure_ne_zero (u : ℝ) : latticeMeasure u ≠ 0 := by
  intro h
  have h1 := latticeMeasure_singleton_self u
  rw [h] at h1
  simp at h1

private lemma latticeMeasure_restrict_Ico_eq_dirac (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (latticeMeasure u).restrict (Set.Ico 0 1) = Measure.dirac u := by
  ext s hs
  rw [Measure.restrict_apply hs]
  unfold latticeMeasure
  rw [Kallenberg.Internal.PointProcesses.sum_dirac_apply_eq_encard (fun k : ℤ ↦ (k : ℝ) + u)
    (hs.inter measurableSet_Ico)]
  have hmem_iff : ∀ k : ℤ, ((k : ℝ) + u ∈ s ∩ Set.Ico 0 1) ↔ (k = 0 ∧ u ∈ s) := by
    intro k
    constructor
    · intro hk
      rw [Set.mem_inter_iff, Set.mem_Ico] at hk
      obtain ⟨hks, hk0, hk1⟩ := hk
      have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith
      have hk_lt : (k : ℝ) < 1 := by linarith
      have hk_gt' : (-1 : ℤ) < k := by exact_mod_cast hk_gt
      have hk_lt' : k < 1 := by exact_mod_cast hk_lt
      have hk_eq : k = 0 := by omega
      subst hk_eq
      simpa using hks
    · rintro ⟨rfl, hus⟩
      rw [Set.mem_inter_iff, Set.mem_Ico]
      simp [hus, hu0, hu1]
  by_cases hu : u ∈ s
  · have hset : {k : ℤ | (k : ℝ) + u ∈ s ∩ Set.Ico 0 1} = {0} := by
      ext k
      rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact (hmem_iff k).trans (by simp [hu])
    rw [hset]
    rw [Measure.dirac_apply' _ hs]
    simp [Set.indicator, hu]
  · have hset : {k : ℤ | (k : ℝ) + u ∈ s ∩ Set.Ico 0 1} = ∅ := by
      ext k
      rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hu ((hmem_iff k).1 h).2
    rw [hset]
    rw [Measure.dirac_apply' _ hs]
    simp [Set.indicator, hu]

end Lattice

section Periodicity

/-- Translation of the integration variable on a half-open interval. -/
private lemma setLIntegral_add_right_eq (f : ℝ → ℝ≥0∞) (a b d : ℝ) :
    ∫⁻ x in Set.Ico a b, f (x + d) = ∫⁻ y in Set.Ico (a + d) (b + d), f y := by
  have hfun : (fun y : ℝ ↦ (Set.Ico a b).indicator (fun x ↦ f (x + d)) (y + (-d))) =
      (Set.Ico (a + d) (b + d)).indicator f := by
    funext y
    by_cases hy : y ∈ Set.Ico (a + d) (b + d)
    · have hy' : y + (-d) ∈ Set.Ico a b := by
        constructor <;> linarith [hy.1, hy.2]
      simp [Set.indicator, hy, hy']
    · have hy' : y + (-d) ∉ Set.Ico a b := by
        intro h
        apply hy
        constructor <;> linarith [h.1, h.2]
      simp [Set.indicator, hy, hy']
  calc
    ∫⁻ x in Set.Ico a b, f (x + d)
        = ∫⁻ x, (Set.Ico a b).indicator (fun x ↦ f (x + d)) x ∂volume :=
          (lintegral_indicator measurableSet_Ico (fun x ↦ f (x + d))).symm
    _ = ∫⁻ y, (Set.Ico a b).indicator (fun x ↦ f (x + d)) (y + (-d)) ∂volume :=
          (lintegral_add_right_eq_self
            (fun y : ℝ ↦ (Set.Ico a b).indicator (fun x ↦ f (x + d)) y) (-d)).symm
    _ = ∫⁻ y, (Set.Ico (a + d) (b + d)).indicator f y ∂volume := by rw [hfun]
    _ = ∫⁻ y in Set.Ico (a + d) (b + d), f y :=
          lintegral_indicator measurableSet_Ico f

/-- A measurable function of period `1` has the same integral over `[0, 1)` as its translate
by any real. -/
private lemma setLIntegral_shift_periodic {g : ℝ → ℝ≥0∞}
    (hg : ∀ x : ℝ, g (x + 1) = g x) (r : ℝ) :
    ∫⁻ x in Set.Ico 0 1, g (x + r) = ∫⁻ x in Set.Ico 0 1, g x := by
  have hper : Function.Periodic g 1 := hg
  have hshift := setLIntegral_add_right_eq g 0 1 r
  rw [zero_add, add_comm (1 : ℝ) r] at hshift
  calc
    ∫⁻ x in Set.Ico 0 1, g (x + r)
        = ∫⁻ y in Set.Ico r (r + 1), g y := hshift
    _ = ∫⁻ y in Set.Ioc r (r + 1), g y := by rw [restrict_Ico_eq_restrict_Ioc]
    _ = ∫⁻ y in Set.Ioc 0 (0 + 1), g y := by
      exact (isAddFundamentalDomain_Ioc (T := 1) one_pos r volume).setLIntegral_eq
        (isAddFundamentalDomain_Ioc (T := 1) one_pos 0 volume) g
        (fun a x ↦ hper.map_vadd_zmultiples a x)
    _ = ∫⁻ y in Set.Ioc 0 1, g y := by norm_num
    _ = ∫⁻ y in Set.Ico 0 1, g y := by rw [restrict_Ico_eq_restrict_Ioc]

end Periodicity

section LatticeStationary

/-- The image of a Dirac mass under any map, with arbitrary codomain measurable space. -/
private lemma map_dirac_real {β : Type*} [MeasurableSpace β] (f : ℝ → β) (a : ℝ) :
    (Measure.dirac a).map f = Measure.dirac (f a) := by
  ext s hs
  rw [Measure.map_apply_of_aemeasurable aemeasurable_dirac hs]
  rw [Measure.dirac_apply' (f a) hs, Measure.dirac_apply a (f ⁻¹' s)]
  by_cases h : f a ∈ s
  · have h' : a ∈ f ⁻¹' s := h
    simp [Set.indicator, h, h']
  · have h' : a ∉ f ⁻¹' s := h
    simp [Set.indicator, h, h']

/-- The pair consisting of the shifted unit lattice and a mark. -/
private noncomputable def latticePair {T : Type*} [MeasurableSpace T] (t₀ : T) (u : ℝ) :
    Measure ℝ × T :=
  (latticeMeasure u, t₀)

private lemma measurable_latticePair {T : Type*} [MeasurableSpace T] (t₀ : T) :
    Measurable (latticePair t₀) :=
  measurable_latticeMeasure.prodMk measurable_const

/-- Shifting the parameter of the lattice pair by `r` does not change its law under Lebesgue
measure on `[0, 1)`. -/
private lemma map_latticePair_shift_eq {T : Type*} [MeasurableSpace T] (t₀ : T) (r : ℝ) :
    ((volume.restrict (Set.Ico 0 1)).map (fun u : ℝ ↦ latticePair t₀ (u + r))) =
      ((volume.restrict (Set.Ico 0 1)).map (latticePair t₀)) := by
  let μ0 : Measure ℝ := volume.restrict (Set.Ico 0 1)
  let φ : ℝ → Measure ℝ × T := latticePair t₀
  have hφ : Measurable φ := measurable_latticePair t₀
  ext A hA
  have hmap (ψ : ℝ → Measure ℝ × T) (hψ : Measurable ψ) :
      (μ0.map ψ) A = ∫⁻ u in Set.Ico 0 1,
        (A.indicator (1 : Measure ℝ × T → ℝ≥0∞)) (ψ u) ∂volume := by
    rw [Measure.map_apply hψ hA]
    have hpre : MeasurableSet (ψ ⁻¹' A) := hA.preimage hψ
    calc
      μ0 (ψ ⁻¹' A) = ∫⁻ u, (ψ ⁻¹' A).indicator (1 : ℝ → ℝ≥0∞) u ∂μ0 :=
        (lintegral_indicator_one hpre).symm
      _ = ∫⁻ u, (A.indicator (1 : Measure ℝ × T → ℝ≥0∞)) (ψ u) ∂μ0 := by
        apply lintegral_congr
        intro u
        rfl
      _ = ∫⁻ u in Set.Ico 0 1,
            (A.indicator (1 : Measure ℝ × T → ℝ≥0∞)) (ψ u) ∂volume := rfl
  have hψr : Measurable (fun u : ℝ ↦ φ (u + r)) := hφ.comp (measurable_id.add_const r)
  rw [hmap (fun u ↦ φ (u + r)) hψr, hmap φ hφ]
  set g : ℝ → ℝ≥0∞ := fun u ↦
    (A.indicator (1 : Measure ℝ × T → ℝ≥0∞)) (latticePair t₀ u)
  have hgper : ∀ u : ℝ, g (u + 1) = g u := by
    intro u
    simp only [g, latticePair]
    rw [latticeMeasure_add_one]
  have hshift := setLIntegral_shift_periodic hgper r
  calc
    ∫⁻ u in Set.Ico 0 1,
        (A.indicator (1 : Measure ℝ × T → ℝ≥0∞)) (latticePair t₀ (u + r)) ∂volume
        = ∫⁻ u in Set.Ico 0 1, g (u + r) ∂volume := rfl
    _ = ∫⁻ u in Set.Ico 0 1, g u ∂volume := hshift
    _ = ∫⁻ u in Set.Ico 0 1,
          (A.indicator (1 : Measure ℝ × T → ℝ≥0∞)) (latticePair t₀ u) ∂volume := rfl

/-- Twice the law of the stationary unit lattice with a fixed mark is a finite time-stationary
law. -/
private lemma isTimeStationaryLaw_lattice {T : Type*} [MeasurableSpace T] [AddAction ℝ T]
    [MeasurableVAdd₂ ℝ T] (t₀ : T) (ht₀ : ∀ r : ℝ, r +ᵥ t₀ = t₀) :
    IsTimeStationaryLaw
      ((2 : ℝ≥0∞) • ((volume.restrict (Set.Ico 0 1)).map (latticePair t₀))) := by
  let μ0 : Measure ℝ := volume.restrict (Set.Ico 0 1)
  let φ : ℝ → Measure ℝ × T := latticePair t₀
  let P0 : Measure (Measure ℝ × T) := μ0.map φ
  let Q : Measure (Measure ℝ × T) := (2 : ℝ≥0∞) • P0
  have hφ : Measurable φ := measurable_latticePair t₀
  have hvadd_on_lattice (u r : ℝ) :
      Measure.vaddPair (S := ℝ) (T := T) r (latticePair t₀ u) = latticePair t₀ (u + r) := by
    change ((latticeMeasure u).map (fun x : ℝ => r +ᵥ x), r +ᵥ t₀) =
      (latticeMeasure (u + r), t₀)
    rw [Prod.mk.injEq]
    constructor
    · have hcoe : (fun x : ℝ ↦ r +ᵥ x) = (fun x : ℝ ↦ r + x) := by
        funext x
        exact vadd_eq_add r x
      rw [hcoe, latticeMeasure_map_add]
    · rw [ht₀ r]
  have hQmap (r : ℝ) : Q.map (Measure.vaddPair r) = Q := by
    calc
      Q.map (Measure.vaddPair r) = ((2 : ℝ≥0∞) • P0).map (Measure.vaddPair r) := rfl
      _ = (2 : ℝ≥0∞) • (P0.map (Measure.vaddPair r)) :=
            Measure.map_smul (2 : ℝ≥0∞) (measurable_vaddPair_const r).aemeasurable
      _ = (2 : ℝ≥0∞) • ((μ0.map φ).map (Measure.vaddPair r)) := rfl
      _ = (2 : ℝ≥0∞) • (μ0.map ((Measure.vaddPair r) ∘ φ)) := by
            rw [Measure.map_map (measurable_vaddPair_const r) hφ]
      _ = (2 : ℝ≥0∞) • (μ0.map (fun u ↦ latticePair t₀ (u + r))) := by
            congr 2
            funext u
            exact hvadd_on_lattice u r
      _ = (2 : ℝ≥0∞) • P0 := by
            rw [map_latticePair_shift_eq t₀ r]
  have hstat : IsVAddStationaryPair ℝ (Prod.fst : Measure ℝ × T → Measure ℝ) Prod.snd Q := by
    intro r
    change IdentDistrib (fun z : Measure ℝ × T ↦ Measure.vaddPair r z) id Q Q
    refine ⟨(measurable_vaddPair_const r).aemeasurable, aemeasurable_id, ?_⟩
    rw [hQmap r]
    simp
  have hbf : ∀ᵐ z ∂Q, z.1.IsBoundedlyFinite := by
    change ∀ᵐ z ∂((2 : ℝ≥0∞) • P0), z.1.IsBoundedlyFinite
    rw [Measure.ae_ennreal_smul_measure_eq (c := 2) (by simp)]
    change ∀ᵐ z ∂(μ0.map φ), z.1.IsBoundedlyFinite
    have hmeas_set : MeasurableSet {z : Measure ℝ × T | z.1.IsBoundedlyFinite} :=
      (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := ℝ)).preimage measurable_fst
    rw [ae_map_iff hφ.aemeasurable hmeas_set]
    exact Filter.Eventually.of_forall fun u ↦ latticeMeasure_isBoundedlyFinite u
  have hsimple : ∀ᵐ z ∂Q, z.1.IsSimplePointMeasure := by
    change ∀ᵐ z ∂((2 : ℝ≥0∞) • P0), z.1.IsSimplePointMeasure
    rw [Measure.ae_ennreal_smul_measure_eq (c := 2) (by simp)]
    change ∀ᵐ z ∂(μ0.map φ), z.1.IsSimplePointMeasure
    have hmeas_set : MeasurableSet {z : Measure ℝ × T | z.1.IsSimplePointMeasure} :=
      (Kallenberg.Internal.PointProcesses.measurableSet_isSimplePointMeasure (S := ℝ)).preimage measurable_fst
    rw [ae_map_iff hφ.aemeasurable hmeas_set]
    exact Filter.Eventually.of_forall fun u ↦ latticeMeasure_isSimplePointMeasure u
  exact ⟨hbf, hsimple, hstat⟩

end LatticeStationary

section TimeToCycle

/-- The Palm measure of the doubled shifted unit lattice on `[0, 1)` is twice the Dirac mass at
the unshifted lattice. -/
private lemma timeToCycle_lattice {T : Type*} [MeasurableSpace T] [AddAction ℝ T]
    [MeasurableVAdd₂ ℝ T] (t₀ : T) (ht₀ : ∀ r : ℝ, r +ᵥ t₀ = t₀) :
    timeToCycle ((2 : ℝ≥0∞) • ((volume.restrict (Set.Ico 0 1)).map (latticePair t₀)))
      = (2 : ℝ≥0∞) • Measure.dirac (latticeMeasure 0, t₀) := by
  let B : Set ℝ := Set.Ico 0 1
  let μ0 : Measure ℝ := volume.restrict B
  let φ : ℝ → Measure ℝ × T := latticePair t₀
  let P0 : Measure (Measure ℝ × T) := μ0.map φ
  let Q : Measure (Measure ℝ × T) := (2 : ℝ≥0∞) • P0
  let K : Measure ℝ × T → Measure (Measure ℝ × T) := fun z =>
    ((z.1.restrict B).map fun x => Measure.vaddPair (-x) z)
  let K' : Measure ℝ × T → Measure (Measure ℝ × T) := fun z =>
    palmMeasureOnMap B (z.1.boundedlyFiniteVersion, z.2)
  have hφ : Measurable φ := measurable_latticePair t₀
  have hKφ : ∀ u ∈ B, K (φ u) = Measure.dirac (latticeMeasure 0, t₀) := by
    intro u hu
    obtain ⟨hu0, hu1⟩ := hu
    simp only [K, φ, latticePair]
    rw [latticeMeasure_restrict_Ico_eq_dirac u hu0 hu1]
    rw [map_dirac_real]
    congr 1
    change ((latticeMeasure u).map (fun x : ℝ => -u +ᵥ x), -u +ᵥ t₀) =
      (latticeMeasure 0, t₀)
    rw [Prod.mk.injEq]
    constructor
    · have hcoe : (fun x : ℝ => -u +ᵥ x) = (fun x : ℝ => -u + x) := by
        funext x
        exact vadd_eq_add (-u) x
      rw [hcoe, latticeMeasure_map_add]
      simp
    · exact ht₀ (-u)
  have hK'meas : Measurable K' := by
    have hbf : Measurable fun z : Measure ℝ × T => z.1.boundedlyFiniteVersion :=
      Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp measurable_fst
    have hpair : Measurable fun z : Measure ℝ × T =>
        (z.1.boundedlyFiniteVersion, z.2) := hbf.prodMk measurable_snd
    exact (measurable_palmMeasureOnMap (T := T) measurableSet_Ico).comp hpair
  have hK_ae : K =ᵐ[Q] K' := by
    have hbf_Q : ∀ᵐ z ∂Q, z.1.IsBoundedlyFinite :=
      (isTimeStationaryLaw_lattice t₀ ht₀).ae_isBoundedlyFinite
    filter_upwards [hbf_Q] with z hz
    simp only [K, K', palmMeasureOnMap]
    rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hz]
  have hK'P0 : AEMeasurable K' P0 := hK'meas.aemeasurable
  have hK'Q : AEMeasurable K' Q := hK'meas.aemeasurable
  have hKφ_ae : (fun u ↦ K' (φ u)) =ᵐ[μ0]
      fun _ ↦ Measure.dirac (latticeMeasure 0, t₀) := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
    have hbfu : (latticeMeasure u).IsBoundedlyFinite := latticeMeasure_isBoundedlyFinite u
    have hK'eq : K' (φ u) = K (φ u) := by
      simp only [K', K, φ, latticePair, palmMeasureOnMap]
      rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hbfu]
    rw [hK'eq]
    exact hKφ u hu
  have htime : timeToCycle Q = (2 : ℝ≥0∞) • Measure.dirac (latticeMeasure 0, t₀) := by
    change (Q.bind K) = _
    rw [Measure.bind_congr_right hK_ae]
    calc
      Q.bind K' = ((2 : ℝ≥0∞) • P0).bind K' := rfl
      _ = (2 : ℝ≥0∞) • (P0.bind K') := Measure.bind_smul (2 : ℝ≥0∞) P0 hK'P0
      _ = (2 : ℝ≥0∞) • (μ0.bind (fun u ↦ K' (φ u))) := by
            rw [show P0 = μ0.map φ from rfl, Measure.bind_map hφ.aemeasurable hK'P0]
      _ = (2 : ℝ≥0∞) • (μ0.bind (fun _ ↦ Measure.dirac (latticeMeasure 0, t₀))) := by
            rw [Measure.bind_congr_right hKφ_ae]
      _ = (2 : ℝ≥0∞) • (μ0 Set.univ • Measure.dirac (latticeMeasure 0, t₀)) := by
            rw [Measure.bind_const]
      _ = (2 : ℝ≥0∞) • Measure.dirac (latticeMeasure 0, t₀) := by
            have huniv : μ0 Set.univ = 1 := by
              simp [μ0, B]
            rw [huniv, one_smul]
  exact htime

/-- The doubled shifted unit lattice is almost surely nonzero. -/
private lemma lattice_ae_ne_zero {T : Type*} [MeasurableSpace T] [AddAction ℝ T]
    [MeasurableVAdd₂ ℝ T] (t₀ : T) :
    ∀ᵐ z ∂((2 : ℝ≥0∞) • ((volume.restrict (Set.Ico 0 1)).map (latticePair t₀))),
      z.1 ≠ 0 := by
  let μ0 : Measure ℝ := volume.restrict (Set.Ico 0 1)
  let φ : ℝ → Measure ℝ × T := latticePair t₀
  let P0 : Measure (Measure ℝ × T) := μ0.map φ
  let Q : Measure (Measure ℝ × T) := (2 : ℝ≥0∞) • P0
  have hφ : Measurable φ := measurable_latticePair t₀
  have hset : MeasurableSet {z : Measure ℝ × T | z.1 ≠ 0} := measurableSet_measure_ne_zero.preimage measurable_fst
  change ∀ᵐ z ∂Q, z.1 ≠ 0
  change ∀ᵐ z ∂((2 : ℝ≥0∞) • P0), z.1 ≠ 0
  rw [Measure.ae_ennreal_smul_measure_eq (c := 2) (by simp)]
  change ∀ᵐ z ∂(μ0.map φ), z.1 ≠ 0
  rw [ae_map_iff hφ.aemeasurable hset]
  exact Filter.Eventually.of_forall fun u ↦ latticeMeasure_ne_zero u

end TimeToCycle

/-- Counterexample for Theorem 31.4 of [kallenberg2021]: the condition `E t_1(ξ) = 1` does not hold
for all the time-stationary pseudo-laws with `ξ ≠ 0`, but only for those of mass `1`. If `T` has a
point that is fixed by the shifts, twice the law of a stationary lattice is a counterexample. -/
theorem exists_isTimeStationaryLaw_lintegral_orderedPoint_timeToCycle_eq_two {T : Type*} [MeasurableSpace T]
    [AddAction ℝ T] [MeasurableVAdd₂ ℝ T] {t₀ : T} (ht₀ : ∀ r : ℝ, r +ᵥ t₀ = t₀) :
    ∃ Q : Measure (Measure ℝ × T), IsFiniteMeasure Q ∧ IsTimeStationaryLaw Q ∧
      (∀ᵐ z ∂Q, z.1 ≠ 0) ∧
      ∫⁻ z, (orderedPoint z.1 1).toENNReal ∂(timeToCycle Q) = 2 := by
  let μ0 : Measure ℝ := volume.restrict (Set.Ico 0 1)
  let φ : ℝ → Measure ℝ × T := latticePair t₀
  let Q : Measure (Measure ℝ × T) := (2 : ℝ≥0∞) • (μ0.map φ)
  have hfin : IsFiniteMeasure Q := by
    have hμ0 : IsFiniteMeasure μ0 := ⟨by simp [μ0]⟩
    have hP0 : IsFiniteMeasure (μ0.map φ) := Measure.isFiniteMeasure_map μ0 φ
    exact (μ0.map φ).smul_finite (by simp)
  have hstat : IsTimeStationaryLaw Q := isTimeStationaryLaw_lattice t₀ ht₀
  have hne : ∀ᵐ z ∂Q, z.1 ≠ 0 := lattice_ae_ne_zero t₀
  have hint : ∫⁻ z, (orderedPoint z.1 1).toENNReal ∂(timeToCycle Q) = 2 := by
    change ∫⁻ z, (orderedPoint z.1 1).toENNReal
      ∂(timeToCycle ((2 : ℝ≥0∞) • ((volume.restrict (Set.Ico 0 1)).map (latticePair t₀)))) = 2
    rw [timeToCycle_lattice t₀ ht₀]
    have hmeas_g : Measurable fun z : Measure ℝ × T => (orderedPoint z.1 1).toENNReal :=
      (measurable_orderedPoint 1).ereal_toENNReal.comp measurable_fst
    rw [lintegral_smul_measure, lintegral_dirac' (latticeMeasure 0, t₀) hmeas_g]
    have hord : orderedPoint (latticeMeasure 0) 1 = (1 : EReal) := by
      have ha : StrictMono (fun k : ℤ => (k : ℝ)) := by
        intro i j hij
        change (i : ℝ) < (j : ℝ)
        exact_mod_cast hij
      have h := orderedPoint_sum_dirac (a := fun k : ℤ => (k : ℝ)) ha (by simp) (by simp) 1
      unfold latticeMeasure
      simpa using h
    rw [hord]
    have h1 : (1 : EReal).toENNReal = (1 : ℝ≥0∞) := by
      change (((1 : ℝ) : EReal).toENNReal) = (1 : ℝ≥0∞)
      rw [EReal.real_coe_toENNReal]
      norm_num
    rw [h1]
    norm_num
  exact ⟨Q, hfin, hstat, hne, hint⟩

section CycleToTime

/-- The kernel of `cycleToTime` with the measure replaced by its boundedly finite version. -/
private noncomputable def cycleKernelMap {T : Type*} [MeasurableSpace T] [AddAction ℝ T]
    (p : BoundedlyFiniteMeasure ℝ × T) : Measure (Measure ℝ × T) :=
  (volume.restrict {r : ℝ | 0 < r ∧ (r : EReal) < orderedPoint (p.1 : Measure ℝ) 1}).map
    fun r => Measure.vaddPair (-r) ((p.1 : Measure ℝ), p.2)

private lemma measurable_cycleKernelMap {T : Type*} [MeasurableSpace T] [AddAction ℝ T]
    [MeasurableVAdd₂ ℝ T] : Measurable (cycleKernelMap (T := T)) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hv : Measurable fun q : (BoundedlyFiniteMeasure ℝ × T) × ℝ => Measure.vaddPair (-q.2) ((q.1.1 : Measure ℝ), q.1.2) :=
    measurable_vaddPair_boundedlyFinite.comp (measurable_snd.neg.prodMk measurable_fst)
  have hS : MeasurableSet {q : (BoundedlyFiniteMeasure ℝ × T) × ℝ |
      0 < q.2 ∧ (q.2 : EReal) < orderedPoint (q.1.1 : Measure ℝ) 1} :=
    (measurableSet_Ioi.preimage measurable_snd).inter (measurableSet_lt (measurable_coe_real_ereal.comp measurable_snd)
      ((measurable_orderedPoint 1).comp (measurable_subtype_coe.comp measurable_fst.fst)))
  convert measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) ((hv hA).inter hS) using 1
  funext p
  have hp : Measurable (fun r : ℝ => Measure.vaddPair (-r) ((p.1 : Measure ℝ), p.2)) :=
    measurable_vaddPair_neg_of_isBoundedlyFinite p.1.2
  rw [cycleKernelMap, Measure.map_apply hp hA, Measure.restrict_apply (hp hA)]
  rfl

/-- The integral of a function against the boundedly finite cycle kernel. -/
private lemma lintegral_cycleKernelMap {T : Type*} [MeasurableSpace T] [AddAction ℝ T]
    [MeasurableVAdd₂ ℝ T] (p : BoundedlyFiniteMeasure ℝ × T)
    {F : Measure ℝ × T → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂(cycleKernelMap p) =
      ∫⁻ r in {r : ℝ | 0 < r ∧ (r : EReal) < orderedPoint (p.1 : Measure ℝ) 1},
        F (Measure.vaddPair (-r) ((p.1 : Measure ℝ), p.2)) ∂volume := by
  have hfr : Measurable (fun r : ℝ => Measure.vaddPair (-r) ((p.1 : Measure ℝ), p.2)) :=
      measurable_vaddPair_neg_of_isBoundedlyFinite p.1.2
  unfold cycleKernelMap
  exact lintegral_map hF hfr

/-- The integral against `cycleToTime Q` as an iterated integral over the cycle and time. -/
theorem lintegral_cycleToTime {T : Type*} [MeasurableSpace T] [AddAction ℝ T]
    [MeasurableVAdd₂ ℝ T] {Q : Measure (Measure ℝ × T)}
    (hbf : ∀ᵐ z ∂Q, z.1.IsBoundedlyFinite)
    {F : Measure ℝ × T → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y ∂(cycleToTime Q) =
      ∫⁻ z, ∫⁻ r in {r : ℝ | 0 < r ∧ (r : EReal) < orderedPoint z.1 1},
        F (Measure.vaddPair (-r) z) ∂volume ∂Q := by
  let K : Measure ℝ × T → Measure (Measure ℝ × T) := fun z =>
    (volume.restrict {r : ℝ | 0 < r ∧ (r : EReal) < orderedPoint z.1 1}).map
      fun r => Measure.vaddPair (-r) z
  let K' : Measure ℝ × T → Measure (Measure ℝ × T) := fun z =>
    cycleKernelMap (z.1.boundedlyFiniteVersion, z.2)
  have hK'meas : Measurable K' := by
    have hbfmeas : Measurable fun z : Measure ℝ × T => z.1.boundedlyFiniteVersion :=
      Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp measurable_fst
    exact (measurable_cycleKernelMap (T := T)).comp (hbfmeas.prodMk measurable_snd)
  have hK_ae : K =ᵐ[Q] K' := by
    filter_upwards [hbf] with z hz
    simp only [K, K', cycleKernelMap]
    rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hz]
  have hK_aem : AEMeasurable K Q := hK'meas.aemeasurable.congr hK_ae.symm
  calc
    ∫⁻ y, F y ∂(cycleToTime Q)
        = ∫⁻ y, F y ∂(Q.bind K) := rfl
    _ = ∫⁻ z, ∫⁻ y, F y ∂(K z) ∂Q := Measure.lintegral_bind hK_aem hF.aemeasurable
    _ = ∫⁻ z, ∫⁻ y, F y ∂(K' z) ∂Q := by
          apply lintegral_congr_ae
          filter_upwards [hK_ae] with z hz
          rw [hz]
    _ = ∫⁻ z, ∫⁻ r in {r : ℝ | 0 < r ∧ (r : EReal) <
            orderedPoint ((z.1.boundedlyFiniteVersion : Measure ℝ)) 1},
          F (Measure.vaddPair (-r) ((z.1.boundedlyFiniteVersion : Measure ℝ), z.2)) ∂volume ∂Q := by
          apply lintegral_congr
          intro z
          exact lintegral_cycleKernelMap (F := F) (z.1.boundedlyFiniteVersion, z.2) hF
    _ = ∫⁻ z, ∫⁻ r in {r : ℝ | 0 < r ∧ (r : EReal) < orderedPoint z.1 1},
          F (Measure.vaddPair (-r) z) ∂volume ∂Q := by
          apply lintegral_congr_ae
          filter_upwards [hbf] with z hz
          rw [Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hz]

/-- The Lebesgue measure of the elapsed times `{r : 0 < r < x}` is `x.toENNReal`. -/
private lemma volume_setOf_pos_lt_ereal (x : EReal) :
    (volume {r : ℝ | 0 < r ∧ (r : EReal) < x}) = x.toENNReal := by
  induction x using EReal.rec with
  | bot => simp
  | top =>
    have hset : {r : ℝ | 0 < r ∧ (r : EReal) < (⊤ : EReal)} = Set.Ioi 0 := by
      ext r
      simp
    rw [hset, Real.volume_Ioi]
    simp
  | coe y =>
    by_cases hy : 0 < y
    · have hset : {r : ℝ | 0 < r ∧ (r : EReal) < (y : EReal)} = Set.Ioo 0 y := by
        ext r
        simp [EReal.coe_lt_coe_iff]
      rw [hset, Real.volume_Ioo, sub_zero, EReal.real_coe_toENNReal]
    · have hset : {r : ℝ | 0 < r ∧ (r : EReal) < (y : EReal)} = ∅ := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hr0 hry
        have hry' : r < y := EReal.coe_lt_coe_iff.1 hry
        linarith
      rw [hset, measure_empty]
      symm
      exact EReal.toENNReal_of_nonpos (by exact_mod_cast le_of_not_gt hy)

/-- The total mass of `cycleToTime Q` is the integral of the first positive point. -/
theorem cycleToTime_univ_eq_lintegral_orderedPoint {T : Type*} [MeasurableSpace T]
    [AddAction ℝ T] [MeasurableVAdd₂ ℝ T] {Q : Measure (Measure ℝ × T)}
    (hbf : ∀ᵐ z ∂Q, z.1.IsBoundedlyFinite) :
    cycleToTime Q Set.univ = ∫⁻ z, (orderedPoint z.1 1).toENNReal ∂Q := by
  rw [← lintegral_one (μ := cycleToTime Q),
    lintegral_cycleToTime hbf (measurable_const (α := ℝ≥0∞) (β := Measure ℝ × T) (a := 1))]
  apply lintegral_congr
  intro z
  rw [setLIntegral_one, volume_setOf_pos_lt_ereal]

/-- On a locally finite simple point measure with infinitely many points on both sides, shifting
by minus the `n`-th point moves the indexing by `n`. -/
theorem orderedPoint_vaddPair_neg_orderedPoint {T : Type*} [MeasurableSpace T] [AddAction ℝ T]
    (z : Measure ℝ × T) (hbf : z.1.IsBoundedlyFinite) (hs : z.1.IsSimplePointMeasure)
    (hpos : z.1 (Set.Ioi 0) = ∞) (hneg : z.1 (Set.Iic 0) = ∞) (n m : ℤ) :
    orderedPoint (Measure.vaddPair (-(orderedPoint z.1 n).toReal) z).1 m =
      (((orderedPoint z.1 (m + n)).toReal - (orderedPoint z.1 n).toReal : ℝ) : EReal) := by
  obtain ⟨a, ha, ha0, ha1, -, -, hμ⟩ :=
    exists_strictMono_sum_dirac_of_isSimplePointMeasure hbf hs hpos hneg
  have hord : ∀ n : ℤ, orderedPoint z.1 n = (a n : EReal) := by
    intro n
    rw [hμ, orderedPoint_sum_dirac ha ha0 ha1 n]
  have hn_toReal : (orderedPoint z.1 n).toReal = a n := by
    rw [hord n]
    simp
  have hv : (Measure.vaddPair (-(orderedPoint z.1 n).toReal) z).1 =
      (Measure.sum fun k : ℤ ↦ Measure.dirac (a k)).map (fun x : ℝ ↦ -a n + x) := by
    change z.1.map (fun x : ℝ ↦ -(orderedPoint z.1 n).toReal +ᵥ x) = _
    rw [hn_toReal, hμ]
    congr 1
  rw [hv, orderedPoint_map_add_neg_sum_dirac ha n m, hord (m + n), hord n]
  simp

/-- A simple locally finite point measure with an atom at `0` and infinitely many points on both
sides has its zeroth ordered point at `0`. -/
theorem orderedPoint_zero_of_singleton_zero_eq_one {μ : Measure ℝ}
    (hbf : μ.IsBoundedlyFinite) (hs : μ.IsSimplePointMeasure)
    (hpos : μ (Set.Ioi 0) = ∞) (hneg : μ (Set.Iic 0) = ∞) (h0 : μ {0} = 1) :
    orderedPoint μ 0 = 0 := by
  obtain ⟨a, ha, ha0, ha1, -, -, hμ⟩ :=
    exists_strictMono_sum_dirac_of_isSimplePointMeasure hbf hs hpos hneg
  have hord : ∀ n : ℤ, orderedPoint μ n = (a n : EReal) := by
    intro n
    rw [hμ, orderedPoint_sum_dirac ha ha0 ha1 n]
  have hsum0 : (Measure.sum fun k : ℤ ↦ Measure.dirac (a k)) {0} = 1 := by
    rw [← hμ]
    exact h0
  have ha0eq : a 0 = 0 := eq_zero_of_sum_dirac_singleton_zero_eq_one ha ha0 ha1 hsum0
  rw [hord 0, ha0eq]
  simp

/-- A measurable set avoided by every shift of a good cycle has zero `cycleToTime` measure. -/
private lemma cycleToTime_eq_zero_of_ae_forall_vaddPair_notMem {T : Type*} [MeasurableSpace T]
    [AddAction ℝ T] [MeasurableVAdd₂ ℝ T] {Q : Measure (Measure ℝ × T)}
    (hbf : ∀ᵐ z ∂Q, z.1.IsBoundedlyFinite) {B : Set (Measure ℝ × T)} (hB : MeasurableSet B)
    (hgood : ∀ᵐ z ∂Q, ∀ r : ℝ, Measure.vaddPair (-r) z ∉ B) :
    cycleToTime Q B = 0 := by
  let F : Measure ℝ × T → ℝ≥0∞ := B.indicator (1 : Measure ℝ × T → ℝ≥0∞)
  have hF : Measurable F :=
    (measurable_const (α := ℝ≥0∞) (β := Measure ℝ × T) (a := 1)).indicator hB
  have h1 : cycleToTime Q B = ∫⁻ a, F a ∂(cycleToTime Q) :=
    (lintegral_indicator_one hB).symm
  rw [h1, lintegral_cycleToTime hbf hF]
  have hinner : ∀ᵐ z ∂Q,
      (∫⁻ r in {r : ℝ | 0 < r ∧ (r : EReal) < orderedPoint z.1 1},
        F (Measure.vaddPair (-r) z) ∂volume) = 0 := by
    filter_upwards [hgood] with z hz
    have hzero : (fun r : ℝ => F (Measure.vaddPair (-r) z)) = fun _ => 0 := by
      funext r
      exact Set.indicator_of_notMem (hz r) 1
    rw [hzero]
    simp
  rw [lintegral_congr_ae hinner]
  simp

/-- Almost every cycle-time measure is boundedly finite. -/
theorem ae_isBoundedlyFinite_cycleToTime {T : Type*} [MeasurableSpace T] [AddAction ℝ T]
    [MeasurableVAdd₂ ℝ T] {Q : Measure (Measure ℝ × T)} (hQ : IsCycleStationaryLaw Q) :
    ∀ᵐ z ∂(cycleToTime Q), z.1.IsBoundedlyFinite := by
  rw [ae_iff]
  change cycleToTime Q {z : Measure ℝ × T | ¬ z.1.IsBoundedlyFinite} = 0
  have hB : MeasurableSet {z : Measure ℝ × T | ¬ z.1.IsBoundedlyFinite} :=
    ((BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := ℝ)).preimage measurable_fst).compl
  apply cycleToTime_eq_zero_of_ae_forall_vaddPair_notMem hQ.ae_isBoundedlyFinite hB
  filter_upwards [hQ.ae_isBoundedlyFinite] with z hz r
  intro hmem
  apply hmem
  exact isBoundedlyFinite_map_add_left hz (-r)

/-- Almost every cycle-time measure is a simple point measure. -/
theorem ae_isSimplePointMeasure_cycleToTime {T : Type*} [MeasurableSpace T] [AddAction ℝ T]
    [MeasurableVAdd₂ ℝ T] {Q : Measure (Measure ℝ × T)} (hQ : IsCycleStationaryLaw Q) :
    ∀ᵐ z ∂(cycleToTime Q), z.1.IsSimplePointMeasure := by
  rw [ae_iff]
  change cycleToTime Q {z : Measure ℝ × T | ¬ z.1.IsSimplePointMeasure} = 0
  have hB : MeasurableSet {z : Measure ℝ × T | ¬ z.1.IsSimplePointMeasure} :=
    ((Kallenberg.Internal.PointProcesses.measurableSet_isSimplePointMeasure (S := ℝ)).preimage measurable_fst).compl
  apply cycleToTime_eq_zero_of_ae_forall_vaddPair_notMem hQ.ae_isBoundedlyFinite hB
  filter_upwards [hQ.ae_isSimplePointMeasure] with z hz r
  intro hmem
  apply hmem
  exact isSimplePointMeasure_map_add_left hz (-r)

/-- Almost every cycle-time measure has infinitely many points on both sides of `0`. -/
theorem ae_eq_top_cycleToTime {T : Type*} [MeasurableSpace T] [AddAction ℝ T]
    [MeasurableVAdd₂ ℝ T] {Q : Measure (Measure ℝ × T)} (hQ : IsCycleStationaryLaw Q) :
    ∀ᵐ z ∂(cycleToTime Q), z.1 (Set.Ioi 0) = ∞ ∧ z.1 (Set.Iic 0) = ∞ := by
  rw [ae_iff]
  let B : Set (Measure ℝ × T) := {z | ¬ (z.1 (Set.Ioi 0) = ∞ ∧ z.1 (Set.Iic 0) = ∞)}
  have hB : MeasurableSet B := by
    have hIoi : MeasurableSet {z : Measure ℝ × T | z.1 (Set.Ioi 0) = ∞} :=
      ((Measure.measurable_coe measurableSet_Ioi).comp measurable_fst) (measurableSet_singleton ∞)
    have hIic : MeasurableSet {z : Measure ℝ × T | z.1 (Set.Iic 0) = ∞} :=
      ((Measure.measurable_coe measurableSet_Iic).comp measurable_fst) (measurableSet_singleton ∞)
    exact (hIoi.inter hIic).compl
  change cycleToTime Q B = 0
  apply cycleToTime_eq_zero_of_ae_forall_vaddPair_notMem hQ.ae_isBoundedlyFinite hB
  filter_upwards [hQ.ae_isBoundedlyFinite, hQ.ae_eq_top] with z hbf htop r
  dsimp only [B, Set.mem_ofPred_eq]
  rw [not_not]
  exact ⟨measure_Ioi_map_add_eq_top hbf (-r) htop.1, measure_Iic_map_add_eq_top hbf (-r) htop.2⟩

end CycleToTime

end Kallenberg.Internal.PalmMeasures
