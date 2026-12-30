/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.SymmetricUnder

/-! # SymmetricPointProcess

Basic symmetry lemmas for point processes: moving finitely many points changes an event by a null
set, and a symmetric point process gives zero mass almost surely to every measurable null set. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval Asymptotics

namespace Kallenberg.Internal.PointProcesses

private noncomputable def collapsePoint {S : Type*} (x0 : S) (N : Set S) : S → S := by
  classical
  exact fun s => if s ∈ N then x0 else s

private lemma measurable_collapsePoint {S : Type*} [MeasurableSpace S]
    {N : Set S} (hN : MeasurableSet N) (x0 : S) : Measurable (collapsePoint x0 N) := by
  classical
  exact Measurable.ite hN measurable_const measurable_id

private lemma measurePreserving_collapsePoint {S : Type*} [MeasurableSpace S]
    {μ : Measure S} {N : Set S} (hN : MeasurableSet N) (hN0 : μ N = 0) (x0 : S) :
    MeasurePreserving (collapsePoint x0 N) μ μ := by
  have hae : ∀ᵐ s ∂μ, s ∉ N := by
    rw [ae_iff]
    have hset : {s : S | ¬ s ∉ N} = N := by ext s; simp
    rwa [hset]
  have hEq : collapsePoint x0 N =ᵐ[μ] id := by
    filter_upwards [hae] with s hs
    simp [collapsePoint, hs]
  refine ⟨measurable_collapsePoint hN x0, ?_⟩
  rw [Measure.map_congr hEq, Measure.map_id]

private noncomputable def swapPoints {S : Type*} (x y : S) : S → S := by
  classical
  exact fun s => if s = x then y else if s = y then x else s

private lemma measurable_swapPoints {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (x y : S) : Measurable (swapPoints x y) := by
  classical
  exact Measurable.ite (measurableSet_singleton x) measurable_const
    (Measurable.ite (measurableSet_singleton y) measurable_const measurable_id)

private lemma measurePreserving_swapPoints {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    {μ : Measure S} [NullSingletonClass μ] (x y : S) :
    MeasurePreserving (swapPoints x y) μ μ := by
  have hxy : μ {x, y} = 0 := by
    rw [show ({x, y} : Set S) = {x} ∪ {y} by ext s; simp; tauto]
    exact measure_union_null (measure_singleton x) (measure_singleton y)
  have hae : ∀ᵐ s ∂μ, s ∉ ({x, y} : Set S) := by
    rw [ae_iff]
    have hset : {s : S | ¬ s ∉ ({x, y} : Set S)} = {x, y} := by
      ext s; simp only [Set.mem_ofPred_eq, not_not, Set.mem_insert_iff, Set.mem_singleton_iff]
    rwa [hset]
  have hEq : swapPoints x y =ᵐ[μ] id := by
    filter_upwards [hae] with s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
    change swapPoints x y s = s
    simp [swapPoints, hs.1, hs.2]
  refine ⟨measurable_swapPoints x y, ?_⟩
  rw [Measure.map_congr hEq, Measure.map_id]

private lemma ae_apply_singleton_eq_zero_of_isSymmetricUnder {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] {ξ : Ω → Measure S} {μ : Measure S} [NullSingletonClass μ] (hμ : μ ≠ 0)
    (hξ : IsPointProcess ξ P) (h : IsSymmetricUnder ξ μ P) (x : S) :
    ∀ᵐ ω ∂P, ξ ω {x} = 0 := by
  have hy : ∃ y : S, y ≠ x := by
    by_contra hcon
    have hcon' : ∀ y : S, y = x := by
      intro y
      by_contra hyx
      exact hcon ⟨y, hyx⟩
    have hU : ({x} : Set S) = Set.univ := Set.eq_univ_of_forall (fun s => hcon' s)
    have hμ0 : μ Set.univ = 0 := by
      rw [← hU]
      exact measure_singleton x
    exact hμ (Measure.measure_univ_eq_zero.1 hμ0)
  obtain ⟨y, hyx⟩ := hy
  have hsw := h (swapPoints x y) (measurePreserving_swapPoints x y)
  have hswEval := hsw.comp (Measure.measurable_coe (measurableSet_singleton x))
  have hpre_swap : swapPoints x y ⁻¹' {x} = {y} := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, swapPoints]
    by_cases hsx : s = x
    · subst hsx
      simp [eq_comm]
    · by_cases hsy : s = y
      · subst hsy
        simp [hsx]
      · simp [hsx, hsy]
  have hswEval' : IdentDistrib (fun ω => ξ ω {y}) (fun ω => ξ ω {x}) P P := by
    have hmap_apply : ∀ ω, (ξ ω).map (swapPoints x y) {x} =
        ξ ω (swapPoints x y ⁻¹' {x}) :=
      fun ω => Measure.map_apply (measurable_swapPoints x y) (measurableSet_singleton x)
    simpa [Function.comp_def, hpre_swap, hmap_apply] using hswEval
  let N : Set S := {x} ∪ {y}
  have hNmeas : MeasurableSet N := (measurableSet_singleton x).union (measurableSet_singleton y)
  have hN0 : μ N = 0 := measure_union_null (measure_singleton x) (measure_singleton y)
  have hcol := h (collapsePoint x N) (measurePreserving_collapsePoint hNmeas hN0 x)
  have hcolEval := hcol.comp (Measure.measurable_coe (measurableSet_singleton x))
  have hpre_col : collapsePoint x N ⁻¹' {x} = N := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, collapsePoint]
    by_cases hs : s ∈ N
    · simp [hs]
    · have hsx : s ≠ x := fun h => hs (by simp [N, h])
      simp [hs, hsx]
  have hcolEval' : IdentDistrib (fun ω => ξ ω N) (fun ω => ξ ω {x}) P P := by
    have hmap_apply : ∀ ω, (ξ ω).map (collapsePoint x N) {x} =
        ξ ω (collapsePoint x N ⁻¹' {x}) :=
      fun ω => Measure.map_apply (measurable_collapsePoint hNmeas x) (measurableSet_singleton x)
    simpa [Function.comp_def, hpre_col, hmap_apply] using hcolEval
  have hle : ∀ ω, ξ ω {x} ≤ ξ ω N := fun ω => measure_mono (by simp [N])
  have hae_eq : ∀ᵐ ω ∂P, ξ ω N = ξ ω {x} :=
    (ae_eq_of_identDistrib_of_le hcolEval'.symm (ae_of_all _ hle)).mono fun ω h => h.symm
  have hNsplit : ∀ ω, ξ ω N = ξ ω {x} + ξ ω {y} := by
    intro ω
    have hdisj : Disjoint ({x} : Set S) ({y} : Set S) := by
      rw [Set.disjoint_singleton]
      exact hyx.symm
    exact measure_union hdisj (measurableSet_singleton y)
  have hae_y : ∀ᵐ ω ∂P, ξ ω {y} = 0 := by
    filter_upwards [hae_eq, hξ.ae_isBoundedlyFinite] with ω hω hbf
    have hfin : ξ ω {x} ≠ ∞ :=
      ne_of_lt (hbf.measure_lt_top_of_isBounded Bornology.isBounded_singleton)
    have hsplit := hNsplit ω
    rw [hsplit] at hω
    exact (ENNReal.add_right_inj hfin).1 (by simpa using hω)
  have hmapl : P.map (fun ω => ξ ω {y}) = Measure.dirac 0 := by
    have hEq : (fun ω => ξ ω {y}) =ᵐ[P] (fun _ => (0 : ℝ≥0∞)) := hae_y
    rw [Measure.map_congr hEq, Measure.map_const]
    simp
  have hmapr : P.map (fun ω => ξ ω {x}) = Measure.dirac 0 := by
    rw [← hswEval'.map_eq, hmapl]
  have hmeasx : Measurable fun ω => ξ ω {x} :=
    (Measure.measurable_coe (measurableSet_singleton x)).comp hξ.measurable
  rw [ae_iff]
  have hpre : (fun ω => ξ ω {x}) ⁻¹' ({(0 : ℝ≥0∞)}ᶜ) = {ω | ¬ ξ ω {x} = 0} := by
    ext ω; simp
  rw [← hpre, ← Measure.map_apply hmeasx (measurableSet_singleton (0 : ℝ≥0∞)).compl, hmapr]
  simp

/-- A symmetric point process gives zero mass almost surely to every measurable set of measure zero.
-/
lemma ae_apply_eq_zero_of_measure_eq_zero_of_isSymmetricUnder {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] {ξ : Ω → Measure S} {μ : Measure S} [NullSingletonClass μ] (hμ : μ ≠ 0)
    (hξ : IsPointProcess ξ P) (h : IsSymmetricUnder ξ μ P) {N : Set S} (hN : MeasurableSet N)
    (hN0 : μ N = 0) :
    ∀ᵐ ω ∂P, ξ ω N = 0 := by
  by_cases hNe : N.Nonempty
  · obtain ⟨x0, hx0⟩ := hNe
    have hcol := h (collapsePoint x0 N) (measurePreserving_collapsePoint hN hN0 x0)
    have hcolEval := hcol.comp (Measure.measurable_coe (measurableSet_singleton x0))
    have hpre : collapsePoint x0 N ⁻¹' {x0} = N := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff, collapsePoint]
      by_cases hs : s ∈ N
      · simp [hs]
      · have hsne : s ≠ x0 := fun h => hs (h ▸ hx0)
        simp [hs, hsne]
    have hcolEval' : IdentDistrib (fun ω => ξ ω N) (fun ω => ξ ω {x0}) P P := by
      have hmap_apply : ∀ ω, (ξ ω).map (collapsePoint x0 N) {x0} =
          ξ ω (collapsePoint x0 N ⁻¹' {x0}) :=
        fun ω => Measure.map_apply (measurable_collapsePoint hN x0) (measurableSet_singleton x0)
      simpa [Function.comp_def, hpre, hmap_apply] using hcolEval
    have hsingle := ae_apply_singleton_eq_zero_of_isSymmetricUnder hμ hξ h x0
    have hmapx : P.map (fun ω => ξ ω {x0}) = Measure.dirac 0 := by
      have hEq : (fun ω => ξ ω {x0}) =ᵐ[P] (fun _ => (0 : ℝ≥0∞)) := hsingle
      rw [Measure.map_congr hEq, Measure.map_const]
      simp
    have hmapN : P.map (fun ω => ξ ω N) = Measure.dirac 0 := by
      rw [hcolEval'.map_eq, hmapx]
    have hmeasN : Measurable fun ω => ξ ω N :=
      (Measure.measurable_coe hN).comp hξ.measurable
    have haeN : ∀ᵐ ω ∂P, ξ ω N = 0 := by
      rw [ae_iff]
      have hpreN : (fun ω => ξ ω N) ⁻¹' ({(0 : ℝ≥0∞)}ᶜ) = {a | ¬ ξ a N = 0} := by
        ext ω; simp
      rw [← hpreN, ← Measure.map_apply hmeasN (measurableSet_singleton (0 : ℝ≥0∞)).compl, hmapN]
      simp
    filter_upwards [haeN, hsingle] with ω h1 h2
    exact h1
  · have hNempty : N = ∅ := Set.not_nonempty_iff_eq_empty.1 hNe
    rw [hNempty]
    filter_upwards with ω
    simp

end Kallenberg.Internal.PointProcesses
