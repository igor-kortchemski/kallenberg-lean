/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
import Kallenberg.Internal.PotentialTheory.PotentialSphereUniform
import Mathlib.Geometry.Euclidean.Basic

/-! # Auxiliary results: Small circles do not suffice for functions that are only measurable

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.SphereMeans`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise

namespace Kallenberg.Internal.PotentialTheory

/-- In dimension at least two, the uniform measure on a sphere of nonzero radius gives
measure zero to every singleton. -/
lemma sphereUniform_singleton_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h : 2 ≤ Module.finrank ℝ E) (x : E) {r : ℝ} (hr : r ≠ 0) (p : E) :
    sphereUniform x r {p} = 0 := by
  let T : Metric.sphere (0 : E) 1 → E := fun z ↦ x + r • (z : E)
  have hT_meas : Measurable T := by
    dsimp [T]
    fun_prop
  have hsing : MeasurableSet ({p} : Set E) := measurableSet_singleton p
  rw [sphereUniform_eq_inv_toSphere_map x r, Measure.smul_apply,
    Measure.map_apply hT_meas hsing]
  have hpre_meas : MeasurableSet (T ⁻¹' {p}) := hT_meas hsing
  have htoSphere : (volume : Measure E).toSphere (T ⁻¹' {p}) = 0 := by
    rw [Measure.toSphere_apply' (μ := (volume : Measure E)) hpre_meas]
    have hsub : Set.Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : E) 1 → E) '' (T ⁻¹' {p})) ⊆
        (Submodule.span ℝ ({r⁻¹ • (p - x)} : Set E) : Set E) := by
      rintro y ⟨t, ht, z, hz, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hz
      have hTz : x + r • (w : E) = p := by
        simpa [T] using hw
      have hw_eq : (w : E) = r⁻¹ • (p - x) := by
        rw [← hTz, add_sub_cancel_left, inv_smul_smul₀ hr]
      change t • (w : E) ∈ Submodule.span ℝ ({r⁻¹ • (p - x)} : Set E)
      rw [hw_eq]
      exact Submodule.smul_mem _ t (Submodule.subset_span (Set.mem_singleton _))
    have hspan_ne_top : Submodule.span ℝ ({r⁻¹ • (p - x)} : Set E) ≠ ⊤ := by
      apply ne_of_lt
      apply Submodule.lt_top_of_finrank_lt_finrank
      calc Module.finrank ℝ (Submodule.span ℝ ({r⁻¹ • (p - x)} : Set E))
          ≤ 1 := by
            simpa using finrank_span_le_card ({r⁻¹ • (p - x)} : Set E)
        _ < Module.finrank ℝ E := by omega
    have hvol : (volume : Measure E) (Submodule.span ℝ ({r⁻¹ • (p - x)} : Set E)) = 0 :=
      Measure.addHaar_submodule volume _ hspan_ne_top
    rw [mul_eq_zero]
    right
    exact measure_mono_null hsub hvol
  rw [htoSphere, smul_eq_mul, mul_zero]

/-- Two distinct circles in the plane whose radii differ by a factor strictly less than `1`
in the sense that one has radius `1` and the other radius `r < 1` meet in finitely many points. -/
private lemma finite_inter_unit_sphere_sphere {x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr1 : r < 1) :
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ Metric.sphere x r).Finite := by
  by_contra hfin
  have hinf : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ Metric.sphere x r).Infinite := hfin
  obtain ⟨t, ht_sub, ht_card⟩ := hinf.exists_subset_card_eq 3
  obtain ⟨p1, p2, p3, hp12, hp13, hp23, ht_eq⟩ := Finset.card_eq_three.mp ht_card
  have hp1 : p1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ Metric.sphere x r :=
    ht_sub (by rw [ht_eq]; simp)
  have hp2 : p2 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ Metric.sphere x r :=
    ht_sub (by rw [ht_eq]; simp)
  have hp3 : p3 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ Metric.sphere x r :=
    ht_sub (by rw [ht_eq]; simp)
  by_cases hx : x = 0
  · subst hx
    have h1 : dist p1 0 = 1 := Metric.mem_sphere.mp hp1.1
    have h2 : dist p1 0 = r := Metric.mem_sphere.mp hp1.2
    linarith
  · have hd := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
        (V := EuclideanSpace ℝ (Fin 2)) (P := EuclideanSpace ℝ (Fin 2))
        finrank_euclideanSpace_fin
        (c₁ := 0) (c₂ := x) (p₁ := p1) (p₂ := p2) (p := p3)
        (r₁ := 1) (r₂ := r) (Ne.symm hx) hp12
        (Metric.mem_sphere.mp hp1.1) (Metric.mem_sphere.mp hp2.1) (Metric.mem_sphere.mp hp3.1)
        (Metric.mem_sphere.mp hp1.2) (Metric.mem_sphere.mp hp2.2) (Metric.mem_sphere.mp hp3.2)
    rcases hd with h | h
    · exact hp13 h.symm
    · exact hp23 h.symm

/-- For `0 < r < 1`, the uniform measure on the circle of centre `x` and radius `r` gives
measure zero to the unit circle. -/
private lemma sphereUniform_unit_sphere_eq_zero (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) :
    sphereUniform x r (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere x r
  have hfin : (S ∩ C).Finite := finite_inter_unit_sphere_sphere hr1
  have hnull_inter : sphereUniform x r (S ∩ C) = 0 := by
    rw [← Set.biUnion_of_singleton (S ∩ C)]
    rw [measure_biUnion_null_iff hfin.countable]
    intro p hp
    exact sphereUniform_singleton_eq_zero
      (by norm_num : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))
      x (ne_of_gt hr) p
  have hnull_compl : sphereUniform x r Cᶜ = 0 := sphereUniform_apply_compl_sphere x hr
  have hsub : S ⊆ (S ∩ C) ∪ Cᶜ := by
    intro p hp
    by_cases hpc : p ∈ C
    · exact Or.inl ⟨hp, hpc⟩
    · exact Or.inr hpc
  exact measure_mono_null hsub (measure_union_null hnull_inter hnull_compl)

/-- The integral of `1` plus the indicator of a measurable set against a probability
measure is `1` plus the measure of the set. -/
private lemma lintegral_one_add_indicator_one {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    (hμ : μ Set.univ = 1) {S : Set α} (hS : MeasurableSet S) :
    ∫⁻ y, (1 + S.indicator (fun _ : α => (1 : ℝ≥0∞)) y) ∂μ = 1 + μ S := by
  rw [lintegral_add_left (measurable_const : Measurable fun _ : α => (1 : ℝ≥0∞)),
    lintegral_one, hμ, lintegral_indicator hS (fun _ : α => (1 : ℝ≥0∞))]
  simp

/-- [kallenberg2021], before Theorem 34.24: the reduction to small balls does not hold for functions
which are only measurable. In the plane, the function equal to `2` on the unit circle and to `1`
elsewhere is measurable and bounded, has spherical average at most its value on every circle of
radius `r < 1`, but is not super-harmonic on the whole plane. -/
theorem exists_not_isSuperharmonicOn_of_lintegral_sphereUniform_le_of_lt :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞, Measurable f ∧ (∀ x, f x ≤ 2) ∧
      (∀ x r, 0 < r → r < 1 →
        ∫⁻ y, f y ∂sphereUniform x r ≤ f x) ∧
      ¬ IsSuperharmonicOn f Set.univ := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun y ↦ 1 + S.indicator (fun _ : EuclideanSpace ℝ (Fin 2) => (1 : ℝ≥0∞)) y
  have hS_meas : MeasurableSet S := Metric.isClosed_sphere.measurableSet
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · exact (measurable_const : Measurable fun _ : EuclideanSpace ℝ (Fin 2) => (1 : ℝ≥0∞)).add
      ((measurable_const : Measurable fun _ : EuclideanSpace ℝ (Fin 2) => (1 : ℝ≥0∞)).indicator hS_meas)
  · intro x
    by_cases hx : x ∈ S
    · have h1 : S.indicator (fun _ : EuclideanSpace ℝ (Fin 2) => (1 : ℝ≥0∞)) x = 1 :=
        Set.indicator_of_mem hx (fun _ => 1)
      rw [show f x = 1 + S.indicator (fun _ : EuclideanSpace ℝ (Fin 2) => (1 : ℝ≥0∞)) x from rfl,
        h1, one_add_one_eq_two]
    · have h0 : S.indicator (fun _ : EuclideanSpace ℝ (Fin 2) => (1 : ℝ≥0∞)) x = 0 :=
        Set.indicator_of_notMem hx (fun _ => 1)
      rw [show f x = 1 + S.indicator (fun _ : EuclideanSpace ℝ (Fin 2) => (1 : ℝ≥0∞)) x from rfl,
        h0, add_zero]
      norm_num
  · intro x r hr hr1
    have hzero : sphereUniform x r S = 0 := sphereUniform_unit_sphere_eq_zero x hr hr1
    have hmu : sphereUniform x r Set.univ = 1 := (isProbabilityMeasure_sphereUniform x r).measure_univ
    have hlint := lintegral_one_add_indicator_one hmu hS_meas (μ := sphereUniform x r)
    change ∫⁻ y, (1 + S.indicator (fun _ : EuclideanSpace ℝ (Fin 2) => (1 : ℝ≥0∞)) y)
      ∂sphereUniform x r ≤ f x
    rw [hlint, hzero, add_zero]
    change (1 : ℝ≥0∞) ≤ 1 + S.indicator (fun _ : EuclideanSpace ℝ (Fin 2) => (1 : ℝ≥0∞)) x
    exact le_add_right le_rfl
  · rintro hf
    have hle := hf.lintegral_le 0 1 one_pos (Set.subset_univ _)
    have hmu : sphereUniform (0 : EuclideanSpace ℝ (Fin 2)) 1 Set.univ = 1 :=
      (isProbabilityMeasure_sphereUniform 0 1).measure_univ
    have hleft : ∫⁻ y, f y ∂sphereUniform 0 1 = 2 := by
      change ∫⁻ y, (1 + S.indicator (fun _ : EuclideanSpace ℝ (Fin 2) => (1 : ℝ≥0∞)) y)
        ∂sphereUniform 0 1 = 2
      rw [lintegral_one_add_indicator_one hmu hS_meas]
      have hcompl : sphereUniform (0 : EuclideanSpace ℝ (Fin 2)) 1 Sᶜ = 0 :=
        sphereUniform_apply_compl_sphere 0 one_pos
      have hmass : sphereUniform (0 : EuclideanSpace ℝ (Fin 2)) 1 S = 1 := by
        have hadd := measure_add_measure_compl (μ := sphereUniform (0 : EuclideanSpace ℝ (Fin 2)) 1) hS_meas
        rw [hcompl, hmu, add_zero] at hadd
        exact hadd
      rw [hmass]
      norm_num
    have hf0 : f 0 = 1 := by
      have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ S := by simp [S]
      have hind : S.indicator (fun _ : EuclideanSpace ℝ (Fin 2) => (1 : ℝ≥0∞)) 0 = 0 :=
        Set.indicator_of_notMem h0 (fun _ => 1)
      rw [show f 0 = 1 + S.indicator (fun _ : EuclideanSpace ℝ (Fin 2) => (1 : ℝ≥0∞)) 0 from rfl,
        hind, add_zero]
    rw [hleft, hf0] at hle
    norm_num at hle

end Kallenberg.Internal.PotentialTheory
