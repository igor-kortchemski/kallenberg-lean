/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.MaximalMeasureCoupling

/-! # Auxiliary results: Coupling and the tail σ-field: (i) to (iii)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ShiftCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg.Internal.ErgodicTheory

/-! ### Measurability for the tail σ-field, and tails of a random time -/

/-- The tail σ-field of a measurable flow is contained in the ambient σ-field. -/
theorem jointTail_le {U : Type*} [MeasurableSpace U] {θ : ℝ≥0 → U → U}
    (hθ : IsMeasurableFlow θ) :
    MeasurableSpace.jointTail θ ≤ (inferInstance : MeasurableSpace U) := by
  intro A hA
  rw [MeasurableSpace.jointTail, MeasurableSpace.measurableSet_iInf] at hA
  have hA0 := hA 0
  rw [MeasurableSpace.measurableSet_comap] at hA0
  obtain ⟨B, hB, hAB⟩ := hA0
  rw [← hAB]
  exact hB.preimage (hθ.measurable_uncurry.comp (measurable_id.prodMk measurable_const))

/-- A set is measurable for `MeasurableSpace.jointTail θ` iff it is the preimage of an ambient
measurable set under each shift `θ t`. -/
private theorem jointTail_measurable_iff {U : Type*} [MeasurableSpace U] {θ : ℝ≥0 → U → U}
    {A : Set U} :
    MeasurableSet[MeasurableSpace.jointTail θ] A ↔
      ∀ t : ℝ≥0, ∃ B : Set U, MeasurableSet B ∧ (θ t) ⁻¹' B = A := by
  rw [MeasurableSpace.jointTail, MeasurableSpace.measurableSet_iInf]
  simp only [MeasurableSpace.measurableSet_comap]

/-- Splitting a shift at an earlier time: for `s ≤ t`, `θ t x = θ (t - s) (θ s x)`. -/
private theorem theta_apply_eq_theta_sub {U : Type*} [MeasurableSpace U] {θ : ℝ≥0 → U → U}
    (hθ : IsMeasurableFlow θ) {s t : ℝ≥0} (hst : s ≤ t) (x : U) :
    θ t x = θ (t - s) (θ s x) := by
  have hsplit : (t - s) + s = t := tsub_add_cancel_of_le hst
  have h := congrFun (hθ.add (t - s) s) x
  rw [hsplit] at h
  exact h

/-- For a finite-valued random time `σ ≥ 0` and a probability measure `P`, the probability
`P {σ > t}` tends to `0` as `t → ∞`. -/
private theorem tendsto_measure_gt_atTop_nnreal {Ω : Type*} {m : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] {σ : Ω → ℝ≥0} (hσ : Measurable σ) :
    Tendsto (fun t : ℝ≥0 ↦ P {ω | t < σ ω}) atTop (𝓝 0) := by
  have hmeas : ∀ t : ℝ≥0, NullMeasurableSet {ω : Ω | t < σ ω} P := fun t =>
    (measurableSet_lt measurable_const hσ).nullMeasurableSet
  have hanti : Antitone (fun t : ℝ≥0 => {ω : Ω | t < σ ω}) := by
    intro s t hst ω hω
    exact lt_of_le_of_lt hst hω
  have hinter : (⋂ t : ℝ≥0, {ω : Ω | t < σ ω}) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨σ ω, lt_irrefl (σ ω)⟩
  have hfin : ∃ t : ℝ≥0, P {ω : Ω | t < σ ω} ≠ ∞ :=
    ⟨0, measure_ne_top P _⟩
  have h := tendsto_measure_iInter_atTop (μ := P) (s := fun t : ℝ≥0 => {ω : Ω | t < σ ω})
    hmeas hanti hfin
  rw [hinter, measure_empty] at h
  exact h

/-! ### (iii) implies (i)

If the shifted laws converge in total variation, then `X` and `Y` agree on the tail σ-field. -/

private theorem eq_on_jointTail_of_tendsto_etvDist {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {U : Type w} [MeasurableSpace U] {θ : ℝ≥0 → U → U}
    (hθ : IsMeasurableFlow θ) {X : Ω → U} (hX : Measurable X) {Y : Ω' → U} (hY : Measurable Y)
    (h3 : Tendsto (fun t ↦ etvDist (P.map fun ω ↦ θ t (X ω)) (P'.map fun ω ↦ θ t (Y ω))) atTop (𝓝 0)) :
    ∀ A, MeasurableSet[MeasurableSpace.jointTail θ] A → P (X ⁻¹' A) = P' (Y ⁻¹' A) := by
  intro A hA
  have hA_amb : MeasurableSet A := jointTail_le hθ A hA
  have hB : ∀ t : ℝ≥0, ∃ B : Set U, MeasurableSet B ∧ (θ t) ⁻¹' B = A :=
    jointTail_measurable_iff.1 hA
  choose B hB_meas hB_pre using hB
  have hmeasX (t : ℝ≥0) : Measurable fun ω : Ω => θ t (X ω) :=
    hθ.measurable_uncurry.comp (hX.prodMk measurable_const)
  have hmeasY (t : ℝ≥0) : Measurable fun ω : Ω' => θ t (Y ω) :=
    hθ.measurable_uncurry.comp (hY.prodMk measurable_const)
  have hμ₁ (t : ℝ≥0) : P (X ⁻¹' A) = (P.map fun ω => θ t (X ω)) (B t) := by
    have hpre : X ⁻¹' A = (fun ω : Ω => θ t (X ω)) ⁻¹' B t := by
      rw [← hB_pre t]
      rfl
    rw [hpre]
    exact (Measure.map_apply (hmeasX t) (hB_meas t)).symm
  have hμ₂ (t : ℝ≥0) : P' (Y ⁻¹' A) = (P'.map fun ω => θ t (Y ω)) (B t) := by
    have hpre : Y ⁻¹' A = (fun ω : Ω' => θ t (Y ω)) ⁻¹' B t := by
      rw [← hB_pre t]
      rfl
    rw [hpre]
    exact (Measure.map_apply (hmeasY t) (hB_meas t)).symm
  have hle₁ (t : ℝ≥0) : P (X ⁻¹' A) ≤ P' (Y ⁻¹' A) +
      etvDist (P.map fun ω => θ t (X ω)) (P'.map fun ω => θ t (Y ω)) := by
    rw [hμ₁ t, hμ₂ t]
    exact Kallenberg.Internal.Measure.apply_le_add_etvDist (hB_meas t)
  have hle₂ (t : ℝ≥0) : P' (Y ⁻¹' A) ≤ P (X ⁻¹' A) +
      etvDist (P.map fun ω => θ t (X ω)) (P'.map fun ω => θ t (Y ω)) := by
    rw [hμ₁ t, hμ₂ t, etvDist_comm]
    exact Kallenberg.Internal.Measure.apply_le_add_etvDist (hB_meas t)
  have hlim₁ : Tendsto (fun t : ℝ≥0 => P' (Y ⁻¹' A) +
      etvDist (P.map fun ω => θ t (X ω)) (P'.map fun ω => θ t (Y ω))) atTop
      (𝓝 (P' (Y ⁻¹' A) + 0)) :=
    tendsto_const_nhds.add h3
  have h1 : P (X ⁻¹' A) ≤ P' (Y ⁻¹' A) := by
    have := le_of_tendsto_of_tendsto tendsto_const_nhds hlim₁ (Eventually.of_forall hle₁)
    simpa using this
  have hlim₂ : Tendsto (fun t : ℝ≥0 => P (X ⁻¹' A) +
      etvDist (P.map fun ω => θ t (X ω)) (P'.map fun ω => θ t (Y ω))) atTop
      (𝓝 (P (X ⁻¹' A) + 0)) :=
    tendsto_const_nhds.add h3
  have h2 : P' (Y ⁻¹' A) ≤ P (X ⁻¹' A) := by
    have := le_of_tendsto_of_tendsto tendsto_const_nhds hlim₂ (Eventually.of_forall hle₂)
    simpa using this
  exact le_antisymm h1 h2

/-! ### (ii) implies (iii)

A coupling of the shifted processes at random times gives convergence of the shifted laws in total
variation. -/

private theorem tendsto_etvDist_of_exists_extension_coupling {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {U : Type w} [MeasurableSpace U] {θ : ℝ≥0 → U → U}
    (hθ : IsMeasurableFlow θ) {X : Ω → U} (hX : Measurable X) {Y : Ω' → U} (hY : Measurable Y)
    (h2 : ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π₁ : Ω₁ → Ω) (σ : Ω₁ → ℝ≥0)
        (Ω₂ : Type v) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (π₂ : Ω₂ → Ω') (τ : Ω₂ → ℝ≥0),
        IsProbabilityMeasure P₁ ∧ MeasurePreserving π₁ P₁ P ∧ Function.Surjective π₁ ∧ Measurable σ ∧
          IsProbabilityMeasure P₂ ∧ MeasurePreserving π₂ P₂ P' ∧ Function.Surjective π₂ ∧ Measurable τ ∧
            IdentDistrib (fun ω ↦ (σ ω, θ (σ ω) (X (π₁ ω))))
              (fun ω ↦ (τ ω, θ (τ ω) (Y (π₂ ω)))) P₁ P₂) :
    Tendsto (fun t ↦ etvDist (P.map fun ω ↦ θ t (X ω)) (P'.map fun ω ↦ θ t (Y ω))) atTop (𝓝 0) := by
  rcases h2 with ⟨Ω₁, m₁, P₁, π₁, σ, Ω₂, m₂, P₂, π₂, τ, hP₁, hπ₁, hsurj₁, hσ,
    hP₂, hπ₂, hsurj₂, hτ, hId⟩
  have hmeasX (t : ℝ≥0) : Measurable fun ω : Ω₁ => θ t (X (π₁ ω)) :=
    hθ.measurable_uncurry.comp ((hX.comp hπ₁.measurable).prodMk measurable_const)
  have hmeasY (t : ℝ≥0) : Measurable fun ω : Ω₂ => θ t (Y (π₂ ω)) :=
    hθ.measurable_uncurry.comp ((hY.comp hπ₂.measurable).prodMk measurable_const)
  have hmeasX0 (t : ℝ≥0) : Measurable fun ω : Ω => θ t (X ω) :=
    hθ.measurable_uncurry.comp (hX.prodMk measurable_const)
  have hmeasY0 (t : ℝ≥0) : Measurable fun ω : Ω' => θ t (Y ω) :=
    hθ.measurable_uncurry.comp (hY.prodMk measurable_const)
  have hmap₁ (t : ℝ≥0) : P.map (fun ω => θ t (X ω)) = P₁.map (fun ω : Ω₁ => θ t (X (π₁ ω))) := by
    conv_lhs => rw [← hπ₁.map_eq]
    rw [Measure.map_map (hmeasX0 t) hπ₁.measurable]
    rfl
  have hmap₂ (t : ℝ≥0) : P'.map (fun ω => θ t (Y ω)) = P₂.map (fun ω : Ω₂ => θ t (Y (π₂ ω))) := by
    conv_lhs => rw [← hπ₂.map_eq]
    rw [Measure.map_map (hmeasY0 t) hπ₂.measurable]
    rfl
  have hbound₁ (t : ℝ≥0) (A : Set U) (hA : MeasurableSet A) :
      (P.map fun ω => θ t (X ω)) A ≤ (P'.map fun ω => θ t (Y ω)) A +
        (P₁ {ω : Ω₁ | t < σ ω} + P₂ {ω : Ω₂ | t < τ ω}) := by
    let H : Set (ℝ≥0 × U) := {q | q.1 ≤ t ∧ θ (t - q.1) q.2 ∈ A}
    have hH : MeasurableSet H := by
      refine MeasurableSet.inter ?_ ?_
      · exact measurableSet_le (f := fun q : ℝ≥0 × U => q.1) (g := fun _ => t)
          measurable_fst measurable_const
      · exact hA.preimage (hθ.measurable_uncurry.comp
          (measurable_snd.prodMk (measurable_const.sub measurable_fst)))
    let S₁ : Set Ω₁ := {ω | θ t (X (π₁ ω)) ∈ A}
    let T₁ : Set Ω₁ := {ω | σ ω ≤ t}
    let S₂ : Set Ω₂ := {ω | θ t (Y (π₂ ω)) ∈ A}
    let T₂ : Set Ω₂ := {ω | τ ω ≤ t}
    have hS₁ : MeasurableSet S₁ := hA.preimage (hmeasX t)
    have hT₁ : MeasurableSet T₁ :=
      measurableSet_le (f := σ) (g := fun _ : Ω₁ => t) hσ measurable_const
    have hS₂ : MeasurableSet S₂ := hA.preimage (hmeasY t)
    have hT₂ : MeasurableSet T₂ :=
      measurableSet_le (f := τ) (g := fun _ : Ω₂ => t) hτ measurable_const
    have hpreH₁ : (fun ω : Ω₁ => (σ ω, θ (σ ω) (X (π₁ ω)))) ⁻¹' H = S₁ ∩ T₁ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_inter_iff, S₁, T₁, H, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hσt, hmem⟩
        refine ⟨?_, hσt⟩
        have hθeq := theta_apply_eq_theta_sub hθ hσt (X (π₁ ω))
        rwa [hθeq]
      · rintro ⟨hmem, hσt⟩
        refine ⟨hσt, ?_⟩
        have hθeq := theta_apply_eq_theta_sub hθ hσt (X (π₁ ω))
        rwa [← hθeq]
    have hpreH₂ : (fun ω : Ω₂ => (τ ω, θ (τ ω) (Y (π₂ ω)))) ⁻¹' H = S₂ ∩ T₂ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_inter_iff, S₂, T₂, H, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hτt, hmem⟩
        refine ⟨?_, hτt⟩
        have hθeq := theta_apply_eq_theta_sub hθ hτt (Y (π₂ ω))
        rwa [hθeq]
      · rintro ⟨hmem, hτt⟩
        refine ⟨hτt, ?_⟩
        have hθeq := theta_apply_eq_theta_sub hθ hτt (Y (π₂ ω))
        rwa [← hθeq]
    have hId_inter : P₁ (S₁ ∩ T₁) = P₂ (S₂ ∩ T₂) := by
      have h := hId.measure_mem_eq hH
      rwa [hpreH₁, hpreH₂] at h
    have hb₁ : P₁ S₁ ≤ P₂ S₂ + P₁ {ω : Ω₁ | t < σ ω} := by
      have hsub : S₁ \ T₁ ⊆ {ω : Ω₁ | t < σ ω} := by
        intro ω hω
        have hnot : ¬ σ ω ≤ t := by simpa [T₁] using hω.2
        exact lt_of_not_ge hnot
      calc P₁ S₁ = P₁ (S₁ ∩ T₁) + P₁ (S₁ \ T₁) := (measure_inter_add_sdiff S₁ hT₁).symm
        _ ≤ P₁ (S₁ ∩ T₁) + P₁ {ω : Ω₁ | t < σ ω} := add_le_add_right (measure_mono hsub) _
        _ = P₂ (S₂ ∩ T₂) + P₁ {ω : Ω₁ | t < σ ω} := by rw [hId_inter]
        _ ≤ P₂ S₂ + P₁ {ω : Ω₁ | t < σ ω} :=
            add_le_add_left (measure_mono Set.inter_subset_left) _
    have hmapS₁ : P₁ S₁ = (P.map fun ω => θ t (X ω)) A := by
      change P₁ ((fun ω : Ω₁ => θ t (X (π₁ ω))) ⁻¹' A) = (P.map fun ω => θ t (X ω)) A
      rw [← Measure.map_apply (hmeasX t) hA, ← hmap₁ t]
    have hmapS₂ : P₂ S₂ = (P'.map fun ω => θ t (Y ω)) A := by
      change P₂ ((fun ω : Ω₂ => θ t (Y (π₂ ω))) ⁻¹' A) = (P'.map fun ω => θ t (Y ω)) A
      rw [← Measure.map_apply (hmeasY t) hA, ← hmap₂ t]
    have h₁ : (P.map fun ω => θ t (X ω)) A ≤ (P'.map fun ω => θ t (Y ω)) A +
        P₁ {ω : Ω₁ | t < σ ω} := by
      rw [← hmapS₁, ← hmapS₂]
      exact hb₁
    exact h₁.trans (add_le_add_right le_self_add _)
  have hbound₂ (t : ℝ≥0) (A : Set U) (hA : MeasurableSet A) :
      (P'.map fun ω => θ t (Y ω)) A ≤ (P.map fun ω => θ t (X ω)) A +
        (P₁ {ω : Ω₁ | t < σ ω} + P₂ {ω : Ω₂ | t < τ ω}) := by
    let H : Set (ℝ≥0 × U) := {q | q.1 ≤ t ∧ θ (t - q.1) q.2 ∈ A}
    have hH : MeasurableSet H := by
      refine MeasurableSet.inter ?_ ?_
      · exact measurableSet_le (f := fun q : ℝ≥0 × U => q.1) (g := fun _ => t)
          measurable_fst measurable_const
      · exact hA.preimage (hθ.measurable_uncurry.comp
          (measurable_snd.prodMk (measurable_const.sub measurable_fst)))
    let S₁ : Set Ω₁ := {ω | θ t (X (π₁ ω)) ∈ A}
    let T₁ : Set Ω₁ := {ω | σ ω ≤ t}
    let S₂ : Set Ω₂ := {ω | θ t (Y (π₂ ω)) ∈ A}
    let T₂ : Set Ω₂ := {ω | τ ω ≤ t}
    have hS₁ : MeasurableSet S₁ := hA.preimage (hmeasX t)
    have hT₁ : MeasurableSet T₁ :=
      measurableSet_le (f := σ) (g := fun _ : Ω₁ => t) hσ measurable_const
    have hS₂ : MeasurableSet S₂ := hA.preimage (hmeasY t)
    have hT₂ : MeasurableSet T₂ :=
      measurableSet_le (f := τ) (g := fun _ : Ω₂ => t) hτ measurable_const
    have hpreH₁ : (fun ω : Ω₁ => (σ ω, θ (σ ω) (X (π₁ ω)))) ⁻¹' H = S₁ ∩ T₁ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_inter_iff, S₁, T₁, H, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hσt, hmem⟩
        refine ⟨?_, hσt⟩
        have hθeq := theta_apply_eq_theta_sub hθ hσt (X (π₁ ω))
        rwa [hθeq]
      · rintro ⟨hmem, hσt⟩
        refine ⟨hσt, ?_⟩
        have hθeq := theta_apply_eq_theta_sub hθ hσt (X (π₁ ω))
        rwa [← hθeq]
    have hpreH₂ : (fun ω : Ω₂ => (τ ω, θ (τ ω) (Y (π₂ ω)))) ⁻¹' H = S₂ ∩ T₂ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_inter_iff, S₂, T₂, H, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hτt, hmem⟩
        refine ⟨?_, hτt⟩
        have hθeq := theta_apply_eq_theta_sub hθ hτt (Y (π₂ ω))
        rwa [hθeq]
      · rintro ⟨hmem, hτt⟩
        refine ⟨hτt, ?_⟩
        have hθeq := theta_apply_eq_theta_sub hθ hτt (Y (π₂ ω))
        rwa [← hθeq]
    have hId_inter : P₁ (S₁ ∩ T₁) = P₂ (S₂ ∩ T₂) := by
      have h := hId.measure_mem_eq hH
      rwa [hpreH₁, hpreH₂] at h
    have hb₂ : P₂ S₂ ≤ P₁ S₁ + P₂ {ω : Ω₂ | t < τ ω} := by
      have hsub : S₂ \ T₂ ⊆ {ω : Ω₂ | t < τ ω} := by
        intro ω hω
        have hnot : ¬ τ ω ≤ t := by simpa [T₂] using hω.2
        exact lt_of_not_ge hnot
      calc P₂ S₂ = P₂ (S₂ ∩ T₂) + P₂ (S₂ \ T₂) := (measure_inter_add_sdiff S₂ hT₂).symm
        _ ≤ P₂ (S₂ ∩ T₂) + P₂ {ω : Ω₂ | t < τ ω} := add_le_add_right (measure_mono hsub) _
        _ = P₁ (S₁ ∩ T₁) + P₂ {ω : Ω₂ | t < τ ω} := by rw [hId_inter]
        _ ≤ P₁ S₁ + P₂ {ω : Ω₂ | t < τ ω} :=
            add_le_add_left (measure_mono Set.inter_subset_left) _
    have hmapS₁ : P₁ S₁ = (P.map fun ω => θ t (X ω)) A := by
      change P₁ ((fun ω : Ω₁ => θ t (X (π₁ ω))) ⁻¹' A) = (P.map fun ω => θ t (X ω)) A
      rw [← Measure.map_apply (hmeasX t) hA, ← hmap₁ t]
    have hmapS₂ : P₂ S₂ = (P'.map fun ω => θ t (Y ω)) A := by
      change P₂ ((fun ω : Ω₂ => θ t (Y (π₂ ω))) ⁻¹' A) = (P'.map fun ω => θ t (Y ω)) A
      rw [← Measure.map_apply (hmeasY t) hA, ← hmap₂ t]
    have h₂ : (P'.map fun ω => θ t (Y ω)) A ≤ (P.map fun ω => θ t (X ω)) A +
        P₂ {ω : Ω₂ | t < τ ω} := by
      rw [← hmapS₁, ← hmapS₂]
      exact hb₂
    exact h₂.trans (add_le_add_right (le_add_left le_rfl) _)
  have hetv (t : ℝ≥0) : etvDist (P.map fun ω => θ t (X ω)) (P'.map fun ω => θ t (Y ω)) ≤
      2 * (P₁ {ω : Ω₁ | t < σ ω} + P₂ {ω : Ω₂ | t < τ ω}) := by
    refine Kallenberg.Internal.Measure.etvDist_le_two_mul_of_forall_le ?_ ?_
    · intro A hA
      exact hbound₁ t A hA
    · intro A hA
      exact hbound₂ t A hA
  have hσ0 : Tendsto (fun t : ℝ≥0 => P₁ {ω : Ω₁ | t < σ ω}) atTop (𝓝 0) :=
    tendsto_measure_gt_atTop_nnreal P₁ hσ
  have hτ0 : Tendsto (fun t : ℝ≥0 => P₂ {ω : Ω₂ | t < τ ω}) atTop (𝓝 0) :=
    tendsto_measure_gt_atTop_nnreal P₂ hτ
  have hsum : Tendsto (fun t : ℝ≥0 => P₁ {ω : Ω₁ | t < σ ω} + P₂ {ω : Ω₂ | t < τ ω})
      atTop (𝓝 0) := by
    have := hσ0.add hτ0
    simpa using this
  have htwo : Tendsto (fun t : ℝ≥0 => 2 * (P₁ {ω : Ω₁ | t < σ ω} + P₂ {ω : Ω₂ | t < τ ω}))
      atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul hsum (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htwo
    (fun _ => zero_le) (fun t => hetv t)

/-! ### (i) implies (ii)

Equality of the laws on the tail σ-field produces a random-time shift coupling on extensions of the
probability spaces. -/

private theorem exists_extension_coupling_of_eq_on_jointTail {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {U : Type w} [MeasurableSpace U] {θ : ℝ≥0 → U → U}
    (hθ : IsMeasurableFlow θ) {X : Ω → U} (hX : Measurable X) {Y : Ω' → U} (hY : Measurable Y)
    (h1 : ∀ A, MeasurableSet[MeasurableSpace.jointTail θ] A → P (X ⁻¹' A) = P' (Y ⁻¹' A)) :
    ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π₁ : Ω₁ → Ω) (σ : Ω₁ → ℝ≥0)
        (Ω₂ : Type v) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (π₂ : Ω₂ → Ω') (τ : Ω₂ → ℝ≥0),
        IsProbabilityMeasure P₁ ∧ MeasurePreserving π₁ P₁ P ∧ Function.Surjective π₁ ∧ Measurable σ ∧
          IsProbabilityMeasure P₂ ∧ MeasurePreserving π₂ P₂ P' ∧ Function.Surjective π₂ ∧ Measurable τ ∧
            IdentDistrib (fun ω ↦ (σ ω, θ (σ ω) (X (π₁ ω))))
              (fun ω ↦ (τ ω, θ (τ ω) (Y (π₂ ω)))) P₁ P₂ := by
  let μ₁ : Measure U := P.map X
  let μ₂ : Measure U := P'.map Y
  let p : ℝ≥0 × U → ℝ≥0 × U := fun q => (q.1, θ q.1 q.2)
  have hp : Measurable p := measurable_fst.prodMk (hθ.measurable_uncurry.comp measurable_swap)
  obtain ⟨ν₁, ν₂, hfin₁, hfin₂, hmaps, hle₁, hle₂, hmax⟩ :=
    Kallenberg.Internal.ErgodicTheory.exists_maximal_pair_map_eq (G := ℝ≥0) (S := U) (S' := ℝ≥0 × U)
      hp μ₁ μ₂
  let ρ₁ : Measure U := μ₁ - ν₁.snd
  let ρ₂ : Measure U := μ₂ - ν₂.snd
  have hfinρ₁ : IsFiniteMeasure ρ₁ := isFiniteMeasure_of_le μ₁ Measure.sub_le
  have hfinρ₂ : IsFiniteMeasure ρ₂ := isFiniteMeasure_of_le μ₂ Measure.sub_le
  -- Step (a): the residuals agree on the tail σ-field.
  have hres_eq : ∀ A, MeasurableSet[MeasurableSpace.jointTail θ] A → ρ₁ A = ρ₂ A := by
    intro A hA
    have hA_amb : MeasurableSet A := jointTail_le hθ A hA
    have hμA : μ₁ A = μ₂ A := by
      change (P.map X) A = (P'.map Y) A
      rw [Measure.map_apply hX hA_amb, Measure.map_apply hY hA_amb]
      exact h1 A hA
    have hνA : ν₁.snd A = ν₂.snd A := by
      have hAn : ∀ n : ℕ, ∃ B : Set U, MeasurableSet B ∧ (θ (n : ℝ≥0)) ⁻¹' B = A := by
        intro n
        exact (jointTail_measurable_iff.1 hA) (n : ℝ≥0)
      choose B hB hBpre using hAn
      let E : ℕ → Set (ℝ≥0 × U) := fun n =>
        {q : ℝ≥0 × U | q.1 ≤ (n : ℝ≥0) ∧ θ ((n : ℝ≥0) - q.1) q.2 ∈ B n}
      have hE (n : ℕ) : MeasurableSet (E n) := by
        refine MeasurableSet.inter ?_ ?_
        · exact measurableSet_le (f := fun q : ℝ≥0 × U => q.1) (g := fun _ => (n : ℝ≥0))
            measurable_fst measurable_const
        · exact (hB n).preimage (hθ.measurable_uncurry.comp
            (measurable_snd.prodMk (measurable_const.sub measurable_fst)))
      have hpreE (n : ℕ) : p ⁻¹' E n = {q : ℝ≥0 × U | q.1 ≤ (n : ℝ≥0) ∧ q.2 ∈ A} := by
        ext q
        simp only [E, p, Set.mem_preimage, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hq, hmem⟩
          refine ⟨hq, ?_⟩
          have hθeq := theta_apply_eq_theta_sub hθ hq q.2
          have hqB : θ (n : ℝ≥0) q.2 ∈ B n := by rwa [hθeq]
          have hqB' : q.2 ∈ (θ (n : ℝ≥0)) ⁻¹' B n := hqB
          rwa [hBpre n] at hqB'
        · rintro ⟨hq, hqA⟩
          refine ⟨hq, ?_⟩
          have hqB : q.2 ∈ (θ (n : ℝ≥0)) ⁻¹' B n := by rwa [hBpre n]
          have hqB' : θ (n : ℝ≥0) q.2 ∈ B n := hqB
          have hθeq := theta_apply_eq_theta_sub hθ hq q.2
          rwa [← hθeq]
      let S : ℕ → Set (ℝ≥0 × U) := fun n => {q | q.1 ≤ (n : ℝ≥0) ∧ q.2 ∈ A}
      have hseq (n : ℕ) : ν₁ (S n) = ν₂ (S n) := by
        have h1' : ν₁ (S n) = (ν₁.map p) (E n) := by
          rw [Measure.map_apply hp (hE n)]
          rw [show S n = p ⁻¹' E n from (hpreE n).symm]
        have h2' : ν₂ (S n) = (ν₂.map p) (E n) := by
          rw [Measure.map_apply hp (hE n)]
          rw [show S n = p ⁻¹' E n from (hpreE n).symm]
        rw [h1', h2', hmaps]
      have hSmono : Monotone S := by
        intro m n hmn q hq
        refine ⟨le_trans hq.1 (by exact_mod_cast hmn), hq.2⟩
      have hS_union : (⋃ n : ℕ, S n) = Prod.snd ⁻¹' A := by
        ext q
        simp only [S, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_preimage]
        constructor
        · rintro ⟨n, -, hqA⟩
          exact hqA
        · intro hqA
          obtain ⟨n, hn⟩ := exists_nat_ge q.1
          exact ⟨n, hn, hqA⟩
      have hlim₁ : Tendsto (fun n : ℕ => ν₁ (S n)) atTop (𝓝 (ν₁ (Prod.snd ⁻¹' A))) := by
        have h := tendsto_measure_iUnion_atTop (μ := ν₁) hSmono
        rwa [hS_union] at h
      have hlim₂ : Tendsto (fun n : ℕ => ν₂ (S n)) atTop (𝓝 (ν₂ (Prod.snd ⁻¹' A))) := by
        have h := tendsto_measure_iUnion_atTop (μ := ν₂) hSmono
        rwa [hS_union] at h
      have hfun : (fun n : ℕ => ν₁ (S n)) = fun n : ℕ => ν₂ (S n) := funext hseq
      have hunion : ν₁ (Prod.snd ⁻¹' A) = ν₂ (Prod.snd ⁻¹' A) := by
        rw [hfun] at hlim₁
        exact tendsto_nhds_unique hlim₁ hlim₂
      rw [Measure.snd_apply hA_amb, Measure.snd_apply hA_amb]
      exact hunion
    calc ρ₁ A = μ₁ A - ν₁.snd A := Measure.sub_apply hA_amb hle₁
      _ = μ₂ A - ν₂.snd A := by rw [hμA, hνA]
      _ = ρ₂ A := (Measure.sub_apply hA_amb hle₂).symm
  -- Step (b): the residual measures are mutually singular after integer shifts; their limsup
  -- is a tail set separating them, forcing both residuals to vanish.
  have hms (n : ℕ) : (((Measure.dirac (n : ℝ≥0)).prod ρ₁).map p) ⟂ₘ
      (((Measure.dirac (n : ℝ≥0)).prod ρ₂).map p) :=
    Kallenberg.Internal.ErgodicTheory.mutuallySingular_map_prod_of_maximal_pair hp hmax
      (Measure.dirac (n : ℝ≥0))
  choose D hD using hms
  have hD_meas (n : ℕ) : MeasurableSet (D n) := (hD n).1
  have hD₁ (n : ℕ) : (((Measure.dirac (n : ℝ≥0)).prod ρ₁).map p) (D n) = 0 := (hD n).2.1
  have hD₂ (n : ℕ) : (((Measure.dirac (n : ℝ≥0)).prod ρ₂).map p) (D n)ᶜ = 0 := (hD n).2.2
  let Dn' : ℕ → Set U := fun n => {x : U | ((n : ℝ≥0), x) ∈ D n}
  let En : ℕ → Set U := fun n => (θ (n : ℝ≥0)) ⁻¹' Dn' n
  have hEn_null₁ : ∀ n : ℕ, ρ₁ (En n) = 0 := by
    intro n
    have hmap_eq : (((Measure.dirac (n : ℝ≥0)).prod ρ₁).map p) (D n) =
        ρ₁ ((θ (n : ℝ≥0)) ⁻¹' Dn' n) := by
      rw [Measure.dirac_prod, Measure.map_map hp (measurable_prodMk_left (x := (n : ℝ≥0)))]
      rw [Measure.map_apply (hp.comp (measurable_prodMk_left (x := (n : ℝ≥0)))) (hD_meas n)]
      congr 1
    exact hmap_eq.symm.trans (hD₁ n)
  have hEn_null₂ : ∀ n : ℕ, ρ₂ (En n)ᶜ = 0 := by
    intro n
    have hmap_eq : (((Measure.dirac (n : ℝ≥0)).prod ρ₂).map p) (D n)ᶜ =
        ρ₂ ((θ (n : ℝ≥0)) ⁻¹' (Dn' n)ᶜ) := by
      rw [Measure.dirac_prod, Measure.map_map hp (measurable_prodMk_left (x := (n : ℝ≥0)))]
      rw [Measure.map_apply (hp.comp (measurable_prodMk_left (x := (n : ℝ≥0)))) (hD_meas n).compl]
      congr 1
    have hpre_compl : (θ (n : ℝ≥0)) ⁻¹' (Dn' n)ᶜ = (En n)ᶜ := by
      ext x
      simp [En]
    rw [hpre_compl] at hmap_eq
    exact hmap_eq.symm.trans (hD₂ n)
  let A : Set U := ⋂ N : ℕ, ⋃ n : ℕ, {x : U | N ≤ n ∧ x ∈ En n}
  have hA_null₁ : ρ₁ A = 0 := by
    have hsub : A ⊆ ⋃ n : ℕ, En n := by
      intro x hx
      simp only [A, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq] at hx
      obtain ⟨n, -, hxn⟩ := hx 0
      exact Set.mem_iUnion.2 ⟨n, hxn⟩
    exact measure_mono_null hsub (measure_iUnion_null hEn_null₁)
  have hA_null₂ : ρ₂ Aᶜ = 0 := by
    have hsub : Aᶜ ⊆ ⋃ n : ℕ, (En n)ᶜ := by
      intro x hx
      simp only [Set.mem_compl_iff, A, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq,
        not_forall, not_exists, not_and] at hx
      obtain ⟨N, hN⟩ := hx
      exact Set.mem_iUnion.2 ⟨N, hN N (le_refl N)⟩
    exact measure_mono_null hsub (measure_iUnion_null hEn_null₂)
  have hA_tail : MeasurableSet[MeasurableSpace.jointTail θ] A := by
    rw [jointTail_measurable_iff]
    intro t
    obtain ⟨Nt, hNt⟩ := exists_nat_ge t
    let Bt : Set U := ⋂ N : ℕ, ⋃ n : ℕ,
      {y : U | max N Nt ≤ n ∧ ((n : ℝ≥0), θ ((n : ℝ≥0) - t) y) ∈ D n}
    refine ⟨Bt, ?_, ?_⟩
    · refine MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => ?_
      by_cases h : max N Nt ≤ n
      · simp only [h, true_and]
        refine (hD_meas n).preimage ?_
        exact measurable_const.prodMk
          (hθ.measurable_uncurry.comp (measurable_id.prodMk measurable_const))
      · simp [h]
    · ext x
      simp only [Bt, A, En, Dn', Set.mem_preimage, Set.mem_iInter, Set.mem_iUnion,
        Set.mem_ofPred_eq]
      constructor
      · intro h N
        obtain ⟨n, hn, hmem⟩ := h N
        refine ⟨n, le_trans (le_max_left N Nt) hn, ?_⟩
        have htn : t ≤ (n : ℝ≥0) :=
          le_trans hNt (by exact_mod_cast le_trans (le_max_right N Nt) hn)
        have hθeq := theta_apply_eq_theta_sub hθ htn x
        rwa [hθeq]
      · intro h N
        obtain ⟨n, hn, hmem⟩ := h (max N Nt)
        refine ⟨n, hn, ?_⟩
        have htn : t ≤ (n : ℝ≥0) :=
          le_trans hNt (by exact_mod_cast le_trans (le_max_right N Nt) hn)
        have hθeq := theta_apply_eq_theta_sub hθ htn x
        rwa [← hθeq]
  have hA_amb : MeasurableSet A := jointTail_le hθ A hA_tail
  have hA_null₂' : ρ₂ A = 0 := by
    rw [← hres_eq A hA_tail]
    exact hA_null₁
  have hρ₂_univ : ρ₂ Set.univ = 0 := by
    have hcomp := measure_add_measure_compl (μ := ρ₂) hA_amb
    rw [hA_null₂', hA_null₂, add_zero] at hcomp
    exact hcomp.symm
  have hρ₂_zero : ρ₂ = 0 := Measure.measure_univ_eq_zero.1 hρ₂_univ
  have hν₂_eq : ν₂.snd = μ₂ := by
    have h := Measure.sub_add_cancel_of_le hle₂
    change ρ₂ + ν₂.snd = μ₂ at h
    rw [hρ₂_zero, zero_add] at h
    exact h
  have hρ₁_univ : ρ₁ Set.univ = 0 := by
    rw [hres_eq Set.univ MeasurableSet.univ]
    exact hρ₂_univ
  have hρ₁_zero : ρ₁ = 0 := Measure.measure_univ_eq_zero.1 hρ₁_univ
  have hν₁_eq : ν₁.snd = μ₁ := by
    have h := Measure.sub_add_cancel_of_le hle₁
    change ρ₁ + ν₁.snd = μ₁ at h
    rw [hρ₁_zero, zero_add] at h
    exact h
  -- Step (c): realize the laws on extensions of the two probability spaces.
  obtain ⟨Ω₁, m₁, P₁, π₁, σ, hP₁, hπ₁, hsurj₁, hσ, hmap₁⟩ :=
    Kallenberg.Internal.ErgodicTheory.exists_extension_map_prodMk_eq (P := P) (X := X) (G := ℝ≥0) (S := U) hX
      (by simpa [μ₁] using hν₁_eq)
  obtain ⟨Ω₂, m₂, P₂, π₂, τ, hP₂, hπ₂, hsurj₂, hτ, hmap₂⟩ :=
    Kallenberg.Internal.ErgodicTheory.exists_extension_map_prodMk_eq (P := P') (X := Y) (G := ℝ≥0) (S := U) hY
      (by simpa [μ₂] using hν₂_eq)
  let z₁ : Ω₁ → ℝ≥0 × U := fun ω => (σ ω, θ (σ ω) (X (π₁ ω)))
  let z₂ : Ω₂ → ℝ≥0 × U := fun ω => (τ ω, θ (τ ω) (Y (π₂ ω)))
  have hmσX : Measurable fun ω : Ω₁ => (σ ω, X (π₁ ω)) :=
    hσ.prodMk (hX.comp hπ₁.measurable)
  have hmτY : Measurable fun ω : Ω₂ => (τ ω, Y (π₂ ω)) :=
    hτ.prodMk (hY.comp hπ₂.measurable)
  have hmz₁ : Measurable z₁ :=
    hσ.prodMk (hθ.measurable_uncurry.comp ((hX.comp hπ₁.measurable).prodMk hσ))
  have hmz₂ : Measurable z₂ :=
    hτ.prodMk (hθ.measurable_uncurry.comp ((hY.comp hπ₂.measurable).prodMk hτ))
  have hpush₁ : P₁.map z₁ = ν₁.map p := by
    rw [← hmap₁, Measure.map_map hp hmσX]
    rfl
  have hpush₂ : P₂.map z₂ = ν₂.map p := by
    rw [← hmap₂, Measure.map_map hp hmτY]
    rfl
  have hId : IdentDistrib z₁ z₂ P₁ P₂ :=
    ⟨hmz₁.aemeasurable, hmz₂.aemeasurable, hpush₁.trans (hmaps.trans hpush₂.symm)⟩
  exact ⟨Ω₁, m₁, P₁, π₁, σ, Ω₂, m₂, P₂, π₂, τ, hP₁, hπ₁, hsurj₁, hσ,
    hP₂, hπ₂, hsurj₂, hτ, hId⟩

/-! ### The equivalence of (i), (ii) and (iii) -/

section Coupling

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {Ω' : Type v}
  {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {U : Type w} [MeasurableSpace U]
  {θ : ℝ≥0 → U → U}

/-- [kallenberg2021], Theorem 25.25, (i) to (iii): let `X` and `Y` be random elements of a
measurable space `U` with a jointly measurable semigroup of shifts `θ_t`, `t ≥ 0`. Equivalent are:
(i) `X` and `Y` have the same law on the tail σ-field; (ii) `(σ, θ_σ X)` and `(τ, θ_τ Y)` have the
same law for some random times `σ, τ ≥ 0`, on extensions of the two probability spaces; (iii) the
total variation distance between the laws of `θ_t X` and `θ_t Y` tends to `0`. -/
theorem jointTail_coupling_tfae (hθ : IsMeasurableFlow θ) {X : Ω → U} (hX : Measurable X)
    {Y : Ω' → U} (hY : Measurable Y) :
    [∀ A, MeasurableSet[MeasurableSpace.jointTail θ] A → P (X ⁻¹' A) = P' (Y ⁻¹' A),
      ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π₁ : Ω₁ → Ω) (σ : Ω₁ → ℝ≥0)
        (Ω₂ : Type v) (_ : MeasurableSpace Ω₂) (P₂ : Measure Ω₂) (π₂ : Ω₂ → Ω') (τ : Ω₂ → ℝ≥0),
        IsProbabilityMeasure P₁ ∧ MeasurePreserving π₁ P₁ P ∧ Function.Surjective π₁ ∧ Measurable σ ∧
          IsProbabilityMeasure P₂ ∧ MeasurePreserving π₂ P₂ P' ∧ Function.Surjective π₂ ∧ Measurable τ ∧
            IdentDistrib (fun ω ↦ (σ ω, θ (σ ω) (X (π₁ ω))))
              (fun ω ↦ (τ ω, θ (τ ω) (Y (π₂ ω)))) P₁ P₂,
      Tendsto (fun t ↦ etvDist (P.map fun ω ↦ θ t (X ω)) (P'.map fun ω ↦ θ t (Y ω))) atTop (𝓝 0)].TFAE := by
  tfae_have 1 → 2 := exists_extension_coupling_of_eq_on_jointTail hθ hX hY
  tfae_have 2 → 3 := tendsto_etvDist_of_exists_extension_coupling hθ hX hY
  tfae_have 3 → 1 := eq_on_jointTail_of_tendsto_etvDist hθ hX hY
  tfae_finish

end Coupling

end Kallenberg.Internal.ErgodicTheory
