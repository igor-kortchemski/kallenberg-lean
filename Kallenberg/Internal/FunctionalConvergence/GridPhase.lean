/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathTightness
import Kallenberg.Internal.RandomWalk.Returns

/-! # Auxiliary results: Maximal increment bound with the grid phase

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.OptionalTimeCriteria`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Uniformity

namespace Kallenberg.Internal.FunctionalConvergence.GridPhase

private lemma comap_eval_le_past {d : ℕ} {Ω : Type*} {W : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {V : Ω → CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d))} {r : ℝ≥0}
    (he : ∀ ω t, V ω t = W ⌊r * t⌋₊ ω) {s t : ℝ≥0} (hts : t ≤ s) :
    MeasurableSpace.comap (fun ω ↦ V ω t) inferInstance ≤
      MeasurableSpace.comap (fun ω (i : Fin (⌊r * s⌋₊ + 1)) ↦ W i ω) inferInstance := by
  intro A hA
  rcases hA with ⟨B, hB, rfl⟩
  have hk : ⌊r * t⌋₊ ≤ ⌊r * s⌋₊ := Nat.floor_mono (mul_le_mul_right hts r)
  let proj : (Fin (⌊r * s⌋₊ + 1) → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ x ⟨⌊r * t⌋₊, Nat.lt_succ_of_le hk⟩
  refine ⟨proj ⁻¹' B, hB.preimage (measurable_pi_apply _), ?_⟩
  ext ω
  simp only [Set.mem_preimage, he ω t]
  rfl

/-- Maximal increment bound with the grid phase: for a random walk `W` and the step process `V`
sampled on the grid `⌊r * t⌋₊`, the increment over `[τ, τ + u]` at a finitely valued stopping time
`τ` is bounded in probability by the two increments of lengths `⌊r * u⌋₊` and `⌊r * u⌋₊ + 1`. -/
theorem measure_edist_le_add_of_isStoppingTime {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {V : Ω → CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d))}
    {r : ℝ≥0} (hw : IsRandomWalk W P) (hv : Measurable V)
    (he : ∀ ω t, V ω t = W ⌊r * t⌋₊ ω) {τ : Ω → ℝ≥0}
    (hs : IsStoppingTime (CadlagMap.inducedFiltration V hv) (fun ω ↦ (τ ω : WithTop ℝ≥0)))
    (hf : (Set.range τ).Finite) (u : ℝ≥0) (e : ℝ≥0∞) :
    P {ω | e ≤ edist (V ω (τ ω)) (V ω (τ ω + u))} ≤
      P {ω | e ≤ edist 0 (W ⌊r * u⌋₊ ω)} + P {ω | e ≤ edist 0 (W (⌊r * u⌋₊ + 1) ω)} := by
  classical
  let l : ℕ := ⌊r * u⌋₊
  let E : Set Ω := {ω | e ≤ edist (V ω (τ ω)) (V ω (τ ω + u))}
  let A : ℝ≥0 → Set Ω := fun s ↦ {ω | τ ω = s}
  let C : ℝ≥0∞ := P {ω | e ≤ edist 0 (W l ω)} + P {ω | e ≤ edist 0 (W (l + 1) ω)}
  have hA_meas : ∀ s ∈ hf.toFinset, MeasurableSet (A s) := by
    intro s _
    have hsF : MeasurableSet[CadlagMap.inducedFiltration V hv s] {ω | τ ω = s} := by
      convert hs.measurableSet_eq s using 1
      ext ω
      exact WithTop.coe_eq_coe.symm
    exact (CadlagMap.inducedFiltration V hv).le s _ hsF
  have hdisj : Set.PairwiseDisjoint (↑hf.toFinset : Set ℝ≥0) A := by
    intro a _ b _ hab
    refine Set.disjoint_left.mpr ?_
    intro ω ha hb
    exact hab (ha.symm.trans hb)
  have hunion : (⋃ s ∈ hf.toFinset, A s) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨τ ω, ?_, rfl⟩
    rw [hf.mem_toFinset]
    exact ⟨ω, rfl⟩
  have hcover : E = ⋃ s ∈ hf.toFinset, (A s ∩ E) := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨τ ω, ?_, rfl, h⟩
      rw [hf.mem_toFinset]
      exact ⟨ω, rfl⟩
    · rintro ⟨s, _, hA, hE⟩
      exact hE
  have hbound : ∀ s ∈ hf.toFinset, P (A s ∩ E) ≤ P (A s) * C := by
    intro s hsS
    let j : ℕ := ⌊r * s⌋₊
    let past : Ω → (Fin (j + 1) → EuclideanSpace ℝ (Fin d)) := fun ω i ↦ W i ω
    let fut : Ω → (Fin (l + 2) → EuclideanSpace ℝ (Fin d)) :=
      fun ω k ↦ W (j + k) ω - W j ω
    let Fut : Set Ω := {ω | e ≤ edist 0 (W (j + l) ω - W j ω) ∨
      e ≤ edist 0 (W (j + l + 1) ω - W j ω)}
    have hFs_le : CadlagMap.inducedFiltration V hv s ≤
        MeasurableSpace.comap past inferInstance := by
      unfold CadlagMap.inducedFiltration MeasureTheory.Filtration.induced
      refine iSup₂_le fun t ht ↦ ?_
      exact comap_eval_le_past he ht
    have hA_past : MeasurableSet[MeasurableSpace.comap past inferInstance] (A s) := by
      have hsF : MeasurableSet[CadlagMap.inducedFiltration V hv s] {ω | τ ω = s} := by
        convert hs.measurableSet_eq s using 1
        ext ω
        exact WithTop.coe_eq_coe.symm
      exact hFs_le _ hsF
    let Bfut : Set (Fin (l + 2) → EuclideanSpace ℝ (Fin d)) :=
      {y | e ≤ edist 0 (y ⟨l, by omega⟩) ∨ e ≤ edist 0 (y ⟨l + 1, by omega⟩)}
    have hBfut : MeasurableSet Bfut := by
      have h1 : Measurable (fun y : Fin (l + 2) → EuclideanSpace ℝ (Fin d) ↦
          edist 0 (y ⟨l, by omega⟩)) :=
        measurable_edist_right.comp (measurable_pi_apply _)
      have h2 : Measurable (fun y : Fin (l + 2) → EuclideanSpace ℝ (Fin d) ↦
          edist 0 (y ⟨l + 1, by omega⟩)) :=
        measurable_edist_right.comp (measurable_pi_apply _)
      exact (measurableSet_le measurable_const h1).union (measurableSet_le measurable_const h2)
    have hFut_meas : MeasurableSet[MeasurableSpace.comap fut inferInstance] Fut :=
      ⟨Bfut, hBfut, rfl⟩
    have hfac : P (A s ∩ Fut) = P (A s) * P Fut := by
      have hIndep : Indep (MeasurableSpace.comap past inferInstance)
          (MeasurableSpace.comap fut inferInstance) P := Kallenberg.Internal.RandomWalk.indepFun_past_future hw j (l + 1)
      exact (Indep_iff _ _ P).1 hIndep (A s) Fut hA_past hFut_meas
    have hFut_shift : P Fut = P {ω | e ≤ edist 0 (W l ω) ∨ e ≤ edist 0 (W (l + 1) ω)} := by
      let g : Ω → (ℕ → EuclideanSpace ℝ (Fin d)) := fun ω k ↦ W (j + k) ω - W j ω
      let B : Set (ℕ → EuclideanSpace ℝ (Fin d)) :=
        {y | e ≤ edist 0 (y l) ∨ e ≤ edist 0 (y (l + 1))}
      have hB : MeasurableSet B := by
        have h1 : Measurable (fun y : ℕ → EuclideanSpace ℝ (Fin d) ↦ edist 0 (y l)) :=
          measurable_edist_right.comp (measurable_pi_apply _)
        have h2 : Measurable (fun y : ℕ → EuclideanSpace ℝ (Fin d) ↦ edist 0 (y (l + 1))) :=
          measurable_edist_right.comp (measurable_pi_apply _)
        exact (measurableSet_le measurable_const h1).union (measurableSet_le measurable_const h2)
      have h1 : Fut = g ⁻¹' B := rfl
      have h2 := (Kallenberg.Internal.RandomWalk.identDistrib_shift hw j).measure_mem_eq hB
      rw [h1]
      exact h2
    have hsplit : {ω | e ≤ edist 0 (W l ω) ∨ e ≤ edist 0 (W (l + 1) ω)} =
        {ω | e ≤ edist 0 (W l ω)} ∪ {ω | e ≤ edist 0 (W (l + 1) ω)} := by
      ext ω
      simp [Set.mem_union]
    have hFut_le : P Fut ≤ C := by
      rw [hFut_shift, hsplit]
      exact measure_union_le _ _
    have hk_floor : ⌊r * (s + u)⌋₊ = j + l ∨ ⌊r * (s + u)⌋₊ = j + l + 1 := by
      have hj_le : (j : ℝ≥0) ≤ r * s := by
        change (⌊r * s⌋₊ : ℝ≥0) ≤ r * s
        exact Nat.floor_le zero_le
      have hl_le : (l : ℝ≥0) ≤ r * u := by
        change (⌊r * u⌋₊ : ℝ≥0) ≤ r * u
        exact Nat.floor_le zero_le
      have hj_lt : r * s < (j : ℝ≥0) + 1 := by
        change r * s < (⌊r * s⌋₊ : ℝ≥0) + 1
        exact Nat.lt_floor_add_one (r * s)
      have hl_lt : r * u < (l : ℝ≥0) + 1 := by
        change r * u < (⌊r * u⌋₊ : ℝ≥0) + 1
        exact Nat.lt_floor_add_one (r * u)
      have hlow : (j + l : ℕ) ≤ ⌊r * (s + u)⌋₊ := by
        rw [Nat.le_floor_iff zero_le]
        push_cast
        exact (add_le_add hj_le hl_le).trans_eq (mul_add r s u).symm
      have hhigh : ⌊r * (s + u)⌋₊ < j + l + 2 := by
        rw [Nat.floor_lt zero_le]
        have hsum : r * (s + u) < ((j + l + 2 : ℕ) : ℝ≥0) := by
          calc r * (s + u) = r * s + r * u := mul_add r s u
            _ < ((j : ℝ≥0) + 1) + ((l : ℝ≥0) + 1) := add_lt_add hj_lt hl_lt
            _ = ((j + l + 2 : ℕ) : ℝ≥0) := by push_cast; ring
        exact hsum
      omega
    have hsub : A s ∩ E ⊆ A s ∩ Fut := by
      intro ω hω
      rcases hω with ⟨hτ, hE⟩
      refine ⟨hτ, ?_⟩
      have hτ' : τ ω = s := hτ
      change e ≤ edist (V ω (τ ω)) (V ω (τ ω + u)) at hE
      rw [hτ'] at hE
      rw [he ω s, he ω (s + u)] at hE
      rcases hk_floor with hk | hk
      · left
        rw [hk] at hE
        simpa [edist_eq_enorm_sub] using hE
      · right
        rw [hk] at hE
        simpa [edist_eq_enorm_sub] using hE
    calc
      P (A s ∩ E) ≤ P (A s ∩ Fut) := measure_mono hsub
      _ = P (A s) * P Fut := hfac
      _ ≤ P (A s) * C := mul_le_mul_right hFut_le _
  calc
    P E = P (⋃ s ∈ hf.toFinset, (A s ∩ E)) := congrArg P hcover
    _ ≤ ∑ s ∈ hf.toFinset, P (A s ∩ E) := measure_biUnion_finset_le _ _
    _ ≤ ∑ s ∈ hf.toFinset, P (A s) * C := Finset.sum_le_sum hbound
    _ = (∑ s ∈ hf.toFinset, P (A s)) * C := (Finset.sum_mul hf.toFinset (fun s ↦ P (A s)) C).symm
    _ = P (⋃ s ∈ hf.toFinset, A s) * C := by rw [← measure_biUnion_finset hdisj hA_meas]
    _ = P Set.univ * C := by rw [hunion]
    _ = C := by rw [measure_univ, one_mul]

end Kallenberg.Internal.FunctionalConvergence.GridPhase
