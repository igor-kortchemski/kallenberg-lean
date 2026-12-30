/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.IncrementDefinitions
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.LevyProcesses.Definitions

import Kallenberg.Feller.Characteristics
import Kallenberg.Internal.LevyProcesses.CadlagPaths
import Kallenberg.Internal.LevyProcesses.IndependentIncrements
import Kallenberg.Internal.LevyProcesses.EuclideanLine
import Kallenberg.LevyProcesses.LevyItoRepresentation
import Kallenberg.Internal.Brownian.Suprema
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Auxiliary results: Symmetry and absence of atoms at every positive time

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.ArcsineLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses.DiffuseTimes

/-- A real Lévy process whose law at time `1` is symmetric is symmetric at every time. -/
private theorem identDistrib_neg_of_identDistrib_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P) (c : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (s : IdentDistrib (fun ω ↦ -X 1 ω) (X 1) P P) :
    ∀ t : ℝ≥0, IdentDistrib (X t) (fun ω ↦ -X t ω) P P := by
  obtain ⟨hprob, hmeas⟩ := Kallenberg.IsLevyProcess.isProbabilityMeasure_and_aemeasurable h
  let diffuseTimesProbability : IsProbabilityMeasure P := hprob
  obtain ⟨Y, hYm, _, hYX⟩ := exists_measurable_eq_of_aemeasurable_isCadlag hmeas c
  have hXY : IsVersion P X Y := fun t ↦ hYX.mono fun ω hω ↦ (hω t).symm
  have hYlevy : IsLevyProcess Y P := isLevyProcess_of_isVersion h hXY
  have hnegYlevy : IsLevyProcess (fun t ω ↦ -Y t ω) P := by
    simpa only [neg_one_mul, zero_mul, add_zero] using isLevyProcess_smul_add hYlevy (-1) 0
  have hnegYm : ∀ t, Measurable (fun ω ↦ -Y t ω) := fun t ↦ (hYm t).neg
  have hYE : IsLevyProcess (fun t ω ↦ toEuclideanOne (Y t ω)) P :=
    isLevyProcess_toEuclideanOne hYlevy
  have hnegYE : IsLevyProcess (fun t ω ↦ toEuclideanOne (-Y t ω)) P :=
    isLevyProcess_toEuclideanOne hnegYlevy
  have hYEm : ∀ t, Measurable (fun ω ↦ toEuclideanOne (Y t ω)) :=
    fun t ↦ continuous_toEuclideanOne.measurable.comp (hYm t)
  have hnegYEm : ∀ t, Measurable (fun ω ↦ toEuclideanOne (-Y t ω)) :=
    fun t ↦ continuous_toEuclideanOne.measurable.comp (hnegYm t)
  have hY1_ae : Y 1 =ᵐ[P] X 1 := hYX.mono fun ω hω ↦ hω 1
  have hnegY1_ae : (fun ω ↦ -Y 1 ω) =ᵐ[P] (fun ω ↦ -X 1 ω) :=
    hYX.mono fun ω hω ↦ by simp only [hω 1]
  have hY1_id : IdentDistrib (Y 1) (X 1) P P :=
    IdentDistrib.of_ae_eq (hYm 1).aemeasurable hY1_ae
  have hnegY1_id : IdentDistrib (fun ω ↦ -Y 1 ω) (fun ω ↦ -X 1 ω) P P :=
    IdentDistrib.of_ae_eq (hnegYm 1).aemeasurable hnegY1_ae
  have hY1_symm : IdentDistrib (Y 1) (fun ω ↦ -Y 1 ω) P P :=
    (hY1_id.trans s.symm).trans hnegY1_id.symm
  have hE1_symm : IdentDistrib (fun ω ↦ toEuclideanOne (Y 1 ω))
      (fun ω ↦ toEuclideanOne (-Y 1 ω)) P P :=
    hY1_symm.comp continuous_toEuclideanOne.measurable
  have hpathE : IdentDistrib (fun ω t ↦ toEuclideanOne (Y t ω))
      (fun ω t ↦ toEuclideanOne (-Y t ω)) P P :=
    Kallenberg.identDistrib_of_isLevyProcess_of_identDistrib_one hYEm hYE hnegYEm hnegYE hE1_symm
  intro t
  have hEt : IdentDistrib (fun ω ↦ (toEuclideanOne (Y t ω)) 0)
      (fun ω ↦ (toEuclideanOne (-Y t ω)) 0) P P :=
    hpathE.comp ((measurable_pi_apply 0).comp
      ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply t)))
  have hYt_symm : IdentDistrib (Y t) (fun ω ↦ -Y t ω) P P := by
    simpa only [toEuclideanOne_apply] using hEt
  have hXt_ae : X t =ᵐ[P] Y t := hYX.mono fun ω hω ↦ (hω t).symm
  have hnegYt_ae : (fun ω ↦ -Y t ω) =ᵐ[P] (fun ω ↦ -X t ω) :=
    hYX.mono fun ω hω ↦ by simp only [hω t]
  exact ((IdentDistrib.of_ae_eq (hmeas t) hXt_ae).trans hYt_symm).trans
    (IdentDistrib.of_ae_eq (hnegYm t).aemeasurable hnegYt_ae)

/-- If a stationary-increment process with zero start has symmetric value at `u` and avoids zero at
`2u`, then its law at `u` has no atoms. -/
private theorem nullSingletonClass_of_zero_avoiding_two_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (h : IsLevyProcess X P)
    (hXm : ∀ t, AEMeasurable (X t) P) {u : ℝ≥0}
    (hsymm : IdentDistrib (X u) (fun ω ↦ -X u ω) P P)
    (hzero : ∀ᵐ ω ∂P, X (u + u) ω ≠ 0) :
    NullSingletonClass (P.map (X u)) := by
  have hstat : IdentDistrib (fun ω ↦ X (u + u) ω - X u ω) (X u) P P := by
    have h1 := h.hasStationaryIncrements u 0 u
    have h2 : (fun ω ↦ X (0 + u) ω - X 0 ω) =ᵐ[P] X u := by
      filter_upwards [h.zero] with ω hω
      simp [hω]
    exact h1.trans (IdentDistrib.of_ae_eq ((hXm (0 + u)).sub (hXm 0)) h2)
  have hstat_neg : IdentDistrib (fun ω ↦ X (u + u) ω - X u ω) (fun ω ↦ -X u ω) P P :=
    hstat.trans hsymm
  have hindep : (X u) ⟂ᵢ[P] (fun ω ↦ X (u + u) ω - X u ω) :=
    h.hasIndepIncrements.indepFun_eval_sub (r := 0) (s := u) (t := u + u)
      zero_le (le_add_of_nonneg_right zero_le) h.zero
  have hzero_set : P ((X (u + u)) ⁻¹' {0}) = 0 := by
    rw [ae_iff] at hzero
    have hset : {ω | ¬ X (u + u) ω ≠ 0} = (X (u + u)) ⁻¹' {0} := by
      ext ω
      simp
    rwa [hset] at hzero
  refine ⟨fun a ↦ ?_⟩
  let A : Set Ω := {ω | X u ω = a}
  let B : Set Ω := {ω | X (u + u) ω - X u ω = -a}
  have hPB : P B = P A := by
    have h := hstat_neg.measure_mem_eq (measurableSet_singleton (-a))
    have hleft : (fun ω ↦ X (u + u) ω - X u ω) ⁻¹' {-a} = B := by
      ext ω
      simp [B]
    have hright : (fun ω ↦ -X u ω) ⁻¹' {-a} = A := by
      ext ω
      simp [A, neg_inj]
    rwa [hleft, hright] at h
  have hAB_sub : A ∩ B ⊆ (X (u + u)) ⁻¹' {0} := by
    intro ω hω
    simp only [Set.mem_inter_iff, A, B, Set.mem_ofPred_eq] at hω
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [hω.1] at hω
    linarith [hω.2]
  have hAB_zero : P (A ∩ B) = 0 := measure_mono_null hAB_sub hzero_set
  have hinter : P (A ∩ B) = P A * P B := by
    have h := hindep.measure_inter_preimage_eq_mul ({a} : Set ℝ) ({-a} : Set ℝ)
      (measurableSet_singleton a) (measurableSet_singleton (-a))
    have h1 : (X u) ⁻¹' {a} = A := by
      ext ω
      simp [A]
    have h2 : (fun ω ↦ X (u + u) ω - X u ω) ⁻¹' {-a} = B := by
      ext ω
      simp [B]
    rwa [h1, h2] at h
  have hA0 : P A = 0 := by
    have h1 : P A * P B = 0 := by
      rw [← hinter]
      exact hAB_zero
    have hsq : P A * P A = 0 := by
      rwa [hPB] at h1
    exact (mul_eq_zero.mp hsq).elim id id
  rw [Measure.map_apply_of_aemeasurable (hXm u) (measurableSet_singleton a)]
  exact hA0

/-- For a real Lévy process with càdlàg paths, symmetric at time `1`, and not hitting `0` at time
`1`, every positive-time marginal is symmetric and has no atoms. -/
theorem symm_and_nullSingleton {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
    (h : IsLevyProcess X P) (c : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (s : IdentDistrib (fun ω ↦ -X 1 ω) (X 1) P P) (z : ∀ᵐ ω ∂P, X 1 ω ≠ 0) :
    ∀ t : ℝ≥0, 0 < t →
      IdentDistrib (X t) (fun ω ↦ -X t ω) P P ∧ NullSingletonClass (P.map (X t)) := by
  obtain ⟨hprob, hmeas⟩ := Kallenberg.IsLevyProcess.isProbabilityMeasure_and_aemeasurable h
  let diffuseTimesProbability : IsProbabilityMeasure P := hprob
  have hsymm : ∀ t : ℝ≥0, IdentDistrib (X t) (fun ω ↦ -X t ω) P P :=
    identDistrib_neg_of_identDistrib_one h c s
  let u : ℕ → ℝ≥0 := fun n ↦ (1 / 2 : ℝ≥0) ^ (n + 1)
  have hdiff_u : ∀ n : ℕ, NullSingletonClass (P.map (X (u n))) := by
    intro n
    induction n with
    | zero =>
        have hzero : ∀ᵐ ω ∂P, X (u 0 + u 0) ω ≠ 0 := by
          have hu0 : u 0 + u 0 = 1 := by
            norm_num [u]
          rwa [hu0]
        exact nullSingletonClass_of_zero_avoiding_two_mul h hmeas (hsymm (u 0)) hzero
    | succ n ih =>
        have hne : ∀ᵐ ω ∂P, X (u n) ω ≠ 0 := by
          rw [ae_iff]
          have hset : {ω | ¬ X (u n) ω ≠ 0} = (X (u n)) ⁻¹' {0} := by
            ext ω
            simp
          rw [hset, ← Measure.map_apply_of_aemeasurable (hmeas (u n)) (measurableSet_singleton 0)]
          exact ih.measure_singleton 0
        have hu2 : u (n + 1) + u (n + 1) = u n := by
          have h1 : u (n + 1) = u n * (1 / 2 : ℝ≥0) := by
            change (1 / 2 : ℝ≥0) ^ ((n + 1) + 1) = (1 / 2 : ℝ≥0) ^ (n + 1) * (1 / 2 : ℝ≥0)
            rw [pow_succ]
          have hhalf : (1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0) = 1 := by norm_num
          calc
            u (n + 1) + u (n + 1) = u n * (1 / 2 : ℝ≥0) + u n * (1 / 2 : ℝ≥0) := by rw [h1]
            _ = u n * ((1 / 2 : ℝ≥0) + (1 / 2 : ℝ≥0)) := by ring
            _ = u n := by rw [hhalf, mul_one]
        have hzero : ∀ᵐ ω ∂P, X (u (n + 1) + u (n + 1)) ω ≠ 0 := by
          rwa [hu2]
        exact nullSingletonClass_of_zero_avoiding_two_mul h hmeas (hsymm (u (n + 1))) hzero
  have htend : Tendsto u atTop (𝓝 0) := by
    have hlim := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ≥0)) (by norm_num)
    have hlim' := hlim.mul_const (1 / 2 : ℝ≥0)
    simpa only [u, pow_succ, zero_mul] using hlim'
  intro t ht
  refine ⟨hsymm t, ?_⟩
  obtain ⟨n, hn⟩ := eventually_atTop.1 (htend.eventually (Iio_mem_nhds ht))
  have hu_lt : u n < t := hn n le_rfl
  have hu_le : u n ≤ t := le_of_lt hu_lt
  refine ⟨fun a ↦ ?_⟩
  have hY_aeme : AEMeasurable (fun ω ↦ a - (X t ω - X (u n) ω)) P :=
    aemeasurable_const.sub ((hmeas t).sub (hmeas (u n)))
  have hindep : IndepFun (X (u n)) (fun ω ↦ a - (X t ω - X (u n) ω)) P := by
    have hψ : Measurable (fun x : ℝ ↦ a - x) := measurable_const.sub measurable_id
    have h1 : IndepFun (id ∘ X (u n)) ((fun x : ℝ ↦ a - x) ∘ (X t - X (u n))) P :=
      (h.hasIndepIncrements.indepFun_eval_sub (r := 0) (s := u n) (t := t)
        zero_le hu_le h.zero).comp measurable_id hψ
    have hf : (id ∘ X (u n)) =ᵐ[P] X (u n) := by
      filter_upwards with ω
      rfl
    have hg : ((fun x : ℝ ↦ a - x) ∘ (X t - X (u n))) =ᵐ[P]
        (fun ω ↦ a - (X t ω - X (u n) ω)) := by
      filter_upwards with ω
      simp only [Function.comp_apply, Pi.sub_apply]
    exact h1.congr hf hg
  have hne := Kallenberg.Internal.Brownian.ae_ne_of_indepFun_of_noAtoms (hmeas (u n)) hY_aeme hindep (hdiff_u n)
  have hsub : {ω | X t ω = a} ⊆ {ω | X (u n) ω = a - (X t ω - X (u n) ω)} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [hω]
    ring
  have hnull : P {ω | X t ω = a} = 0 := by
    refine measure_mono_null hsub ?_
    have h0 : P {ω | ¬ X (u n) ω ≠ a - (X t ω - X (u n) ω)} = 0 := ae_iff.1 hne
    simpa only [not_ne_iff] using h0
  rw [Measure.map_apply_of_aemeasurable (hmeas t) (measurableSet_singleton a)]
  exact hnull

end Kallenberg.Internal.LevyProcesses.DiffuseTimes
