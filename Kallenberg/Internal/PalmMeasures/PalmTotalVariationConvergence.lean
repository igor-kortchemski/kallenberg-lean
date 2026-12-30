/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.SmallSetHittingProbability
public import Kallenberg.Internal.PalmMeasures.TotalVariationSmallCells

/-! # Auxiliary results: Convergence in total variation to the Palm distribution

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmInversion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

section OnePointDomination

variable {Ω E T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  [MeasurableSpace E] [AddCommGroup E] [MeasurableAdd₂ E]
  [MeasurableNeg E] [Bornology E] [LocalizedSpace E] [MeasurableSpace T] [AddAction E T]
  [MeasurableVAdd₂ E T] {ξ : Ω → Measure E} {η : Ω → T}

private lemma aemeasurable_vaddPair_neg (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    {σ : Ω → E} (hσ : Measurable σ) :
    AEMeasurable (fun ω => Measure.vaddPair (-(σ ω)) (ξ ω, η ω)) P := by
  have hf : Measurable fun ω ↦ Measure.vaddPair (-(σ ω)) (boundedlyFinitePair (ξ ω, η ω)) :=
    measurable_vaddPair_boundedlyFinitePair.comp (hσ.neg.prodMk (hξ.measurable.prodMk hη))
  refine hf.aemeasurable.congr ?_
  filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
  rw [boundedlyFinitePair_eq_self hω]

private lemma map_restrict_vaddPair_neg_le_palmMeasureOn (hξ : IsRandomMeasure ξ P)
    (hη : Measurable η) {B : Set E} (hB : MeasurableSet B) {σ : Ω → E} (hσ : Measurable σ)
    (hσB : ∀ᵐ ω ∂P, ξ ω B = 1 → (ξ ω).restrict B = Measure.dirac (σ ω)) :
    (P.restrict {ω | ξ ω B = 1}).map
        (fun ω => Measure.vaddPair (-(σ ω)) (ξ ω, η ω)) ≤ palmMeasureOn B ξ η P := by
  classical
  let R : Ω → Measure E × T := fun ω => Measure.vaddPair (-(σ ω)) (ξ ω, η ω)
  let S : Set Ω := {ω | ξ ω B = 1}
  have hR : AEMeasurable R P := aemeasurable_vaddPair_neg hξ hη hσ
  have hS : MeasurableSet S :=
    ((Measure.measurable_coe hB).comp hξ.measurable) (measurableSet_singleton 1)
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [Measure.map_apply_of_aemeasurable hR.restrict hA,
    Measure.restrict_apply₀ (hR.restrict.nullMeasurableSet_preimage hA)]
  have hpre : NullMeasurableSet (R ⁻¹' A) P := hR.nullMeasurableSet_preimage hA
  have hset : NullMeasurableSet (R ⁻¹' A ∩ S) P := hpre.inter hS.nullMeasurableSet
  rw [← lintegral_indicator_one₀ hset]
  rw [palmMeasureOn_eq_bind_palmMeasureOnMap hξ B,
    Measure.bind_apply hA (aemeasurable_palmMeasureOnMap hξ hη hB)]
  refine lintegral_mono_ae ?_
  filter_upwards [hξ.ae_isBoundedlyFinite, hσB] with ω hω hσω
  by_cases h1 : ξ ω B = 1
  · have hmem : ω ∈ R ⁻¹' A ∩ S ↔ R ω ∈ A := by simp [S, h1]
    simp only [Set.indicator_apply, hmem]
    have hfy : Measurable (fun y : E => Measure.vaddPair (-y) (ξ ω, η ω)) :=
      measurable_vaddPair_neg_of_isBoundedlyFinite hω
    have hμ : (((ξ ω).boundedlyFiniteVersion : BoundedlyFiniteMeasure E) : Measure E) = ξ ω :=
      Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω
    simp only [palmMeasureOnMap, hμ]
    rw [hσω h1, Measure.map_dirac' hfy, Measure.dirac_apply' _ hA]
    rfl
  · have hmem : ω ∉ R ⁻¹' A ∩ S := by simp [S, h1]
    rw [Set.indicator_of_notMem hmem]
    exact zero_le

end OnePointDomination

section EuclideanNormalization

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [SFinite P]
  [MeasurableSpace T] {d : ℕ} [AddAction (EuclideanSpace ℝ (Fin d)) T]
  [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}

private lemma inv_bind_smul_palmMeasureOn_eq_palmDistribution (hξ : IsRandomMeasure ξ P)
    (hη : Measurable η) (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) (hBpos : volume B ≠ 0)
    (hfin : P.bind ξ B ≠ ∞) (hc0 : palmMeasure ξ η P Set.univ ≠ 0) :
    (P.bind ξ B)⁻¹ • palmMeasureOn B ξ η P = palmDistribution ξ η P := by
  have hbind : P.bind ξ B = volume B * palmMeasure ξ η P Set.univ :=
    bind_apply_eq_mul_palmMass hξ hη hst hB
  have hvtop : volume B ≠ ∞ := by
    intro hv
    apply hfin
    rw [hbind, hv]
    simp [hc0]
  rw [palmMeasureOn_eq_smul_palmMeasure hξ hη hst hB, hbind, smul_smul]
  unfold palmDistribution
  congr 1
  calc
    (volume B * palmMeasure ξ η P Set.univ)⁻¹ * volume B =
        (volume B)⁻¹ * (palmMeasure ξ η P Set.univ)⁻¹ * volume B := by
      rw [ENNReal.mul_inv (Or.inl hBpos) (Or.inl hvtop)]
    _ = (palmMeasure ξ η P Set.univ)⁻¹ * ((volume B)⁻¹ * volume B) := by ac_rfl
    _ = (palmMeasure ξ η P Set.univ)⁻¹ := by
      rw [ENNReal.inv_mul_cancel hBpos hvtop, mul_one]

end EuclideanNormalization

section Origin

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace T] {d : ℕ} [AddAction (EuclideanSpace ℝ (Fin d)) T]
  [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T]
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}
  {B : ℕ → Set (EuclideanSpace ℝ (Fin d))}

/-- [kallenberg2021], Theorem 31.5 (ii): the conditional shifted law on the one-point event
converges in total variation to the Palm distribution. -/
theorem tendsto_etvDist_cond_apply_eq_one_palmDistribution (hξ : IsPointProcess ξ P)
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hη : Measurable η)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (h0 : ¬ ∀ᵐ ω ∂P, ξ ω = 0) (hB : ∀ n, MeasurableSet (B n))
    (hBpos : ∀ n, volume (B n) ≠ 0)
    (hBlim : ∀ ε > 0, ∀ᶠ n in atTop, B n ⊆ Metric.ball 0 ε)
    (hfin : P.bind ξ (B 0) ≠ ∞) {σ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hσ : ∀ n, Measurable (σ n))
    (hσB : ∀ n, ∀ᵐ ω ∂P, ξ ω (B n) = 1 →
      (ξ ω).restrict (B n) = Measure.dirac (σ n ω)) :
    Tendsto (fun n ↦ etvDist
      (P[|{ω | ξ ω (B n) = 1}].map fun ω ↦ Measure.vaddPair (-(σ n ω)) (ξ ω, η ω))
      (palmDistribution ξ η P)) atTop (𝓝 0) := by
  have hstξ : IsTranslationStationary ξ P := isTranslationStationary_of_isVAddStationaryPair hst
  let p : ℕ → ℝ≥0∞ := fun n => P {ω | ξ ω (B n) = 1}
  let mass : ℕ → ℝ≥0∞ := fun n => P.bind ξ (B n)
  have hconv : Tendsto (fun n => p n / mass n) atTop (𝓝 1) := by
    simpa only [p, mass] using tendsto_measure_apply_eq_one_div_bind hξ hsimple hstξ h0 hB hBpos
      hBlim hfin
  have hsub : Tendsto (fun n => 1 - p n / mass n) atTop (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ≥0∞ => 1 - x) :=
      ENNReal.continuous_sub_left ENNReal.one_ne_top
    simpa [Function.comp_def] using (hcont.tendsto (1 : ℝ≥0∞)).comp hconv
  have htwo : Tendsto (fun n => 2 * (1 - p n / mass n)) atTop (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hsub (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    simpa using h
  have hc0 : palmMeasure ξ η P Set.univ ≠ 0 := by
    rw [palmMeasure_apply_univ_eq_bind_cube hξ.toIsRandomMeasure hη]
    exact bind_euclideanCube_ne_zero hξ.toIsRandomMeasure hstξ h0
  have hgood : ∀ᶠ n in atTop, 0 < p n ∧ mass n ≠ ∞ := by
    have hpos := hconv.eventually (isOpen_Ioi.mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
    filter_upwards [hpos] with n hn
    exact ⟨pos_iff_ne_zero.mpr (ENNReal.div_pos_iff.mp hn).1, (ENNReal.div_pos_iff.mp hn).2⟩
  have hbound : ∀ᶠ n in atTop,
      etvDist (P[|{ω | ξ ω (B n) = 1}].map
          fun ω ↦ Measure.vaddPair (-(σ n ω)) (ξ ω, η ω)) (palmDistribution ξ η P) ≤
        2 * (1 - p n / mass n) := by
    filter_upwards [hgood] with n hn
    let R : Ω → Measure (EuclideanSpace ℝ (Fin d)) × T :=
      fun ω => Measure.vaddPair (-(σ n ω)) (ξ ω, η ω)
    let N : Measure (Measure (EuclideanSpace ℝ (Fin d)) × T) :=
      (P.restrict {ω | ξ ω (B n) = 1}).map R
    let M : Measure (Measure (EuclideanSpace ℝ (Fin d)) × T) := palmMeasureOn (B n) ξ η P
    have hR : AEMeasurable R P := aemeasurable_vaddPair_neg hξ.toIsRandomMeasure hη (hσ n)
    have hN_le_M : N ≤ M := map_restrict_vaddPair_neg_le_palmMeasureOn hξ.toIsRandomMeasure hη
      (hB n) (hσ n) (hσB n)
    have hN_univ : N Set.univ = p n := by
      rw [Measure.map_apply_of_aemeasurable hR.restrict MeasurableSet.univ]
      simp [p]
    have hM_univ : M Set.univ = mass n := by
      change palmMeasureOn (B n) ξ η P Set.univ = P.bind ξ (B n)
      rw [palmMeasureOn_eq_smul_palmMeasure hξ.toIsRandomMeasure hη hst (hB n),
        Measure.smul_apply, smul_eq_mul,
        bind_apply_eq_mul_palmMass hξ.toIsRandomMeasure hη hst (hB n)]
    have hMfin : IsFiniteMeasure M := by
      rw [isFiniteMeasure_iff, hM_univ]
      exact lt_top_iff_ne_top.mpr hn.2
    have hp0 : N Set.univ ≠ 0 := by rw [hN_univ]; exact hn.1.ne'
    have hle := etvDist_inv_smul_le_two_mul_one_sub_div (N := N) (N' := M) hN_le_M hp0
    have hcond : P[|{ω | ξ ω (B n) = 1}].map R = (p n)⁻¹ • N := by
      change ((P {ω | ξ ω (B n) = 1})⁻¹ • P.restrict {ω | ξ ω (B n) = 1}).map R = _
      exact Measure.map_smul _ hR.restrict
    have hcondM : (mass n)⁻¹ • M = palmDistribution ξ η P :=
      inv_bind_smul_palmMeasureOn_eq_palmDistribution hξ.toIsRandomMeasure hη hst (hB n)
        (hBpos n) hn.2 hc0
    change etvDist (P[|{ω | ξ ω (B n) = 1}].map R) (palmDistribution ξ η P) ≤ _
    rw [hcond, ← hcondM]
    rwa [hN_univ, hM_univ] at hle
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htwo
    (Eventually.of_forall fun _ => zero_le) hbound

end Origin

end Kallenberg.Internal.PalmMeasures
