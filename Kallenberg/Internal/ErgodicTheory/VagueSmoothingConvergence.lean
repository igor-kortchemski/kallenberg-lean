/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.Internal.ErgodicTheory.TotalVariationSmoothing
public import Kallenberg.Internal.ErgodicTheory.WeightAverageProbabilityConvergence
public import Kallenberg.Internal.Measure.TotalVariation
public import Kallenberg.VagueConvergence.VagueTopology

/-! # Auxiliary results

Smoothing by weakly asymptotically invariant laws, vague convergence in probability.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.InvariantSmoothing`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- Reflection preserves asymptotic invariance of a uniformly bounded family of finite measures on
Euclidean space. -/
private theorem isAsymptoticallyInvariant_map_neg {d : ℕ}
    {μ : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsFiniteMeasure (μ n)]
    (hμ : Measure.IsAsymptoticallyInvariant μ atTop) :
    Measure.IsAsymptoticallyInvariant (fun n ↦ (μ n).map fun x ↦ -x) atTop := by
  rcases hμ with ⟨⟨C, hC, hmass⟩, hshift⟩
  refine ⟨⟨C, hC, fun n ↦ ?_⟩, fun s ↦ ?_⟩
  · rw [Measure.map_apply measurable_neg MeasurableSet.univ]
    simpa using hmass n
  · have hconv : ∀ n, ((μ n).map fun x ↦ -x) ∗ Measure.dirac s =
        (μ n ∗ Measure.dirac (-s)).map fun x ↦ -x := by
      intro n
      simpa using (Measure.map_conv_addMonoidHom (μ := μ n) (ν := Measure.dirac (-s))
        negAddMonoidHom measurable_neg).symm
    have hbound : ∀ n, etvDist ((μ n).map fun x ↦ -x)
        (((μ n).map fun x ↦ -x) ∗ Measure.dirac s) ≤
          2 * etvDist (μ n) (μ n ∗ Measure.dirac (-s)) := by
      intro n
      rw [hconv n]
      exact Kallenberg.Internal.Measure.etvDist_map_le_two_mul measurable_neg
    have hlim := ENNReal.Tendsto.const_mul (a := 2) (hshift (-s)) (Or.inr (by norm_num))
    rw [mul_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n ↦ zero_le) hbound

/-- [kallenberg2021], Theorem 30.12 (i): smoothing a stationary random measure by weakly
asymptotically invariant laws gives vague convergence in probability to its sample intensity times
volume. -/
theorem tendstoInMeasureVague_conv_sampleIntensity_smul_volume {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsProbabilityMeasure (ν n)]
    (hξ : IsStationaryRandomMeasure ξ P) (hfin : ∀ᵐ ω ∂P, sampleIntensity ξ P ω < ∞)
    (hν : Measure.IsWeaklyAsymptoticallyInvariant volume ν atTop) :
    TendstoInMeasureVague (fun n ω ↦ ξ ω ∗ ν n) atTop
      (fun ω ↦ sampleIntensity ξ P ω • volume) P := by
  have _ := hfin
  intro g hg
  let m : ℝ≥0∞ := ∫⁻ x, (g x : ℝ≥0∞)
  have hgmeas : Measurable fun x ↦ (g x : ℝ≥0∞) := hg.continuous.measurable.coe_nnreal_ennreal
  have hvolbf : (volume : Measure (EuclideanSpace ℝ (Fin d))).IsBoundedlyFinite :=
    ⟨fun _B hB ↦ hB.measure_lt_top⟩
  have hmfin : m < ∞ := lintegral_lt_top_of_isVagueTestFunction hg hvolbf
  by_cases hm0 : m = 0
  · have hgae : (fun x ↦ (g x : ℝ≥0∞)) =ᵐ[volume] 0 :=
      (lintegral_eq_zero_iff hgmeas).mp hm0
    have hgzero : g = 0 := by
      have h := (Continuous.ae_eq_iff_eq volume
        (ENNReal.continuous_coe.comp hg.continuous) continuous_zero).mp hgae
      funext x
      have hx := congrFun h x
      simpa using hx
    subst g
    simp [TendstoInMeasureENNReal, tendstoInMeasure_iff_dist]
    intro ε hε
    have hset : {x : Ω | ε ≤ (0 : ℝ)} = ∅ := by
      ext x
      simp [not_le_of_gt hε]
    rw [hset, measure_empty]
  · obtain ⟨K, hK⟩ := hg.exists_le
    let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun n x ↦
      m⁻¹ * ∫⁻ y, (g (x + y) : ℝ≥0∞) ∂ν n
    let f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0 := fun n x ↦ (F n x).toNNReal
    have hinmeas : ∀ n, Measurable fun x ↦ ∫⁻ y, (g (x + y) : ℝ≥0∞) ∂ν n := fun n ↦
      (hgmeas.comp measurable_add).lintegral_prod_right'
    have hFmeas : ∀ n, Measurable (F n) := fun n ↦ measurable_const.mul (hinmeas n)
    have hinlt : ∀ n x, (∫⁻ y, (g (x + y) : ℝ≥0∞) ∂ν n) < ∞ := by
      intro n x
      calc
        (∫⁻ y, (g (x + y) : ℝ≥0∞) ∂ν n) ≤ ∫⁻ _y, (K : ℝ≥0∞) ∂ν n :=
          lintegral_mono fun y ↦ ENNReal.coe_le_coe.mpr (hK (x + y))
        _ = (K : ℝ≥0∞) := by simp
        _ < ∞ := ENNReal.coe_lt_top
    have hFlt : ∀ n x, F n x < ∞ := fun n x ↦
      ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hm0)) (hinlt n x)
    have hf_coe : ∀ n x, (f n x : ℝ≥0∞) = F n x := fun n x ↦
      ENNReal.coe_toNNReal (hFlt n x).ne
    have hm_int : ∫⁻ x, m⁻¹ * (g x : ℝ≥0∞) = 1 := by
      rw [lintegral_const_mul _ hgmeas, ENNReal.inv_mul_cancel hm0 hmfin.ne]
    have hFint : ∀ n, ∫⁻ x, F n x = 1 := by
      intro n
      have hunc : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin d) ↦
          (g (x + y) : ℝ≥0∞)) := hgmeas.comp measurable_add
      have hswap : (∫⁻ x, ∫⁻ y, (g (x + y) : ℝ≥0∞) ∂ν n) =
          ∫⁻ y, (∫⁻ x, (g (x + y) : ℝ≥0∞)) ∂ν n :=
        lintegral_lintegral_swap (μ := volume) (ν := ν n) hunc.aemeasurable
      calc
        (∫⁻ x, F n x) = m⁻¹ * ∫⁻ x, ∫⁻ y, (g (x + y) : ℝ≥0∞) ∂ν n :=
          lintegral_const_mul _ (hinmeas n)
        _ = m⁻¹ * ∫⁻ y, (∫⁻ x, (g (x + y) : ℝ≥0∞)) ∂ν n := by rw [hswap]
        _ = m⁻¹ * ∫⁻ _y, m ∂ν n :=
          congrArg (m⁻¹ * ·) (lintegral_congr fun y ↦
            lintegral_add_right_eq_self (fun x ↦ (g x : ℝ≥0∞)) y)
        _ = m⁻¹ * m := by simp
        _ = 1 := ENNReal.inv_mul_cancel hm0 hmfin.ne
    have hfweight : ∀ n, IsWeightFunction (f n) := by
      intro n
      refine ⟨(hFmeas n).ennreal_toNNReal, ?_⟩
      rw [lintegral_congr (hf_coe n)]
      exact hFint n
    let q : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun x ↦ m⁻¹ * (g x : ℝ≥0∞)
    let ρ : Measure (EuclideanSpace ℝ (Fin d)) := volume.withDensity q
    let α : Measure (EuclideanSpace ℝ (Fin d)) := ρ.map fun x ↦ -x
    have hqmeas : Measurable q := measurable_const.mul hgmeas
    have hρprob : IsProbabilityMeasure ρ := ⟨by
      simp only [ρ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact hm_int⟩
    have hαprob : IsProbabilityMeasure α := ⟨by
      simp only [α, Measure.map_apply measurable_neg MeasurableSet.univ, Set.preimage_univ]
      exact measure_univ (μ := ρ)⟩
    have hαac : α ≪ volume := by
      intro s hs
      change (ρ.map fun x ↦ -x) s = 0
      rw [measurableEmbedding_neg.map_apply]
      apply withDensity_absolutelyContinuous volume q
      rw [(Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d)))).measure_preimage
        (NullMeasurableSet.of_null hs)]
      exact hs
    have hconvinv : Measure.IsAsymptoticallyInvariant (fun n ↦ ν n ∗ α) atTop :=
      hν.2 α inferInstance hαac
    have hmapinv := isAsymptoticallyInvariant_map_neg hconvinv
    have hαmap : (α.map fun x ↦ -x) = ρ := by
      change ((ρ.map fun x ↦ -x).map fun x ↦ -x) = ρ
      rw [Measure.map_map measurable_neg measurable_neg]
      simp
    have hdensity : ∀ n, volume.withDensity (fun x ↦ (f n x : ℝ≥0∞)) = (ν n ∗ α).map (fun x ↦ -x) := by
      intro n
      calc
        volume.withDensity (fun x ↦ (f n x : ℝ≥0∞)) = volume.withDensity (F n) := by
          congr 1
          funext x
          exact hf_coe n x
        _ = volume.withDensity (fun x ↦ ∫⁻ y, q (x - y) ∂((ν n).map fun y ↦ -y)) := by
          congr 1
          funext x
          rw [lintegral_map (μ := ν n) (f := fun y ↦ q (x - y)) (g := fun y ↦ -y)
            (hqmeas.comp (measurable_const.sub measurable_id)) measurable_neg]
          simp only [F, q, sub_neg_eq_add]
          exact (lintegral_const_mul _ ((hgmeas.comp (measurable_const_add x)))).symm
        _ = (ν n).map (fun x ↦ -x) ∗ ρ :=
          (conv_withDensity_eq_withDensity_lintegral ((ν n).map fun x ↦ -x) hqmeas).symm
        _ = (ν n ∗ α).map (fun x ↦ -x) := by
          have h := Measure.map_conv_addMonoidHom (μ := ν n) (ν := α)
            negAddMonoidHom measurable_neg
          change (ν n ∗ α).map (fun x ↦ -x) =
            (ν n).map (fun x ↦ -x) ∗ α.map (fun x ↦ -x) at h
          rw [hαmap] at h
          exact h.symm
    have hinv : Measure.IsAsymptoticallyInvariant
        (fun n ↦ volume.withDensity fun x ↦ (f n x : ℝ≥0∞)) atTop := by
      simpa only [hdensity] using hmapinv
    have hweight := tendstoInMeasureENNReal_lintegral_sampleIntensity hξ hfweight hinv
    have hmul := tendstoInMeasureENNReal_const_mul hweight hmfin
    rw [TendstoInMeasureENNReal] at hmul ⊢
    refine hmul.congr (fun n ↦ Eventually.of_forall fun ω ↦ ?_)
      (Eventually.of_forall fun ω ↦ ?_)
    · have hconv : (∫⁻ s, (g s : ℝ≥0∞) ∂(ξ ω ∗ ν n)) = m * ∫⁻ x, f n x ∂ξ ω := by
        calc
          (∫⁻ s, (g s : ℝ≥0∞) ∂(ξ ω ∗ ν n)) =
              ∫⁻ x, ∫⁻ y, (g (x + y) : ℝ≥0∞) ∂ν n ∂ξ ω :=
            Measure.lintegral_conv hgmeas
          _ = m * ∫⁻ x, F n x ∂ξ ω := by
            rw [lintegral_const_mul _ (hinmeas n), ← mul_assoc,
              ENNReal.mul_inv_cancel hm0 hmfin.ne, one_mul]
          _ = m * ∫⁻ x, f n x ∂ξ ω := by rw [lintegral_congr (hf_coe n)]
      simpa using congrArg ENNReal.expNeg hconv.symm
    · simp only [lintegral_smul_measure, smul_eq_mul]
      rw [mul_comm]

end Kallenberg.Internal.ErgodicTheory
