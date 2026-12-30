/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.EmpiricalLimitErgodicity
public import Kallenberg.Internal.ErgodicTheory.ConvexAveragingSequences
public import Kallenberg.Internal.ErgodicTheory.WienerNonnegativeConvergence
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Auxiliary results: The set of the ergodic measures is measurable

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ErgodicDecomposition`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v w

namespace Kallenberg.Internal.ErgodicTheory

variable {d : ℕ} {S : Type*} [MeasurableSpace S] {T : EuclideanSpace ℝ (Fin d) → S → S}

/-- The kernel from probability measures to the state space given by the identity. -/
private noncomputable def probabilityMeasureKernel (S : Type*) [MeasurableSpace S] :
    Kernel {μ : Measure S // IsProbabilityMeasure μ} S where
  toFun := fun μ => μ.1
  measurable' := measurable_subtype_coe

private local instance isMarkovKernel_probabilityMeasureKernel (S : Type*) [MeasurableSpace S] :
    IsMarkovKernel (probabilityMeasureKernel S) :=
  ⟨fun μ => μ.2⟩

/-- A probability measure is preserved by all the maps of a flow if and only if, for Lebesgue-almost
every time, it gives the same mass to the preimages of a measure-determining π-system. -/
private lemma invariant_iff_ae_eval_eq
    {A : ℕ → Set S} (hA : ∀ k, MeasurableSet (A k))
    (hpi : IsPiSystem (Set.range A))
    (hgen : (‹MeasurableSpace S› : MeasurableSpace S) = MeasurableSpace.generateFrom (Set.range A))
    (hT : IsMeasurableFlow T) {μ : Measure S} [IsProbabilityMeasure μ] :
    (∀ s, MeasurePreserving (T s) μ μ) ↔
      ∀ᵐ s ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        ∀ k, μ ((T s) ⁻¹' A k) = μ (A k) := by
  constructor
  · intro hμ
    exact Filter.Eventually.of_forall fun s k => by
      have hTm : Measurable (T s) :=
        hT.measurable_uncurry.comp (measurable_id.prodMk measurable_const)
      calc μ ((T s) ⁻¹' A k) = (μ.map (T s)) (A k) := (Measure.map_apply hTm (hA k)).symm
        _ = μ (A k) := by rw [(hμ s).map_eq]
  · intro hae
    have hmap_ae : ∀ᵐ s ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), μ.map (T s) = μ := by
      filter_upwards [hae] with s hs
      have hTm : Measurable (T s) :=
        hT.measurable_uncurry.comp (measurable_id.prodMk measurable_const)
      refine ext_of_generate_finite (Set.range A) hgen hpi (μ := μ.map (T s)) (ν := μ) ?_ ?_
      · intro C hC
        obtain ⟨k, rfl⟩ := hC
        rw [Measure.map_apply hTm (hA k), hs k]
      · simp
    exact measurePreserving_of_ae_measurePreserving hT hmap_ae

/-- The set of invariant probability measures is measurable. -/
private lemma measurableSet_invariantFamily (hT : IsMeasurableFlow T)
    {A : ℕ → Set S} (hA : ∀ k, MeasurableSet (A k))
    (hpi : IsPiSystem (Set.range A))
    (hgen : (‹MeasurableSpace S› : MeasurableSpace S) = MeasurableSpace.generateFrom (Set.range A)) :
    MeasurableSet {μ : {μ : Measure S // IsProbabilityMeasure μ} |
      ∀ s, MeasurePreserving (T s) μ.1 μ.1} := by
  let P := {μ : Measure S // IsProbabilityMeasure μ}
  let E := EuclideanSpace ℝ (Fin d)
  let S_inv : Set (P × E) :=
    {p | ∀ k, p.1.1 ((T p.2) ⁻¹' A k) = p.1.1 (A k)}
  have hS_inv : MeasurableSet S_inv := by
    have hS_inv_eq : S_inv = ⋂ k : ℕ, {p : P × E | p.1.1 ((T p.2) ⁻¹' A k) = p.1.1 (A k)} := by
      ext p
      simp [S_inv]
    rw [hS_inv_eq]
    refine MeasurableSet.iInter fun k : ℕ => ?_
    let L : Kernel (P × E) S := (probabilityMeasureKernel S).comap Prod.fst measurable_fst
    let t : Set ((P × E) × S) := {q | T q.1.2 q.2 ∈ A k}
    have ht : MeasurableSet t := by
      have hfun : Measurable fun q : (P × E) × S => T q.1.2 q.2 :=
        hT.measurable_uncurry.comp
          (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
      exact hfun (hA k)
    have hleft : Measurable fun p : P × E => p.1.1 ((T p.2) ⁻¹' A k) := by
      have h := Kernel.measurable_kernel_prodMk_left (κ := L) ht
      convert h using 1
      ext p
      rfl
    have hright : Measurable fun p : P × E => p.1.1 (A k) :=
      (Measure.measurable_coe (hA k)).comp (measurable_subtype_coe.comp measurable_fst)
    exact measurableSet_eq_fun hleft hright
  have hpre : Measurable fun μ : P => (volume : Measure E) (Prod.mk μ ⁻¹' S_invᶜ) :=
    measurable_measure_prodMk_left (ν := (volume : Measure E)) hS_inv.compl
  have hset : {μ : P | ∀ s, MeasurePreserving (T s) μ.1 μ.1} =
      (fun μ : P => (volume : Measure E) (Prod.mk μ ⁻¹' S_invᶜ)) ⁻¹' {0} := by
    ext μ
    have : IsProbabilityMeasure μ.1 := μ.2
    change (∀ s, MeasurePreserving (T s) μ.1 μ.1) ↔
      (volume : Measure E) (Prod.mk μ ⁻¹' S_invᶜ) = 0
    have hset_eq : {s : E | ¬ ∀ k, μ.1 ((T s) ⁻¹' A k) = μ.1 (A k)} =
        Prod.mk μ ⁻¹' S_invᶜ := by
      ext s
      simp [S_inv]
    rw [invariant_iff_ae_eval_eq hA hpi hgen hT (μ := μ.1), ae_iff, hset_eq]
  rw [hset]
  exact hpre (measurableSet_singleton 0)

/-- The set of probability measures for which the empirical averages converge almost surely to their
masses on a measurable sequence is measurable. -/
private lemma measurableSet_empiricalFamily (hT : IsMeasurableFlow T)
    {A : ℕ → Set S} (hA : ∀ k, MeasurableSet (A k))
    (B : ℕ → Set (EuclideanSpace ℝ (Fin d))) :
    MeasurableSet {μ : {μ : Measure S // IsProbabilityMeasure μ} |
      ∀ k, ∀ᵐ y ∂μ.1, Tendsto
        (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, (A k).indicator 1 (T s y))
        atTop (𝓝 (μ.1 (A k)))} := by
  let P := {μ : Measure S // IsProbabilityMeasure μ}
  let g : ℕ → S → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
    fun k y s => (A k).indicator (1 : S → ℝ≥0∞) (T s y)
  let a : ℕ → S → ℕ → ℝ≥0∞ :=
    fun k y n => (volume (B n))⁻¹ * ∫⁻ s in B n, g k y s ∂volume
  have hg_meas : ∀ k, Measurable (Function.uncurry (g k)) := by
    intro k
    have hind : Measurable ((A k).indicator (1 : S → ℝ≥0∞)) :=
      (measurable_const : Measurable fun _ : S => (1 : ℝ≥0∞)).indicator (hA k)
    exact hind.comp hT.measurable_uncurry
  have ha_meas : ∀ k n, Measurable fun y : S => a k y n := by
    intro k n
    exact measurable_const.mul ((hg_meas k).lintegral_prod_right' (ν := volume.restrict (B n)))
  have hset : {μ : P | ∀ k, ∀ᵐ y ∂μ.1, Tendsto
        (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, (A k).indicator 1 (T s y))
        atTop (𝓝 (μ.1 (A k)))} =
      ⋂ k : ℕ, {μ : P | ∀ᵐ y ∂μ.1, Tendsto (fun n => a k y n) atTop (𝓝 (μ.1 (A k)))} := by
    ext μ
    simp [a, g]
  rw [hset]
  refine MeasurableSet.iInter fun k : ℕ => ?_
  let S_k : Set (P × S) :=
    {p | Tendsto (fun n => a k p.2 n) atTop (𝓝 (p.1.1 (A k)))}
  have hS_k : MeasurableSet S_k := by
    have hf : ∀ n, Measurable fun p : P × S => a k p.2 n :=
      fun n => (ha_meas k n).comp measurable_snd
    have hg : Measurable fun p : P × S => p.1.1 (A k) :=
      (Measure.measurable_coe (hA k)).comp (measurable_subtype_coe.comp measurable_fst)
    exact measurableSet_tendsto_fun hf hg
  have hmeas_zero : Measurable fun μ : P => μ.1 (Prod.mk μ ⁻¹' S_kᶜ) := by
    have h := Kernel.measurable_kernel_prodMk_left (κ := probabilityMeasureKernel S) hS_k.compl
    simpa [probabilityMeasureKernel] using h
  have hEq : {μ : P | ∀ᵐ y ∂μ.1, Tendsto (fun n => a k y n) atTop (𝓝 (μ.1 (A k)))} =
      (fun μ : P => μ.1 (Prod.mk μ ⁻¹' S_kᶜ)) ⁻¹' {0} := by
    ext μ
    change (∀ᵐ y ∂μ.1, Tendsto (fun n => a k y n) atTop (𝓝 (μ.1 (A k)))) ↔
      μ.1 (Prod.mk μ ⁻¹' S_kᶜ) = 0
    have hset_eq : {y : S | ¬ Tendsto (fun n => a k y n) atTop (𝓝 (μ.1 (A k)))} =
        Prod.mk μ ⁻¹' S_kᶜ := by
      ext y
      simp [S_k]
    rw [ae_iff, hset_eq]
  rw [hEq]
  exact hmeas_zero (measurableSet_singleton 0)

/-- A probability measure is ergodic for a measurable flow if and only if it is invariant and the
empirical averages of its indicator functions converge almost surely to its masses. -/
private lemma ergodicFamily_iff_invariant_and_empirical
    (hT : IsMeasurableFlow T)
    {A : ℕ → Set S} (hA : ∀ k, MeasurableSet (A k))
    (hdet : IsMeasureDetermining (Set.range A))
    {B : ℕ → Set (EuclideanSpace ℝ (Fin d))} (hB : IsConvexAveragingSequence B)
    {μ : Measure S} [IsProbabilityMeasure μ] :
    ErgodicFamily T μ ↔
      (∀ s, MeasurePreserving (T s) μ μ) ∧
      ∀ k, ∀ᵐ y ∂μ, Tendsto
        (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, (A k).indicator 1 (T s y))
        atTop (𝓝 (μ (A k))) := by
  constructor
  · intro hErg
    refine ⟨hErg.measurePreserving, ?_⟩
    intro k
    exact ae_tendsto_inv_volume_mul_setLIntegral_indicator_eq_measure_of_ergodicFamily
      hT hErg hB (hA k)
  · rintro ⟨hInv, hEmp⟩
    have h := ergodicFamily_of_ae_tendsto_empirical (T := T) (P := μ) (ξ := id)
      measurable_id hT ?_ hB hA hdet ?_
    · simpa [Measure.map_id] using h
    · simpa [Measure.map_id] using hInv
    · simpa [Measure.map_id] using hEmp

/-- Used for [kallenberg2021], Theorem 25.24 (ii): on a Borel space, the ergodic probability
measures of a measurable flow form a measurable set in the space of measures, with the σ-field
generated by the evaluations. So a mixing measure can be restricted to this set. -/
theorem measurableSet_ergodicFamily [StandardBorelSpace S] (hT : IsMeasurableFlow T) :
    MeasurableSet {μ : Measure S | IsProbabilityMeasure μ ∧ ErgodicFamily T μ} := by
  obtain ⟨A, hA, hpi, hgen, hdet⟩ := exists_measureDetermining_sequence S
  let B : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n => Metric.ball (0 : EuclideanSpace ℝ (Fin d)) n
  have hB : IsConvexAveragingSequence B := isConvexAveragingSequence_ball
  let P := {μ : Measure S // IsProbabilityMeasure μ}
  have hP : MeasurableSet {μ : Measure S | IsProbabilityMeasure μ} :=
    ProbabilityMeasure.measurableSet_isProbabilityMeasure
  have hInv : MeasurableSet {μ : P | ∀ s, MeasurePreserving (T s) μ.1 μ.1} :=
    measurableSet_invariantFamily hT hA hpi hgen
  have hEmp : MeasurableSet {μ : P | ∀ k, ∀ᵐ y ∂μ.1, Tendsto
      (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, (A k).indicator 1 (T s y))
      atTop (𝓝 (μ.1 (A k)))} :=
    measurableSet_empiricalFamily hT hA B
  have hErgP : MeasurableSet {μ : P | ErgodicFamily T μ.1} := by
    have hEq : {μ : P | ErgodicFamily T μ.1} =
        {μ : P | ∀ s, MeasurePreserving (T s) μ.1 μ.1} ∩
        {μ : P | ∀ k, ∀ᵐ y ∂μ.1, Tendsto
          (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, (A k).indicator 1 (T s y))
          atTop (𝓝 (μ.1 (A k)))} := by
      ext μ
      have : IsProbabilityMeasure μ.1 := μ.2
      change ErgodicFamily T μ.1 ↔
        (∀ s, MeasurePreserving (T s) μ.1 μ.1) ∧
        (∀ k, ∀ᵐ y ∂μ.1, Tendsto
          (fun n ↦ (volume (B n))⁻¹ * ∫⁻ s in B n, (A k).indicator 1 (T s y))
          atTop (𝓝 (μ.1 (A k))))
      exact ergodicFamily_iff_invariant_and_empirical hT hA hdet hB (μ := μ.1)
    rw [hEq]
    exact hInv.inter hEmp
  have hsubtype : MeasurableEmbedding ((↑) : P → Measure S) :=
    MeasurableEmbedding.subtype_coe hP
  have himg : ((↑) : P → Measure S) '' {μ : P | ErgodicFamily T μ.1} =
      {μ : Measure S | IsProbabilityMeasure μ ∧ ErgodicFamily T μ} := by
    ext μ
    constructor
    · rintro ⟨μ', hμ', rfl⟩
      exact ⟨μ'.2, hμ'⟩
    · rintro ⟨hprob, herg⟩
      exact ⟨⟨μ, hprob⟩, herg, rfl⟩
  rw [← himg]
  exact hsubtype.measurableSet_image.mpr hErgP

end Kallenberg.Internal.ErgodicTheory
