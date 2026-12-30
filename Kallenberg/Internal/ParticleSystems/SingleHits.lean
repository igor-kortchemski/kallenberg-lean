/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.ArrayLaws
import Kallenberg.Internal.InfinitelyDivisible.LevyIto
import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne

/-! # Auxiliary results: Single-hit intensities on a window

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.PoissonSuperpositions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

namespace Kallenberg.Internal.ParticleSystems.SingleHits

/-- For a measure whose measurable sets all have mass `0` or `1`, `1 - e^{-∫ f dμ}` is the integral
of `1 - e^{-f}`. -/
theorem linear {S : Type*} [MeasurableSpace S] {μ : Measure S}
    (h : ∀ A, MeasurableSet A → μ A = 0 ∨ μ A = 1) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.oneSubExpNeg (∫⁻ s, f s ∂μ) = ∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ := by
  let ν : Measure ℝ≥0∞ := μ.map f
  have hν : ∀ A, MeasurableSet A → ν A = 0 ∨ ν A = 1 := by
    intro A hA
    rw [Measure.map_apply hf hA]
    exact h (f ⁻¹' A) (hf hA)
  have hL : ∫⁻ s, f s ∂μ = ∫⁻ x, x ∂ν := (lintegral_map measurable_id hf).symm
  have hR : ∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ = ∫⁻ x, ENNReal.oneSubExpNeg x ∂ν :=
    (lintegral_map Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg hf).symm
  by_cases h0 : ν = 0
  · rw [h0] at hL hR
    rw [hL, hR]
    simp [Kallenberg.Internal.PointProcesses.oneSubExpNeg_zero]
  · have : NeZero ν := ⟨h0⟩
    have : IsZeroOneMeasure ν := ⟨hν⟩
    obtain ⟨x₀, hx₀⟩ := IsZeroOneMeasure.exists_eq_dirac (μ := ν)
    rw [hx₀] at hL hR
    rw [hL, hR, lintegral_dirac' x₀ (f := fun x : ℝ≥0∞ => x) measurable_id,
      lintegral_dirac' x₀ (f := fun x : ℝ≥0∞ => ENNReal.oneSubExpNeg x)
        Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg]

open Classical in
/-- The single-hit transform of a measure `μ` on a set `B`: it is `μ` restricted to `B` when
`μ B = 1`, and `0` otherwise. -/
noncomputable def hit {S : Type*} [MeasurableSpace S] (B : Set S) (μ : Measure S) : Measure S :=
  if μ B = 1 then μ.restrict B else 0

/-- For a measurable set `B`, the single-hit transform `hit B` is measurable on the space of
measures. -/
theorem measurable_hit {S : Type*} [MeasurableSpace S] {B : Set S} (hm : MeasurableSet B) :
    Measurable (hit B) := by
  classical
  unfold hit
  have hp : MeasurableSet {a : Measure S | a B = 1} := by
    have hpre : {a : Measure S | a B = 1} = (fun μ : Measure S => μ B) ⁻¹' {1} := rfl
    rw [hpre]
    exact (Measure.measurable_coe hm) (measurableSet_singleton (1 : ℝ≥0∞))
  exact Measurable.ite hp (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hm) measurable_const

private lemma hit_apply {S : Type*} [MeasurableSpace S] {B : Set S} (μ : Measure S)
    (A : Set S) (hA : MeasurableSet A) :
    hit B μ A = if μ B = 1 then μ (A ∩ B) else 0 := by
  classical
  unfold hit
  split_ifs with h
  · rw [Measure.restrict_apply hA]
  · rfl

private lemma hit_univ {S : Type*} [MeasurableSpace S] (B : Set S) (μ : Measure S) :
    hit B μ Set.univ = if μ B = 1 then 1 else 0 := by
  classical
  unfold hit
  split_ifs with h
  · rw [Measure.restrict_apply_univ, h]
  · rfl

private lemma hit_ne_zero_iff {S : Type*} [MeasurableSpace S] {B : Set S} (μ : Measure S) :
    hit B μ ≠ 0 ↔ μ B = 1 := by
  classical
  unfold hit
  by_cases h : μ B = 1
  · rw [ite_eq_left h]
    refine ⟨fun _ => h, fun _ hzero => ?_⟩
    have := congrArg (fun m : Measure S => m Set.univ) hzero
    rw [Measure.restrict_apply_univ, h] at this
    simp at this
  · rw [ite_eq_right h]
    simp [h]

private lemma isPointMeasure_hit {S : Type*} [MeasurableSpace S] [Bornology S] {B : Set S} {μ : Measure S}
    (hμ : μ.IsPointMeasure) (hm : MeasurableSet B) (hb : Bornology.IsBounded B) :
    (∀ A, MeasurableSet A → hit B μ A = 0 ∨ hit B μ A = 1) ∧
      (μ B ≤ 1 → hit B μ = μ.restrict B) := by
  classical
  constructor
  · intro A hA
    rw [hit_apply μ A hA]
    by_cases hB : μ B = 1
    · rw [ite_eq_left hB]
      obtain ⟨n, hn⟩ := hμ (A ∩ B) (hA.inter hm) (hb.subset Set.inter_subset_right)
      have hle : (n : ℝ≥0∞) ≤ 1 := by
        rw [← hn, ← hB]
        exact measure_mono Set.inter_subset_right
      have hn1 : n ≤ 1 := by exact_mod_cast hle
      interval_cases n
      · left
        simp [hn]
      · right
        simp [hn]
    · rw [ite_eq_right hB]
      exact Or.inl rfl
  · intro hle
    obtain ⟨n, hn⟩ := hμ B hm hb
    have hn1 : n ≤ 1 := by
      have : (n : ℝ≥0∞) ≤ 1 := by rw [← hn]; exact hle
      exact_mod_cast this
    interval_cases n
    · have h0 : μ B = 0 := by simpa using hn
      rw [hit, ite_eq_right (by rw [h0]; exact zero_ne_one), Measure.restrict_eq_zero.2 h0]
    · rw [hit, ite_eq_left (by simpa using hn)]

/-- The single-hit transform of an almost surely point-measure-valued random measure has values in
zero-one measures, agrees with restriction when the mass is at most one, and has the expected law
and total mass. -/
theorem spec {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [Bornology S] {P : Measure Ω}
    {B : Set S} {X : Ω → Measure S} (hx : IsPointProcess X P) (hm : MeasurableSet B)
    (hb : Bornology.IsBounded B) :
    (∀ᵐ ω ∂P, (∀ A, MeasurableSet A → hit B (X ω) A = 0 ∨ hit B (X ω) A = 1) ∧
        (X ω B ≤ 1 → hit B (X ω) = (X ω).restrict B)) ∧
      P.bind (hit B ∘ X) = ((P.restrict {ω | X ω B = 1}).bind X).restrict B ∧
      (P.bind (hit B ∘ X)) Set.univ = P {ω | X ω B = 1} := by
  classical
  have hX : Measurable X := hx.measurable
  have hmeasB : Measurable fun μ : Measure S => μ B := Measure.measurable_coe hm
  have hS0 : MeasurableSet {ω | X ω B = 1} := by
    have hpre : {ω | X ω B = 1} = X ⁻¹' ((fun μ : Measure S => μ B) ⁻¹' {1}) := rfl
    rw [hpre]
    exact hX (hmeasB (measurableSet_singleton (1 : ℝ≥0∞)))
  have hhit : Measurable (hit B ∘ X) := (measurable_hit hm).comp hX
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hx.ae_isPointMeasure] with ω hω
    exact isPointMeasure_hit hω hm hb
  · ext A hA
    have h1 : (P.bind (hit B ∘ X)) A = ∫⁻ ω, hit B (X ω) A ∂P :=
      Measure.bind_apply hA hhit.aemeasurable
    have h2 : (((P.restrict {ω | X ω B = 1}).bind X).restrict B) A =
        ∫⁻ ω in {ω | X ω B = 1}, X ω (A ∩ B) ∂P := by
      rw [Measure.restrict_apply hA, Measure.bind_apply (hA.inter hm) hX.aemeasurable]
    rw [h1, h2]
    have hfun : (fun ω => hit B (X ω) A) =
        {ω | X ω B = 1}.indicator (fun ω => X ω (A ∩ B)) := by
      funext ω
      rw [hit_apply (X ω) A hA]
      by_cases h : X ω B = 1
      · rw [ite_eq_left h, Set.indicator_of_mem (show ω ∈ {ω | X ω B = 1} from h)]
      · rw [ite_eq_right h, Set.indicator_of_notMem (show ω ∉ {ω | X ω B = 1} from h)]
    rw [hfun, lintegral_indicator hS0]
  · have h1 : (P.bind (hit B ∘ X)) Set.univ = ∫⁻ ω, hit B (X ω) Set.univ ∂P :=
      Measure.bind_apply MeasurableSet.univ hhit.aemeasurable
    rw [h1]
    have hfun : (fun ω => hit B (X ω) Set.univ) =
        {ω | X ω B = 1}.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext ω
      rw [hit_univ B (X ω)]
      by_cases h : X ω B = 1
      · rw [ite_eq_left h, Set.indicator_of_mem (show ω ∈ {ω | X ω B = 1} from h)]
      · rw [ite_eq_right h, Set.indicator_of_notMem (show ω ∉ {ω | X ω B = 1} from h)]
    rw [hfun]
    change lintegral P ({ω | X ω B = 1}.indicator (1 : Ω → ℝ≥0∞)) = P {ω | X ω B = 1}
    exact lintegral_indicator_one (μ := P) hS0

/-- The single-hit transform of a point process is nonzero exactly when its mass on `B` is `1`, and
the probability of this event is bounded by the expected mass truncated at `1`. -/
theorem chance {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [Bornology S] {P : Measure Ω}
    {B : Set S} {X : Ω → Measure S} (hx : IsPointProcess X P) (hm : MeasurableSet B) :
    (P.map (hit B ∘ X)) {0}ᶜ = P {ω | X ω B = 1} ∧
      P {ω | X ω B = 1} ≤ ∫⁻ ω, min (X ω B) 1 ∂P := by
  classical
  have hX : Measurable X := hx.measurable
  have hmeasB : Measurable fun μ : Measure S => μ B := Measure.measurable_coe hm
  have hS0 : MeasurableSet {ω | X ω B = 1} := by
    have hpre : {ω | X ω B = 1} = X ⁻¹' ((fun μ : Measure S => μ B) ⁻¹' {1}) := rfl
    rw [hpre]
    exact hX (hmeasB (measurableSet_singleton (1 : ℝ≥0∞)))
  have hhit : Measurable (hit B ∘ X) := (measurable_hit hm).comp hX
  have h0 : MeasurableSet ({0} : Set (Measure S)) := by
    have hset : ({0} : Set (Measure S)) = (fun μ : Measure S => μ Set.univ) ⁻¹' {0} := by
      ext μ
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      exact Measure.measure_univ_eq_zero.symm
    rw [hset]
    exact (Measure.measurable_coe MeasurableSet.univ) (measurableSet_singleton (0 : ℝ≥0∞))
  constructor
  · rw [Measure.map_apply hhit h0.compl]
    congr 1
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply]
    exact hit_ne_zero_iff (X ω)
  · rw [show P {ω | X ω B = 1} = lintegral P ({ω | X ω B = 1}.indicator (1 : Ω → ℝ≥0∞)) from
      (lintegral_indicator_one (μ := P) hS0).symm]
    refine lintegral_mono fun ω => ?_
    by_cases h : X ω B = 1
    · rw [Set.indicator_of_mem (show ω ∈ {ω | X ω B = 1} from h), h]
      simp
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | X ω B = 1} from h)]
      exact zero_le

end Kallenberg.Internal.ParticleSystems.SingleHits
