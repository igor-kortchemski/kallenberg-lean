/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.Localized
public import Kallenberg.ParticleSystems.DefinitionsNullArrays
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Kernel.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Auxiliary results: Cemetery mass and retention probabilities

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.TransformLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.ParticleSystems

/-! ### Checks of the definitions -/

private lemma withCemetery_apply_univ {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (ν : Kernel T S) (t : T) :
    ν.withCemetery t Set.univ = ν t Set.univ + (1 - ν t Set.univ) := by
  rw [show ν.withCemetery t =
    (ν t).map Sum.inl + (1 - ν t Set.univ) • Measure.dirac (Sum.inr ()) from rfl]
  rw [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.map_apply measurable_inl MeasurableSet.univ]
  simp

/-- Check of `Kernel.withCemetery`: it is a probability kernel iff the masses `ν t S` are at most
`1`. -/
theorem Retention.isMarkovKernel_withCemetery_iff {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (ν : Kernel T S) : IsMarkovKernel ν.withCemetery ↔ ∀ t, ν t Set.univ ≤ 1 := by
  constructor
  · intro h t
    have ht : ν.withCemetery t Set.univ = 1 := (h.isProbabilityMeasure t).measure_univ
    rw [withCemetery_apply_univ] at ht
    calc ν t Set.univ ≤ ν t Set.univ + (1 - ν t Set.univ) := le_self_add
      _ = 1 := ht
  · intro h
    refine ⟨fun t ↦ ⟨?_⟩⟩
    rw [withCemetery_apply_univ]
    exact add_tsub_cancel_of_le (h t)

/-- Check of `retentionKernel`: its value at `s` is `p s δ_s`. -/
theorem Retention.retentionKernel_apply {S : Type*} [MeasurableSpace S] {p : S → I} (hp : Measurable p)
    (s : S) : retentionKernel p s = ENNReal.ofReal (p s) • Measure.dirac s := by
  have hpR : Measurable (fun x : S × S ↦ ((p x.1 : I) : ℝ)) :=
    continuous_subtype_val.measurable.comp (hp.comp measurable_fst)
  have hmeas : Measurable (fun x : S × S ↦ ENNReal.ofReal (p x.1)) :=
    ENNReal.continuous_ofReal.measurable.comp hpR
  have hm : Measurable (Function.uncurry fun (s : S) (_ : S) ↦ ENNReal.ofReal (p s)) := hmeas
  rw [retentionKernel, Kernel.withDensity_apply _ hm, Kernel.id_apply, withDensity_const]

/-- Check of `Kernel.withCemetery`: it is a probability kernel iff the masses `ν t S` are at most
`1`. -/
theorem isMarkovKernel_withCemetery_iff {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (ν : Kernel T S) : IsMarkovKernel ν.withCemetery ↔ ∀ t, ν t Set.univ ≤ 1 :=
  Retention.isMarkovKernel_withCemetery_iff ν

/-- Check of `retentionKernel`: its value at `s` is `p s δ_s`. -/
theorem retentionKernel_apply {S : Type*} [MeasurableSpace S] {p : S → I} (hp : Measurable p) (s : S) :
    retentionKernel p s = ENNReal.ofReal (p s) • Measure.dirac s :=
  Retention.retentionKernel_apply hp s

/-! ### Dissipativity of constant retention kernels -/

private lemma retentionKernel_const_apply_of_mem {S : Type*} [MeasurableSpace S] (p : I) {t : S}
    {B : Set S} (hB : MeasurableSet B) (ht : t ∈ B) :
    retentionKernel (fun _ : S ↦ p) t B = ENNReal.ofReal (p : ℝ) := by
  rw [retentionKernel_apply measurable_const t, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hB, Set.indicator_of_mem ht, Pi.one_apply, mul_one]

private lemma retentionKernel_const_apply_le {S : Type*} [MeasurableSpace S] (p : I) (t : S)
    (B : Set S) :
    retentionKernel (fun _ : S ↦ p) t B ≤ ENNReal.ofReal (p : ℝ) := by
  calc retentionKernel (fun _ : S ↦ p) t B
      = ENNReal.ofReal (p : ℝ) * Measure.dirac t B := by
        rw [retentionKernel_apply measurable_const t, Measure.smul_apply, smul_eq_mul]
    _ ≤ ENNReal.ofReal (p : ℝ) * 1 := by
        gcongr
        calc Measure.dirac t B ≤ Measure.dirac t Set.univ := measure_mono (Set.subset_univ B)
          _ = 1 := measure_univ
    _ = ENNReal.ofReal (p : ℝ) := mul_one _

private lemma tendsto_ofReal_iff {p : ℕ → I} :
    Tendsto (fun n ↦ ENNReal.ofReal (p n)) atTop (𝓝 0) ↔ Tendsto p atTop (𝓝 0) := by
  rw [tendsto_subtype_rng]
  constructor
  · intro h
    have h' : Tendsto (fun n ↦ ENNReal.toReal (ENNReal.ofReal (p n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ENNReal.toReal (ENNReal.ofReal (p n : ℝ))) atTop
          (𝓝 ((0 : ℝ≥0∞).toReal)) :=
        (ENNReal.tendsto_toReal (a := 0) (by simp)).comp h
      simpa using h1
    have h'' : (fun n ↦ ENNReal.toReal (ENNReal.ofReal (p n : ℝ))) = fun n ↦ (p n : ℝ) := by
      funext n
      exact ENNReal.toReal_ofReal (p n).2.1
    rwa [h''] at h'
  · intro h
    simpa using ENNReal.tendsto_ofReal h

/-- Check of `Kernel.IsDissipativeAlong`: for constants `p_n`, the kernels `s ↦ p_n δ_s` are
dissipative iff `p_n → 0`. -/
theorem isDissipativeAlong_retentionKernel_iff {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] [Nonempty S] {p : ℕ → I} :
    Kernel.IsDissipativeAlong (fun n ↦ retentionKernel fun _ : S ↦ p n) atTop ↔ Tendsto p atTop (𝓝 0) := by
  constructor
  · intro h
    obtain ⟨s⟩ := ‹Nonempty S›
    have hs : s ∈ ⋃ k, LocalizedSpace.seq S k := by
      rw [LocalizedSpace.iUnion_seq]
      exact Set.mem_univ s
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hs
    have hlim := h (LocalizedSpace.seq S k) (LocalizedSpace.measurableSet_seq k)
      (LocalizedSpace.isBounded_seq k)
    have hsup : (fun n ↦ ⨆ t, retentionKernel (fun _ : S ↦ p n) t (LocalizedSpace.seq S k))
        = fun n ↦ ENNReal.ofReal (p n) := by
      funext n
      apply le_antisymm
      · exact iSup_le fun t ↦ retentionKernel_const_apply_le (p n) t _
      · calc ENNReal.ofReal (p n) = retentionKernel (fun _ : S ↦ p n) s (LocalizedSpace.seq S k) := by
              rw [retentionKernel_const_apply_of_mem (p n) (LocalizedSpace.measurableSet_seq k) hk]
          _ ≤ ⨆ t, retentionKernel (fun _ : S ↦ p n) t (LocalizedSpace.seq S k) :=
              le_iSup (fun t ↦ retentionKernel (fun _ : S ↦ p n) t (LocalizedSpace.seq S k)) s
    rw [hsup] at hlim
    exact tendsto_ofReal_iff.mp hlim
  · intro hp B _ _
    have hpR : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) := tendsto_subtype_rng.mp hp
    have hof : Tendsto (fun n ↦ ENNReal.ofReal (p n : ℝ)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hpR
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hof
      (fun n ↦ bot_le) (fun n ↦ iSup_le fun t ↦ retentionKernel_const_apply_le (p n) t B)

end Kallenberg.Internal.ParticleSystems
