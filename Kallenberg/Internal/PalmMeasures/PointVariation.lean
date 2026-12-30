/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.DefinitionsPalmAverages
import Kallenberg.ErgodicTheory.ExtendedConvergence
import Kallenberg.Internal.ErgodicTheory.StationaryMeasureTranslationFlow
import Kallenberg.ErgodicTheory.SampleAverages
import Kallenberg.Internal.PalmMeasures.AverageKernels
import Kallenberg.Internal.PalmMeasures.MovingEvents
import Kallenberg.Internal.PalmMeasures.PalmMass
import Kallenberg.Internal.PalmMeasures.WeightedCampbell
import Kallenberg.Internal.PalmMeasures.StationaryTranslations

/-! # Auxiliary results: Uniform point-law comparison despite defects

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmVariation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-- The defect `1 - min (m⁻¹) (s⁻¹) * m` of a mass `m` compared with the mass `s`. -/
private noncomputable def massDefect (m s : ℝ≥0∞) : ℝ≥0∞ := 1 - min m⁻¹ s⁻¹ * m

/-- Changing the normalization of a part `a` of the mass `m` from `m` to `s` costs at most the
defect. -/
private theorem inv_mul_le_add_massDefect {a m s : ℝ≥0∞} (h : a ≤ m) :
    m⁻¹ * a ≤ s⁻¹ * a + massDefect m s := by
  rcases eq_or_ne m ∞ with rfl | hm
  · simp
  have hb : min m⁻¹ s⁻¹ ≤ m⁻¹ := min_le_left _ _
  calc
    m⁻¹ * a = (min m⁻¹ s⁻¹ + (m⁻¹ - min m⁻¹ s⁻¹)) * a := by rw [add_tsub_cancel_of_le hb]
    _ = min m⁻¹ s⁻¹ * a + (m⁻¹ - min m⁻¹ s⁻¹) * a := add_mul _ _ _
    _ ≤ s⁻¹ * a + (m⁻¹ - min m⁻¹ s⁻¹) * m := by
      gcongr
      exact min_le_right _ _
    _ = s⁻¹ * a + (m⁻¹ * m - min m⁻¹ s⁻¹ * m) := by rw [ENNReal.sub_mul fun _ _ ↦ hm]
    _ ≤ s⁻¹ * a + massDefect m s := by
      unfold massDefect
      gcongr
      exact ENNReal.inv_mul_le_one m

private theorem one_le_add_massDefect (m s : ℝ≥0∞) : 1 ≤ m⁻¹ * m + massDefect m s :=
  calc
    1 ≤ massDefect m s + min m⁻¹ s⁻¹ * m := le_tsub_add
    _ ≤ massDefect m s + m⁻¹ * m := by
      gcongr
      exact min_le_left _ _
    _ = m⁻¹ * m + massDefect m s := add_comm _ _

private theorem tendsto_massDefect {ι : Type*} {l : Filter ι} {m : ι → ℝ≥0∞} {s : ℝ≥0∞} (h0 : 0 < s) (h1 : s < ∞)
    (hm : Tendsto m l (𝓝 s)) : Tendsto (fun i ↦ massDefect (m i) s) l (𝓝 0) := by
  have hb : Tendsto (fun i ↦ min (m i)⁻¹ s⁻¹) l (𝓝 s⁻¹) := by
    simpa using (tendsto_inv_iff.2 hm).min (tendsto_const_nhds (x := s⁻¹))
  have hbm : Tendsto (fun i ↦ min (m i)⁻¹ s⁻¹ * m i) l (𝓝 1) := by
    have h := ENNReal.Tendsto.mul hb (Or.inr h1.ne) hm (Or.inr (ENNReal.inv_ne_top.2 h0.ne'))
    rwa [ENNReal.inv_mul_cancel h0.ne' h1.ne] at h
  simpa [massDefect] using ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hbm (Or.inl ENNReal.one_ne_top)

private theorem measurable_massDefect {Ω : Type*} {mΩ : MeasurableSpace Ω} {m s : Ω → ℝ≥0∞} (hm : Measurable m)
    (hs : Measurable s) : Measurable fun ω ↦ massDefect (m ω) (s ω) :=
  measurable_const.sub ((hm.inv.min hs.inv).mul hm)

variable {Ω T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace T] {d : ℕ}
  {ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))} {η : Ω → T}

/-- The mean defect tends to zero when the masses converge in probability to an almost surely
positive and finite limit. -/
private theorem tendsto_lintegral_massDefect [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ≥0∞} {Z : Ω → ℝ≥0∞}
    (hX : ∀ n, Measurable (X n)) (hZ : Measurable Z) (h : TendstoInMeasureENNReal X atTop Z P)
    (hpos : ∀ᵐ ω ∂P, 0 < Z ω ∧ Z ω < ∞) :
    Tendsto (fun n ↦ ∫⁻ ω, massDefect (X n ω) (Z ω) ∂P) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨φ, -, hφ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ψ, -, hψ⟩ := (tendstoInMeasureENNReal_iff_forall_exists_subseq
    (fun n ↦ (hX n).aemeasurable) hZ.aemeasurable).1 h _ hφ
  refine ⟨φ ∘ ψ, ?_⟩
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := P)
    (F := fun k ω ↦ massDefect (X (ns (φ (ψ k))) ω) (Z ω)) (f := fun _ ↦ 0) (fun _ ↦ 1)
    (fun k ↦ measurable_massDefect (hX _) hZ) (fun k ↦ ae_of_all _ fun ω ↦ tsub_le_self) (by simp)
    (by
      filter_upwards [hψ, hpos] with ω hω hp
      exact tendsto_massDefect hp.1 hp.2 hω)
  simpa using hlim

/-- In the setting of [kallenberg2021], Theorem 31.8 (ii) (Slivnyak, Zähle), let `(ξ, η)` be
stationary, with `0 < ξ̄ < ∞` almost surely, and let the weight functions `p_n` be asymptotically
invariant. Then the averaged laws `f ↦ E (ξ p_n)⁻¹ ∫ f(θ_{-x} (ξ, η)) p_n(x) ξ(dx)`, which can have
mass less than `1`, converge in total variation to the modified Palm distribution, the law of every
modified Palm version. Ergodicity is not needed. The case of `η` alone follows by projection. -/
theorem tendsto_etvDist_pointAveragedLaw_modifiedPalmDistribution [IsProbabilityMeasure P] [AddAction (EuclideanSpace ℝ (Fin d)) T]
    [MeasurableVAdd₂ (EuclideanSpace ℝ (Fin d)) T] (hξ : IsRandomMeasure ξ P)
    (hst : IsVAddStationaryPair (EuclideanSpace ℝ (Fin d)) ξ η P)
    (hpos : ∀ᵐ ω ∂P, 0 < sampleIntensity ξ P ω ∧ sampleIntensity ξ P ω < ∞) {p : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0}
    (hp : ∀ n, IsWeightFunction (p n))
    (hinv : Measure.IsAsymptoticallyInvariant (fun n ↦ volume.withDensity fun x ↦ (p n x : ℝ≥0∞)) atTop) :
    Tendsto (fun n ↦ etvDist (pointAveragedLaw (p n) ξ η P) (modifiedPalmDistribution ξ η P)) atTop (𝓝 0) := by
  have hη : AEMeasurable η P := (hst 0).aemeasurable_snd.snd
  have hstat : IsStationaryRandomMeasure ξ P :=
    { hξ with
      identDistrib_translate := fun s ↦ by
        simpa only [Measure.translate, add_comm] using isTranslationStationary_of_isVAddStationaryPair hst s }
  have hs : Measurable (sampleIntensity ξ P) :=
    (Kallenberg.Internal.ErgodicTheory.measurable_sampleIntensity ξ P).mono
      (Kallenberg.Internal.ErgodicTheory.comap_jointInvariants_translate_le hξ.measurable) le_rfl
  have hM : ∀ n, Measurable fun ω ↦ ∫⁻ x, (p n x : ℝ≥0∞) ∂ξ ω := fun n ↦
    (Measure.measurable_lintegral (measurable_coe_nnreal_ennreal.comp (hp n).measurable)).comp hξ.measurable
  have hD : ∀ n, Measurable fun ω ↦ massDefect (∫⁻ x, (p n x : ℝ≥0∞) ∂ξ ω) (sampleIntensity ξ P ω) := fun n ↦
    measurable_massDefect (hM n) hs
  have hδ := tendsto_lintegral_massDefect hM hs (tendstoInMeasureENNReal_lintegral_sampleIntensity hstat hp hinv) hpos
  have : IsProbabilityMeasure (modifiedPalmDistribution ξ η P) := PalmMass.probability hξ hη hpos
  have : ∀ n, IsFiniteMeasure (pointAveragedLaw (p n) ξ η P) := fun n ↦ ⟨by
    rw [pointAveragedLaw_univ (hp n).measurable hξ hη]
    exact measure_lt_top _ _⟩
  refine MovingEvents.criterion hδ (fun n ↦ ?_) fun A hA ↦ ?_
  · rw [measure_univ, ← lintegral_one (μ := pointAveragedLaw (p n) ξ η P),
      lintegral_pointAveragedLaw (hp n).measurable hξ hη measurable_const, ← lintegral_add_right _ (hD n)]
    calc
      (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂P := by simp
      _ ≤ _ := lintegral_mono fun ω ↦ by simpa only [mul_one] using one_le_add_massDefect _ _
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ (fun _ ↦ zero_le) fun n ↦ ?_
    have hind : Measurable ((A n).indicator (1 : Measure (EuclideanSpace ℝ (Fin d)) × T → ℝ≥0∞)) :=
      measurable_one.indicator (hA n)
    refine tsub_le_iff_left.2 ?_
    rw [← lintegral_indicator_one (hA n), ← lintegral_indicator_one (hA n),
      lintegral_pointAveragedLaw (hp n).measurable hξ hη hind, WeightedCampbell.lintegral_modifiedPalmDistribution_eq hξ hst (hp n) hind,
      ← lintegral_add_right _ (hD n)]
    refine lintegral_mono fun ω ↦ inv_mul_le_add_massDefect (lintegral_mono fun x ↦ ?_)
    exact mul_le_of_le_one_right' (Set.indicator_le_self' (fun _ _ ↦ zero_le) _)

end Kallenberg.Internal.PalmMeasures
