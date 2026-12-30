/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.DefinitionsSpectral

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-! # Auxiliary results: Normalize window spectra and recover the limiting law

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.SpectralRepresentation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace Kallenberg.Internal.WienerChaos.SpectralLimit

/-- Scaling of the characteristic function by a nonnegative real scalar. -/
private lemma charFun_ofReal_smul {ν : Measure ℝ} {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    charFun (ENNReal.ofReal c • ν) t = (c : ℂ) * charFun ν t := by
  rw [charFun_apply_real, charFun_apply_real, integral_smul_measure, ENNReal.toReal_ofReal hc,
    Complex.real_smul]

/-- Normalizing a finite measure on `ℝ` whose window characteristic function is known gives a
probability measure with characteristic function `t ↦ max (1 - |t| / L) 0 * (r t / r 0)`. -/
private lemma exists_probabilityMeasure_charFun_windows
    {r : ℝ → ℝ} (hr : 0 < r 0) {L : ℝ} (hL : 0 < L) {μ : Measure ℝ}
    (hchar : ∀ t : ℝ, charFun μ t = ((max (L - |t|) 0 * r t : ℝ) : ℂ)) :
    ∃ ν : ProbabilityMeasure ℝ, ∀ t : ℝ,
      charFun (ν : Measure ℝ) t = ((max (1 - |t| / L) 0 * (r t / r 0) : ℝ) : ℂ) := by
  have hLr : 0 < L * r 0 := mul_pos hL hr
  let ν₀ : Measure ℝ := ENNReal.ofReal ((L * r 0)⁻¹) • μ
  have hreal : μ.real Set.univ = L * r 0 := by
    have h0 := hchar 0
    rw [charFun_zero, abs_zero, sub_zero, max_eq_left hL.le] at h0
    exact Complex.ofReal_injective h0
  have hν₀_prob : IsProbabilityMeasure ν₀ := by
    rw [isProbabilityMeasure_iff_real]
    dsimp [ν₀]
    rw [measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal (inv_nonneg.mpr hLr.le), hreal]
    exact inv_mul_cancel₀ hLr.ne'
  refine ⟨⟨ν₀, hν₀_prob⟩, fun t => ?_⟩
  change charFun ν₀ t = ((max (1 - |t| / L) 0 * (r t / r 0) : ℝ) : ℂ)
  calc
    charFun ν₀ t = (((L * r 0)⁻¹ : ℝ) : ℂ) * charFun μ t := by
      rw [charFun_ofReal_smul (inv_nonneg.mpr hLr.le)]
    _ = (((L * r 0)⁻¹ : ℝ) : ℂ) * ((max (L - |t|) 0 * r t : ℝ) : ℂ) := by rw [hchar t]
    _ = (((L * r 0)⁻¹ * (max (L - |t|) 0 * r t) : ℝ) : ℂ) := by push_cast; ring
    _ = ((max (1 - |t| / L) 0 * (r t / r 0) : ℝ) : ℂ) := by
      congr 1
      rcases le_total |t| L with ht | ht
      · have hmax1 : max (L - |t|) 0 = L - |t| := max_eq_left (by linarith)
        have hmax2 : max (1 - |t| / L) 0 = 1 - |t| / L := by
          apply max_eq_left
          rw [sub_nonneg, div_le_one hL]
          linarith
        rw [hmax1, hmax2]
        field_simp [hL.ne', hr.ne']
      · have hmax1 : max (L - |t|) 0 = 0 := max_eq_right (by linarith)
        have hmax2 : max (1 - |t| / L) 0 = 0 := by
          apply max_eq_right
          rw [sub_nonpos, one_le_div hL]
          linarith
        simp [hmax1, hmax2]

/-- A function on `ℝ` continuous at zero that is a pointwise limit of windowed characteristic
functions is a characteristic function. -/
theorem exists_isFiniteMeasure_charFun (r : ℝ → ℝ) (hc : ContinuousAt r 0) (hp : 0 < r 0)
    (hw : ∀ L : ℝ, 0 < L → ∃ μ : Measure ℝ,
      ∀ t : ℝ, charFun μ t = ((max (L - |t|) 0 * r t : ℝ) : ℂ)) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t, charFun μ t = (r t : ℂ) := by
  have hν_exists : ∀ n : ℕ, ∃ ν : ProbabilityMeasure ℝ, ∀ t : ℝ,
      charFun (ν : Measure ℝ) t =
        ((max (1 - |t| / ((n : ℝ) + 1)) 0 * (r t / r 0) : ℝ) : ℂ) := by
    intro n
    have hL : 0 < (n : ℝ) + 1 := by positivity
    obtain ⟨μ, hchar⟩ := hw ((n : ℝ) + 1) hL
    exact exists_probabilityMeasure_charFun_windows hp hL hchar
  choose ν hν using hν_exists
  let f : ℝ → ℂ := fun t => ((r t / r 0 : ℝ) : ℂ)
  have hf : ContinuousAt f 0 :=
    Complex.continuous_ofReal.continuousAt.comp (hc.div_const (r 0))
  have hlim : ∀ t : ℝ, Tendsto (fun n : ℕ => charFun (ν n : Measure ℝ) t) atTop (𝓝 (f t)) := by
    intro t
    have hdiv : Tendsto (fun n : ℕ => |t| / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |t|
      simpa [div_eq_mul_inv] using h
    have hsub : Tendsto (fun n : ℕ => 1 - |t| / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hdiv
    have hmax : Tendsto (fun n : ℕ => max (1 - |t| / ((n : ℝ) + 1)) 0) atTop (𝓝 (max 1 0)) := by
      have hcontmax : Continuous fun x : ℝ => max x 0 :=
        (continuous_id : Continuous fun x : ℝ => x).max continuous_const
      simpa [Function.comp_def] using hcontmax.continuousAt.tendsto.comp hsub
    have hmul : Tendsto (fun n : ℕ => max (1 - |t| / ((n : ℝ) + 1)) 0 * (r t / r 0))
        atTop (𝓝 (1 * (r t / r 0))) := by
      simpa using hmax.mul (tendsto_const_nhds (x := r t / r 0))
    have hcomp : Tendsto (fun n : ℕ => ((max (1 - |t| / ((n : ℝ) + 1)) 0 * (r t / r 0) : ℝ) : ℂ))
        atTop (𝓝 (((1 * (r t / r 0) : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hmul
    have hf_eq : (((1 * (r t / r 0) : ℝ) : ℂ)) = f t := by simp [f]
    rw [hf_eq] at hcomp
    simpa only [hν] using hcomp
  have htight : IsTightMeasureSet (Set.range fun n => (ν n : Measure ℝ)) :=
    isTightMeasureSet_of_tendsto_charFun (f := f) hf hlim
  have hcpt : IsCompact (closure (Set.range ν)) :=
    isCompact_closure_of_isTightMeasureSet (by simpa [Set.range] using htight)
  obtain ⟨μ, -, subseq, hsubseq, hμlim⟩ :=
    hcpt.isSeqCompact (fun n => subset_closure (Set.mem_range_self n))
  have hchar : ∀ t : ℝ, charFun (μ : Measure ℝ) t = f t := by
    intro t
    exact tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp hμlim t)
      ((hlim t).comp hsubseq.tendsto_atTop)
  have hη_fin : IsFiniteMeasure (ENNReal.ofReal (r 0) • (μ : Measure ℝ)) :=
    Measure.smul_finite (μ : Measure ℝ) ENNReal.ofReal_ne_top
  refine ⟨ENNReal.ofReal (r 0) • (μ : Measure ℝ), hη_fin, fun t => ?_⟩
  rw [charFun_ofReal_smul hp.le t, hchar t]
  dsimp [f]
  rw [← Complex.ofReal_mul]
  congr 1
  field_simp [hp.ne']

end Kallenberg.Internal.WienerChaos.SpectralLimit
