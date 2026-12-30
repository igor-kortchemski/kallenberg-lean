/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.DefinitionsSpectral
public import Kallenberg.Internal.WienerChaos.FourierShift

/-! # Auxiliary results: A finite-window spectral measure by Plancherel

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.SpectralRepresentation`.

A continuous curve `Z` in a complex Hilbert space, with `⟪Z s, Z (s + t)⟫ = r t` for all `s` and
`t`, is cut to the window `[0, L]`. The squared norm of the Fourier transform of the cut curve is,
up to a dilation by `2π`, the density of a finite measure, whose characteristic function is
`t ↦ (L - |t|)⁺ r t` by the Plancherel theorem.

## Main statements

* `Kallenberg.Internal.WienerChaos.WindowSpectrum.exists_isFiniteMeasure_charFun_window`: the
  spectral measure of a finite window. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal FourierTransform

namespace Kallenberg.Internal.WienerChaos.WindowSpectrum

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- The curve `Z`, cut to the window `[0, L]`, is in `L²(ℝ)`. -/
private lemma memLp_window (Z : ℝ → F) (hZ : Continuous Z) (r : ℝ → ℝ)
    (hg : ∀ s t, inner ℂ (Z s) (Z (s + t)) = (r t : ℂ)) (L : ℝ) :
    MemLp ((Set.Icc 0 L).indicator Z) 2 (volume : Measure ℝ) := by
  rw [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet]
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 L)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])
  refine MemLp.of_bound hZ.stronglyMeasurable.aestronglyMeasurable (√(r 0)) (.of_forall fun s ↦ ?_)
  have h := hg s 0
  rw [add_zero, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖Z s‖ ^ 2 = r 0 := Complex.ofReal_injective ((Complex.ofReal_pow _ _).trans h)
  rw [← h', Real.sqrt_sq (norm_nonneg _)]

/-- The integral over `ℝ` of the inner products of the cut curve and its translate by `t`. -/
private lemma integral_inner_window (Z : ℝ → F) (r : ℝ → ℝ)
    (hg : ∀ s t, inner ℂ (Z s) (Z (s + t)) = (r t : ℂ)) (L t : ℝ) :
    ∫ x : ℝ, inner ℂ ((Set.Icc 0 L).indicator Z x) ((Set.Icc 0 L).indicator Z (x + t)) =
      ((max (L - |t|) 0 * r t : ℝ) : ℂ) := by
  have h : (fun x : ℝ ↦ inner ℂ ((Set.Icc 0 L).indicator Z x) ((Set.Icc 0 L).indicator Z (x + t))) =
      (Set.Icc (max 0 (-t)) (min L (L - t))).indicator fun _ ↦ (r t : ℂ) := by
    ext x
    have hiff : x ∈ Set.Icc (max 0 (-t)) (min L (L - t)) ↔ x ∈ Set.Icc 0 L ∧ x + t ∈ Set.Icc 0 L := by
      simp only [Set.mem_Icc, max_le_iff, le_min_iff]
      constructor
      · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
        exact ⟨⟨h₁, h₃⟩, by linarith, by linarith⟩
      · rintro ⟨⟨h₁, h₃⟩, h₂, h₄⟩
        exact ⟨⟨h₁, by linarith⟩, h₃, by linarith⟩
    by_cases h₁ : x ∈ Set.Icc 0 L
    · by_cases h₂ : x + t ∈ Set.Icc 0 L
      · rw [Set.indicator_of_mem h₁, Set.indicator_of_mem h₂, Set.indicator_of_mem (hiff.2 ⟨h₁, h₂⟩), hg]
      · rw [Set.indicator_of_notMem h₂, Set.indicator_of_notMem fun h ↦ h₂ (hiff.1 h).2, inner_zero_right]
    · rw [Set.indicator_of_notMem h₁, Set.indicator_of_notMem fun h ↦ h₁ (hiff.1 h).1, inner_zero_left]
  have hlen : min L (L - t) - max 0 (-t) = L - |t| := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht, min_eq_right (by linarith), max_eq_left (by linarith), sub_zero]
    · rw [abs_of_nonpos ht, min_eq_left (by linarith), max_eq_right (by linarith)]
  rw [h, integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc, hlen, Complex.real_smul,
    ← Complex.ofReal_mul]

/-- The characteristic function of the dilation by `2π` of the measure with density `‖U‖²`, as an
integral. -/
private lemma charFun_density (U : Lp F 2 (volume : Measure ℝ)) (t : ℝ) :
    charFun ((volume.withDensity fun w ↦ ENNReal.ofReal (‖U w‖ ^ 2)).map ((2 * Real.pi) * ·)) t =
      ∫ w : ℝ, inner ℂ (U w) (Complex.exp (↑(2 * Real.pi * t * w) * Complex.I) • U w) := by
  have hm : Measurable fun w ↦ ENNReal.ofReal (‖U w‖ ^ 2) :=
    ((Lp.stronglyMeasurable U).norm.measurable.pow_const 2).ennreal_ofReal
  rw [charFun_map_mul, charFun_apply_real,
    integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp only
  rw [ENNReal.toReal_ofReal (sq_nonneg _), inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.real_smul,
    Complex.ofReal_pow, mul_comm, Complex.ofReal_mul (2 * Real.pi * t) w]
  rfl

/-- Let `Z` be a continuous curve in a complex Hilbert space, such that `⟪Z s, Z (s + t)⟫ = r t` for
all `s` and `t`. For every real `L`, the function `t ↦ (L - |t|)⁺ r t` is the characteristic
function of a finite measure on `ℝ`. -/
theorem exists_isFiniteMeasure_charFun_window {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (Z : ℝ → F) (hZ : Continuous Z) (r : ℝ → ℝ)
    (hg : ∀ s t, inner ℂ (Z s) (Z (s + t)) = (r t : ℂ))
    (L : ℝ) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ t : ℝ, charFun μ t = ((max (L - |t|) 0 * r t : ℝ) : ℂ) := by
  have hG := memLp_window Z hZ r hg L
  let u : Lp F 2 (volume : Measure ℝ) := hG.toLp _
  let U : Lp F 2 (volume : Measure ℝ) := 𝓕 u
  have hU : Integrable (fun w ↦ ‖U w‖ ^ 2) (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp U).aestronglyMeasurable).mp (Lp.memLp U)
  have hν : IsFiniteMeasure ((volume : Measure ℝ).withDensity fun w ↦ ENNReal.ofReal (‖U w‖ ^ 2)) :=
    isFiniteMeasure_withDensity_ofReal hU.2
  refine ⟨(volume.withDensity fun w ↦ ENNReal.ofReal (‖U w‖ ^ 2)).map ((2 * Real.pi) * ·), inferInstance,
    fun t ↦ ?_⟩
  obtain ⟨v, hv, hFv⟩ := FourierShift.translate u t
  have hu : ∀ᵐ x : ℝ, u x = (Set.Icc 0 L).indicator Z x := hG.coeFn_toLp
  have hut : ∀ᵐ x : ℝ, u (x + t) = (Set.Icc 0 L).indicator Z (x + t) :=
    (measurePreserving_add_right volume t).quasiMeasurePreserving.ae hu
  calc
    _ = ∫ w : ℝ, inner ℂ (U w) (Complex.exp (↑(2 * Real.pi * t * w) * Complex.I) • U w) := charFun_density U t
    _ = ∫ w : ℝ, inner ℂ (U w) ((𝓕 v : Lp F 2 (volume : Measure ℝ)) w) :=
      integral_congr_ae (by filter_upwards [hFv] with w hw; rw [hw])
    _ = inner ℂ (𝓕 u) (𝓕 v) := (L2.inner_def _ _).symm
    _ = inner ℂ u v := Lp.inner_fourier_eq u v
    _ = ∫ x : ℝ, inner ℂ (u x) (v x) := L2.inner_def _ _
    _ = ∫ x : ℝ, inner ℂ ((Set.Icc 0 L).indicator Z x) ((Set.Icc 0 L).indicator Z (x + t)) :=
      integral_congr_ae (by filter_upwards [hu, hv, hut] with x h₁ h₂ h₃; rw [h₁, h₂, h₃])
    _ = _ := integral_inner_window Z r hg L t

end Kallenberg.Internal.WienerChaos.WindowSpectrum
