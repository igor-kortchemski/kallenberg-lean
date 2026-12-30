/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.DefinitionsSpectral

import Kallenberg.Internal.WienerChaos.SpectralChecks
import Kallenberg.Internal.WienerChaos.SpectralLimit
import Kallenberg.Internal.WienerChaos.WindowSpectrum

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Covariance

/-! # Auxiliary results: Stationary centered vectors and the spectral measure

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.SpectralRepresentation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal FourierTransform NNReal Topology

namespace Kallenberg.Internal.WienerChaos

/-- [kallenberg2021], before Proposition 14.19: by Bochner's theorem, a stationary, `L²`-continuous
process has a unique spectral measure. The process need not be Gaussian nor centered. -/
theorem existsUnique_hasSpectralMeasure {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℝ → Ω → ℝ} (hst : IsStationaryProcess X P)
    (hc : IsL2Continuous X P) :
    ∃! μ : Measure ℝ, HasSpectralMeasure X μ P := by
  obtain ⟨hLp, hcontX⟩ := (isL2Continuous_iff_continuous_toLp (P := P)).mp hc
  let y : ℝ → Lp ℝ 2 P := fun t ↦ (hLp t).toLp (X t)
  have hy_cont : Continuous y := hcontX
  let m₀ : ℝ := ∫ ω, X 0 ω ∂P
  have hmean : ∀ t : ℝ, ∫ ω, X t ω ∂P = m₀ := by
    intro t
    have h := ((hst t).comp (u := fun f : ℝ → ℝ ↦ f 0) (measurable_pi_apply (0 : ℝ))).integral_eq
    simpa [m₀, shiftPath, zero_add] using h
  let r : ℝ → ℝ := fun t ↦ cov[X 0, X t; P]
  have hshiftcov : ∀ s t : ℝ, cov[X s, X (s + t); P] = r t := by
    intro s t
    let g : (ℝ → ℝ) → ℝ := fun f ↦ (f 0 - m₀) * (f t - m₀)
    have hg : Measurable g := by
      dsimp [g]
      exact ((measurable_pi_apply (0 : ℝ)).sub measurable_const).mul
        ((measurable_pi_apply (t : ℝ)).sub measurable_const)
    have h := ((hst s).comp (u := g) hg).integral_eq
    calc
      cov[X s, X (s + t); P]
          = ∫ ω, (X s ω - m₀) * (X (s + t) ω - m₀) ∂P := by
              rw [covariance, hmean s, hmean (s + t)]
      _ = ∫ ω, (X 0 ω - m₀) * (X t ω - m₀) ∂P := by
              simpa [g, shiftPath, add_comm, add_left_comm, add_assoc] using h
      _ = r t := by
              simp [r, covariance, hmean 0, hmean t]
  let c : Lp ℝ 2 P := (memLp_const (p := 2) (μ := P) m₀).toLp fun _ ↦ m₀
  let z : ℝ → Lp ℝ 2 P := fun t ↦ y t - c
  let Z : ℝ → Lp ℂ 2 P := fun t ↦ Complex.ofRealCLM.compLpL 2 P (z t)
  have hz_cont : Continuous z := hy_cont.sub continuous_const
  have hZ_cont : Continuous Z :=
    (Complex.ofRealCLM.compLpL 2 P).continuous.comp hz_cont
  have hZ_ae : ∀ t : ℝ, Z t =ᵐ[P] fun ω ↦ ((X t ω - m₀ : ℝ) : ℂ) := by
    intro t
    filter_upwards [ContinuousLinearMap.coeFn_compLpL Complex.ofRealCLM (z t),
      Lp.coeFn_sub (y t) c, MemLp.coeFn_toLp (hLp t),
      MemLp.coeFn_toLp (memLp_const (p := 2) (μ := P) m₀)] with ω hZ hy hXt hcω
    have hy' : y t ω = X t ω := by simpa [y] using hXt
    have hc' : c ω = m₀ := by simpa [c] using hcω
    have hy'' : (y t - c) ω = y t ω - c ω := by simpa using hy
    have hz' : z t ω = X t ω - m₀ := by
      change (y t - c) ω = X t ω - m₀
      rw [hy'', hy', hc']
    rw [hZ]
    change Complex.ofRealCLM (z t ω) = _
    rw [hz', Complex.ofRealCLM_apply]
  have hg : ∀ s t : ℝ, inner ℂ (Z s) (Z (s + t)) = (r t : ℂ) := by
    intro s t
    rw [L2.inner_def]
    have h1 : (fun ω ↦ inner ℂ (Z s ω) (Z (s + t) ω)) =ᵐ[P]
        fun ω ↦ (((X s ω - m₀) * (X (s + t) ω - m₀) : ℝ) : ℂ) := by
      filter_upwards [hZ_ae s, hZ_ae (s + t)] with ω hs ht
      rw [hs, ht]
      rw [RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul]
      ring_nf
    rw [integral_congr_ae h1, integral_complex_ofReal]
    congr 1
    rw [← hshiftcov s t, covariance, hmean s, hmean (s + t)]
  have hr_cont : Continuous r := by
    have hinner : Continuous fun t : ℝ ↦ inner ℂ (Z 0) (Z t) :=
      continuous_const.inner hZ_cont
    have hr_eq : r = fun t : ℝ ↦ Complex.re (inner ℂ (Z 0) (Z t)) := by
      funext t
      have h := hg 0 t
      rw [zero_add] at h
      exact (congrArg Complex.re h).symm
    rw [hr_eq]
    exact Complex.continuous_re.comp hinner
  have hr0 : r 0 = ‖Z 0‖ ^ 2 := by
    have h := hg 0 0
    rw [add_zero, inner_self_eq_norm_sq_to_K] at h
    exact Complex.ofReal_injective (by rw [Complex.ofReal_pow]; exact h.symm)
  have hspec_of_pos : 0 < r 0 → ∃ μ : Measure ℝ, HasSpectralMeasure X μ P := by
    intro hr0pos
    have hw : ∀ L : ℝ, 0 < L → ∃ μ : Measure ℝ,
        ∀ t : ℝ, charFun μ t = ((max (L - |t|) 0 * r t : ℝ) : ℂ) := by
      intro L _
      obtain ⟨μ, _, hchar⟩ :=
        WindowSpectrum.exists_isFiniteMeasure_charFun_window Z hZ_cont r hg L
      exact ⟨μ, hchar⟩
    obtain ⟨μ, hμfin, hμchar⟩ :=
      SpectralLimit.exists_isFiniteMeasure_charFun r hr_cont.continuousAt hr0pos hw
    refine ⟨μ, ⟨inferInstance, hc.memLp, hμfin, fun s t ↦ ?_⟩⟩
    rw [hshiftcov s t, hμchar t]
  have hex : ∃ μ : Measure ℝ, HasSpectralMeasure X μ P := by
    by_cases hr0zero : r 0 = 0
    · have hZ0 : Z 0 = 0 := by
        have hnorm : ‖Z 0‖ = 0 := by
          have hsq : ‖Z 0‖ ^ 2 = 0 := by simpa [hr0] using hr0zero
          exact sq_eq_zero_iff.mp hsq
        exact norm_eq_zero.mp hnorm
      have hr_zero : ∀ t : ℝ, r t = 0 := by
        intro t
        have h := hg 0 t
        rw [hZ0, inner_zero_left] at h
        exact Complex.ofReal_injective h.symm
      refine ⟨0, ⟨inferInstance, hc.memLp, inferInstance, fun s t ↦ ?_⟩⟩
      simp [hshiftcov s t, hr_zero t]
    · have hr0pos : 0 < r 0 := lt_of_le_of_ne (by rw [hr0]; positivity) (Ne.symm hr0zero)
      exact hspec_of_pos hr0pos
  obtain ⟨μ, hμ⟩ := hex
  exact ⟨μ, hμ, fun ν hν ↦ (isNegInvariant_and_eq_of_hasSpectralMeasure hμ).2 ν hν⟩

end Kallenberg.Internal.WienerChaos
