/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.DefinitionsSpectral

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Topology.Instances.ENNReal.Lemmas

import Kallenberg.Brownian.GaussianProcesses

/-! # Auxiliary results: Continuity, reflection and Gaussian stationarity

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.SpectralRepresentation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.WienerChaos.SpectralChecks

noncomputable section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Check of `IsL2Continuous`: it is the continuity of `t ↦ X t` as a map into the space `L²(P)`. -/
theorem isL2Continuous_iff_continuous_toLp {T E : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] {X : T → Ω → E} :
    IsL2Continuous X P ↔ ∃ h : ∀ t, MemLp (X t) 2 P, Continuous fun t ↦ (h t).toLp (X t) := by
  constructor
  · intro hc
    refine ⟨hc.memLp, ?_⟩
    rw [continuous_iff_continuousAt]
    intro t
    rw [ContinuousAt, tendsto_iff_edist_tendsto_0]
    simpa only [Lp.edist_toLp_toLp] using hc.tendsto_eLpNorm_sub t
  · rintro ⟨h, hcont⟩
    refine ⟨h, fun t ↦ ?_⟩
    have ht : ContinuousAt (fun s ↦ (h s).toLp (X s)) t :=
      (continuous_iff_continuousAt.mp hcont) t
    have hed : Tendsto (fun s ↦ edist ((h s).toLp (X s)) ((h t).toLp (X t))) (𝓝 t) (𝓝 0) :=
      tendsto_iff_edist_tendsto_0.mp ht
    simpa only [Lp.edist_toLp_toLp] using hed

/-- Check of `HasSpectralMeasure`, and [kallenberg2021], before Proposition 14.19: a spectral
measure is symmetric, and a process has at most one. -/
theorem isNegInvariant_and_eq_of_hasSpectralMeasure {X : ℝ → Ω → ℝ} {μ : Measure ℝ}
    (hμ : HasSpectralMeasure X μ P) :
    μ.IsNegInvariant ∧ ∀ ν, HasSpectralMeasure X ν P → ν = μ := by
  have spectralChecksFiniteμ : IsFiniteMeasure μ := hμ.isFiniteMeasure
  have hchar_neg : charFun (Measure.map Neg.neg μ) = charFun μ := by
    funext t
    have h1 : charFun (Measure.map Neg.neg μ) t = charFun μ (-t) := by
      simpa only [neg_one_mul] using charFun_map_mul (μ := μ) (-1) t
    rw [h1, charFun_neg, ← hμ.covariance_eq_charFun 0 t]
    exact Complex.conj_ofReal _
  have hneg : μ.IsNegInvariant := by
    refine ⟨?_⟩
    have spectralChecksFiniteMap : IsFiniteMeasure (Measure.map Neg.neg μ) :=
      Measure.isFiniteMeasure_map μ Neg.neg
    rw [Measure.neg_def]
    exact Measure.ext_of_charFun hchar_neg
  refine ⟨hneg, ?_⟩
  intro ν hν
  have spectralChecksFiniteν : IsFiniteMeasure ν := hν.isFiniteMeasure
  have hchar : charFun ν = charFun μ := by
    funext t
    rw [← hν.covariance_eq_charFun 0 t, ← hμ.covariance_eq_charFun 0 t]
  exact Measure.ext_of_charFun hchar

/-- Check of `HasSpectralMeasure`: a centered process with a spectral measure is `L²`-continuous. It
need not be Gaussian. -/
theorem isL2Continuous_of_hasSpectralMeasure {X : ℝ → Ω → ℝ}
    (h0 : ∀ t, ∫ ω, X t ω ∂P = 0) {μ : Measure ℝ} (hμ : HasSpectralMeasure X μ P) :
    IsL2Continuous X P := by
  have spectralChecksFiniteμ : IsFiniteMeasure μ := hμ.isFiniteMeasure
  let y : ℝ → Lp ℝ 2 P := fun t ↦ (hμ.memLp t).toLp (X t)
  have hinner : ∀ s t : ℝ, inner ℝ (y s) (y t) = (charFun μ (t - s)).re := by
    intro s t
    rw [L2.inner_def]
    have h1 : (fun ω ↦ inner ℝ (y s ω) (y t ω)) =ᵐ[P] fun ω ↦ X s ω * X t ω := by
      filter_upwards [(hμ.memLp s).coeFn_toLp, (hμ.memLp t).coeFn_toLp] with ω hs ht
      rw [hs, ht]
      simp [mul_comm]
    rw [integral_congr_ae h1]
    have hcov : cov[X s, X t; P] = ∫ ω, X s ω * X t ω ∂P := by
      rw [covariance]
      simp only [h0 s, h0 t, sub_zero]
    have hcovst : cov[X s, X t; P] = (charFun μ (t - s)).re := by
      have h := hμ.covariance_eq_charFun s (t - s)
      have h' : ((cov[X s, X t; P] : ℝ) : ℂ) = charFun μ (t - s) := by
        simpa [add_sub_cancel] using h
      have := congrArg Complex.re h'
      simpa using this
    rw [← hcov, hcovst]
  refine ⟨hμ.memLp, ?_⟩
  intro t
  let g : ℝ → ℝ := fun s ↦ 2 * (charFun μ 0).re - 2 * (charFun μ (t - s)).re
  have hnorm_sq : ∀ s : ℝ, ‖y s - y t‖ ^ 2 = g s := by
    intro s
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (y s),
      ← real_inner_self_eq_norm_sq (y t), hinner s s, hinner s t, hinner t t]
    simp only [sub_self, g]
    ring
  have hcont_g : Continuous g := by
    unfold g
    have hchar : Continuous (fun s : ℝ ↦ (charFun μ (t - s)).re) :=
      Complex.continuous_re.comp <|
        (continuous_charFun (μ := μ)).comp (continuous_const.sub continuous_id)
    exact continuous_const.sub (continuous_const.mul hchar)
  have hg_t : g t = 0 := by
    simp [g]
  have hnorm : ∀ s : ℝ, ‖y s - y t‖ = √(g s) := by
    intro s
    rw [← Real.sqrt_sq (norm_nonneg (y s - y t)), hnorm_sq s]
  have hsqrt_tendsto : Tendsto (fun s ↦ √(g s)) (𝓝 t) (𝓝 0) := by
    have hcont_sqrt : Continuous fun s ↦ √(g s) := Real.continuous_sqrt.comp hcont_g
    have h := hcont_sqrt.tendsto t
    rwa [hg_t, Real.sqrt_zero] at h
  have hnorm_tendsto : Tendsto (fun s ↦ ‖y s - y t‖) (𝓝 t) (𝓝 0) := by
    simpa only [hnorm] using hsqrt_tendsto
  have hytendsto : Tendsto y (𝓝 t) (𝓝 (y t)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tendsto
  have hed : Tendsto (fun s ↦ edist (y s) (y t)) (𝓝 t) (𝓝 0) :=
    tendsto_iff_edist_tendsto_0.mp hytendsto
  exact Filter.Tendsto.congr (fun s ↦ by simp only [y, Lp.edist_toLp_toLp]) hed

/-- Check of `HasSpectralMeasure`, the converse of `existsUnique_hasSpectralMeasure` for a centered
Gaussian process with measurable variables: if it has a spectral measure, then it is stationary and
`L²`-continuous. The measurability of each `X t` is used for the stationarity only. Neither property
is needed as a hypothesis in the representations below. -/
theorem isStationaryProcess_and_isL2Continuous_of_hasSpectralMeasure {X : ℝ → Ω → ℝ}
    (hXm : ∀ t, Measurable (X t)) (hX : IsGaussianProcess X P)
    (h0 : ∀ t, ∫ ω, X t ω ∂P = 0) {μ : Measure ℝ} (hμ : HasSpectralMeasure X μ P) :
    IsStationaryProcess X P ∧ IsL2Continuous X P := by
  have spectralChecksProbP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine ⟨?_, isL2Continuous_of_hasSpectralMeasure h0 hμ⟩
  intro a
  let Y : ℝ → Ω → ℝ := fun s ω ↦ X (s + a) ω
  have hYm : ∀ s, Measurable (Y s) := fun s ↦ hXm (s + a)
  have hYgauss : IsGaussianProcess Y P := hX.comp_right (fun s : ℝ ↦ s + a)
  have hmean : ∀ s, ∫ ω, Y s ω ∂P = ∫ ω, X s ω ∂P := by
    intro s
    simp only [Y]
    rw [h0 (s + a), h0 s]
  have hcov : ∀ s t : ℝ, cov[Y s, Y t; P] = cov[X s, X t; P] := by
    intro s t
    have hlag1 : (s + a) + (t - s) = t + a := by ring
    have hlag2 : s + (t - s) = t := by ring
    have h1 : ((cov[Y s, Y t; P] : ℝ) : ℂ) = charFun μ (t - s) := by
      simpa only [Y, hlag1] using hμ.covariance_eq_charFun (s + a) (t - s)
    have h2 : ((cov[X s, X t; P] : ℝ) : ℂ) = charFun μ (t - s) := by
      simpa only [hlag2] using hμ.covariance_eq_charFun s (t - s)
    exact Complex.ofReal_inj.mp (h1.trans h2.symm)
  have hshift : IdentDistrib (fun ω s ↦ Y s ω) (fun ω s ↦ X s ω) P P :=
    _root_.Kallenberg.identDistrib_of_covariance_eq hYm hXm hYgauss hX hmean hcov
  change IdentDistrib (fun ω s ↦ X (s + a) ω) (fun ω s ↦ X s ω) P P
  simpa only [Y] using hshift

end

end Kallenberg.Internal.WienerChaos.SpectralChecks

namespace Kallenberg.Internal.WienerChaos

@[inherit_doc SpectralChecks.isL2Continuous_iff_continuous_toLp]
alias isL2Continuous_iff_continuous_toLp :=
  SpectralChecks.isL2Continuous_iff_continuous_toLp

@[inherit_doc SpectralChecks.isNegInvariant_and_eq_of_hasSpectralMeasure]
alias isNegInvariant_and_eq_of_hasSpectralMeasure :=
  SpectralChecks.isNegInvariant_and_eq_of_hasSpectralMeasure

@[inherit_doc SpectralChecks.isL2Continuous_of_hasSpectralMeasure]
alias isL2Continuous_of_hasSpectralMeasure :=
  SpectralChecks.isL2Continuous_of_hasSpectralMeasure

@[inherit_doc SpectralChecks.isStationaryProcess_and_isL2Continuous_of_hasSpectralMeasure]
alias isStationaryProcess_and_isL2Continuous_of_hasSpectralMeasure :=
  SpectralChecks.isStationaryProcess_and_isL2Continuous_of_hasSpectralMeasure

end Kallenberg.Internal.WienerChaos
