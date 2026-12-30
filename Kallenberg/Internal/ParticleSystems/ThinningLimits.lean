/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DissipativeTransforms
public import Kallenberg.Internal.ParticleSystems.Retention
-- `import all` for the private `retentionKernel_const_apply_le`
import all Kallenberg.Internal.ParticleSystems.Retention
public import Kallenberg.Internal.ParticleSystems.RetentionLaw
public import Kallenberg.Internal.ParticleSystems.ScatterLimit
public import Kallenberg.Internal.ParticleSystems.ScatterExistence
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Auxiliary results: Vanishing retention and intensity scaling

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.CoxThinnings`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

namespace Kallenberg.Internal.ParticleSystems

section ConstantRetention

variable {S : Type*} [MeasurableSpace S]

/-- Constant-retention kernels with vanishing retention are dissipative, with no nonemptiness
assumption on the space. -/
private lemma isDissipativeAlong_retentionKernel_const [Bornology S] (p : ℕ → I)
    (hp : Tendsto p atTop (𝓝 0)) :
    Kernel.IsDissipativeAlong (fun n ↦ retentionKernel (fun _ : S ↦ p n)) atTop := by
  intro B _ _
  have hpR : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) := tendsto_subtype_rng.mp hp
  have hof : Tendsto (fun n ↦ ENNReal.ofReal (p n : ℝ)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hpR
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hof
    (fun n ↦ bot_le) (fun n ↦ iSup_le fun t ↦ retentionKernel_const_apply_le (p n) t B)

/-- Binding a measure with a constant-retention kernel scales the measure by the retention
parameter, including at zero and on sets of infinite mass. -/
private lemma bind_retentionKernel_const (p : I) (μ : Measure S) :
    μ.bind (retentionKernel (fun _ : S ↦ p)) = ENNReal.ofReal (p : ℝ) • μ := by
  ext A hA
  rw [Measure.bind_apply hA (retentionKernel (fun _ : S ↦ p)).aemeasurable,
    Measure.smul_apply, smul_eq_mul]
  calc ∫⁻ t, retentionKernel (fun _ : S ↦ p) t A ∂μ
      = ∫⁻ t, ENNReal.ofReal (p : ℝ) * A.indicator (1 : S → ℝ≥0∞) t ∂μ := by
          apply lintegral_congr
          intro t
          rw [Retention.retentionKernel_apply measurable_const t, Measure.smul_apply,
            smul_eq_mul, Measure.dirac_apply' t hA]
    _ = ENNReal.ofReal (p : ℝ) * ∫⁻ t, A.indicator (1 : S → ℝ≥0∞) t ∂μ :=
          lintegral_const_mul _ (measurable_const.indicator hA)
    _ = ENNReal.ofReal (p : ℝ) * μ A := by
          have h1 : ∫⁻ t, A.indicator (1 : S → ℝ≥0∞) t ∂μ = μ A := by
            rw [show A.indicator (1 : S → ℝ≥0∞) = A.indicator (fun _ : S ↦ (1 : ℝ≥0∞)) from rfl]
            rw [lintegral_indicator_const hA (1 : ℝ≥0∞), one_mul]
          rw [h1]

end ConstantRetention

section Thinnings

variable {S : Type u} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*}
  {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {p : ℕ → I} {ξ η : ∀ n, Ω n → Measure S}

/-- [kallenberg2021], Corollary 30.7, with a given limit: let `ξ_n` be a `p_n`-thinning of the point
process `η_n`, with `p_n → 0`, and let `ζ` be a Cox process directed by `θ`. Then `ξ_n → ζ` in
distribution for the vague topology iff `p_n η_n → θ`. -/
theorem tendstoInLawVague_iff_of_isThinning_of_tendsto_zero (hp : Tendsto p atTop (𝓝 0))
    (hξ : ∀ n, IsThinning (ξ n) (η n) (fun _ ↦ p n) (P n)) {ζ θ : Ω' → Measure S} (hζ : IsCoxProcess ζ θ P') :
    TendstoInLawVague ξ atTop ζ P P' ↔ TendstoInLawVague (fun n ω ↦ ENNReal.ofReal (p n) • η n ω) atTop θ P P' := by
  let ν : ℕ → Kernel S S := fun n ↦ retentionKernel (fun _ : S ↦ p n)
  have hν : Kernel.IsDissipativeAlong ν atTop :=
    isDissipativeAlong_retentionKernel_const p hp
  have hξ_sub : ∀ n, IsSubMarkovTransform (ξ n) (η n) (ν n) (P n) := by
    intro n
    exact (RetentionLaw.isThinning_iff_isSubMarkovTransform
      (p := fun _ : S ↦ p n) measurable_const).mp (hξ n)
  have hiff := ScatterLimit.tendstoInLawVague_iff_of_isDissipativeAlong hν hξ_sub hζ
  have hD : (fun n ω ↦ (η n ω).bind (ν n)) = fun n ω ↦ ENNReal.ofReal (p n) • η n ω := by
    funext n ω
    exact bind_retentionKernel_const (p n) (η n ω)
  rwa [hD] at hiff

/-- [kallenberg2021], Corollary 30.7, existence of the other limit: let `ξ_n` be a `p_n`-thinning of
the point process `η_n`, with `p_n → 0`. If one of the sequences `ξ_n` and `p_n η_n` converges in
distribution to some random measure `ζ`, for the vague topology, then there are a random measure
`θ₀` and a Cox process `ζ₀` directed by `θ₀` such that `ξ_n → ζ₀` and `p_n η_n → θ₀`, and `ζ` has
the law of `ζ₀`, or of `θ₀`, respectively. -/
theorem ThinningLimits.exists_isCoxProcess_of_tendstoInLawVague_of_isThinning (hp : Tendsto p atTop (𝓝 0))
    (hξ : ∀ n, IsThinning (ξ n) (η n) (fun _ ↦ p n) (P n)) {ζ : Ω' → Measure S} (hζ : IsRandomMeasure ζ P') :
    (TendstoInLawVague ξ atTop ζ P P' →
      ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
        IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ₀ θ₀ P₀ ∧ IdentDistrib ζ₀ ζ P₀ P' ∧ TendstoInLawVague ξ atTop ζ₀ P P₀ ∧
          TendstoInLawVague (fun n ω ↦ ENNReal.ofReal (p n) • η n ω) atTop θ₀ P P₀) ∧
      (TendstoInLawVague (fun n ω ↦ ENNReal.ofReal (p n) • η n ω) atTop ζ P P' →
        ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
          IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ₀ θ₀ P₀ ∧ IdentDistrib θ₀ ζ P₀ P' ∧ TendstoInLawVague ξ atTop ζ₀ P P₀ ∧
            TendstoInLawVague (fun n ω ↦ ENNReal.ofReal (p n) • η n ω) atTop θ₀ P P₀) := by
  let ν : ℕ → Kernel S S := fun n ↦ retentionKernel (fun _ : S ↦ p n)
  have hν : Kernel.IsDissipativeAlong ν atTop :=
    isDissipativeAlong_retentionKernel_const p hp
  have hξ_sub : ∀ n, IsSubMarkovTransform (ξ n) (η n) (ν n) (P n) := by
    intro n
    exact (RetentionLaw.isThinning_iff_isSubMarkovTransform
      (p := fun _ : S ↦ p n) measurable_const).mp (hξ n)
  have h := ScatterExistence.exists_isCoxProcess_of_tendstoInLawVague_of_isDissipativeAlong hν hξ_sub hζ
  have hD : (fun n ω ↦ (η n ω).bind (ν n)) = fun n ω ↦ ENNReal.ofReal (p n) • η n ω := by
    funext n ω
    exact bind_retentionKernel_const (p n) (η n ω)
  rwa [hD] at h

/-- [kallenberg2021], Corollary 30.7, existence of the other limit: let `ξ_n` be a `p_n`-thinning of
the point process `η_n`, with `p_n → 0`. If one of the sequences `ξ_n` and `p_n η_n` converges in
distribution to some random measure `ζ`, for the vague topology, then there are a random measure
`θ₀` and a Cox process `ζ₀` directed by `θ₀` such that `ξ_n → ζ₀` and `p_n η_n → θ₀`, and `ζ` has
the law of `ζ₀`, or of `θ₀`, respectively. -/
theorem exists_isCoxProcess_of_tendstoInLawVague_of_isThinning (hp : Tendsto p atTop (𝓝 0))
    (hξ : ∀ n, IsThinning (ξ n) (η n) (fun _ ↦ p n) (P n)) {ζ : Ω' → Measure S} (hζ : IsRandomMeasure ζ P') :
    (TendstoInLawVague ξ atTop ζ P P' →
      ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
        IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ₀ θ₀ P₀ ∧ IdentDistrib ζ₀ ζ P₀ P' ∧ TendstoInLawVague ξ atTop ζ₀ P P₀ ∧
          TendstoInLawVague (fun n ω ↦ ENNReal.ofReal (p n) • η n ω) atTop θ₀ P P₀) ∧
      (TendstoInLawVague (fun n ω ↦ ENNReal.ofReal (p n) • η n ω) atTop ζ P P' →
        ∃ (Ω₀ : Type u) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (ζ₀ θ₀ : Ω₀ → Measure S),
          IsProbabilityMeasure P₀ ∧ IsCoxProcess ζ₀ θ₀ P₀ ∧ IdentDistrib θ₀ ζ P₀ P' ∧ TendstoInLawVague ξ atTop ζ₀ P P₀ ∧
            TendstoInLawVague (fun n ω ↦ ENNReal.ofReal (p n) • η n ω) atTop θ₀ P P₀) := by
  exact ThinningLimits.exists_isCoxProcess_of_tendstoInLawVague_of_isThinning hp hξ hζ

end Thinnings

end Kallenberg.Internal.ParticleSystems
