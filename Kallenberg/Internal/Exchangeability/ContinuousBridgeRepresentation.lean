/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.BridgePaths
public import Kallenberg.Internal.Exchangeability.BridgeExchangeability
public import Kallenberg.Internal.Exchangeability.BridgeJumpCoefficients
public import Kallenberg.Internal.Exchangeability.ScalarBridgeRepresentation

/-! # Auxiliary results: continuous exchangeable processes on `[0, 1]`

* `isExchangeableProcess_iff_exists_isBrownianBridgeReal_of_continuous`: a real process on `[0, 1]`
  with continuous paths is exchangeable iff it is of the form `α t + σ B_t`, for a Brownian bridge
  `B` independent of `(α, σ)`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-- Uniform limits of functions on `[0, 1]` are unique. -/
private lemma eq_of_tendstoUniformly {F : ℕ → I → ℝ} {f g : I → ℝ}
    (hf : TendstoUniformly F f atTop) (hg : TendstoUniformly F g atTop) :
    ∀ t, f t = g t :=
  fun t ↦ tendsto_nhds_unique (hf.tendsto_at t) (hg.tendsto_at t)

/-- [kallenberg2021], after Theorem 27.10: a real process on `[0, 1]` with almost surely continuous
paths is exchangeable iff on some extension `X_t = α t + σ B_t` almost surely for all `t`, where `B`
is a Brownian bridge independent of the pair `(α, σ)`. -/
theorem isExchangeableProcess_iff_exists_isBrownianBridgeReal_of_continuous {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : I → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (hXc : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) :
    IsExchangeableProcess X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (α σ : Ω' → ℝ) (B : I → Ω' → ℝ), IsProbabilityMeasure P' ∧
        MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable α ∧ Measurable σ ∧ IsBrownianBridgeReal B P' ∧
          IndepFun (fun ω ↦ (α ω, σ ω)) (fun ω t ↦ B t ω) P' ∧ ∀ᵐ ω ∂P', ∀ t, X t (π ω) = α ω * t + σ ω * B t ω := by
  constructor
  · intro hXex
    obtain ⟨Ω', m', P', π, Z, α, σ, β, B, τ, hP', hπ, hπsurj, hrep, hver⟩ :=
      exists_isBridgeJumpRepresentation_of_isExchangeableProcess hX hXex
    have : IsProbabilityMeasure P' := hP'
    obtain ⟨Z₀, -, hZ₀cad, hZ₀rep⟩ :=
      exists_isCadlag_isBridgeJumpRepresentation_of_isBridgeJumpSystem hrep.toIsBridgeJumpSystem
    have hZeq : ∀ᵐ ω ∂P', ∀ t, Z t ω = Z₀ t ω := by
      filter_upwards [hrep.ae_tendstoUniformly, hZ₀rep.ae_tendstoUniformly] with ω hω hω₀
      exact eq_of_tendstoUniformly hω hω₀
    have hXcπ : ∀ᵐ ω ∂P', Continuous fun t ↦ X t (π ω) :=
      hπ.quasiMeasurePreserving.ae hXc
    have hXZ (t : I) : ∀ᵐ ω ∂P', X t (π ω) = Z₀ t ω := by
      filter_upwards [hver t, hZeq] with ω h1 h2
      rw [h1, h2 t]
    have hXπeqZ₀ : ∀ᵐ ω ∂P', ∀ t, X t (π ω) = Z₀ t ω :=
      ae_forall_eq_of_isVersion_of_continuous_of_isCadlag hXZ hXcπ (ae_of_all _ hZ₀cad)
    have hZ₀cont : ∀ᵐ ω ∂P', Continuous fun t ↦ Z₀ t ω := by
      filter_upwards [hXπeqZ₀, hXcπ] with ω h₁ h₂
      have hfun : (fun t ↦ Z₀ t ω) = (fun t ↦ X t (π ω)) := funext fun t ↦ (h₁ t).symm
      rw [hfun]
      exact h₂
    have hβ0 : ∀ᵐ ω ∂P', ∀ j, β j ω = 0 := by
      filter_upwards [hZ₀cont, ae_jumps_of_isBridgeJumpRepresentation hZ₀rep] with ω hcont hjump
      intro j
      have hpos : (0 : I) < τ j ω := (hjump.2.1 j).1
      have hleft := hjump.2.2.1 j
      have hcontLeft : Tendsto (fun t ↦ Z₀ t ω) (𝓝[<] (τ j ω)) (𝓝 (Z₀ (τ j ω) ω)) :=
        (hcont.continuousAt (x := τ j ω)).tendsto.mono_left nhdsWithin_le_nhds
      have hne : (𝓝[<] (τ j ω)).NeBot := nhdsLT_neBot_of_exists_lt ⟨(0 : I), hpos⟩
      have heq := tendsto_nhds_unique hleft hcontLeft
      linarith
    have hcjs : ∀ᵐ ω ∂P', ∀ (n : ℕ) (t : I),
        centeredJumpSum (fun j ↦ β j ω) (fun j ↦ τ j ω) n t = 0 := by
      filter_upwards [hβ0] with ω hβ
      intro n t
      simp [centeredJumpSum, hβ]
    have hZ₀eq : ∀ᵐ ω ∂P', ∀ t, Z₀ t ω = α ω * t + σ ω * B t ω := by
      filter_upwards [hZ₀rep.ae_tendstoUniformly, hcjs] with ω hω hc
      intro t
      have hlim := hω.tendsto_at t
      have hconst : (fun n : ℕ ↦ α ω * t + σ ω * B t ω +
          centeredJumpSum (fun j ↦ β j ω) (fun j ↦ τ j ω) n t) =ᶠ[atTop]
          fun _ : ℕ ↦ α ω * t + σ ω * B t ω :=
        Eventually.of_forall fun n ↦ by simp only [hc n t, add_zero]
      have hlim' : Tendsto (fun _ : ℕ ↦ α ω * t + σ ω * B t ω) atTop (𝓝 (Z₀ t ω)) :=
        hlim.congr' hconst
      exact tendsto_nhds_unique hlim' tendsto_const_nhds
    have hφ : Measurable fun p : ℝ × ℝ × (ℕ → ℝ) ↦ (p.1, p.2.1) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    have hindep : IndepFun (fun ω ↦ (α ω, σ ω)) (fun ω t ↦ B t ω) P' := by
      have h := hrep.indepFun_coefficients.comp hφ measurable_fst
      simpa only [Function.comp_def] using h
    refine ⟨Ω', m', P', π, α, σ, B, hP', hπ, hπsurj,
      hrep.measurable_drift, hrep.measurable_diffusion, hrep.isBrownianBridgeReal, hindep, ?_⟩
    filter_upwards [hXπeqZ₀, hZ₀eq] with ω h₁ h₂
    intro t
    exact (h₁ t).trans (h₂ t)
  · rintro ⟨Ω', m', P', π, α, σ, B, hP', hπ, hπsurj, hαm, hσm, hB, hindep, hXeq⟩
    have : IsProbabilityMeasure P' := hP'
    have hZex : IsExchangeableProcess (fun (t : I) (ω : Ω') ↦ α ω * (t : ℝ) + σ ω * B t ω) P' :=
      isExchangeableProcess_add_mul (c := fun t : I ↦ (t : ℝ)) continuous_subtype_val rfl
        (fun s t hst ↦ by rw [dist_comm, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hst))])
        hαm hσm (isExchangeableProcess_and_not_isRotatableProcess_of_isBrownianBridgeReal hB).1
        (fun t ↦ hB.isGaussianProcess.aemeasurable t) hB.cont hindep
    have hver : IsVersion P' (fun (t : I) (ω : Ω') ↦ X t (π ω))
        (fun (t : I) (ω : Ω') ↦ α ω * (t : ℝ) + σ ω * B t ω) := by
      intro t
      filter_upwards [hXeq] with ω hω
      exact hω t
    have hver' : IsVersion P' (fun (t : I) (ω : Ω') ↦ α ω * (t : ℝ) + σ ω * B t ω)
        (fun (t : I) (ω : Ω') ↦ X t (π ω)) :=
      fun t ↦ (hver t).symm
    have hcomp : IsExchangeableProcess (fun (t : I) (ω : Ω') ↦ X t (π ω)) P' :=
      isExchangeableProcess_of_isVersion hver' hZex
    exact isExchangeableProcess_of_comp_measurePreserving hπ hX hcomp

end Kallenberg.Internal.Exchangeability
