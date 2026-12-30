/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Feller.Base
public import Kallenberg.Feller.DefinitionsSemigroup
public import Kallenberg.Internal.Feller.UniformKilling
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.UrysohnsLemma

/-! # Auxiliary results: uniform killing: semigroup, resolvent, generator, conservativity

Lemmas for the proofs of the statements of `Kallenberg.Feller.Operators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

universe u

namespace Kallenberg.Internal.Feller

variable {S : Type*} [TopologicalSpace S]

/-- Characterization of the chosen resolvent by its pointwise integral formula. -/
theorem fellerResolvent_eq_of_forall (T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)) (lam : ℝ)
    (R : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (hR : ∀ (f : C₀(S, ℝ)) (x : S),
      R f x = ∫ t : ℝ≥0, Real.exp (-lam * t) * T t f x ∂lebesgueNNReal) :
    fellerResolvent T lam = R := by
  classical
  let h₀ : ∃ R : C₀(S, ℝ) →L[ℝ] C₀(S, ℝ),
      ∀ f x, R f x = ∫ t : ℝ≥0, Real.exp (-lam * t) * T t f x ∂lebesgueNNReal := ⟨R, hR⟩
  rw [fellerResolvent, dite_eq_left h₀]
  ext f x
  exact (h₀.choose_spec f x).trans (hR f x).symm

/-- Integration on `ℝ≥0` with `lebesgueNNReal` is integration on `[0, ∞)` in `ℝ`. -/
private lemma integral_lebesgueNNReal_eq_Ici (g : ℝ → ℝ) :
    (∫ t : ℝ≥0, g t ∂lebesgueNNReal) = ∫ t in Set.Ici (0 : ℝ), g t := by
  change (∫ t : Set.Ici (0 : ℝ), g t ∂Measure.comap Subtype.val volume) = _
  exact integral_subtype_comap measurableSet_Ici g

/-- The Laplace integral of an exponential on the nonnegative half-line. -/
private lemma integral_exp_neg_mul_lebesgueNNReal {a : ℝ} (ha : 0 < a) :
    (∫ t : ℝ≥0, Real.exp (-a * (t : ℝ)) ∂lebesgueNNReal) = a⁻¹ := by
  rw [integral_lebesgueNNReal_eq_Ici (g := fun t : ℝ => Real.exp (-a * t)),
    integral_Ici_eq_integral_Ioi,
    integral_exp_mul_Ioi (a := -a) (by linarith) 0]
  simp [neg_div_neg_eq, one_div]

/-- The resolvent of uniform killing is `(λ + c)⁻¹ I`. -/
private theorem fellerResolvent_uniformKilling (c : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) :
    fellerResolvent (uniformKilling S c) lam =
      (lam + (c : ℝ))⁻¹ • ContinuousLinearMap.id ℝ C₀(S, ℝ) := by
  apply fellerResolvent_eq_of_forall
  intro f x
  have hpos : 0 < lam + (c : ℝ) := by
    have hc : (0 : ℝ) ≤ c := c.coe_nonneg
    linarith
  simp only [smul_apply, ContinuousLinearMap.id_apply,
    ZeroAtInftyContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  simp_rw [uniformKilling_apply]
  have hpointwise : ∀ t : ℝ≥0,
      Real.exp (-lam * (t : ℝ)) * (Real.exp (-(c * t)) * f x) =
        Real.exp (-(lam + (c : ℝ)) * (t : ℝ)) * f x := by
    intro t
    have harg : -lam * (t : ℝ) + -(c * t) = -(lam + (c : ℝ)) * (t : ℝ) := by
      ring
    rw [← mul_assoc, ← Real.exp_add, harg]
  simp_rw [hpointwise]
  rw [integral_mul_const, integral_exp_neg_mul_lebesgueNNReal hpos]

/-- The difference quotient of uniform killing converges to `-c` in norm. -/
private lemma slope_uniformKilling_tendsto (c : ℝ≥0) (f : C₀(S, ℝ)) :
    Tendsto (fun h : ℝ≥0 => (h : ℝ)⁻¹ • (uniformKilling S c h f - f))
      (𝓝[>] 0) (𝓝 ((-(c : ℝ)) • f)) := by
  have hderiv : HasDerivAt (fun y : ℝ => Real.exp (-(c : ℝ) * y)) (-(c : ℝ)) 0 := by
    have h1 : HasDerivAt (fun y : ℝ => -(c : ℝ) * y) (-(c : ℝ)) 0 :=
      hasDerivAt_const_mul (-(c : ℝ)) (x := 0)
    simpa [Real.exp_zero] using h1.exp
  have hscalarR : Tendsto (fun t : ℝ => t⁻¹ * (Real.exp (-(c : ℝ) * t) - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (-(c : ℝ))) := by
    simpa [smul_eq_mul, Real.exp_zero] using hderiv.tendsto_slope_zero_right
  have hcoe : Tendsto ((↑) : ℝ≥0 → ℝ) (𝓝[>] (0 : ℝ≥0)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨continuous_subtype_val.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact_mod_cast hh
  have hscalarNN : Tendsto
      (fun h : ℝ≥0 => (h : ℝ)⁻¹ * (Real.exp (-(c : ℝ) * (h : ℝ)) - 1))
      (𝓝[>] (0 : ℝ≥0)) (𝓝 (-(c : ℝ))) :=
    hscalarR.comp hcoe
  have hlim : Tendsto
      (fun h : ℝ≥0 => ((h : ℝ)⁻¹ * (Real.exp (-(c : ℝ) * (h : ℝ)) - 1)) • f)
      (𝓝[>] (0 : ℝ≥0)) (𝓝 ((-(c : ℝ)) • f)) :=
    hscalarNN.smul_const f
  have hvec_eq : ∀ h : ℝ≥0,
      (h : ℝ)⁻¹ • (uniformKilling S c h f - f) =
        ((h : ℝ)⁻¹ * (Real.exp (-(c : ℝ) * (h : ℝ)) - 1)) • f := by
    intro h
    have hsub : uniformKilling S c h f - f =
        (Real.exp (-(c : ℝ) * (h : ℝ)) - 1) • f := by
      rw [uniformKilling]
      simp only [smul_apply, ContinuousLinearMap.id_apply]
      have harg : -(↑c * (h : ℝ)) = -(c : ℝ) * (h : ℝ) := by ring
      rw [harg, sub_smul, one_smul]
    rw [hsub, smul_smul]
  exact Tendsto.congr (fun h => (hvec_eq h).symm) hlim

/-- The generator of uniform killing is `-c I` on the whole space. -/
private theorem semigroupGenerator_uniformKilling (c : ℝ≥0) :
    semigroupGenerator (uniformKilling S c) =
      ((-(c : ℝ)) • LinearMap.id : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤ := by
  have hmem : ∀ f : C₀(S, ℝ), f ∈ (semigroupGenerator (uniformKilling S c)).domain :=
    fun f => ⟨_, slope_uniformKilling_tendsto c f⟩
  apply LinearPMap.ext
  · apply eq_top_iff.mpr
    intro f _
    exact hmem f
  · intro x hx _
    have hval : hx.choose = (-(c : ℝ)) • x :=
      tendsto_nhds_unique hx.choose_spec (slope_uniformKilling_tendsto c x)
    change hx.choose = ((-(c : ℝ)) • LinearMap.id : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)) x
    simpa using hval

/-- Uniform killing `T_t = e^{-c t} I` is a Feller semigroup, with resolvents `R_λ = (λ + c)⁻¹ I`,
and its generator is `-c I` on the whole space. -/
theorem uniformKilling_spec (c : ℝ≥0) :
    IsFellerSemigroup (uniformKilling S c) ∧
      (∀ lam : ℝ, 0 < lam →
        fellerResolvent (uniformKilling S c) lam = (lam + c)⁻¹ • ContinuousLinearMap.id ℝ C₀(S, ℝ)) ∧
      semigroupGenerator (uniformKilling S c) =
        ((-(c : ℝ)) • LinearMap.id : C₀(S, ℝ) →ₗ[ℝ] C₀(S, ℝ)).toPMap ⊤ := by
  refine ⟨isFellerSemigroup_uniformKilling c, ?_, semigroupGenerator_uniformKilling c⟩
  intro lam hlam
  exact fellerResolvent_uniformKilling c hlam

/-- The conservativity set of uniform killing has least upper bound `e^{-ct}`. -/
private lemma isLUB_uniformKilling_set [LocallyCompactSpace S] [T2Space S]
    (c t : ℝ≥0) (x : S) :
    IsLUB {r | ∃ f : C₀(S, ℝ), (∀ y, f y ≤ 1) ∧ uniformKilling S c t f x = r}
      (Real.exp (-(c * t))) := by
  obtain ⟨g, hg1, -, hgcomp, hgrange⟩ :=
    exists_continuous_one_zero_of_isCompact (s := {x}) (t := ∅) isCompact_singleton isClosed_empty
      (Set.disjoint_empty _)
  let f : C₀(S, ℝ) :=
    { toFun := g
      continuous_toFun := g.continuous
      zero_at_infty' := hgcomp.is_zero_at_infty }
  have hfx : f x = 1 := by
    simpa [f] using hg1 (Set.mem_singleton x)
  have hfle : ∀ y, f y ≤ 1 := fun y => (hgrange y).2
  refine ⟨?_, ?_⟩
  · rintro r ⟨g, hg, rfl⟩
    rw [uniformKilling_apply]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (hg x)
  · intro b hb
    have hval : uniformKilling S c t f x = Real.exp (-(c * t)) := by
      rw [uniformKilling_apply, hfx, mul_one]
    exact hb ⟨f, hfle, hval⟩

/-- If `S` is not empty, uniform killing at rate `c` is conservative iff `c = 0`. -/
theorem isConservativeSemigroup_uniformKilling_iff [LocallyCompactSpace S] [T2Space S]
    [Nonempty S] (c : ℝ≥0) :
    IsConservativeSemigroup (uniformKilling S c) ↔ c = 0 := by
  constructor
  · intro h
    obtain ⟨x⟩ := ‹Nonempty S›
    have h1 : IsLUB {r | ∃ f : C₀(S, ℝ), (∀ y, f y ≤ 1) ∧ uniformKilling S c 1 f x = r} 1 :=
      h 1 x
    have h2 := isLUB_uniformKilling_set (S := S) c 1 x
    have hexp : Real.exp (-(c * 1)) = 1 := le_antisymm (h2.2 h1.1) (h1.2 h2.1)
    have harg : -(↑(c * (1 : ℝ≥0)) : ℝ) = 0 := Real.exp_injective (by simpa using hexp)
    have harg' : -(c : ℝ) = 0 := by simpa using harg
    have hc : (c : ℝ) = 0 := by linarith
    exact_mod_cast hc
  · intro hc
    subst hc
    intro t x
    simpa using isLUB_uniformKilling_set (S := S) (0 : ℝ≥0) t x

end Kallenberg.Internal.Feller
