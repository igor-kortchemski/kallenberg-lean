/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MetricRateOperators
public import Kallenberg.StochasticGeometry.TraceClocks
public import Kallenberg.StochasticGeometry.BrownianGenerators

/-! # Auxiliary results: Brownian motion up to the interval exit

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.BrownianTests`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- A filtration Brownian motion carries a probability measure. -/
private lemma isProbabilityMeasure_of_isFiltrationBrownianReal {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ} (hB : IsFiltrationBrownianReal 𝓕 P B) :
    IsProbabilityMeasure P :=
  (hB.isBrownianReal.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure

/-- The constant vector of dimension one encoding a real process is adapted. -/
private lemma adapted_finOne {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsFiltrationBrownianReal 𝓕 P B) :
    Adapted 𝓕 (fun (t : ℝ≥0) (ω : Ω) (_ : Fin 1) ↦ 1 / 2 + B t ω) := by
  intro t
  refine (@measurable_pi_iff Ω (Fin 1) (fun _ : Fin 1 ↦ ℝ) (𝓕 t) _ _).mpr fun i ↦ ?_
  have hconst : Measurable[𝓕 t] (fun _ : Ω ↦ (1 / 2 : ℝ)) := measurable_const
  exact hconst.add (hB.hasIndepFutureIncrements.adapted t)

/-- The pull-back of the Euclidean metric on the line by the inclusion of an open subset is the
squared differential of the inclusion. -/
private lemma inner_eq_tensorForm {U : TopologicalSpace.Opens ℝ} {ρ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) U}
    (hρ : ∀ x, ρ.inner x = pullbackBilinearForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : U → ℝ) (euclideanMetric ℝ).inner x) :
    ρ.inner = tensorForm 𝓘(ℝ, ℝ)
      (fun x : U ↦ mvfderiv 𝓘(ℝ, ℝ) (⟨((↑) : U → ℝ), contMDiff_subtype_val⟩ : C^∞⟮𝓘(ℝ, ℝ), U; ℝ⟯) x)
      (fun x : U ↦ mvfderiv 𝓘(ℝ, ℝ) (⟨((↑) : U → ℝ), contMDiff_subtype_val⟩ : C^∞⟮𝓘(ℝ, ℝ), U; ℝ⟯) x) := by
  funext x
  rw [hρ x]
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simp only [tensorForm, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
    pullbackBilinearForm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]
  set a : TangentSpace 𝓘(ℝ, ℝ) (x : ℝ) := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : U → ℝ) x u
  set b : TangentSpace 𝓘(ℝ, ℝ) (x : ℝ) := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : U → ℝ) x v
  have hab : (euclideanMetric ℝ).inner (x : ℝ) a b =
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (v := (x : ℝ)) a *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (v := (x : ℝ)) b := by
    change (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (v := (x : ℝ)) a)
      (NormedSpace.fromTangentSpace (𝕜 := ℝ) (v := (x : ℝ)) b) = _
    rw [innerSL_apply_apply, Real.inner_apply]
  rw [hab]
  simp [mvfderiv, a, b]

/-- In dimension one, equal lengths of the gradients of two smooth functions imply equality of the
tensor squares of their differentials. -/
private lemma tensorForm_eq_of_inner_metricGradient_eq {U : TopologicalSpace.Opens ℝ}
    {ρ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) U} (f g : C^∞⟮𝓘(ℝ, ℝ), U; ℝ⟯)
    (hfg : ∀ x : U, ρ.inner x (metricGradient ρ f x) (metricGradient ρ f x) =
      ρ.inner x (metricGradient ρ g x) (metricGradient ρ g x)) :
    tensorForm 𝓘(ℝ, ℝ) (fun x : U ↦ mvfderiv 𝓘(ℝ, ℝ) f x) (fun x : U ↦ mvfderiv 𝓘(ℝ, ℝ) f x) =
      tensorForm 𝓘(ℝ, ℝ) (fun x : U ↦ mvfderiv 𝓘(ℝ, ℝ) g x) (fun x : U ↦ mvfderiv 𝓘(ℝ, ℝ) g x) := by
  funext x
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simp only [tensorForm, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
  let e : TangentSpace 𝓘(ℝ, ℝ) x := (show TangentSpace 𝓘(ℝ, ℝ) x from (1 : ℝ))
  have he : e ≠ 0 := by
    intro h
    have h' : ((1 : ℝ) : ℝ) = 0 := h
    exact one_ne_zero h'
  have hdim : Module.finrank ℝ (TangentSpace 𝓘(ℝ, ℝ) x) = 1 := by
    simp only [TangentSpace]
    exact Module.finrank_self ℝ
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' e he).1 hdim (metricGradient ρ f x)
  obtain ⟨b, hb⟩ := (finrank_eq_one_iff_of_nonzero' e he).1 hdim (metricGradient ρ g x)
  have h1 : ρ.inner x (a • e) (a • e) = ρ.inner x (b • e) (b • e) := by
    simpa only [← ha, ← hb] using hfg x
  have h1' : a * (a * ρ.inner x e e) = b * (b * ρ.inner x e e) := by
    simpa only [map_smul, smul_apply, smul_eq_mul] using h1
  rw [← mul_assoc, ← mul_assoc] at h1'
  have hab : a * a = b * b := mul_right_cancel₀ (ρ.pos x e he).ne' h1'
  have hfu : mvfderiv 𝓘(ℝ, ℝ) f x u = a * ρ.inner x e u := by
    rw [← MetricPairing.inner_metricGradient ρ f x u, ← ha]
    simp only [map_smul, smul_apply, smul_eq_mul]
  have hfv : mvfderiv 𝓘(ℝ, ℝ) f x v = a * ρ.inner x e v := by
    rw [← MetricPairing.inner_metricGradient ρ f x v, ← ha]
    simp only [map_smul, smul_apply, smul_eq_mul]
  have hgu : mvfderiv 𝓘(ℝ, ℝ) g x u = b * ρ.inner x e u := by
    rw [← MetricPairing.inner_metricGradient ρ g x u, ← hb]
    simp only [map_smul, smul_apply, smul_eq_mul]
  have hgv : mvfderiv 𝓘(ℝ, ℝ) g x v = b * ρ.inner x e v := by
    rw [← MetricPairing.inner_metricGradient ρ g x v, ← hb]
    simp only [map_smul, smul_apply, smul_eq_mul]
  rw [hfu, hfv, hgu, hgv]
  calc
    a * ρ.inner x e u * (a * ρ.inner x e v)
        = (a * a) * (ρ.inner x e u * ρ.inner x e v) := by ring
    _ = (b * b) * (ρ.inner x e u * ρ.inner x e v) := by rw [hab]
    _ = b * ρ.inner x e u * (b * ρ.inner x e v) := by ring

/-- If a continuous path leaves the open interval `(0, 1)` at a finite time, no compact subset of
`(0, 1)` contains all its values before that time. -/
private lemma explosionTime_finOne {U : TopologicalSpace.Opens ℝ}
    (hU : (U : Set ℝ) = Set.Ioo 0 1) {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} {Y : ℝ≥0 → Ω → U}
    (hBcont : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ B t ω)
    (hY : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) < firstExitTime (fun t ω ↦ 1 / 2 + B t ω) (Set.Ioo 0 1) ω →
      (Y t ω : ℝ) = 1 / 2 + B t ω)
    (hpos : ∀ᵐ ω ∂P, 0 < firstExitTime (fun t ω ↦ 1 / 2 + B t ω) (Set.Ioo 0 1) ω) :
    IsManifoldExplosionTime P (firstExitTime (fun t ω ↦ 1 / 2 + B t ω) (Set.Ioo 0 1)) Y := by
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ 1 / 2 + B t ω
  let Xc : ℝ≥0 → Ω → Fin 1 → ℝ := fun t ω _ ↦ Z t ω
  let Dvec : Set (Fin 1 → ℝ) := (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' Set.Ioo 0 1
  let ζ : Ω → WithTop ℝ≥0 := firstExitTime Z (Set.Ioo 0 1)
  have hDopen : IsOpen Dvec := isOpen_Ioo.preimage (continuous_apply 0)
  have hζD : firstExitTime Xc Dvec = ζ := by
    funext ω
    rfl
  filter_upwards [hpos, hBcont, hY] with ω hposω hBω hYω
  intro htop K hK
  by_contra hno
  have hno' : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → Y t ω ∈ K := by
    intro t ht
    by_contra hnot
    exact hno ⟨t, ht, hnot⟩
  let τ : ℝ≥0 := (ζ ω).untopA
  have hτcoe : (τ : WithTop ℝ≥0) = ζ ω := by
    change (((ζ ω).untopA : ℝ≥0) : WithTop ℝ≥0) = ζ ω
    rw [WithTop.untopA_eq_untop htop, WithTop.coe_untop _ htop]
  have hτpos : 0 < τ := by
    have : (0 : WithTop ℝ≥0) < (τ : WithTop ℝ≥0) := by rwa [hτcoe]
    exact WithTop.coe_lt_coe.mp this
  have hcontZω : Continuous fun t : ℝ≥0 ↦ Z t ω := continuous_const.add hBω
  have hcontXcω : Continuous fun t : ℝ≥0 ↦ Xc t ω := continuous_pi fun _ ↦ hcontZω
  let K' : Set ℝ := ((↑) : U → ℝ) '' K
  have hK'closed : IsClosed K' := (hK.image continuous_subtype_val).isClosed
  have hK'U : K' ⊆ (U : Set ℝ) := by
    rintro z ⟨y, -, rfl⟩
    exact y.2
  have hZτnotK' : Z τ ω ∉ K' := by
    intro hmemK'
    have hZτU : Z τ ω ∈ (U : Set ℝ) := hK'U hmemK'
    have hZτIoo : Z τ ω ∈ Set.Ioo 0 1 := by rwa [← hU]
    have hmemDvec : Xc τ ω ∈ Dvec := hZτIoo
    have hτexit : firstExitTime Xc Dvec ω = (τ : WithTop ℝ≥0) := by
      rw [hζD]; exact hτcoe.symm
    have hnotDvec : Xc τ ω ∉ Dvec :=
      (Kallenberg.Internal.StochasticCalculus.firstExitTime_spec Xc Dvec ω).2 hDopen hcontXcω τ hτexit
    exact hnotDvec hmemDvec
  have hZmemK' : ∀ t : ℝ≥0, t < τ → Z t ω ∈ K' := by
    intro t ht
    have htζ : (t : WithTop ℝ≥0) < ζ ω := by
      rw [← hτcoe]
      exact WithTop.coe_lt_coe.mpr ht
    refine ⟨Y t ω, hno' t htζ, ?_⟩
    exact hYω t htζ
  have hne : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτpos⟩
  have htend : Tendsto (fun t : ℝ≥0 ↦ Z t ω) (𝓝[<] τ) (𝓝 (Z τ ω)) :=
    hcontZω.continuousAt.continuousWithinAt
  have hZτK' : Z τ ω ∈ K' := by
    apply hK'closed.mem_of_tendsto htend
    filter_upwards [self_mem_nhdsWithin (s := Set.Iio τ) (a := τ)] with t ht
    exact hZmemK' t ht
  exact hZτnotK' hZτK'

/-- Check of `IsManifoldBrownianMotionBefore` and `IsManifoldExplosionTime` on an open subset: in
the interval `(0, 1)`, a real Brownian motion started at `1/2` is a Brownian motion before the time
`ζ` when it leaves the interval, and `ζ` is its explosion time. -/
theorem isManifoldBrownianMotionBefore_Ioo {U : TopologicalSpace.Opens ℝ} {ρ : SmoothRiemannianMetric 𝓘(ℝ, ℝ) U}
    {D : HessianConnection 𝓘(ℝ, ℝ) U} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) (hU : (U : Set ℝ) = Set.Ioo 0 1)
    (hρ : ∀ x, ρ.inner x = pullbackBilinearForm 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ((↑) : U → ℝ) (euclideanMetric ℝ).inner x)
    (hD : IsAffineMap D (flatConnection ℝ) ⟨((↑) : U → ℝ), contMDiff_subtype_val⟩) {B : ℝ≥0 → Ω → ℝ} (hB : IsFiltrationBrownianReal 𝓕 P B)
    {Y : ℝ≥0 → Ω → U} (hY : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (t : WithTop ℝ≥0) < firstExitTime (fun t ω ↦ 1 / 2 + B t ω) (Set.Ioo 0 1) ω → (Y t ω : ℝ) = 1 / 2 + B t ω) :
    IsManifoldBrownianMotionBefore ρ D 𝓕 P (firstExitTime (fun t ω ↦ 1 / 2 + B t ω) (Set.Ioo 0 1)) Y ∧
      IsManifoldExplosionTime P (firstExitTime (fun t ω ↦ 1 / 2 + B t ω) (Set.Ioo 0 1)) Y := by
  let intervalExitIsProbabilityMeasure : IsProbabilityMeasure P :=
    isProbabilityMeasure_of_isFiltrationBrownianReal hB
  classical
  let Z : ℝ≥0 → Ω → ℝ := fun t ω ↦ 1 / 2 + B t ω
  let Xc : ℝ≥0 → Ω → Fin 1 → ℝ := fun t ω _ ↦ Z t ω
  let Dvec : Set (Fin 1 → ℝ) := (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' Set.Ioo 0 1
  let ζ : Ω → WithTop ℝ≥0 := firstExitTime Z (Set.Ioo 0 1)
  have hDopen : IsOpen Dvec := isOpen_Ioo.preimage (continuous_apply 0)
  have hζD : firstExitTime Xc Dvec = ζ := by
    funext ω
    rfl
  have hBcont : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ B t ω := hB.isBrownianReal.cont
  have hB0 : ∀ᵐ ω ∂P, B 0 ω = 0 := hB.isBrownianReal.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hcontXc : ∀ᵐ ω ∂P, Continuous fun t : ℝ≥0 ↦ Xc t ω := by
    filter_upwards [hBcont] with ω hω
    exact continuous_pi fun _ ↦ continuous_const.add hω
  have hXc_adapted : Adapted 𝓕 Xc := by
    simpa only [Xc, Z] using adapted_finOne hB
  have hAnn : IsAnnouncedBy 𝓕 P ζ (approachTime Xc Dvec) := by
    rw [← hζD]
    exact Kallenberg.Internal.StochasticCalculus.isAnnouncedBy_firstExitTime h𝓕 hXc_adapted hcontXc hDopen
  have hpos : ∀ᵐ ω ∂P, 0 < ζ ω := by
    filter_upwards [hB0, hcontXc] with ω hB0ω hcontXcω
    by_contra hnot
    have hzero : ζ ω = 0 := le_antisymm (le_of_not_gt hnot) zero_le
    have hnotD : Xc 0 ω ∉ Dvec :=
      (Kallenberg.Internal.StochasticCalculus.firstExitTime_spec Xc Dvec ω).2 hDopen hcontXcω 0
        (by rw [hζD]; exact hzero)
    have hmemD : Xc 0 ω ∈ Dvec := by
      change 1 / 2 + B 0 ω ∈ Set.Ioo 0 1
      rw [hB0ω]
      norm_num
    exact hnotD hmemD
  have hexpl : IsManifoldExplosionTime P ζ Y :=
    explosionTime_finOne hU hBcont hY hpos
  have hMain : IsManifoldBrownianMotionBefore ρ D 𝓕 P ζ Y := by
    refine ⟨approachTime Xc Dvec, hAnn, fun k ↦ ?_⟩
    let σ : Ω → WithTop ℝ≥0 := approachTime Xc Dvec k
    have hσ_stop : IsStoppingTime 𝓕 σ := hAnn.isStoppingTime k
    let Yk : ℝ≥0 → Ω → U := stoppedProcess Y σ
    let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ (Yk t ω : ℝ)
    have hIndist : Indistinguishable P W (stoppedProcess Z σ) := by
      filter_upwards [hY, hpos, hAnn.lt] with ω hYω hposω hltω
      intro t
      let τ : ℝ≥0 := (min (t : WithTop ℝ≥0) (σ ω)).untopA
      have hσlt : σ ω < ζ ω := hltω hposω k
      have hτ_ne : min (t : WithTop ℝ≥0) (σ ω) ≠ ⊤ :=
        ne_top_of_lt (lt_of_le_of_lt (min_le_right _ _) hσlt)
      have hτcoe : (τ : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (σ ω) := by
        change ((((min (t : WithTop ℝ≥0) (σ ω)).untopA : ℝ≥0) : WithTop ℝ≥0)) = _
        rw [WithTop.untopA_eq_untop hτ_ne, WithTop.coe_untop _ hτ_ne]
      have hτlt : (τ : WithTop ℝ≥0) < ζ ω := by
        rw [hτcoe]
        exact lt_of_le_of_lt (min_le_right _ _) hσlt
      change (Y τ ω : ℝ) = Z τ ω
      exact hYω τ hτlt
    have hBpair := Kallenberg.isCovariation_brownian hB.isBrownianReal hB.hasIndepFutureIncrements
    have hB_lm : IsContinuousLocalMartingale 𝓕 P B := hBpair.1
    have hB_cov : IsCovariation 𝓕 P B B (fun t _ ↦ (t : ℝ)) := hBpair.2
    have hconst_meas : Measurable[𝓕 0] (fun _ : Ω ↦ (1 / 2 : ℝ)) := measurable_const
    have hconst_lm : IsContinuousLocalMartingale 𝓕 P (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 / 2 : ℝ)) :=
      (Kallenberg.isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω ↦ (1 / 2 : ℝ)) hconst_meas).1
    have hZ_lm : IsContinuousLocalMartingale 𝓕 P Z := by
      simpa only [Z] using Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.add h𝓕 hconst_lm hB_lm
    have hZ_cov : IsCovariation 𝓕 P Z Z (fun t _ ↦ (t : ℝ)) := by
      have h := Kallenberg.Internal.BrownianCalculus.isCovariation_add_initial h𝓕 hB_lm hB_lm hB_cov
        (ξ := fun _ : Ω ↦ (1 / 2 : ℝ)) (η := fun _ : Ω ↦ (1 / 2 : ℝ)) hconst_meas hconst_meas
      have hEq : (fun t ω ↦ B t ω + (1 / 2 : ℝ)) = Z := by
        funext t ω
        simp only [Z, add_comm]
      rwa [hEq] at h
    have hZstop_lm : IsContinuousLocalMartingale 𝓕 P (stoppedProcess Z σ) :=
      Kallenberg.Internal.StochasticCalculus.isContinuousLocalMartingale_stoppedProcess h𝓕 hZ_lm hσ_stop
    have hZstop_cov : IsCovariation 𝓕 P (stoppedProcess Z σ) (stoppedProcess Z σ)
        (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) σ) :=
      (Kallenberg.Internal.StochasticCalculus.isCovariation_stoppedProcess h𝓕 hZ_lm hZ_lm hZ_cov hσ_stop).2
    have hW_lm : IsContinuousLocalMartingale 𝓕 P W :=
      Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕 hZstop_lm hIndist.symm
    have hW_cov : IsCovariation 𝓕 P W W (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) σ) :=
      Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h𝓕 hZstop_cov hIndist.symm hIndist.symm
        (Indistinguishable.refl P _)
    have hW_semcov : IsSemimartingaleCovariation 𝓕 P W W (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) σ) :=
      (Kallenberg.Internal.StochasticCalculus.isSemimartingaleCovariation_iff h𝓕
        (Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hW_lm)
        (Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hW_lm)
        (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) σ)).2 hW_cov
    have hflat : IsConnectionMartingale (flatConnection ℝ) 𝓕 P W :=
      CircleBrownian.isConnectionMartingale_real h𝓕 hW_lm
    have hCM : IsConnectionMartingale D 𝓕 P Yk := by
      exact (isConnectionMartingale_opens_iff h𝓕 hD).2 hflat
    have hXk : IsManifoldSemimartingale 𝓘(ℝ, ℝ) 𝓕 P Yk := hCM.isManifoldSemimartingale
    have hIso : IsIsotropicMartingale ρ D 𝓕 P Yk := by
      refine ⟨hCM, fun f g hfg ↦ ?_⟩
      have hTensor := tensorForm_eq_of_inner_metricGradient_eq (ρ := ρ) f g hfg
      have hf_sem : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ f (Yk t ω)) :=
        hXk.isContinuousSemimartingale f
      have hg_sem : IsContinuousSemimartingale 𝓕 P (fun t ω ↦ g (Yk t ω)) :=
        hXk.isContinuousSemimartingale g
      obtain ⟨Cf, hCf⟩ :=
        (Kallenberg.Internal.StochasticCalculus.exists_isSemimartingaleCovariation_and_unique h𝓕 hf_sem hf_sem).1
      obtain ⟨Cg, hCg⟩ :=
        (Kallenberg.Internal.StochasticCalculus.exists_isSemimartingaleCovariation_and_unique h𝓕 hg_sem hg_sem).1
      have hVf : IsManifoldCovariation 𝓘(ℝ, ℝ) 𝓕 P Yk
          (tensorForm 𝓘(ℝ, ℝ) (fun x : U ↦ mvfderiv 𝓘(ℝ, ℝ) f x)
            (fun x : U ↦ mvfderiv 𝓘(ℝ, ℝ) f x)) Cf :=
        (Kallenberg.isManifoldCovariation_tensorForm_iff h𝓕 hXk f f Cf).2 hCf
      have hVg : IsManifoldCovariation 𝓘(ℝ, ℝ) 𝓕 P Yk
          (tensorForm 𝓘(ℝ, ℝ) (fun x : U ↦ mvfderiv 𝓘(ℝ, ℝ) g x)
            (fun x : U ↦ mvfderiv 𝓘(ℝ, ℝ) g x)) Cg :=
        (Kallenberg.isManifoldCovariation_tensorForm_iff h𝓕 hXk g g Cg).2 hCg
      have hVg' : IsManifoldCovariation 𝓘(ℝ, ℝ) 𝓕 P Yk
          (tensorForm 𝓘(ℝ, ℝ) (fun x : U ↦ mvfderiv 𝓘(ℝ, ℝ) f x)
            (fun x : U ↦ mvfderiv 𝓘(ℝ, ℝ) f x)) Cg := by
        rwa [← hTensor] at hVg
      obtain ⟨α, hα⟩ := Kallenberg.exists_smoothOneForm_eq_mvfderiv (I := 𝓘(ℝ, ℝ)) (S := U) f
      obtain ⟨b, hb⟩ := Kallenberg.exists_smoothBilinearForm_eq_tensorForm (I := 𝓘(ℝ, ℝ)) (S := U) α α
      have hbt : (tensorForm 𝓘(ℝ, ℝ) (fun x : U ↦ mvfderiv 𝓘(ℝ, ℝ) f x)
          (fun x : U ↦ mvfderiv 𝓘(ℝ, ℝ) f x)) =
          (⇑b : ∀ x : U, TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ) := by
        funext x
        refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
        rw [(hb x).2 u v, hα x]
        simp only [tensorForm, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
      have hVfb : IsManifoldCovariation 𝓘(ℝ, ℝ) 𝓕 P Yk b Cf := by
        rwa [hbt] at hVf
      have hVgb : IsManifoldCovariation 𝓘(ℝ, ℝ) 𝓕 P Yk b Cg := by
        rwa [hbt] at hVg'
      have hIndC : Indistinguishable P Cg Cf :=
        (((Kallenberg.exists_isManifoldCovariation_and_unique h𝓕 hXk b).2 Cf Cg hVfb).1 hVgb).2
      have hCg' : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ g (Yk t ω))
          (fun t ω ↦ g (Yk t ω)) Cf :=
        Kallenberg.Internal.StochasticCalculus.isSemimartingaleCovariation_congr h𝓕 hCg
          (Indistinguishable.refl P _) (Indistinguishable.refl P _) hIndC
      exact ⟨Cf, hCf, hCg'⟩
    have hMetricCov : IsManifoldCovariation 𝓘(ℝ, ℝ) 𝓕 P Yk ρ.inner
        (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ Module.finrank ℝ ℝ * (t : ℝ)) σ) := by
      have hclock : stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ Module.finrank ℝ ℝ * (t : ℝ)) σ =
          stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) σ := by
        congr 1
        funext t ω
        rw [Module.finrank_self ℝ]
        norm_num
      rw [hclock, inner_eq_tensorForm hρ]
      exact (Kallenberg.isManifoldCovariation_tensorForm_iff h𝓕 hXk
        (⟨((↑) : U → ℝ), contMDiff_subtype_val⟩ : C^∞⟮𝓘(ℝ, ℝ), U; ℝ⟯)
        (⟨((↑) : U → ℝ), contMDiff_subtype_val⟩ : C^∞⟮𝓘(ℝ, ℝ), U; ℝ⟯)
        (stoppedProcess (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ)) σ)).2 (by simpa [W, Yk] using hW_semcov)
    exact ⟨hIso, hMetricCov⟩
  exact ⟨hMain, hexpl⟩

end Kallenberg.Internal.StochasticGeometry
