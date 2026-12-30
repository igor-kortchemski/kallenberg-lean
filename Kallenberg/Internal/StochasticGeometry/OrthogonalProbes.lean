/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MetricRateOperators
public import Kallenberg.Internal.StochasticGeometry.GradientBox
import Kallenberg.Internal.StochasticGeometry.MetricPairing
import Kallenberg.Internal.StochasticGeometry.PositiveMetric
import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Auxiliary results: Global tests with prescribed orthogonal differentials

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TraceClocks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Flat

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A linear form cut off near zero, with a second cutoff function that is locally constant wherever
the first function has a nonzero derivative. Both vanish outside a given ball. -/
private lemma exists_cutoff_pair (L : F →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a χ : F → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ χ ∧ a 0 = 0 ∧ fderiv ℝ a 0 = L ∧ χ 0 = 1 ∧
      (∀ z, ε ≤ ‖z‖ → a z = 0) ∧ (∀ z, ε ≤ ‖z‖ → χ z = 0) ∧
      ∀ z, fderiv ℝ a z = 0 ∨ fderiv ℝ χ z = 0 := by
  let η : ContDiffBump (0 : F) := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  let χ : ContDiffBump (0 : F) := ⟨3 * ε / 4, ε, by linarith, by linarith⟩
  have hzero : ∀ z : F, ε / 2 ≤ ‖z‖ → η z = 0 := fun z hz ↦
    η.zero_of_le_dist (by simpa [η] using hz)
  have ha0 : (fun z ↦ L z * η z) =ᶠ[𝓝 0] L := by
    filter_upwards [η.eventuallyEq_one] with z hz
    simp [hz]
  refine ⟨fun z ↦ L z * η z, χ, L.contDiff.mul η.contDiff, χ.contDiff, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha0.fderiv_eq, L.fderiv]
  · exact χ.eventuallyEq_one.eq_of_nhds
  · intro z hz
    simp [hzero z (by linarith)]
  · intro z hz
    exact χ.zero_of_le_dist (by simpa [χ] using hz)
  · intro z
    rcases lt_or_ge (ε / 2) ‖z‖ with hz | hz
    · left
      have h : (fun z ↦ L z * η z) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
        simp [hzero w (le_of_lt hw)]
      rw [h.fderiv_eq]
      exact fderiv_const_apply 0
    · right
      have hz' : z ∈ Metric.ball (0 : F) χ.rIn := by
        rw [mem_ball_zero_iff]
        change ‖z‖ < 3 * ε / 4
        linarith
      rw [(χ.eventuallyEq_one_of_mem_ball hz').fderiv_eq]
      exact fderiv_const_apply 1

end Flat

section Products

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivative of a product of a function of `r` and a function of `q`. -/
private lemma mvfderiv_product {r : S → ℝ} {q : S → F} {y : S} (hr : MDifferentiableAt I 𝓘(ℝ, ℝ) r y)
    (hq : MDifferentiableAt I 𝓘(ℝ, F) q y) {α : ℝ → ℝ} {β : F → ℝ} (hα : ContDiff ℝ ∞ α)
    (hβ : ContDiff ℝ ∞ β) (w : TangentSpace I y) :
    mvfderiv I (fun y ↦ α (r y) * β (q y)) y w =
      β (q y) * fderiv ℝ α (r y) (mvfderiv I r y w) + α (r y) * fderiv ℝ β (q y) (mvfderiv I q y w) := by
  have hα' : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) α (r y) :=
    ((hα.differentiable (by simp)) _).mdifferentiableAt
  have hβ' : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ) β (q y) :=
    ((hβ.differentiable (by simp)) _).mdifferentiableAt
  have h1 : mvfderiv I (fun y ↦ α (r y)) y w = fderiv ℝ α (r y) (mvfderiv I r y w) := by
    have h := mvfderiv_comp_apply (g := α) (f := r) y hα' hr w
    rw [mvfderiv_eq_fderiv] at h
    exact h
  have h2 : mvfderiv I (fun y ↦ β (q y)) y w = fderiv ℝ β (q y) (mvfderiv I q y w) := by
    have h := mvfderiv_comp_apply (g := β) (f := q) y hβ' hq w
    rw [mvfderiv_eq_fderiv] at h
    exact h
  have h3 := mvfderiv_mul (I := I) (f := fun y ↦ α (r y)) (g := fun y ↦ β (q y)) (x := y)
    (hα'.comp y hr) (hβ'.comp y hq)
  have h4 := congrArg (fun T ↦ T w) h3
  change mvfderiv I (fun y ↦ α (r y) * β (q y)) y w = _ at h4
  rw [h4]
  simp only [add_apply, smul_apply, smul_eq_mul, h1, h2]
  ring

end Products

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise orthogonality of the gradients of two products of functions of `r` and `q`, when the
gradient of `r` is tangent to the level sets of `q`. -/
private lemma inner_products_eq_zero (ρ : SmoothRiemannianMetric I S) {r : S → ℝ} {q : S → F} {y : S}
    (hr : MDifferentiableAt I 𝓘(ℝ, ℝ) r y) (hq : MDifferentiableAt I 𝓘(ℝ, F) q y)
    (hqr : mvfderiv I q y (metricGradient ρ r y) = 0) {a ψ : ℝ → ℝ} {χ b : F → ℝ}
    (ha : ContDiff ℝ ∞ a) (hψ : ContDiff ℝ ∞ ψ) (hχ : ContDiff ℝ ∞ χ) (hb : ContDiff ℝ ∞ b)
    (h1 : fderiv ℝ a (r y) = 0 ∨ fderiv ℝ ψ (r y) = 0)
    (h2 : fderiv ℝ b (q y) = 0 ∨ fderiv ℝ χ (q y) = 0) :
    ρ.inner y (metricGradient ρ (fun y ↦ a (r y) * χ (q y)) y)
      (metricGradient ρ (fun y ↦ ψ (r y) * b (q y)) y) = 0 := by
  set Y := metricGradient ρ (fun y ↦ ψ (r y) * b (q y)) y with hY
  have hY' : ∀ w, ρ.inner y Y w = b (q y) * fderiv ℝ ψ (r y) (mvfderiv I r y w) +
      ψ (r y) * fderiv ℝ b (q y) (mvfderiv I q y w) := fun w ↦ by
    rw [hY, MetricPairing.inner_metricGradient, mvfderiv_product hr hq hψ hb]
  have hrY : mvfderiv I r y Y =
      b (q y) * fderiv ℝ ψ (r y) (mvfderiv I r y (metricGradient ρ r y)) := by
    rw [← MetricPairing.inner_metricGradient ρ r y Y, ρ.symm, hY', hqr]
    simp
  rw [MetricPairing.inner_metricGradient, mvfderiv_product hr hq ha hχ]
  have t1 : fderiv ℝ a (r y) (mvfderiv I r y Y) = 0 := by
    rcases h1 with h | h
    · simp [h]
    · rw [hrY, h]
      simp
  have t2 : fderiv ℝ χ (q y) (mvfderiv I q y Y) = 0 := by
    rcases h2 with h | h
    · have hYR : (b (q y) * fderiv ℝ ψ (r y) 1) • metricGradient ρ r y = Y := by
        refine (eq_metricGradient_iff ρ _ y _).2 fun w ↦ ?_
        rw [mvfderiv_product hr hq hψ hb, h, map_smul, smul_apply,
          MetricPairing.inner_metricGradient]
        have h5 : fderiv ℝ ψ (r y) (mvfderiv I r y w) = mvfderiv I r y w * fderiv ℝ ψ (r y) 1 := by
          have := (fderiv ℝ ψ (r y)).map_smul (mvfderiv I r y w) (1 : ℝ)
          simpa only [smul_eq_mul, mul_one] using this
        rw [h5]
        simp only [zero_apply, mul_zero, add_zero, smul_eq_mul]
        ring
      rw [← hYR, map_smul, hqr]
      simp
    · simp [h]
  rw [t1, t2]
  simp

/-- The gradient at a point depends only on the germ of the function. -/
private lemma metricGradient_congr (ρ : SmoothRiemannianMetric I S) {f g : S → ℝ} {y : S}
    (h : f =ᶠ[𝓝 y] g) : metricGradient ρ f y = metricGradient ρ g y := by
  refine (eq_metricGradient_iff ρ g y _).2 fun w ↦ ?_
  rw [MetricPairing.inner_metricGradient, mvfderiv, mvfderiv, h.mfderiv_eq]
  rfl

/-- The gradient of a constant function vanishes. -/
private lemma metricGradient_const (ρ : SmoothRiemannianMetric I S) (c : ℝ) (y : S) :
    metricGradient ρ (fun _ ↦ c) y = 0 := by
  refine ((eq_metricGradient_iff ρ _ y _).2 fun w ↦ ?_).symm
  rw [mvfderiv_const]
  simp

end Metric

section Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Extension by zero of a function that is smooth on an open set and vanishes there outside a
closed subset of `S` contained in the open set. -/
private lemma exists_extend_zero {V C : Set S} (hV : IsOpen V) (hC : IsClosed C) (hCV : C ⊆ V)
    {f : S → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f V) (h0 : ∀ y ∈ V, y ∉ C → f y = 0) :
    ∃ g : C^∞⟮I, S; ℝ⟯, (∀ y ∈ V, g y = f y) ∧ ∀ y ∉ C, g y = 0 := by
  classical
  have hz : ∀ y ∉ C, V.indicator f y = 0 := fun y hy ↦ by
    by_cases hyV : y ∈ V
    · rw [Set.indicator_of_mem hyV, h0 y hyV hy]
    · exact Set.indicator_of_notMem hyV f
  have hts : tsupport (V.indicator f) ⊆ C := closure_minimal
    (fun y hy ↦ by_contra fun h ↦ hy (hz y h)) hC
  refine ⟨⟨V.indicator f, contMDiff_of_tsupport fun y hy ↦ ?_⟩, fun y hy ↦ Set.indicator_of_mem hy f, hz⟩
  have hyV := hV.mem_nhds (hCV (hts hy))
  refine (hf.contMDiffAt hyV).congr_of_eventuallyEq ?_
  filter_upwards [hyV] with z hzV
  exact Set.indicator_of_mem hzV f

end Extension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- Two orthogonal tangent vectors at a point are the gradients, at this point, of two smooth
functions on the manifold whose gradients are orthogonal everywhere. -/
theorem OrthogonalProbes.probes (ρ : SmoothRiemannianMetric I S) (x : S) (u v : TangentSpace I x)
    (h : ρ.inner x u v = 0) :
    ∃ f g : C^∞⟮I, S; ℝ⟯, metricGradient ρ f x = u ∧ metricGradient ρ g x = v ∧
      ∀ y, ρ.inner y (metricGradient ρ f y) (metricGradient ρ g y) = 0 := by
  classical
  by_cases hu : u = 0
  · obtain ⟨g, hg⟩ := MetricPairing.exists_metricGradient_eq ρ x v
    let f : C^∞⟮I, S; ℝ⟯ := ⟨fun _ ↦ 0, contMDiff_const⟩
    have h0 : ∀ y, metricGradient ρ f y = 0 := fun y ↦ metricGradient_const ρ 0 y
    refine ⟨f, g, (h0 x).trans hu.symm, hg, fun y ↦ ?_⟩
    rw [h0 y]
    simp
  -- a function `r` with gradient `u` at `x`, and vanishing at `x`
  obtain ⟨r, hr0, hrx⟩ : ∃ r : C^∞⟮I, S; ℝ⟯, r x = 0 ∧ metricGradient ρ r x = u := by
    obtain ⟨r₁, hr₁⟩ := MetricPairing.exists_metricGradient_eq ρ x u
    refine ⟨⟨fun y ↦ r₁ y - r₁ x, r₁.contMDiff.sub contMDiff_const⟩, sub_self _, ?_⟩
    rw [← hr₁]
    refine (eq_metricGradient_iff ρ _ x _).2 fun w ↦ ?_
    rw [MetricPairing.inner_metricGradient]
    have h1 := mvfderiv_sub (I := I) (g := (r₁ : S → ℝ)) (g' := fun _ ↦ r₁ x) (x := x)
      (r₁.contMDiff.mdifferentiable (by simp) x) mdifferentiableAt_const
    rw [mvfderiv_const, sub_zero] at h1
    exact congrArg (fun T ↦ T w) h1
  obtain ⟨U, q, hU, hxU, hqs, hq0, hqr, hinj, hker⟩ := GradientBox.box ρ r x (by rwa [hrx])
  have hrd : ∀ y, MDifferentiableAt I 𝓘(ℝ, ℝ) r y := fun y ↦ r.contMDiff.mdifferentiable (by simp) y
  have hqd : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) q y := fun y hy ↦
    (hqs.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  have hdr : ∀ w, mvfderiv I r x w = ρ.inner x u w := fun w ↦ by
    rw [← hrx, MetricPairing.inner_metricGradient]
  have hqu : mvfderiv I q x u = 0 := by
    have h1 := hqr x hxU
    rw [hrx] at h1
    exact h1
  -- the covector of `v` factors through the derivative of `q`
  obtain ⟨L, hL⟩ : ∃ L : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] ℝ,
      ∀ w, L (mvfderiv I q x w) = ρ.inner x v w := by
    have hmem : (ρ.inner x v).toLinearMap ∈
        LinearMap.range (mvfderiv I q x).toLinearMap.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      intro w hw
      have hw' : mvfderiv I q x w = 0 := hw
      have huu : ρ.inner x u u ≠ 0 := (ρ.pos x u hu).ne'
      have hz : w - (ρ.inner x u w / ρ.inner x u u) • u = 0 := by
        refine hker _ ?_ ?_
        · rw [map_sub, map_smul, hdr, hdr, smul_eq_mul, div_mul_cancel₀ _ huu, sub_self]
        · change mvfderiv I q x _ = 0
          rw [map_sub, map_smul, hw', hqu, smul_zero, sub_zero]
      rw [sub_eq_zero.1 hz]
      change ρ.inner x v _ = 0
      rw [map_smul, ρ.symm x v u, h, smul_zero]
    obtain ⟨L, hL⟩ := hmem
    exact ⟨LinearMap.toContinuousLinearMap L, fun w ↦ LinearMap.congr_fun hL w⟩
  -- a compact neighborhood of `x` in the box
  obtain ⟨κ, hκc, hκU, -, hκ1⟩ := SmoothCutoff.cutoff I (isCompact_singleton (x := x)) hU
    (Set.singleton_subset_iff.2 hxU)
  rw [nhdsSet_singleton] at hκ1
  set K : Set S := tsupport κ
  have hK : IsCompact K := hκc
  have hKc : IsClosed K := isClosed_tsupport κ
  have hxV : x ∈ interior K := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hκ1] with y hy
    exact subset_tsupport _ (by simp [hy])
  let Φ : S → ℝ × (Fin (Module.finrank ℝ E) → ℝ) := fun y ↦ (r y, q y)
  have hΦ : ContinuousOn Φ K :=
    r.contMDiff.continuous.continuousOn.prodMk (hqs.continuousOn.mono hκU)
  have hfr : frontier K ⊆ K := hKc.frontier_subset
  obtain ⟨ε, hε, hεK⟩ := (hK.of_isClosed_subset isClosed_frontier hfr).exists_forall_le'
    (hΦ.mono hfr).norm (a := 0) (fun y hy ↦ by
      refine norm_pos_iff.2 fun h0 ↦ ?_
      have hyx : y = x := by
        have h1 : (⟨y, hκU (hfr hy)⟩ : U) = ⟨x, hxU⟩ := hinj (by
          change Φ y = Φ x
          rw [h0]
          exact Prod.ext hr0.symm hq0.symm)
        exact congrArg Subtype.val h1
      rw [hyx, hKc.frontier_eq] at hy
      exact hy.2 hxV)
  let C : Set S := K ∩ Φ ⁻¹' Metric.closedBall 0 (ε / 2)
  have hC : IsClosed C := hΦ.preimage_isClosed_of_isClosed hKc Metric.isClosed_closedBall
  have hCV : C ⊆ interior K := by
    rintro y ⟨hyK, hy⟩
    by_contra hyV
    have h1 := hεK y (by rw [hKc.frontier_eq]; exact ⟨hyK, hyV⟩)
    have h2 : ‖Φ y‖ ≤ ε / 2 := by simpa using hy
    linarith
  have hVU : interior K ⊆ U := interior_subset.trans hκU
  have hout : ∀ y ∈ interior K, y ∉ C → ε / 2 ≤ ‖r y‖ ∨ ε / 2 ≤ ‖q y‖ := by
    intro y hy hyC
    by_contra hcon
    push Not at hcon
    refine hyC ⟨interior_subset hy, ?_⟩
    rw [Set.mem_preimage, mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le hcon.1.le hcon.2.le
  -- the two products
  obtain ⟨a, ψ, ha, hψ, ha0, hda, hψ0, haz, hψz, haψ⟩ :=
    exists_cutoff_pair (ContinuousLinearMap.id ℝ ℝ) (half_pos hε)
  obtain ⟨b, χ, hb, hχ, hb0, hdb, hχ0, hbz, hχz, hbχ⟩ := exists_cutoff_pair L (half_pos hε)
  have hsm : ∀ {α : ℝ → ℝ} {β : (Fin (Module.finrank ℝ E) → ℝ) → ℝ}, ContDiff ℝ ∞ α → ContDiff ℝ ∞ β →
      ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ α (r y) * β (q y)) (interior K) := fun hα hβ ↦
    (hα.contMDiff.comp r.contMDiff).contMDiffOn.mul (hβ.contMDiff.comp_contMDiffOn (hqs.mono hVU))
  obtain ⟨f, hfV, hfC⟩ := exists_extend_zero isOpen_interior hC hCV (hsm ha hχ) (fun y hy hyC ↦ by
    rcases hout y hy hyC with h1 | h1
    · simp [haz _ h1]
    · simp [hχz _ h1])
  obtain ⟨g, hgV, -⟩ := exists_extend_zero isOpen_interior hC hCV (hsm hψ hb) (fun y hy hyC ↦ by
    rcases hout y hy hyC with h1 | h1
    · simp [hψz _ h1]
    · simp [hbz _ h1])
  have hfg : ∀ y ∈ interior K, metricGradient ρ f y = metricGradient ρ (fun y ↦ a (r y) * χ (q y)) y :=
    fun y hy ↦ metricGradient_congr ρ (by
      filter_upwards [isOpen_interior.mem_nhds hy] with z hz using hfV z hz)
  have hgg : ∀ y ∈ interior K, metricGradient ρ g y = metricGradient ρ (fun y ↦ ψ (r y) * b (q y)) y :=
    fun y hy ↦ metricGradient_congr ρ (by
      filter_upwards [isOpen_interior.mem_nhds hy] with z hz using hgV z hz)
  refine ⟨f, g, ?_, ?_, fun y ↦ ?_⟩
  · rw [hfg x hxV]
    refine ((eq_metricGradient_iff ρ _ x u).2 fun w ↦ ?_).symm
    rw [mvfderiv_product (hrd x) (hqd x hxU) ha hχ, hr0, hq0, ha0, hχ0, hda, ← hdr]
    simp
  · rw [hgg x hxV]
    refine ((eq_metricGradient_iff ρ _ x v).2 fun w ↦ ?_).symm
    rw [mvfderiv_product (hrd x) (hqd x hxU) hψ hb, hr0, hq0, hb0, hψ0, hdb, hL]
    simp
  · by_cases hy : y ∈ interior K
    · rw [hfg y hy, hgg y hy]
      exact inner_products_eq_zero ρ (hrd y) (hqd y (hVU hy)) (hqr y (hVU hy)) ha hψ hχ hb
        (haψ _) (hbχ _)
    · have hyC : y ∉ C := fun h1 ↦ hy (hCV h1)
      have h1 : metricGradient ρ f y = 0 := by
        rw [metricGradient_congr ρ (g := fun _ ↦ 0) (by
          filter_upwards [hC.isOpen_compl.mem_nhds hyC] with z hz using hfC z hz)]
        exact metricGradient_const ρ 0 y
      rw [h1]
      simp

end Kallenberg.Internal.StochasticGeometry
