/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.TraceIdentity
public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.MetricRateOperators
import Kallenberg.StochasticGeometry.ManifoldIntegrals
import Kallenberg.Internal.StochasticGeometry.FormBundles
import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping

/-! # Auxiliary results: Construction and converse for the clock

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.TraceClocks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A bilinear form on a zero-dimensional tangent space has zero trace. -/
private lemma metricTrace_eq_zero_of_finrank_eq_zero (ρ : SmoothRiemannianMetric I S) {x : S}
    (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (hn : Module.finrank ℝ E = 0) :
    metricTrace ρ x b = 0 := by
  have hfin : Module.finrank ℝ (TangentSpace I x) = 0 := by
    rw [(tangentSpaceCastModel (I := I) x).toLinearEquiv.finrank_eq]
    exact hn
  have hsub : Subsingleton (TangentSpace I x) := Module.finrank_zero_iff.mp hfin
  have hzero : (ρ.inner x).inverse.comp b = 0 := by
    ext w
    exact @Subsingleton.elim (TangentSpace I x) hsub _ _
  simp [metricTrace, hzero]

/-- Subtracting `(tr b) / n` times the metric from a bilinear form gives a trace-free form, with
`1 / 0 = 0`. -/
private lemma metricTrace_sub_smul_metric_div (ρ : SmoothRiemannianMetric I S) (x : S)
    (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    metricTrace ρ x (b - (metricTrace ρ x b / (Module.finrank ℝ E : ℝ)) • ρ.inner x) = 0 := by
  by_cases hn : Module.finrank ℝ E = 0
  · have hb0 : metricTrace ρ x b = 0 := metricTrace_eq_zero_of_finrank_eq_zero ρ b hn
    simp [hb0]
  · have hlin : metricTrace ρ x (b - (metricTrace ρ x b / (Module.finrank ℝ E : ℝ)) • ρ.inner x) =
        metricTrace ρ x b - (metricTrace ρ x b / (Module.finrank ℝ E : ℝ)) *
          metricTrace ρ x (ρ.inner x) := by
      rw [← TraceTensor.apply ρ x, map_sub, map_smul, ← TraceTensor.apply ρ x, ← TraceTensor.apply ρ x]
      simp [smul_eq_mul]
    rw [hlin, metricTrace_inner]
    have hnR : (Module.finrank ℝ E : ℝ) ≠ 0 := by exact_mod_cast hn
    rw [div_mul_cancel₀ _ hnR, sub_self]

end Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- In [kallenberg2021], Theorem 35.22, (i) ⇔ (ii), a martingale `M` for a connection `D` in the
Riemannian manifold `(S, ρ)` is isotropic if and only if `b[M] = (tr b)(M) · T` for every smooth
bilinear form `b`, with one increasing process `T`. The right-hand side is the finite-variation
integral against `T`. It is not needed that `D` is the Riemannian connection of `ρ`. The dimension
can be `0`: then `M` is almost surely constant in time and both conditions hold. -/
theorem isIsotropicMartingale_iff_exists_isTraceClock {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) (ρ : SmoothRiemannianMetric I S) {D : HessianConnection I S} {M : ℝ≥0 → Ω → S}
    (hM : IsConnectionMartingale D 𝓕 P M) : IsIsotropicMartingale ρ D 𝓕 P M ↔ ∃ T : ℝ≥0 → Ω → ℝ, IsTraceClock ρ 𝓕 P M T := by
  classical
  constructor
  · intro hIso
    let n : ℕ := Module.finrank ℝ E
    let ρf : SmoothBilinearForm I S := ρ.toSmoothBilinearForm
    have hX : IsManifoldSemimartingale I 𝓕 P M := hM.isManifoldSemimartingale
    obtain ⟨V, hV⟩ := (exists_isManifoldCovariation_and_unique h𝓕 hX ρf).1
    let T : ℝ≥0 → Ω → ℝ := fun t ω ↦ V t ω / (n : ℝ)
    have hTadapted : Adapted 𝓕 T := fun t ↦ (hV.adapted t).div_const (n : ℝ)
    have hTzero : ∀ᵐ ω ∂P, T 0 ω = 0 := by
      filter_upwards [hV.zero] with ω hω
      simp [T, hω]
    have hmetric_nonneg : ∀ (x : S) (u : TangentSpace I x), 0 ≤ ρ.inner x u u := by
      intro x u
      by_cases hu : u = 0
      · rw [hu]
        simp
      · exact le_of_lt (ρ.pos x u hu)
    have hVmono : ∀ᵐ ω ∂P, Monotone fun t ↦ V t ω :=
      IsManifoldCovariation.ae_monotone h𝓕 hV hmetric_nonneg
    have hTmono : ∀ᵐ ω ∂P, Monotone fun t ↦ T t ω := by
      filter_upwards [hVmono] with ω hω s t hst
      exact div_le_div_of_nonneg_right (hω hst) (Nat.cast_nonneg n)
    have hTright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ T t ω := by
      filter_upwards [hV.continuous] with ω hω
      exact (hω.div_const (n : ℝ)).isRightContinuous
    have hcov_all : ∀ b : SmoothBilinearForm I S,
        IsManifoldCovariation I 𝓕 P M b
          (finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (b (M s ω))) T) := by
      intro b
      let c : C^∞⟮I, S; ℝ⟯ :=
        ⟨fun x ↦ metricTrace ρ x (b x) / (n : ℝ), by
          have htr : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x ↦ metricTrace ρ x (b x) := by
            simpa only [TraceTensor.apply] using TraceTensor.smooth ρ b
          exact htr.div_const (n : ℝ)⟩
      let m : SmoothBilinearForm I S := FormBundles.mulTwo c ρf
      have htrace0 : ∀ x, metricTrace ρ x ((b - m) x) = 0 := by
        intro x
        have hx : (b - m) x = b x - (metricTrace ρ x (b x) / (n : ℝ)) • ρ.inner x := by
          change b x - m x = _
          rw [show m x = c x • ρf x from FormBundles.mulTwo_apply c ρf x]
          rfl
        rw [hx]
        exact metricTrace_sub_smul_metric_div ρ x (b x)
      let d0 : SmoothBilinearForm I S := b - m
      have hd0 : IsManifoldCovariation I 𝓕 P M d0 0 := TraceIdentity.zero h𝓕 hIso d0 htrace0
      obtain ⟨W, hW⟩ := (exists_isManifoldCovariation_and_unique h𝓕 hX m).1
      let Wc : ℝ≥0 → Ω → ℝ := finiteVariationIntegral (fun t ω ↦ c (M t ω)) V
      have hWsmul : IsManifoldCovariation I 𝓕 P M (fun x ↦ c x • ρf x) W := hW
      obtain ⟨hWadapted, hWind⟩ := (isManifoldCovariation_smul_iff h𝓕 hV c W).1 hWsmul
      change Indistinguishable P W Wc at hWind
      have hWcadapted : Adapted 𝓕 Wc :=
        (stronglyAdapted_of_indistinguishable h𝓕 hWadapted.stronglyAdapted hWind).adapted
      have hWcm : IsManifoldCovariation I 𝓕 P M m Wc :=
        ((exists_isManifoldCovariation_and_unique h𝓕 hX m).2 W Wc hW).2 ⟨hWcadapted, hWind.symm⟩
      have hsum := isManifoldCovariation_smul_add_smul (b := d0) (b' := m) h𝓕 hd0 hWcm (1 : ℝ) (1 : ℝ)
      have hbcovWc : IsManifoldCovariation I 𝓕 P M b Wc := by
        have hform : (1 : ℝ) • (⇑d0 : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) +
            (1 : ℝ) • (⇑m : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) = ⇑b := by
          funext x
          simp only [Pi.add_apply, one_smul]
          change d0 x + m x = b x
          have hd0x : d0 x = b x - m x := rfl
          rw [hd0x]
          abel
        have hproc : (fun t ω ↦ (1 : ℝ) * (0 : ℝ≥0 → Ω → ℝ) t ω + (1 : ℝ) * Wc t ω) = Wc := by
          funext t ω
          simp
        rwa [hform, hproc] at hsum
      let Dproc : ℝ≥0 → Ω → ℝ :=
        finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (b (M s ω))) T
      have hDind : Indistinguishable P Dproc Wc := by
        filter_upwards [hV.hasLocallyFiniteVariation, hV.continuous] with ω hvar hcont t
        have hrc : IsRightContinuous fun s ↦ V s ω := hcont.isRightContinuous
        have h1 : Wc t ω =
            (n : ℝ)⁻¹ * pathIntegral (fun s ↦ metricTrace ρ (M s ω) (b (M s ω))) (fun s ↦ V s ω) t := by
          change pathIntegral (fun s ↦ c (M s ω)) (fun s ↦ V s ω) t = _
          rw [pathIntegral_congr (fun s ↦ V s ω) (fun s _ _ ↦ ?_), pathIntegral_const_mul]
          dsimp [c]
          rw [div_eq_mul_inv, mul_comm]
        have h2 : Dproc t ω =
            (n : ℝ)⁻¹ * pathIntegral (fun s ↦ metricTrace ρ (M s ω) (b (M s ω))) (fun s ↦ V s ω) t := by
          change pathIntegral (fun s ↦ metricTrace ρ (M s ω) (b (M s ω))) (fun s ↦ T s ω) t = _
          have hTpath : (fun s ↦ T s ω) = fun s ↦ (n : ℝ)⁻¹ * V s ω := by
            funext s
            dsimp [T]
            rw [div_eq_mul_inv, mul_comm]
          rw [hTpath, pathIntegral_const_mul_integrator (n : ℝ)⁻¹ _ hvar hrc t]
        exact h2.trans h1.symm
      have hDadapted : Adapted 𝓕 Dproc :=
        (stronglyAdapted_of_indistinguishable h𝓕 hWcadapted.stronglyAdapted hDind.symm).adapted
      exact ((exists_isManifoldCovariation_and_unique h𝓕 hX b).2 Wc Dproc hbcovWc).2
        ⟨hDadapted, hDind⟩
    refine ⟨T, ?_⟩
    exact { adapted := hTadapted
            zero := hTzero
            monotone := hTmono
            isRightContinuous := hTright
            isManifoldCovariation := hcov_all }
  · rintro ⟨T, hT⟩
    refine ⟨hM, ?_⟩
    intro f g hfg
    have hX : IsManifoldSemimartingale I 𝓕 P M := hM.isManifoldSemimartingale
    obtain ⟨α, hα⟩ := exists_smoothOneForm_eq_mvfderiv f
    obtain ⟨q, hq⟩ := exists_smoothBilinearForm_eq_tensorForm α α
    obtain ⟨β, hβ⟩ := exists_smoothOneForm_eq_mvfderiv g
    obtain ⟨r, hr⟩ := exists_smoothBilinearForm_eq_tensorForm β β
    have hαfun : α = fun x ↦ mvfderiv I f x := funext hα
    have hβfun : β = fun x ↦ mvfderiv I g x := funext hβ
    have hqeq : (fun x ↦ q x) = tensorForm I (fun x ↦ mvfderiv I f x) (fun x ↦ mvfderiv I f x) := by
      funext x
      rw [(hq x).1, hαfun]
    have hreq : (fun x ↦ r x) = tensorForm I (fun x ↦ mvfderiv I g x) (fun x ↦ mvfderiv I g x) := by
      funext x
      rw [(hr x).1, hβfun]
    have htrace_eq : ∀ x, metricTrace ρ x (q x) = metricTrace ρ x (r x) := by
      intro x
      have hqtr : metricTrace ρ x (q x) =
          ρ.inner x (metricGradient ρ f x) (metricGradient ρ f x) := by
        rw [(hq x).1, hαfun]
        simpa only [TraceTensor.apply] using TraceTensor.square ρ f x
      have hrtr : metricTrace ρ x (r x) =
          ρ.inner x (metricGradient ρ g x) (metricGradient ρ g x) := by
        rw [(hr x).1, hβfun]
        simpa only [TraceTensor.apply] using TraceTensor.square ρ g x
      rw [hqtr, hrtr]
      exact hfg x
    let C : ℝ≥0 → Ω → ℝ := finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (q (M s ω))) T
    have hqcov : IsManifoldCovariation I 𝓕 P M (fun x ↦ q x) C := hT.isManifoldCovariation q
    have hq_tensor : IsManifoldCovariation I 𝓕 P M
        (tensorForm I (fun x ↦ mvfderiv I f x) (fun x ↦ mvfderiv I f x)) C := by
      rwa [hqeq] at hqcov
    let Cr : ℝ≥0 → Ω → ℝ := finiteVariationIntegral (fun s ω ↦ metricTrace ρ (M s ω) (r (M s ω))) T
    have hrcov : IsManifoldCovariation I 𝓕 P M (fun x ↦ r x) Cr := hT.isManifoldCovariation r
    have hCrC : Cr = C := by
      funext t ω
      change pathIntegral (fun s ↦ metricTrace ρ (M s ω) (r (M s ω))) (fun s ↦ T s ω) t =
        pathIntegral (fun s ↦ metricTrace ρ (M s ω) (q (M s ω))) (fun s ↦ T s ω) t
      apply pathIntegral_congr
      intro s _ _
      exact (htrace_eq (M s ω)).symm
    rw [hCrC] at hrcov
    have hr_tensor : IsManifoldCovariation I 𝓕 P M
        (tensorForm I (fun x ↦ mvfderiv I g x) (fun x ↦ mvfderiv I g x)) C := by
      rwa [hreq] at hrcov
    have hfsem : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f (M t ω))
        (fun t ω ↦ f (M t ω)) C :=
      (isManifoldCovariation_tensorForm_iff h𝓕 hX f f C).1 hq_tensor
    have hgsem : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ g (M t ω))
        (fun t ω ↦ g (M t ω)) C :=
      (isManifoldCovariation_tensorForm_iff h𝓕 hX g g C).1 hr_tensor
    exact ⟨C, hfsem, hgsem⟩

end Kallenberg.Internal.StochasticGeometry
