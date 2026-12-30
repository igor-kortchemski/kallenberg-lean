/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Brownian.StrongMarkov
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Kallenberg.Internal.BrownianCalculus.Covariance

/-! # Auxiliary results

Checks of isonormal processes, of Brownian motion for a filtration, of the bridge, and of analytic
branches.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.DefinitionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.BrownianCalculus

/-- Check of `IsIsonormal`: almost surely `ζ (a h + b k) = a ζ h + b ζ k`, and `ζ h` has second
moment `‖h‖²`. -/
theorem ae_linear_and_integral_sq_eq_of_isIsonormal {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ζ : H → Ω → ℝ} (hζ : IsIsonormal ζ P) (a b : ℝ) (h k : H) :
    (∀ᵐ ω ∂P, ζ (a • h + b • k) ω = a * ζ h ω + b * ζ k ω) ∧
      ∫ ω, ζ h ω ^ 2 ∂P = ‖h‖ ^ 2 := by
  have hG := hζ.isGaussianProcess
  have hmem : ∀ u : H, MemLp (ζ u) 2 P := fun u ↦ (hG.hasGaussianLaw_eval u).memLp_two
  have hmean : ∀ u : H, ∫ ω, ζ u ω ∂P = 0 := hζ.integral_eval
  have hcov : ∀ u v : H, cov[ζ u, ζ v; P] = inner ℝ u v := hζ.covariance_eval
  have hint_sq : ∫ ω, ζ h ω ^ 2 ∂P = ‖h‖ ^ 2 := by
    have hcovself : cov[ζ h, ζ h; P] = Var[ζ h; P] := covariance_self (hG.aemeasurable h)
    have hvar : Var[ζ h; P] = ∫ ω, ζ h ω ^ 2 ∂P :=
      variance_of_integral_eq_zero (hG.aemeasurable h) (hmean h)
    rw [← hvar, ← hcovself, hcov h h, real_inner_self_eq_norm_sq]
  refine ⟨?_, hint_sq⟩
  let v : H := a • h + b • k
  let f : Ω → ℝ := fun ω => a * ζ h ω + b * ζ k ω
  let X : Ω → ℝ := ζ v
  let Z : Ω → ℝ := fun ω => X ω - f ω
  have hlin_mem : MemLp (a • ζ h + b • ζ k) 2 P :=
    ((hmem h).const_smul a).add ((hmem k).const_smul b)
  have hmem_f : MemLp f 2 P := hlin_mem
  have hmem_X : MemLp X 2 P := hmem v
  have hmem_Z : MemLp Z 2 P := hmem_X.sub hmem_f
  have hcov_Xf : cov[X, f; P] = inner ℝ v v := by
    have hf_eq : f = a • ζ h + b • ζ k := by
      ext ω; simp [f, Pi.add_apply, Pi.smul_apply]
    rw [hf_eq]
    rw [covariance_add_right hmem_X ((hmem h).const_smul a) ((hmem k).const_smul b)]
    rw [covariance_smul_right, covariance_smul_right]
    rw [hcov v h, hcov v k]
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  have hcov_ff : cov[f, f; P] = inner ℝ v v := by
    have hf_eq : f = a • ζ h + b • ζ k := by
      ext ω; simp [f, Pi.add_apply, Pi.smul_apply]
    rw [hf_eq]
    rw [covariance_add_left ((hmem h).const_smul a) ((hmem k).const_smul b) hlin_mem]
    rw [covariance_add_right ((hmem h).const_smul a) ((hmem h).const_smul a) ((hmem k).const_smul b)]
    rw [covariance_add_right ((hmem k).const_smul b) ((hmem h).const_smul a) ((hmem k).const_smul b)]
    rw [covariance_smul_left, covariance_smul_right, covariance_smul_left, covariance_smul_right,
      covariance_smul_left, covariance_smul_right, covariance_smul_left, covariance_smul_right]
    rw [hcov h h, hcov h k, hcov k h, hcov k k]
    simp only [v, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    ring
  have hcov_Z : cov[Z, Z; P] = 0 := by
    have h1 := covariance_fun_sub_fun_sub hmem_X hmem_f hmem_X hmem_f
    change cov[fun ω => X ω - f ω, fun ω => X ω - f ω; P] = 0
    rw [h1, hcov v v, hcov_Xf]
    have h2 : cov[f, X; P] = inner ℝ v v := by
      rw [covariance_comm f X, hcov_Xf]
    rw [h2, hcov_ff]
    ring
  have hvar_Z : Var[Z; P] = 0 := by
    rw [← covariance_self hmem_Z.aemeasurable]
    exact hcov_Z
  have hmean_f : ∫ ω, f ω ∂P = 0 := by
    have hEq : f = fun ω => a * ζ h ω + b * ζ k ω := rfl
    rw [hEq, integral_add (((hmem h).integrable (by simp)).const_mul a)
      (((hmem k).integrable (by simp)).const_mul b)]
    rw [integral_const_mul, integral_const_mul, hmean h, hmean k]
    ring
  have hmean_Z : ∫ ω, Z ω ∂P = 0 := by
    change ∫ ω, X ω - f ω ∂P = 0
    rw [integral_sub (hmem_X.integrable (by simp)) (hmem_f.integrable (by simp))]
    rw [hmean v, hmean_f, sub_zero]
  have hae_Z : ∀ᵐ ω ∂P, Z ω = 0 := by
    have h := ae_eq_integral_of_variance_eq_zero hmem_Z hvar_Z
    rwa [hmean_Z] at h
  filter_upwards [hae_Z] with ω hω
  exact sub_eq_zero.mp hω

/-- Check of `IsFiltrationBrownianVec`: the coordinates are real `𝓕`-Brownian motions, and a
Brownian motion with measurable values is a Brownian motion for the filtration that it induces. -/
theorem isFiltrationBrownianReal_apply_and_isFiltrationBrownianVec_induced {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    (IsFiltrationBrownianVec 𝓕 P B → ∀ i, IsFiltrationBrownianReal 𝓕 P fun t ω ↦ B t ω i) ∧
      ∀ hBm : ∀ t, Measurable (B t), IsBrownianVec B P →
        IsFiltrationBrownianVec (Filtration.induced B hBm) P B := by
  constructor
  · intro hB i
    refine ⟨hB.isBrownianVec.isBrownianReal i, ?_⟩
    refine ⟨?_, ?_⟩
    · intro t
      exact (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp (hB.hasIndepFutureIncrements.adapted t)
    · intro s
      let g : Ω → (ℝ≥0 → EuclideanSpace ℝ (Fin d)) := fun ω t => B (s + t) ω - B s ω
      let proj : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → (ℝ≥0 → ℝ) := fun x t => x t i
      have hproj : Measurable proj := by
        refine Measurable.of_eval fun t => ?_
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp (measurable_pi_apply t)
      have hcomp : (fun ω (t : ℝ≥0) => B (s + t) ω i - B s ω i) = proj ∘ g := by
        ext ω t
        simp [proj, g]
      rw [hcomp]
      have hle : MeasurableSpace.comap proj (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)) ≤
          (inferInstance : MeasurableSpace (ℝ≥0 → EuclideanSpace ℝ (Fin d))) := hproj.comap_le
      have hle' : (MeasurableSpace.comap proj (inferInstance : MeasurableSpace (ℝ≥0 → ℝ))).comap g ≤
          MeasurableSpace.comap g
            (inferInstance : MeasurableSpace (ℝ≥0 → EuclideanSpace ℝ (Fin d))) :=
        MeasurableSpace.comap_mono hle
      rw [← MeasurableSpace.comap_comp (m := (inferInstance : MeasurableSpace (ℝ≥0 → ℝ)))
        (f := proj) (g := g)]
      exact indep_of_indep_of_le_left (hB.hasIndepFutureIncrements.indep s) hle'
  · intro hBm hB
    exact ⟨hB, Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced hBm hB⟩

/-- Check of `IsFiltrationBrownianBridge`: the process is, on `[0, 1]`, a Brownian bridge in the
sense of Chapter 14. -/
theorem isBrownianBridgeReal_of_isFiltrationBrownianBridge {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} (hX : IsFiltrationBrownianBridge 𝓕 P X) :
    IsBrownianBridgeReal (fun (t : I) ω ↦ X (unitInterval.toNNReal t) ω) P := by
  have hB0 : IsBrownianBridgeReal (bridgeFuture X 0) P := hX.isBrownianBridgeReal 0 (by norm_num)
  have h0 : ∀ᵐ ω ∂P, X 0 ω = 0 := hX.zero
  have hae : ∀ t : I, bridgeFuture X 0 t =ᵐ[P] fun ω => X (unitInterval.toNNReal t) ω := by
    intro t
    filter_upwards [h0] with ω hω
    simp [bridgeFuture, hω]
  refine ⟨?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · exact hB0.isGaussianProcess.congr hae
    · intro t
      rw [← integral_congr_ae (hae t)]
      exact hB0.integral_eval t
    · intro s t
      rw [← covariance_congr_ae (hae s) (hae t)]
      exact hB0.covariance_eval s t
  · filter_upwards [hB0.cont, h0] with ω hcont hzero
    convert hcont using 1
    ext t
    simp [bridgeFuture, hzero]

/-- Check of `Complex.HasAnalyticBranches`: it contains the functions that are analytic on an open
set, and the logarithm. -/
theorem hasAnalyticBranches_subtype_and_exp :
    (∀ (D : Set ℂ) (f : ℂ → ℂ), IsOpen D → AnalyticOnNhd ℂ f D →
      Complex.HasAnalyticBranches (fun x : D ↦ (x : ℂ)) (fun x ↦ f x) fun x ↦ deriv f x) ∧
      Complex.HasAnalyticBranches Complex.exp (fun w ↦ w) fun w ↦ (Complex.exp w)⁻¹ := by
  constructor
  · intro D f _ hf x
    exact ⟨f, hf x x.2, Filter.Eventually.of_forall fun _ => ⟨rfl, rfl⟩⟩
  · intro w
    let g : ℂ → ℂ := fun z => w + Complex.log (z * Complex.exp (-w))
    refine ⟨g, ?_, ?_⟩
    · have hmem : Complex.exp w * Complex.exp (-w) ∈ Complex.slitPlane := by
        have h : Complex.exp w * Complex.exp (-w) = 1 := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        rw [h]; exact Complex.one_mem_slitPlane
      have h1 : AnalyticAt ℂ (fun z : ℂ => z * Complex.exp (-w)) (Complex.exp w) :=
        analyticAt_id.mul analyticAt_const
      exact analyticAt_const.add (h1.clog hmem)
    · filter_upwards [Metric.ball_mem_nhds w Real.pi_pos] with y hy
      have hnorm : ‖y - w‖ < Real.pi := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have him_abs : |(y - w).im| < Real.pi := lt_of_le_of_lt (Complex.abs_im_le_norm _) hnorm
      have hcord : -Real.pi < (y - w).im ∧ (y - w).im ≤ Real.pi :=
        ⟨(abs_lt.mp him_abs).1, le_of_lt (abs_lt.mp him_abs).2⟩
      have harg : (y - w).im ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) :=
        ⟨hcord.1, by linarith [hcord.2]⟩
      have hto : toIocMod Real.two_pi_pos (-Real.pi) (y - w).im = (y - w).im :=
        (toIocMod_eq_self Real.two_pi_pos).2 harg
      have hslit : Complex.exp (y - w) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff_arg, Complex.arg_exp, hto]
        exact ⟨ne_of_lt (abs_lt.mp him_abs).2, Complex.exp_ne_zero _⟩
      have hmul : Complex.exp y * Complex.exp (-w) = Complex.exp (y - w) := by
        rw [← Complex.exp_add, sub_eq_add_neg]
      have hlog : Complex.log (Complex.exp (y - w)) = y - w :=
        Complex.log_exp hcord.1 hcord.2
      have hgy : g (Complex.exp y) = y := by
        simp [g, hmul, hlog]
      constructor
      · exact hgy.symm
      · have hderiv_u : HasDerivAt (fun z : ℂ => z * Complex.exp (-w))
            (Complex.exp (-w)) (Complex.exp y) := by
          simpa using (hasDerivAt_id (Complex.exp y)).mul_const (Complex.exp (-w))
        have hderiv_log : HasDerivAt Complex.log (Complex.exp (y - w))⁻¹
            (Complex.exp (y - w)) := Complex.hasDerivAt_log hslit
        have hderiv_log' : HasDerivAt Complex.log (Complex.exp y * Complex.exp (-w))⁻¹
            (Complex.exp y * Complex.exp (-w)) := by
          rw [hmul]
          exact hderiv_log
        have hderiv_comp : HasDerivAt (Complex.log ∘ fun z : ℂ => z * Complex.exp (-w))
            ((Complex.exp y * Complex.exp (-w))⁻¹ * Complex.exp (-w)) (Complex.exp y) :=
          hderiv_log'.comp (Complex.exp y) hderiv_u
        have hderiv_g : HasDerivAt g ((Complex.exp y * Complex.exp (-w))⁻¹ * Complex.exp (-w))
            (Complex.exp y) := by
          have h := hderiv_comp.const_add w
          simpa [g, Function.comp_def] using h
        have hval : (Complex.exp y * Complex.exp (-w))⁻¹ * Complex.exp (-w) = (Complex.exp y)⁻¹ := by
          rw [mul_inv, mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
        rw [hderiv_g.deriv, hval]

end Kallenberg.Internal.BrownianCalculus
