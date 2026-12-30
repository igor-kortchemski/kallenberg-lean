/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Auxiliary results: Variation under the integral

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricGeodesics`: the
energy of a smooth family of curves on a compact interval is differentiable, and the derivative is
computed under the integral. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.EnergyDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {ρ : SmoothRiemannianMetric I S} {a b : ℝ} {h : ℝ → ℝ → S}

/-- The energy density `½ ‖∂_t h(s, t)‖²` of a family of curves `h s`, for the metric `ρ`. The
derivative in `t` is two-sided. -/
noncomputable def density (ρ : SmoothRiemannianMetric I S) (h : ℝ → ℝ → S) (s t : ℝ) : ℝ :=
  let v := mfderiv 𝓘(ℝ, ℝ) I (h s) t (1 : ℝ)
  ρ.inner (h s t) v v / 2

/-- The order `2` is below `∞`. -/
private lemma two_le_infty : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

/-- The energy density is nonnegative. -/
private lemma density_nonneg (ρ : SmoothRiemannianMetric I S) (h : ℝ → ℝ → S) (s t : ℝ) : 0 ≤ density ρ h s t := by
  have key : ∀ v : TangentSpace I (h s t), 0 ≤ ρ.inner (h s t) v v := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · exact (ρ.pos _ v hv).le
  exact div_nonneg (key _) zero_le_two

omit [IsManifold I ∞ S] in
/-- The velocity of the curves of a `C²` family is a `C¹` section along the family. -/
private lemma contMDiffAt_velocity [IsManifold I 2 S] {p₀ : ℝ × ℝ}
    (hh : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun p : ℝ × ℝ ↦ h p.1 p.2) p₀) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 1
      (fun p : ℝ × ℝ ↦ Bundle.TotalSpace.mk' E (E := (TangentSpace I : S → Type _)) (h p.1 p.2)
        (mfderiv 𝓘(ℝ, ℝ) I (h p.1) p.2 (1 : ℝ))) p₀ := by
  have : IsManifold I 1 S := IsManifold.of_le (n := 2) (by norm_num)
  have hsec : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent 1
      (fun p : ℝ × ℝ ↦ (⟨p, ((0, 1) : ℝ × ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) p₀ :=
    contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const
  have htan : ContMDiffAt 𝓘(ℝ, ℝ × ℝ).tangent I.tangent 1
      (tangentMap 𝓘(ℝ, ℝ × ℝ) I (fun p : ℝ × ℝ ↦ h p.1 p.2))
      (⟨p₀, ((0, 1) : ℝ × ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
    ContMDiffAt.contMDiffAt_tangentMap (n := 2) hh (by norm_num)
  refine (htan.comp p₀ hsec).congr_of_eventuallyEq ?_
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hh] with p hp
  have hj : HasFDerivAt (fun t : ℝ ↦ (p.1, t)) (ContinuousLinearMap.inr ℝ ℝ ℝ) p.2 := hasFDerivAt_prodMk_right p.1 p.2
  have hcomp := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I) p.2
    (g := fun p : ℝ × ℝ ↦ h p.1 p.2) (f := fun t : ℝ ↦ (p.1, t)) (hp.mdifferentiableAt (by simp))
    hj.differentiableAt.mdifferentiableAt (1 : ℝ)
  rw [mfderiv_eq_fderiv, hj.fderiv] at hcomp
  have hone : (ContinuousLinearMap.inr ℝ ℝ ℝ) (1 : ℝ) = ((0, 1) : ℝ × ℝ) := rfl
  erw [hone] at hcomp
  exact congrArg (Bundle.TotalSpace.mk' E (E := (TangentSpace I : S → Type _)) (h p.1 p.2)) hcomp

/-- The energy density of a family of curves is `C¹` at every point where the family is `C²`. -/
theorem contDiffAt_density (ρ : SmoothRiemannianMetric I S) {p₀ : ℝ × ℝ}
    (hh : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun p : ℝ × ℝ ↦ h p.1 p.2) p₀) :
    ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ density ρ h p.1 p.2) p₀ := by
  have : IsManifold I 2 S := IsManifold.of_le (n := ∞) two_le_infty
  have hv := contMDiffAt_velocity hh
  have hρ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × ℝ ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (h p.1 p.2) (ρ.inner (h p.1 p.2))) p₀ :=
    ((ρ.contMDiff.of_le (by exact_mod_cast le_top)).contMDiffAt).comp p₀ (hh.of_le (by norm_num))
  have happ := ContMDiffAt.clm_bundle_apply₂ (E₁ := (TangentSpace I : S → Type _)) (E₂ := (TangentSpace I : S → Type _))
    (E₃ := Bundle.Trivial S ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ) hρ hv hv
  have hsnd := (Bundle.contMDiffAt_totalSpace.1 happ).2
  have hreal : ContDiffAt ℝ 1 (fun p : ℝ × ℝ ↦ ρ.inner (h p.1 p.2) (mfderiv 𝓘(ℝ, ℝ) I (h p.1) p.2 (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) I (h p.1) p.2 (1 : ℝ))) p₀ := hsnd.contDiffAt
  exact hreal.div_const 2

/-- The energy of a curve of the family is the integral of the density, if the density is measurable
on the interval. -/
theorem toReal_curveEnergy (ρ : SmoothRiemannianMetric I S) (h : ℝ → ℝ → S) (s : ℝ)
    (hm : AEStronglyMeasurable (density ρ h s) (volume.restrict (Set.Icc a b))) :
    (curveEnergy ρ (h s) (Set.Icc a b)).toReal = ∫ t in Set.Icc a b, density ρ h s t := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t ↦ density_nonneg ρ h s t) hm, curveEnergy,
    ← restrict_Ioo_eq_restrict_Icc]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hvel : curveVelocityWithin I (h s) (Set.Icc a b) t = mfderiv 𝓘(ℝ, ℝ) I (h s) t (1 : ℝ) := by
    rw [curveVelocityWithin, mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  have hnn := density_nonneg ρ h s t
  simp only [density] at hnn ⊢
  rw [curveSpeed, hvel, Real.sq_sqrt (by linarith)]

/-- **Variation under the integral.** For a family of curves `h s`, smooth in `(s, t)` near
`{0} × [a, b]`, the energy on `[a, b]` is differentiable at `s = 0`, and its derivative is the
integral of the derivative of the density, which is continuous on `[a, b]`. -/
theorem differentiate (ρ : SmoothRiemannianMetric I S) (hab : a ≤ b)
    (hh : ∀ t ∈ Set.Icc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ ↦ h p.1 p.2) (0, t)) :
    let L := fun t ↦ deriv (fun s ↦ density ρ h s t) 0
    ContinuousOn L (Set.Icc a b) ∧
      HasDerivAt (fun s ↦ (curveEnergy ρ (h s) (Set.Icc a b)).toReal) (∫ t in a..b, L t) 0 := by
  intro L
  have : IsManifold I 2 S := IsManifold.of_le (n := ∞) two_le_infty
  set D : ℝ × ℝ → ℝ := fun p ↦ density ρ h p.1 p.2 with hD
  set U : Set (ℝ × ℝ) := {p | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun p : ℝ × ℝ ↦ h p.1 p.2) p} with hU
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun p hp ↦ (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hp
  have hDU : ContDiffOn ℝ 1 D U := fun p hp ↦ (contDiffAt_density ρ hp).contDiffWithinAt
  -- the partial derivative in `s`
  set G : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ D p (1, 0) with hG
  have hGc : ContinuousOn G U := (hDU.continuousOn_fderiv_of_isOpen hUo le_rfl).clm_apply continuousOn_const
  have hGd : ∀ s t, (s, t) ∈ U → HasDerivAt (fun s ↦ density ρ h s t) (G (s, t)) s := by
    intro s t hst
    have h1 : HasFDerivAt D (fderiv ℝ D (s, t)) (s, t) :=
      ((contDiffAt_density ρ hst).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun s : ℝ ↦ (s, t)) (ContinuousLinearMap.inl ℝ ℝ ℝ) s := hasFDerivAt_prodMk_left s t
    exact (h1.comp s h2).hasDerivAt
  -- a strip of constant width
  have hsub : ({0} : Set ℝ) ×ˢ Set.Icc a b ⊆ U := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    obtain rfl : s = 0 := hs
    exact (hh t ht).of_le two_le_infty
  obtain ⟨u, v, huo, -, hu, hv, huv⟩ := generalized_tube_lemma isCompact_singleton isCompact_Icc hUo hsub
  obtain ⟨ε, hε, hεu⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (huo.mem_nhds (hu rfl))
  have hK : Metric.closedBall (0 : ℝ) ε ×ˢ Set.Icc a b ⊆ U := (Set.prod_mono hεu hv).trans huv
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ) ε).prod isCompact_Icc).exists_bound_of_continuousOn (hGc.mono hK)
  have h0 : (0 : ℝ) ∈ Metric.closedBall (0 : ℝ) ε := Metric.mem_closedBall_self hε.le
  have hslice : ∀ s ∈ Metric.closedBall (0 : ℝ) ε, ∀ F : ℝ × ℝ → ℝ, ContinuousOn F U →
      ContinuousOn (fun t ↦ F (s, t)) (Set.Icc a b) := fun s hs F hF ↦
    hF.comp (Continuous.prodMk_right s).continuousOn fun t ht ↦ hK ⟨hs, ht⟩
  have hDs : ∀ s ∈ Metric.closedBall (0 : ℝ) ε, ContinuousOn (density ρ h s) (Set.Icc a b) := fun s hs ↦
    hslice s hs D hDU.continuousOn
  have hLG : Set.EqOn L (fun t ↦ G (0, t)) (Set.Icc a b) := fun t ht ↦ (hGd 0 t (hK ⟨h0, ht⟩)).deriv
  refine ⟨(hslice 0 h0 G hGc).congr hLG, ?_⟩
  have hball : Metric.closedBall (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds 0 hε
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Icc a b))
    (F := density ρ h) (F' := fun s t ↦ G (s, t)) (bound := fun _ ↦ C) hball
    (by filter_upwards [hball] with s hs using (hDs s hs).aestronglyMeasurable measurableSet_Icc)
    ((hDs 0 h0).integrableOn_compact isCompact_Icc)
    ((hslice 0 h0 G hGc).aestronglyMeasurable measurableSet_Icc)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht s hs using hC (s, t) ⟨hs, ht⟩)
    (integrable_const C)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht s hs using hGd s t (hK ⟨hs, ht⟩))).2
  have hint : ∫ t in a..b, L t = ∫ t in Set.Icc a b, G (0, t) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_congr_fun measurableSet_Icc hLG
  rw [hint]
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [hball] with s hs
  exact toReal_curveEnergy ρ h s ((hDs s hs).aestronglyMeasurable measurableSet_Icc)

end Kallenberg.Internal.StochasticGeometry.EnergyDerivative
