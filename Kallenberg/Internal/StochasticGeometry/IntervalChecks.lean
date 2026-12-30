/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.ItoAlgebra
public import Kallenberg.Internal.StochasticGeometry.StraightLines
public import Kallenberg.StochasticGeometry.ProcessChecks
-- opened for the private lemma `fderiv_fderiv_apply_eq_sum`
import all Kallenberg.Internal.StochasticCalculus.ItoAlgebra
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Auxiliary results: Intervals and one-sided velocities

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.GeodesicsAndConvexity`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Derivatives within an interval -/

/-- An interval of the real line with at least two points has unique derivatives, also at its
endpoints. -/
theorem IntervalChecks.uniqueDiffOn {J : Set ℝ} (hJ : J.OrdConnected) (hJ' : J.Nontrivial) : UniqueDiffOn ℝ J := by
  obtain ⟨a, ha, b, hb, hab⟩ := hJ'.exists_lt
  refine uniqueDiffOn_convex hJ.convex ?_
  exact (Set.nonempty_Ioo.2 hab).mono (interior_maximal (Set.Ioo_subset_Icc_self.trans (hJ.out ha hb)) isOpen_Ioo)

/-- The derivative of a component within a set is the component of the derivative. -/
private lemma derivWithin_component {n : ℕ} {y : ℝ → Fin n → ℝ} {J : Set ℝ} {t : ℝ}
    (hy : DifferentiableWithinAt ℝ y J t) (i : Fin n) :
    derivWithin (fun s ↦ y s i) J t = derivWithin y J t i := by
  have h : ∀ j, DifferentiableWithinAt ℝ (fun s ↦ y s j) J t :=
    fun j ↦ (hasDerivWithinAt_pi.1 hy.hasDerivWithinAt j).differentiableWithinAt
  simpa using congrFun (derivWithin_pi h).symm i

/-- The first derivative of `H ∘ y` within an interval, for a curve `y` in `ℝ^n`, in coordinates. At
an endpoint it is one-sided. -/
theorem IntervalChecks.chain_first {n : ℕ} {y : ℝ → Fin n → ℝ} {H : (Fin n → ℝ) → ℝ} {J : Set ℝ} (hJ : J.OrdConnected) (hJ' : J.Nontrivial)
    {t : ℝ} (ht : t ∈ J) (hy : DifferentiableWithinAt ℝ y J t) (hH : DifferentiableAt ℝ H (y t)) :
    derivWithin (fun s ↦ H (y s)) J t = ∑ i, partialDeriv i H (y t) * derivWithin (fun s ↦ y s i) J t := by
  have hU := IntervalChecks.uniqueDiffOn hJ hJ' t ht
  have h1 : HasDerivWithinAt (fun s ↦ H (y s)) (fderiv ℝ H (y t) (derivWithin y J t)) J t :=
    hH.hasFDerivAt.comp_hasDerivWithinAt t hy.hasDerivWithinAt
  rw [h1.derivWithin hU, Internal.StochasticCalculus.fderiv_eq_sum_partialDeriv]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [derivWithin_component hy i, mul_comm]

/-- The second derivative of `H ∘ y` within an interval, for a smooth curve `y` in `ℝ^n` and a
function `H` that is smooth near `y t`, in coordinates:
`(H ∘ y)'' = ∑ H_i y_i'' + ∑ H_{ij} y_i' y_j'`. At an endpoint the derivatives are one-sided. -/
theorem IntervalChecks.chain {n : ℕ} {y : ℝ → Fin n → ℝ} {H : (Fin n → ℝ) → ℝ} {J : Set ℝ} (hJ : J.OrdConnected) (hJ' : J.Nontrivial)
    (hy : ContDiffOn ℝ ∞ y J) {t : ℝ} (ht : t ∈ J) (hH : ContDiffAt ℝ ∞ H (y t)) :
    derivWithin (derivWithin (fun s ↦ H (y s)) J) J t =
      ∑ i, partialDeriv i H (y t) * derivWithin (derivWithin (fun s ↦ y s i) J) J t +
        ∑ i, ∑ j, partialDeriv i (partialDeriv j H) (y t) * derivWithin (fun s ↦ y s i) J t * derivWithin (fun s ↦ y s j) J t := by
  have hU := IntervalChecks.uniqueDiffOn hJ hJ'
  have hyd : DifferentiableOn ℝ y J := hy.differentiableOn (by simp)
  have hv : DifferentiableOn ℝ (derivWithin y J) J := (hy.derivWithin (m := ∞) hU (by simp)).differentiableOn (by simp)
  have hH2 : ContDiffAt ℝ 2 H (y t) := hH.of_le (by simp)
  have hdH : DifferentiableAt ℝ (fderiv ℝ H) (y t) := (hH.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hev : ∀ᶠ s in 𝓝[J] t, DifferentiableAt ℝ H (y s) :=
    (hyd t ht).continuousWithinAt.eventually ((hH2.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp))
  have heq : derivWithin (fun s ↦ H (y s)) J =ᶠ[𝓝[J] t] fun s ↦ fderiv ℝ H (y s) (derivWithin y J s) := by
    filter_upwards [hev, self_mem_nhdsWithin] with s hs hsJ
    exact (hs.hasFDerivAt.comp_hasDerivWithinAt s (hyd s hsJ).hasDerivWithinAt).derivWithin (hU s hsJ)
  have h1 : HasDerivWithinAt (fun s ↦ fderiv ℝ H (y s)) (fderiv ℝ (fderiv ℝ H) (y t) (derivWithin y J t)) J t :=
    hdH.hasFDerivAt.comp_hasDerivWithinAt t (hyd t ht).hasDerivWithinAt
  have h2 := h1.clm_apply (hv t ht).hasDerivWithinAt
  have hc : ∀ i, derivWithin (derivWithin (fun s ↦ y s i) J) J t = derivWithin (derivWithin y J) J t i := fun i ↦ by
    rw [derivWithin_congr (fun s hs ↦ derivWithin_component (hyd s hs) i) (derivWithin_component (hyd t ht) i)]
    exact derivWithin_component (hv t ht) i
  rw [heq.derivWithin_eq (heq.self_of_nhdsWithin ht), h2.derivWithin (hU t ht), Internal.StochasticCalculus.fderiv_fderiv_apply_eq_sum hdH,
    Internal.StochasticCalculus.fderiv_eq_sum_partialDeriv, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc i, mul_comm]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [derivWithin_component (hyd t ht) i, derivWithin_component (hyd t ht) j]
    ring

/-! ### Affine maps on smaller open sets -/

section Restriction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']

/-- Moving the base point of a bilinear form along an equality. -/
private lemma bilinearForm_comp_tangentSpaceCast (b : ∀ y : S', TangentSpace I' y →L[ℝ] TangentSpace I' y →L[ℝ] ℝ) {p q : S'} (h : p = q)
    (u v : TangentSpace I' q) : b p (tangentSpaceCast I' q p u) (tangentSpaceCast I' q p v) = b q u v := by
  subst h
  rfl

/-- The pull-back of a bilinear form at a point depends only on the map near this point. -/
theorem IntervalChecks.pullbackBilinearForm_congr {φ ψ : S → S'} {x : S} (h : ψ =ᶠ[𝓝 x] φ)
    (b : ∀ y : S', TangentSpace I' y →L[ℝ] TangentSpace I' y →L[ℝ] ℝ) :
    pullbackBilinearForm I I' ψ b x = pullbackBilinearForm I I' φ b x := by
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  change b (ψ x) (mfderiv I I' ψ x u) (mfderiv I I' ψ x v) = b (φ x) (mfderiv I I' φ x u) (mfderiv I I' φ x v)
  rw [h.mfderiv_eq]
  exact bilinearForm_comp_tangentSpaceCast b h.eq_of_nhds _ _

/-- A map that agrees on an open set with an affine map is affine on this open set. -/
theorem IntervalChecks.isAffineMapOn_congr [IsManifold I ∞ S] [IsManifold I' ∞ S'] {D : HessianConnection I S} {D' : HessianConnection I' S'}
    {φ ψ : S → S'} {U V : Set S} (hφ : IsAffineMapOn D D' φ U) (hV : IsOpen V) (hVU : V ⊆ U) (h : Set.EqOn ψ φ V) :
    IsAffineMapOn D D' ψ V := by
  refine ⟨(hφ.1.mono hVU).congr h, fun f g x hx hg ↦ ?_⟩
  have hev : ψ =ᶠ[𝓝 x] φ := h.eventuallyEq_of_mem (hV.mem_nhds hx)
  rw [IntervalChecks.pullbackBilinearForm_congr hev]
  refine hφ.2 f g x (hVU hx) ?_
  filter_upwards [hg, hev] with y h1 h2
  rw [h1, h2]

end Restriction

/-! ### Geodesics on intervals and one-sided velocities -/

section Geodesics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- Check of `IsGeodesicOnInterval`: on an open interval it is `IsGeodesicOn`. -/
theorem isGeodesicOnInterval_iff_isGeodesicOn (D : HessianConnection I S) (γ : ℝ → S) {J : Set ℝ} (hJ : IsOpen J) :
    IsGeodesicOnInterval D γ J ↔ IsGeodesicOn D γ J := by
  constructor
  · rintro ⟨hJ', K, η, hJK, hη, hγη⟩
    exact ⟨hJ, hJ', IntervalChecks.isAffineMapOn_congr hη.2.2 hJ hJK hγη⟩
  · intro h
    exact ⟨h.2.1, J, γ, subset_rfl, h, fun _ _ ↦ rfl⟩

/-- Check of `IsGeodesicOnInterval`: for the flat connection the geodesics on any interval are the
uniform motions on straight lines. -/
theorem isGeodesicOnInterval_flatConnection_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {J : Set ℝ} (hJ : J.OrdConnected) (γ : ℝ → F) :
    IsGeodesicOnInterval (flatConnection F) γ J ↔ ∃ a c : F, ∀ t ∈ J, γ t = a + t • c := by
  constructor
  · rintro ⟨-, K, η, hJK, hη, hγη⟩
    obtain ⟨a, c, h⟩ := (isGeodesicOn_flatConnection_iff hη.1 hη.2.1 η).1 hη
    exact ⟨a, c, fun t ht ↦ (hγη ht).trans (h t (hJK ht))⟩
  · rintro ⟨a, c, h⟩
    exact ⟨hJ, Set.univ, fun t ↦ a + t • c, Set.subset_univ J,
      (isGeodesicOn_flatConnection_iff isOpen_univ Set.ordConnected_univ _).2 ⟨a, c, fun _ _ ↦ rfl⟩, h⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
/-- Check of `curveVelocityWithin`: `df(γ̇_t)` is the derivative of `f ∘ γ` at `t`, one-sided at an
endpoint of the interval. -/
theorem mvfderiv_curveVelocityWithin {γ : ℝ → S} {J : Set ℝ} (hJ : J.OrdConnected) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J) {t : ℝ} (ht : t ∈ J)
    (f : C^∞⟮I, S; ℝ⟯) : mvfderiv I f (γ t) (curveVelocityWithin I γ J t) = derivWithin (fun s ↦ f (γ s)) J t := by
  rcases J.subsingleton_or_nontrivial with hs | hn
  · have hc : ∀ s ∈ J, γ s = γ t := fun s hs' ↦ by rw [hs hs' ht]
    have h1 : curveVelocityWithin I γ J t = 0 := by
      rw [curveVelocityWithin, mfderivWithin_congr_of_mem (f := fun _ ↦ γ t) hc ht, mfderivWithin_const,
        ContinuousLinearMap.comp_zero]
      rfl
    have h2 : derivWithin (fun s ↦ f (γ s)) J t = derivWithin (fun _ ↦ f (γ t)) J t :=
      derivWithin_congr (fun s hs' ↦ by simp only [hc s hs']) rfl
    rw [h1, map_zero, h2]
    simp
  · have hU := IntervalChecks.uniqueDiffOn hJ hn
    have h := mvfderiv_comp_mfderivWithin t (f.contMDiff.mdifferentiable (by simp) (γ t)) (hγ.mdifferentiableOn (by simp) t ht)
      (hU.uniqueMDiffOn t ht)
    rw [mvfderivWithin_eq_fderivWithin] at h
    exact (DFunLike.congr_fun h (1 : ℝ)).symm

end Geodesics

end Kallenberg.Internal.StochasticGeometry
