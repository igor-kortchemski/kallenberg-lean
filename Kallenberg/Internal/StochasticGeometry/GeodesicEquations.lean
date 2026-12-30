/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ProcessChecks
public import Kallenberg.Internal.StochasticGeometry.ChartExistence
public import Kallenberg.Internal.StochasticGeometry.ChristoffelForm
public import Kallenberg.Internal.StochasticGeometry.CoordinateFrame
public import Kallenberg.Internal.StochasticGeometry.EndpointExtension
public import Kallenberg.Internal.StochasticGeometry.FrameComponents
public import Kallenberg.Internal.StochasticGeometry.GeodesicFlow
public import Kallenberg.Internal.StochasticGeometry.IntervalChecks
-- opened for the private lemmas `coordDeriv_coordDeriv` and `contMDiffOn_coord`
import all Kallenberg.Internal.StochasticGeometry.ChristoffelForm
-- opened for the private lemma `hasDerivWithinAt_chartPair`
import all Kallenberg.Internal.StochasticGeometry.EndpointExtension
-- opened for the private lemma `bilinearForm_comp_tangentSpaceCast`
import all Kallenberg.Internal.StochasticGeometry.IntervalChecks
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # Auxiliary results: One-sided geodesic equations

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.GeodesicsAndConvexity`.

The equations of geodesics on an interval of any kind, with one-sided derivatives at the endpoints
that belong to it. The scalar equations `(f ∘ γ)'' = ∇f(γ̇, γ̇)` are equivalent to the equations in
local coordinates, in all charts or in one chart near every time. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Derivatives within a set -/

/-- The second derivative within a set at a point of the set depends only on the function near this
point in the set. -/
private lemma derivWithin_derivWithin_congr {u v : ℝ → ℝ} {J : Set ℝ} {t : ℝ} (ht : t ∈ J) (h : u =ᶠ[𝓝[J] t] v) :
    derivWithin (derivWithin u J) J t = derivWithin (derivWithin v J) J t := by
  refine Filter.EventuallyEq.derivWithin_eq_of_mem ?_ ht
  filter_upwards [eventually_eventually_nhdsWithin.2 h, self_mem_nhdsWithin] with s hs hsJ
  exact Filter.EventuallyEq.derivWithin_eq_of_mem hs hsJ

/-- The derivative within a set with at most one point is zero. -/
private lemma derivWithin_of_subsingleton {J : Set ℝ} (hJ : J.Subsingleton) (u : ℝ → ℝ) (t : ℝ) : derivWithin u J t = 0 :=
  derivWithin_zero_of_not_accPt fun h ↦ by
    obtain ⟨s, hs, hst⟩ := (accPt_iff_nhds.1 h) Set.univ univ_mem
    obtain ⟨r, hr, hrs⟩ := (accPt_iff_nhds.1 h) {s}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm hst))
    exact hr.1 (hJ hr.2 hs.2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
/-- The velocity of a curve on a set with at most one point is zero. -/
private lemma curveVelocityWithin_of_subsingleton {γ : ℝ → S} {J : Set ℝ} (hJ : J.Subsingleton) {t : ℝ} (ht : t ∈ J) :
    curveVelocityWithin I γ J t = 0 := by
  have hc : ∀ s ∈ J, γ s = γ t := fun s hs ↦ by rw [hJ hs ht]
  rw [curveVelocityWithin, mfderivWithin_congr_of_mem (f := fun _ ↦ γ t) hc ht, mfderivWithin_const, ContinuousLinearMap.comp_zero]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
/-- The value of a bilinear form at the velocity depends only on the curve on the set of times. -/
private lemma bilinearForm_curveVelocityWithin_congr {γ η : ℝ → S} {J : Set ℝ} (h : Set.EqOn γ η J) {t : ℝ} (ht : t ∈ J)
    (b : ∀ p : S, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ) :
    b (γ t) (curveVelocityWithin I γ J t) (curveVelocityWithin I γ J t) =
      b (η t) (curveVelocityWithin I η J t) (curveVelocityWithin I η J t) := by
  rw [curveVelocityWithin, mfderivWithin_congr_of_mem h ht]
  exact bilinearForm_comp_tangentSpaceCast b (h ht) _ _

/-! ### The equations -/

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A geodesic on an interval of any kind satisfies `(f ∘ γ)'' = ∇f(γ̇, γ̇)` on the interval, for
every smooth function `f`. The derivatives are taken in the interval, so they are one-sided at an
endpoint. -/
theorem GeodesicEquations.scalar_of_isGeodesicOnInterval {D : HessianConnection I S} {γ : ℝ → S} {J : Set ℝ} (hγ : IsGeodesicOnInterval D γ J)
    {t : ℝ} (ht : t ∈ J) (f : C^∞⟮I, S; ℝ⟯) : derivWithin (derivWithin (fun s ↦ f (γ s)) J) J t =
      D.hessian f (γ t) (curveVelocityWithin I γ J t) (curveVelocityWithin I γ J t) := by
  obtain ⟨hJ, K, η, hJK, hη, hγη⟩ := hγ
  rcases J.subsingleton_or_nontrivial with hs | hn
  · rw [derivWithin_of_subsingleton hs, curveVelocityWithin_of_subsingleton hs ht, map_zero]
  have hU := IntervalChecks.uniqueDiffOn hJ hn
  obtain ⟨hc, he⟩ := (GeodesicFlow.openAffine D hη.1 hη.2.1).1 hη
  have hfη : ContDiffOn ℝ ∞ (fun s ↦ f (η s)) K := contMDiffOn_iff_contDiffOn.1 (f.contMDiff.comp_contMDiffOn hc)
  have h1 : Set.EqOn (derivWithin (fun s ↦ f (γ s)) J) (deriv fun s ↦ f (η s)) J := fun s hs ↦ by
    rw [derivWithin_congr (fun r hr ↦ congrArg f (hγη hr)) (congrArg f (hγη hs))]
    exact ((hfη.differentiableOn (by simp)).differentiableAt (hη.1.mem_nhds (hJK hs))).derivWithin (hU s hs)
  have h2 : DifferentiableAt ℝ (deriv fun s ↦ f (η s)) t :=
    ((hfη.deriv_of_isOpen (m := ∞) hη.1 (by simp)).differentiableOn (by simp)).differentiableAt (hη.1.mem_nhds (hJK ht))
  have h3 : curveVelocityWithin I η J t = mfderiv 𝓘(ℝ, ℝ) I η t (1 : ℝ) := by
    rw [curveVelocityWithin, mfderivWithin_eq_mfderiv (hU.uniqueMDiffOn t ht)
      ((hc.contMDiffAt (hη.1.mem_nhds (hJK ht))).mdifferentiableAt (by simp))]
  rw [derivWithin_congr h1 (h1 ht), h2.derivWithin (hU t ht), he t (hJK ht) f,
    bilinearForm_curveVelocityWithin_congr hγη ht fun p ↦ D.hessian f p, h3]

/-- The scalar equations `(f ∘ γ)'' = ∇f(γ̇, γ̇)` on an interval give the equations of geodesics in
any local coordinates, at the times when the curve is in their domain. -/
theorem GeodesicEquations.chart_of_scalar (D : HessianConnection I S) {γ : ℝ → S} {J : Set ℝ} (hJ : J.OrdConnected)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J)
    (he : ∀ t ∈ J, ∀ f : C^∞⟮I, S; ℝ⟯, derivWithin (derivWithin (fun s ↦ f (γ s)) J) J t =
      D.hessian f (γ t) (curveVelocityWithin I γ J t) (curveVelocityWithin I γ J t))
    {n : ℕ} (z : LocalCoordinates I S n) {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D.hessian Γ) {t : ℝ} (ht : t ∈ J)
    (hx : γ t ∈ z.source) (k : Fin n) : derivWithin (derivWithin (fun s ↦ z (γ s) k) J) J t =
      -∑ i, ∑ j, Γ k i j (γ t) * derivWithin (fun s ↦ z (γ s) i) J t * derivWithin (fun s ↦ z (γ s) j) J t := by
  rcases J.subsingleton_or_nontrivial with hs | hn
  · simp [derivWithin_of_subsingleton hs]
  have h := (hasDerivWithinAt_pi.1 (hasDerivWithinAt_chartPair D hJ hn hγ he z hΓ ht hx).snd k).derivWithin (IntervalChecks.uniqueDiffOn hJ hn t ht)
  have hl : z.toOpenPartialHomeomorph.symm (z (γ t)) = γ t := z.toOpenPartialHomeomorph.left_inv hx
  refine h.trans ?_
  change -∑ i, ∑ j, Γ k i j (z.toOpenPartialHomeomorph.symm (z (γ t))) * derivWithin (fun s ↦ z (γ s) i) J t *
    derivWithin (fun s ↦ z (γ s) j) J t = _
  rw [hl]

/-- The equations of geodesics at one time in some local coordinates give `(f ∘ γ)'' = ∇f(γ̇, γ̇)`
at this time, for every smooth function `f`. -/
theorem GeodesicEquations.scalar_of_chart (D : HessianConnection I S) {γ : ℝ → S} {J : Set ℝ} (hJ : J.OrdConnected)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J) {n : ℕ} (z : LocalCoordinates I S n) {Γ : Fin n → Fin n → Fin n → S → ℝ}
    (hΓ : z.IsChristoffelSymbol D.hessian Γ) {t : ℝ} (ht : t ∈ J) (hx : γ t ∈ z.source)
    (he : ∀ k, derivWithin (derivWithin (fun s ↦ z (γ s) k) J) J t =
      -∑ i, ∑ j, Γ k i j (γ t) * derivWithin (fun s ↦ z (γ s) i) J t * derivWithin (fun s ↦ z (γ s) j) J t) (f : C^∞⟮I, S; ℝ⟯) :
    derivWithin (derivWithin (fun s ↦ f (γ s)) J) J t =
      D.hessian f (γ t) (curveVelocityWithin I γ J t) (curveVelocityWithin I γ J t) := by
  rcases J.subsingleton_or_nontrivial with hs | hn
  · rw [derivWithin_of_subsingleton hs, curveVelocityWithin_of_subsingleton hs ht, map_zero]
  let e := z.toOpenPartialHomeomorph
  have hγt : ContinuousWithinAt γ J t := (hγ t ht).continuousWithinAt
  -- smooth functions on `S` that agree with the coordinates near `γ t`
  choose g hg using fun i ↦ exists_contMDiffMap_eventuallyEq I e.open_source (contMDiffOn_coord z i) hx
  have hev : ∀ i, (fun s ↦ g i (γ s)) =ᶠ[𝓝[J] t] fun s ↦ z (γ s) i := fun i ↦ hγt.eventually (hg i)
  let y : ℝ → Fin n → ℝ := fun s i ↦ g i (γ s)
  have hy : ContDiffOn ℝ ∞ y J := contDiffOn_pi.2 fun i ↦ contMDiffOn_iff_contDiffOn.1 ((g i).contMDiff.comp_contMDiffOn hγ)
  have hyt : y t = z (γ t) := funext fun i ↦ (hg i).self_of_nhds
  have hF : ContDiffAt ℝ ∞ (fun u ↦ f (e.symm u)) (y t) := by
    rw [hyt]
    exact (contMDiffOn_iff_contDiffOn.1 (f.contMDiff.comp_contMDiffOn z.contMDiffOn_symm)).contDiffAt (e.open_target.mem_nhds (e.map_source hx))
  have hfy : (fun s ↦ f (γ s)) =ᶠ[𝓝[J] t] fun s ↦ f (e.symm (y s)) := by
    filter_upwards [eventually_all.2 hev, hγt.eventually_mem (e.open_source.mem_nhds hx)] with s hs hsx
    have h1 : y s = e (γ s) := funext hs
    rw [h1, e.left_inv hsx]
  -- the components of the velocity
  have hvel : ∀ i, mvfderiv I (fun p ↦ z p i) (γ t) (curveVelocityWithin I γ J t) = derivWithin (fun s ↦ z (γ s) i) J t := fun i ↦ by
    have h0 := congrArg (fun L : TangentSpace I (γ t) →L[ℝ] ℝ ↦ L (curveVelocityWithin I γ J t)) (mvfderiv_congr_of_eventuallyEq (I := I) (hg i))
    exact h0.symm.trans ((mvfderiv_curveVelocityWithin hJ hγ ht (g i)).trans ((hev i).derivWithin_eq_of_mem ht))
  have hd1 : ∀ i, derivWithin (fun s ↦ y s i) J t = derivWithin (fun s ↦ z (γ s) i) J t := fun i ↦ (hev i).derivWithin_eq_of_mem ht
  have hd2 : ∀ k, derivWithin (derivWithin (fun s ↦ y s k) J) J t =
      -∑ i, ∑ j, Γ k i j (γ t) * derivWithin (fun s ↦ z (γ s) i) J t * derivWithin (fun s ↦ z (γ s) j) J t := fun k ↦
    (derivWithin_derivWithin_congr ht (hev k)).trans (he k)
  have hcd : ∀ k, z.coordDeriv k f (γ t) = partialDeriv k (fun u ↦ f (e.symm u)) (z (γ t)) := fun _ ↦ rfl
  rw [derivWithin_derivWithin_congr ht hfy, IntervalChecks.chain (H := fun u ↦ f (e.symm u)) hJ hn hy ht hF]
  refine Eq.trans ?_ ((eq_sum_apply_coordVector z hx (D.hessian f (γ t)) _ _).trans
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hvel i, hvel j, hΓ.apply_coordVector f _ hx, coordDeriv_coordDeriv z hx])).symm
  simp only [hcd, hd2, hd1, hyt, sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [neg_add_eq_sub]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- [kallenberg2021], Lemma 35.9: let `γ : J → S` be a smooth curve on an interval `J`, which may
contain its endpoints. These conditions are equivalent: `γ` is a geodesic on `J`; (i)
`(f ∘ γ)'' = ∇f(γ̇, γ̇)` on `J`, for every smooth function `f` on `S`; (ii) in all local
coordinates, `γ̈^k = -∑_{i,j} Γ^k_{ij}(γ) γ̇^i γ̇^j` for every `k`, at the times when `γ` is in
their domain; (ii') at every time of `J`, the equations of (ii) hold in some local coordinates
defined near `γ_t`. The derivatives are taken in `J`, so they are one-sided at an endpoint. In (ii)
the indices `i` and `j` are summed, and only `k` is free. -/
theorem isGeodesicOnInterval_tfae [BoundarylessManifold I S] (D : HessianConnection I S) {γ : ℝ → S} {J : Set ℝ} (hJ : J.OrdConnected)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J) :
    List.TFAE [
      IsGeodesicOnInterval D γ J,
      ∀ t ∈ J, ∀ f : C^∞⟮I, S; ℝ⟯, derivWithin (derivWithin (fun s ↦ f (γ s)) J) J t =
        D.hessian f (γ t) (curveVelocityWithin I γ J t) (curveVelocityWithin I γ J t),
      ∀ (n : ℕ) (z : LocalCoordinates I S n) (Γ : Fin n → Fin n → Fin n → S → ℝ), z.IsChristoffelSymbol D.hessian Γ → ∀ t ∈ J, γ t ∈ z.source →
        ∀ k, derivWithin (derivWithin (fun s ↦ z (γ s) k) J) J t =
          -∑ i, ∑ j, Γ k i j (γ t) * derivWithin (fun s ↦ z (γ s) i) J t * derivWithin (fun s ↦ z (γ s) j) J t,
      ∀ t ∈ J, ∃ (n : ℕ) (z : LocalCoordinates I S n) (Γ : Fin n → Fin n → Fin n → S → ℝ), z.IsChristoffelSymbol D.hessian Γ ∧ γ t ∈ z.source ∧
        ∀ k, derivWithin (derivWithin (fun s ↦ z (γ s) k) J) J t =
          -∑ i, ∑ j, Γ k i j (γ t) * derivWithin (fun s ↦ z (γ s) i) J t * derivWithin (fun s ↦ z (γ s) j) J t] := by
  tfae_have 1 → 2 := fun h _ ht f ↦ GeodesicEquations.scalar_of_isGeodesicOnInterval h ht f
  tfae_have 2 → 1 := fun h ↦ EndpointExtension.extend D hJ hγ h
  tfae_have 2 → 3 := fun h _ z _ hΓ _ ht hx k ↦ GeodesicEquations.chart_of_scalar D hJ hγ h z hΓ ht hx k
  tfae_have 3 → 4 := fun h t ht ↦ by
    obtain ⟨z, hx⟩ := (exists_localCoordinates_mem_source (I := I) (γ t)).1
    obtain ⟨Γ, hΓ⟩ := HessianConnection_exists_isChristoffelSymbol D z
    exact ⟨_, z, Γ, hΓ, hx, h _ z Γ hΓ t ht hx⟩
  tfae_have 4 → 2 := fun h t ht f ↦ by
    obtain ⟨_, z, _, hΓ, hx, he⟩ := h t ht
    exact GeodesicEquations.scalar_of_chart D hJ hγ z hΓ ht hx he f
  tfae_finish

end Kallenberg.Internal.StochasticGeometry
