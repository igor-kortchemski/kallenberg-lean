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
public import Kallenberg.Internal.StochasticGeometry.FrameComponents
public import Kallenberg.Internal.StochasticGeometry.GeodesicFlow
public import Kallenberg.Internal.StochasticGeometry.IntervalChecks
-- opened for the private lemma `contMDiffOn_coord`
import all Kallenberg.Internal.StochasticGeometry.ChristoffelForm
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique

/-! # Auxiliary results: Extension across included endpoints

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.GeodesicsAndConvexity`.

A smooth curve on an interval `J` of any kind that satisfies the scalar equations of geodesics,
one-sided at the endpoints in `J`, is the restriction of a geodesic on an open interval. Near every
time of `J` the curve agrees on `J` with a geodesic on an open interval, by uniqueness for the
differential equation in a chart. The geodesics at the endpoints then extend the curve. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-! ### The equation in a chart, with one-sided derivatives at the endpoints -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The pair (position, velocity) of a curve in local coordinates, with derivatives within the
interval. -/
private noncomputable def chartPair {n : ℕ} (z : LocalCoordinates I S n) (γ : ℝ → S) (J : Set ℝ) (r : ℝ) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (z (γ r), fun i ↦ derivWithin (fun q ↦ z (γ q) i) J r)

/-- The scalar equations of geodesics give the differential equation in a chart, at every time of
the interval. -/
private lemma hasDerivWithinAt_chartPair [T2Space S] (D : HessianConnection I S) {γ : ℝ → S} {J : Set ℝ} (hj : J.OrdConnected) (hn : J.Nontrivial)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J)
    (he : ∀ t ∈ J, ∀ f : C^∞⟮I, S; ℝ⟯, derivWithin (derivWithin (fun s ↦ f (γ s)) J) J t =
      D.hessian f (γ t) (curveVelocityWithin I γ J t) (curveVelocityWithin I γ J t))
    {n : ℕ} (z : LocalCoordinates I S n) {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D.hessian Γ) {s : ℝ} (hs : s ∈ J)
    (hx : γ s ∈ z.source) : HasDerivWithinAt (chartPair z γ J) (GeodesicFlow.field z Γ (chartPair z γ J s)) J s := by
  have hU := IntervalChecks.uniqueDiffOn hj hn
  have hγ : ContinuousWithinAt γ J s := (hc s hs).continuousWithinAt
  choose g hg using fun i ↦ exists_contMDiffMap_eventuallyEq I z.toOpenPartialHomeomorph.open_source (contMDiffOn_coord z i) hx
  have hev : ∀ i, (fun q ↦ g i (γ q)) =ᶠ[𝓝[J] s] fun q ↦ z (γ q) i := fun i ↦ hγ.eventually (hg i)
  have hev' : ∀ i, derivWithin (fun q ↦ g i (γ q)) J =ᶠ[𝓝[J] s] derivWithin (fun q ↦ z (γ q) i) J := fun i ↦ by
    filter_upwards [eventually_eventually_nhdsWithin.2 (hev i), self_mem_nhdsWithin] with q hq hqJ
    exact Filter.EventuallyEq.derivWithin_eq_of_mem hq hqJ
  have hsm : ∀ i, ContDiffOn ℝ ∞ (fun q ↦ g i (γ q)) J := fun i ↦
    contMDiffOn_iff_contDiffOn.1 ((g i).contMDiff.comp_contMDiffOn hc)
  have hvel : ∀ i, mvfderiv I (fun p ↦ z p i) (γ s) (curveVelocityWithin I γ J s) = derivWithin (fun q ↦ z (γ q) i) J s := fun i ↦ by
    have hg' : (g i : S → ℝ) =ᶠ[𝓝 (γ s)] fun p ↦ z p i := hg i
    have h0 : mvfderiv I (g i) (γ s) (curveVelocityWithin I γ J s) = mvfderiv I (fun p ↦ z p i) (γ s) (curveVelocityWithin I γ J s) := by
      rw [mvfderiv, mvfderiv, hg'.mfderiv_eq]
      rfl
    rw [← h0, mvfderiv_curveVelocityWithin hj hc hs, (hev i).derivWithin_eq_of_mem hs]
  have h1 : ∀ i, HasDerivWithinAt (fun q ↦ z (γ q) i) (derivWithin (fun q ↦ z (γ q) i) J s) J s := fun i ↦ by
    rw [← (hev i).derivWithin_eq_of_mem hs]
    exact ((hsm i).differentiableOn (by simp) s hs).hasDerivWithinAt.congr_of_eventuallyEq_of_mem (hev i).symm hs
  have h2 : ∀ k, HasDerivWithinAt (derivWithin (fun q ↦ z (γ q) k) J) (-∑ i, ∑ j, Γ k i j (z.toOpenPartialHomeomorph.symm (z (γ s))) *
      derivWithin (fun q ↦ z (γ q) i) J s * derivWithin (fun q ↦ z (γ q) j) J s) J s := fun k ↦ by
    have hd := ((((hsm k).derivWithin (m := ∞) hU (by simp)).differentiableOn (by simp)) s hs).hasDerivWithinAt
    have hval : derivWithin (derivWithin (fun q ↦ g k (γ q)) J) J s = -∑ i, ∑ j, Γ k i j (z.toOpenPartialHomeomorph.symm (z (γ s))) *
        derivWithin (fun q ↦ z (γ q) i) J s * derivWithin (fun q ↦ z (γ q) j) J s := by
      rw [he s hs (g k), eq_sum_apply_coordVector z hx, z.toOpenPartialHomeomorph.left_inv hx, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hvel i, hvel j, (LocalCoordinates_IsChristoffelSymbol_eq_neg_hessian hΓ hx k).2 (g k) (hg k) i j]
      ring
    rw [hval] at hd
    exact hd.congr_of_eventuallyEq_of_mem (hev' k).symm hs
  exact (hasDerivWithinAt_pi.2 h1).prodMk (hasDerivWithinAt_pi.2 h2)

/-! ### Local agreement with a geodesic -/

/-- Near every time of the interval, endpoints included, the curve agrees on the interval with a
geodesic on an open interval. -/
private lemma exists_isGeodesicOn_eqOn [BoundarylessManifold I S] [T2Space S] (D : HessianConnection I S) {γ : ℝ → S} {J : Set ℝ}
    (hj : J.OrdConnected) (hc : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J)
    (he : ∀ t ∈ J, ∀ f : C^∞⟮I, S; ℝ⟯, derivWithin (derivWithin (fun s ↦ f (γ s)) J) J t =
      D.hessian f (γ t) (curveVelocityWithin I γ J t) (curveVelocityWithin I γ J t)) {t : ℝ} (ht : t ∈ J) :
    ∃ ε > (0 : ℝ), ∃ η : ℝ → S, IsGeodesicOn D η (Set.Ioo (t - ε) (t + ε)) ∧ Set.EqOn γ η (J ∩ Set.Ioo (t - ε) (t + ε)) := by
  obtain ⟨z, hx⟩ := (exists_localCoordinates_mem_source (I := I) (γ t)).1
  obtain ⟨Γ, hΓ⟩ := HessianConnection_exists_isChristoffelSymbol D z
  have hy₀ : z (γ t) ∈ z.toOpenPartialHomeomorph.target := z.toOpenPartialHomeomorph.map_source hx
  obtain ⟨ε, hε, w, hw₀, -, hw, hgeo⟩ := GeodesicFlow.solve D z hΓ t hy₀ (chartPair z γ J t).2
  have hwt : w t = chartPair z γ J t := hw₀
  have htε : t ∈ Set.Ioo (t - ε) (t + ε) := ⟨by linarith, by linarith⟩
  have hηt : γ t = z.toOpenPartialHomeomorph.symm (w t).1 := by
    rw [hwt]
    exact (z.toOpenPartialHomeomorph.left_inv hx).symm
  rcases J.subsingleton_or_nontrivial with hsub | hn
  · refine ⟨ε, hε, _, hgeo, fun s hs ↦ ?_⟩
    rw [hsub hs.1 ht]
    exact hηt
  -- a neighbourhood on which the vector field is Lipschitz
  have hF : ContDiffAt ℝ 1 (GeodesicFlow.field z Γ) (chartPair z γ J t) :=
    ((GeodesicFlow.contDiffOn_field hΓ).contDiffAt
      ((z.toOpenPartialHomeomorph.open_target.prod isOpen_univ).mem_nhds ⟨hy₀, Set.mem_univ _⟩)).of_le (by simp)
  obtain ⟨K, N, hN, hLip⟩ := hF.exists_lipschitzOnWith
  have hu : ∀ᶠ r in 𝓝[J] t, chartPair z γ J r ∈ N ∧ γ r ∈ z.source :=
    ((hasDerivWithinAt_chartPair D hj hn hc he z hΓ ht hx).continuousWithinAt.eventually_mem hN).and
      ((hc t ht).continuousWithinAt.eventually_mem (z.toOpenPartialHomeomorph.open_source.mem_nhds hx))
  have hwN : ∀ᶠ r in 𝓝 t, w r ∈ N := (hw t htε).2.continuousAt.eventually_mem (by rwa [hwt])
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.1 ((eventually_nhdsWithin_iff.1 hu).and hwN)
  let δ := min ε δ₁
  have hδ : 0 < δ := lt_min hε hδ₁
  have hsubε : Set.Ioo (t - δ) (t + δ) ⊆ Set.Ioo (t - ε) (t + ε) :=
    Set.Ioo_subset_Ioo (by linarith [min_le_left ε δ₁]) (by linarith [min_le_left ε δ₁])
  have hN' : ∀ r ∈ Set.Ioo (t - δ) (t + δ), (r ∈ J → chartPair z γ J r ∈ N ∧ γ r ∈ z.source) ∧ w r ∈ N := fun r hr ↦ h₁ (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2, min_le_right ε δ₁])
  have hdu : ∀ r ∈ J ∩ Set.Ioo (t - δ) (t + δ), HasDerivWithinAt (chartPair z γ J) (GeodesicFlow.field z Γ (chartPair z γ J r)) J r := fun r hr ↦
    hasDerivWithinAt_chartPair D hj hn hc he z hΓ hr.1 ((hN' r hr.2).1 hr.1).2
  have hdw : ∀ r ∈ Set.Ioo (t - δ) (t + δ), HasDerivAt w (GeodesicFlow.field z Γ (w r)) r := fun r hr ↦ (hw r (hsubε hr)).2
  refine ⟨δ, hδ, _, ⟨isOpen_Ioo, Set.ordConnected_Ioo, IntervalChecks.isAffineMapOn_congr hgeo.2.2 isOpen_Ioo hsubε fun _ _ ↦ rfl⟩, fun s hs ↦ ?_⟩
  have htδ : t ∈ J ∩ Set.Ioo (t - δ) (t + δ) := ⟨ht, by linarith, by linarith⟩
  have hJδ : (J ∩ Set.Ioo (t - δ) (t + δ)).OrdConnected := hj.inter Set.ordConnected_Ioo
  -- uniqueness on the closed interval between `t` and `s`
  have key : chartPair z γ J s = w s := by
    rcases le_total t s with hts | hst
    · have hI := hJδ.out htδ hs
      exact ODE_solution_unique_of_mem_Icc_right (v := fun _ ↦ GeodesicFlow.field z Γ) (s := fun _ ↦ N) (fun _ _ ↦ hLip)
        (fun r hr ↦ (hdu r (hI hr)).continuousWithinAt.mono fun q hq ↦ (hI hq).1)
        (fun r hr ↦ (hdu r (hI (Set.Ico_subset_Icc_self hr))).mono_of_mem_nhdsWithin
          (mem_of_superset (Icc_mem_nhdsGE hr.2) fun q hq ↦ (hI ⟨hr.1.trans hq.1, hq.2⟩).1))
        (fun r hr ↦ ((hN' r (hI (Set.Ico_subset_Icc_self hr)).2).1 (hI (Set.Ico_subset_Icc_self hr)).1).1)
        (fun r hr ↦ (hdw r (hI hr).2).continuousAt.continuousWithinAt)
        (fun r hr ↦ (hdw r (hI (Set.Ico_subset_Icc_self hr)).2).hasDerivWithinAt)
        (fun r hr ↦ (hN' r (hI (Set.Ico_subset_Icc_self hr)).2).2) hwt.symm (Set.right_mem_Icc.2 hts)
    · have hI := hJδ.out hs htδ
      exact ODE_solution_unique_of_mem_Icc_left (v := fun _ ↦ GeodesicFlow.field z Γ) (s := fun _ ↦ N) (fun _ _ ↦ hLip)
        (fun r hr ↦ (hdu r (hI hr)).continuousWithinAt.mono fun q hq ↦ (hI hq).1)
        (fun r hr ↦ (hdu r (hI (Set.Ioc_subset_Icc_self hr))).mono_of_mem_nhdsWithin
          (mem_of_superset (Icc_mem_nhdsLE hr.1) fun q hq ↦ (hI ⟨hq.1, hq.2.trans hr.2⟩).1))
        (fun r hr ↦ ((hN' r (hI (Set.Ioc_subset_Icc_self hr)).2).1 (hI (Set.Ioc_subset_Icc_self hr)).1).1)
        (fun r hr ↦ (hdw r (hI hr).2).continuousAt.continuousWithinAt)
        (fun r hr ↦ (hdw r (hI (Set.Ioc_subset_Icc_self hr)).2).hasDerivWithinAt)
        (fun r hr ↦ (hN' r (hI (Set.Ioc_subset_Icc_self hr)).2).2) hwt.symm (Set.left_mem_Icc.2 hst)
  change γ s = z.toOpenPartialHomeomorph.symm (w s).1
  rw [← key]
  exact (z.toOpenPartialHomeomorph.left_inv ((hN' s hs.2).1 hs.1).2).symm

/-! ### Gluing -/

omit [FiniteDimensional ℝ E] in
/-- A curve that agrees near every time of an open interval with a geodesic is a geodesic on this
interval. -/
private lemma isGeodesicOn_of_eventuallyEq (D : HessianConnection I S) {γ : ℝ → S} {K : Set ℝ} (hK : IsOpen K) (hK' : K.OrdConnected)
    (h : ∀ s ∈ K, ∃ (η : ℝ → S) (U : Set ℝ), s ∈ U ∧ IsGeodesicOn D η U ∧ γ =ᶠ[𝓝 s] η) : IsGeodesicOn D γ K := by
  refine ⟨hK, hK', fun s hs ↦ ?_, fun f g s hs hg ↦ ?_⟩
  · obtain ⟨η, U, hsU, hη, hev⟩ := h s hs
    exact ((hη.2.2.1.contMDiffAt (hη.1.mem_nhds hsU)).congr_of_eventuallyEq hev).contMDiffWithinAt
  · obtain ⟨η, U, hsU, hη, hev⟩ := h s hs
    rw [IntervalChecks.pullbackBilinearForm_congr hev]
    refine hη.2.2.2 f g s hsU ?_
    filter_upwards [hg, hev] with y h1 h2
    rw [h1, h2]

/-- A smooth curve on an interval of any kind, possibly empty or a single point, that satisfies
`(f ∘ γ)'' = ∇f(γ̇, γ̇)` for every smooth function `f`, with one-sided derivatives at the endpoints
that belong to the interval, is a geodesic on this interval: it extends to a geodesic on an open
interval. -/
theorem EndpointExtension.extend [BoundarylessManifold I S] [T2Space S] (D : HessianConnection I S) {γ : ℝ → S} {J : Set ℝ} (hj : J.OrdConnected)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J)
    (he : ∀ t ∈ J, ∀ f : C^∞⟮I, S; ℝ⟯, derivWithin (derivWithin (fun s ↦ f (γ s)) J) J t =
      D.hessian f (γ t) (curveVelocityWithin I γ J t) (curveVelocityWithin I γ J t)) : IsGeodesicOnInterval D γ J := by
  classical
  have : Nonempty (ℝ → S) := ⟨γ⟩
  choose! ε hε η hη hγη using fun t (ht : t ∈ J) ↦ exists_isGeodesicOn_eqOn D hj hc he ht
  -- the extended interval and the extended curve
  let K : Set ℝ := {s | s ∈ J ∨ (∃ a, IsLeast J a ∧ s ∈ Set.Ioo (a - ε a) a) ∨ ∃ b, IsGreatest J b ∧ s ∈ Set.Ioo b (b + ε b)}
  let ζ : ℝ → S := fun s ↦ if s ∈ J then γ s else if ∃ t ∈ J, s < t then η (sInf J) s else η (sSup J) s
  have hζJ : ∀ s ∈ J, ζ s = γ s := fun s hs ↦ ite_eq_left hs
  have hζl : ∀ a, IsLeast J a → ∀ s < a, ζ s = η a s := fun a ha s hs ↦ by
    have h1 : s ∉ J := fun h ↦ (ha.2 h).not_gt hs
    have h2 : ∃ t ∈ J, s < t := ⟨a, ha.1, hs⟩
    simp only [ζ, ite_eq_right h1, ite_eq_left h2, ha.csInf_eq]
  have hζr : ∀ b, IsGreatest J b → ∀ s > b, ζ s = η b s := fun b hb s hs ↦ by
    have h1 : s ∉ J := fun h ↦ (hb.2 h).not_gt hs
    have h2 : ¬∃ t ∈ J, s < t := fun ⟨t, ht, hst⟩ ↦ (hb.2 ht).not_gt (hs.trans hst)
    simp only [ζ, ite_eq_right h1, ite_eq_right h2, hb.csSup_eq]
  -- near every point of `K` the extended curve is one of the local geodesics
  have hloc : ∀ s ∈ K, ∃ t ∈ J, s ∈ Set.Ioo (t - ε t) (t + ε t) ∧ ∀ᶠ r in 𝓝 s, r ∈ K ∧ ζ r = η t r := by
    rintro s (hs | ⟨a, ha, hs⟩ | ⟨b, hb, hs⟩)
    · have hsI : s ∈ Set.Ioo (s - ε s) (s + ε s) := ⟨by linarith [hε s hs], by linarith [hε s hs]⟩
      have hleft : ∀ᶠ r in 𝓝 s, r < s → r ∈ J ∨ IsLeast J s := by
        by_cases h : IsLeast J s
        · exact Eventually.of_forall fun _ _ ↦ Or.inr h
        · obtain ⟨d, hd, hds⟩ : ∃ d ∈ J, d < s := by
            by_contra! h'
            exact h ⟨hs, h'⟩
          filter_upwards [lt_mem_nhds hds] with r hr hrs
          exact Or.inl (hj.out hd hs ⟨hr.le, hrs.le⟩)
      have hright : ∀ᶠ r in 𝓝 s, s < r → r ∈ J ∨ IsGreatest J s := by
        by_cases h : IsGreatest J s
        · exact Eventually.of_forall fun _ _ ↦ Or.inr h
        · obtain ⟨d, hd, hds⟩ : ∃ d ∈ J, s < d := by
            by_contra! h'
            exact h ⟨hs, h'⟩
          filter_upwards [gt_mem_nhds hds] with r hr hrs
          exact Or.inl (hj.out hs hd ⟨hrs.le, hr.le⟩)
      refine ⟨s, hs, hsI, ?_⟩
      filter_upwards [hleft, hright, isOpen_Ioo.mem_nhds hsI] with r h1 h2 h3
      by_cases hr : r ∈ J
      · exact ⟨Or.inl hr, (hζJ r hr).trans (hγη s hs ⟨hr, h3⟩)⟩
      rcases lt_trichotomy r s with h | h | h
      · have hl := (h1 h).resolve_left hr
        exact ⟨Or.inr (Or.inl ⟨s, hl, h3.1, h⟩), hζl s hl r h⟩
      · exact absurd (h ▸ hs) hr
      · have hg := (h2 h).resolve_left hr
        exact ⟨Or.inr (Or.inr ⟨s, hg, h, h3.2⟩), hζr s hg r h⟩
    · refine ⟨a, ha.1, ⟨hs.1, by linarith [hs.2, hε a ha.1]⟩, ?_⟩
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact ⟨Or.inr (Or.inl ⟨a, ha, hr⟩), hζl a ha r hr.2⟩
    · refine ⟨b, hb.1, ⟨by linarith [hs.1, hε b hb.1], hs.2⟩, ?_⟩
      filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
      exact ⟨Or.inr (Or.inr ⟨b, hb, hr⟩), hζr b hb r hr.1⟩
  have hKo : IsOpen K := isOpen_iff_mem_nhds.2 fun s hs ↦ by
    obtain ⟨t, -, -, h⟩ := hloc s hs
    exact h.mono fun _ hr ↦ hr.1
  have hKc : K.OrdConnected := by
    refine ⟨fun x hx y hy s hs ↦ ?_⟩
    by_cases hsJ : s ∈ J
    · exact Or.inl hsJ
    by_cases h : ∃ t ∈ J, s < t
    · obtain ⟨t, ht, hst⟩ := h
      rcases hx with hx | ⟨a, ha, hx⟩ | ⟨b, hb, hx⟩
      · exact absurd (hj.out hx ht ⟨hs.1, hst.le⟩) hsJ
      · refine Or.inr (Or.inl ⟨a, ha, hx.1.trans_le hs.1, ?_⟩)
        by_contra! h'
        exact hsJ (hj.out ha.1 ht ⟨h', hst.le⟩)
      · exact absurd (hb.2 ht) (not_le.2 ((hx.1.trans_le hs.1).trans hst))
    · push Not at h
      rcases hy with hy | ⟨a, ha, hy⟩ | ⟨b, hb, hy⟩
      · exact absurd (le_antisymm hs.2 (h y hy) ▸ hy) hsJ
      · exact absurd (h a ha.1) (not_le.2 (hs.2.trans_lt hy.2))
      · exact Or.inr (Or.inr ⟨b, hb, lt_of_le_of_ne (h b hb.1) fun h' ↦ hsJ (h' ▸ hb.1), hs.2.trans_lt hy.2⟩)
  refine ⟨hj, K, ζ, fun s hs ↦ Or.inl hs, isGeodesicOn_of_eventuallyEq D hKo hKc fun s hs ↦ ?_, fun s hs ↦ (hζJ s hs).symm⟩
  obtain ⟨t, ht, hst, h⟩ := hloc s hs
  exact ⟨η t, _, hst, hη t ht, h.mono fun _ hr ↦ hr.2⟩

end Kallenberg.Internal.StochasticGeometry
