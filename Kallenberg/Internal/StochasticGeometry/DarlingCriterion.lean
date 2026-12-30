/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Semimartingales.PathIntegrals
public import Kallenberg.Internal.StochasticGeometry.ChartBracket
public import Kallenberg.Internal.StochasticGeometry.ChartCriterion
public import Kallenberg.Internal.StochasticGeometry.ChartDrift
public import Kallenberg.Internal.StochasticGeometry.ChartExistence
public import Kallenberg.Internal.StochasticGeometry.ChristoffelForm
-- opened for the private lemma `contMDiffOn_coord`
import all Kallenberg.Internal.StochasticGeometry.ChristoffelForm
public import Kallenberg.Internal.StochasticGeometry.ConvexJets
public import Kallenberg.Internal.StochasticGeometry.FlatConvexity
public import Kallenberg.Internal.StochasticGeometry.FrameComponents
public import Kallenberg.Internal.StochasticGeometry.GeodesicEquations
-- opened for the private lemma `derivWithin_of_subsingleton`
import all Kallenberg.Internal.StochasticGeometry.GeodesicEquations
public import Kallenberg.Internal.StochasticGeometry.GermHessian
public import Kallenberg.Internal.StochasticGeometry.IntegralOrder
public import Kallenberg.Internal.StochasticGeometry.IntervalChecks
public import Kallenberg.Internal.StochasticGeometry.PositiveMatrix
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
public import Kallenberg.Internal.StochasticGeometry.SubmartDrift
public import Kallenberg.StochasticGeometry.ProcessChecks

/-! # Auxiliary results: Local convex tests for both criteria

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.GeodesicsAndConvexity`.

Geodesics and martingales in a small open set are characterized by the convex functions on this set.
The sufficiency uses only a countable family of tests whose first and second coordinate derivatives
approach, at every point, those of a coordinate of either sign that is affine to second order. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

universe w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Real analysis -/

section Analysis

/-- A linear form with coefficients `c` is nonnegative at `a` if forms with coefficients arbitrarily
close to `c` are. -/
private lemma sum_nonneg_of_approx {ι : Type*} [Fintype ι] {c a : ι → ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ d : ι → ℝ, (∀ i, |d i - c i| < ε) ∧ 0 ≤ ∑ i, d i * a i) : 0 ≤ ∑ i, c i * a i := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hK : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  obtain ⟨d, hd, h0⟩ := h (δ / (∑ i, |a i| + 1)) (by positivity)
  have h1 : ∑ i, d i * a i - ∑ i, c i * a i ≤ δ / (∑ i, |a i| + 1) * ∑ i, |a i| := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← sub_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hd i).le (abs_nonneg _)
  have h2 : δ / (∑ i, |a i| + 1) * ∑ i, |a i| ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- At a time around which the set is a neighborhood, the second derivative within the set is the
second derivative. -/
private lemma derivWithin_derivWithin_of_mem_nhds {u : ℝ → ℝ} {J : Set ℝ} {t : ℝ} (hJ : J ∈ 𝓝 t) :
    derivWithin (derivWithin u J) J t = deriv (deriv u) t := by
  rw [derivWithin_of_mem_nhds hJ]
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [eventually_mem_nhds_iff.2 hJ] with s hs using derivWithin_of_mem_nhds hs

end Analysis

/-! ### Convex functions in local coordinates -/

section Components

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- The components in local coordinates of the Hessian of a function that is smooth on an open part
of their domain are continuous there. -/
theorem DarlingCriterion.continuousOn_components {D : HessianConnection I S} {n : ℕ} (z : LocalCoordinates I S n) {U : Set S} (hU : IsOpen U)
    (hUz : U ⊆ z.source) {f : S → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    {β : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} (hβ : D.IsHessianOn f U β) (i j : Fin n) :
    ContinuousOn (fun x ↦ β x (z.coordVector i x) (z.coordVector j x)) U := by
  intro x hx
  obtain ⟨g, hg⟩ := exists_contMDiffMap_eventuallyEq I hU hf hx
  have h1 : ContinuousAt (fun y ↦ D.hessian g y (z.coordVector i y) (z.coordVector j y)) x :=
    (FrameComponents.two_component z (D.hessian g) i j).continuousOn.continuousAt
      (z.toOpenPartialHomeomorph.open_source.mem_nhds (hUz hx))
  refine (h1.congr ?_).continuousWithinAt
  filter_upwards [hg.eventually_nhds, hU.mem_nhds hx] with y hy hyU
  rw [hβ g y hyU hy]

/-- The matrix in local coordinates of the Hessian of a convex function on an open set is
nonnegative. -/
theorem DarlingCriterion.components_nonneg {D : HessianConnection I S} {n : ℕ} (z : LocalCoordinates I S n) {U : Set S} (hU : IsOpen U)
    {f : S → ℝ} (hf : D.IsConvexOn f U) {β : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} (hβ : D.IsHessianOn f U β)
    {x : S} (hx : x ∈ U) (v : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, β x (z.coordVector i x) (z.coordVector j x) * (v i * v j) := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_eventuallyEq I hU hf.1 hx
  have h1 := hf.2 g x hx hg (∑ i, v i • z.coordVector i x)
  rw [← hβ g x hx hg] at h1
  refine h1.trans_eq ?_
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end Components

/-! ### Curves -/

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- A function that is convex on an open set is convex along every geodesic in this set, on an
interval of any kind. -/
theorem DarlingCriterion.convexOn_of_isGeodesicOnInterval {D : HessianConnection I S} {γ : ℝ → S} {J : Set ℝ} (hγ : IsGeodesicOnInterval D γ J)
    {U : Set S} (hU : IsOpen U) (hJU : Set.MapsTo γ J U) {f : S → ℝ} (hf : D.IsConvexOn f U) : ConvexOn ℝ J fun t ↦ f (γ t) := by
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J := by
    obtain ⟨-, K, η, hJK, hη, h⟩ := hγ
    exact (hη.2.2.1.mono hJK).congr h
  have hfγ : ContDiffOn ℝ ∞ (fun t ↦ f (γ t)) J := contMDiffOn_iff_contDiffOn.1 (hf.1.comp hc hJU)
  have hfi := hfγ.mono interior_subset
  refine convexOn_of_deriv2_nonneg hγ.1.convex hfγ.continuousOn (hfi.differentiableOn (by simp))
    ((hfi.deriv_of_isOpen (m := ∞) isOpen_interior (by simp)).differentiableOn (by simp)) fun t ht ↦ ?_
  have htJ : J ∈ 𝓝 t := mem_interior_iff_mem_nhds.1 ht
  obtain ⟨g, hg⟩ := exists_contMDiffMap_eventuallyEq I hU hf.1 (hJU (interior_subset ht))
  have hev : (fun s ↦ g (γ s)) =ᶠ[𝓝 t] fun s ↦ f (γ s) := (hc.continuousOn.continuousAt htJ).eventually hg
  have h := GeodesicEquations.scalar_of_isGeodesicOnInterval hγ (interior_subset ht) g
  rw [derivWithin_derivWithin_of_mem_nhds htJ, hev.deriv.deriv_eq] at h
  change 0 ≤ deriv (deriv fun s ↦ f (γ s)) t
  rw [h]
  exact hf.2 g _ (hJU (interior_subset ht)) hg _

/-- Let the functions of the family `T` have, at every point of `U`, first and second partial
derivatives arbitrarily close to `± δ_{ik}` and `± Γ^k_{ij}`. A smooth curve in `U` along which
every function of `T` is convex is a geodesic. -/
theorem DarlingCriterion.isGeodesicOnInterval_of_tests [BoundarylessManifold I S] {D : HessianConnection I S} {n : ℕ} {z : LocalCoordinates I S n}
    {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D.hessian Γ) {U : Set S} (hUz : U ⊆ z.source) {T : Set C^∞⟮I, S; ℝ⟯}
    (hT : ∀ y ∈ U, ∀ k : Fin n, ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ ε : ℝ, 0 < ε → ∃ f ∈ T,
      (∀ i, |z.coordDeriv i f y - (if i = k then s else 0)| < ε) ∧
        ∀ i j, |z.coordDeriv i (z.coordDeriv j f) y - s * Γ k i j y| < ε)
    {J : Set ℝ} {γ : ℝ → S} (hJ : J.OrdConnected) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J) (hJU : Set.MapsTo γ J U)
    (h : ∀ f ∈ T, ConvexOn ℝ J fun t ↦ f (γ t)) : IsGeodesicOnInterval D γ J := by
  have hchart : ∀ k, ∀ t ∈ J, derivWithin (derivWithin (fun s ↦ z (γ s) k) J) J t =
      -∑ i, ∑ j, Γ k i j (γ t) * derivWithin (fun s ↦ z (γ s) i) J t * derivWithin (fun s ↦ z (γ s) j) J t := by
    intro k
    rcases J.subsingleton_or_nontrivial with hs | hn
    · intro t ht
      simp [derivWithin_of_subsingleton hs]
    let e := z.toOpenPartialHomeomorph
    have hUD := IntervalChecks.uniqueDiffOn hJ hn
    have hy : ContDiffOn ℝ ∞ (fun s ↦ z (γ s)) J :=
      contMDiffOn_iff_contDiffOn.1 (z.contMDiffOn.comp hγ fun s hs ↦ hUz (hJU hs))
    have hyi : ∀ i, ContDiffOn ℝ ∞ (fun s ↦ z (γ s) i) J := fun i ↦ contDiffOn_pi.1 hy i
    have hy1 : ∀ i, ContDiffOn ℝ ∞ (derivWithin (fun s ↦ z (γ s) i) J) J := fun i ↦ (hyi i).derivWithin hUD (by simp)
    have hy2 : ContDiffOn ℝ ∞ (derivWithin (derivWithin (fun s ↦ z (γ s) k) J) J) J := (hy1 k).derivWithin hUD (by simp)
    have hΓc : ∀ i j, ContinuousOn (fun t ↦ Γ k i j (γ t)) J := fun i j ↦
      (hΓ.contMDiffOn k i j).continuousOn.comp hγ.continuousOn fun s hs ↦ hUz (hJU hs)
    have hrhs : ContinuousOn (fun t ↦ -∑ i, ∑ j, Γ k i j (γ t) * derivWithin (fun s ↦ z (γ s) i) J t * derivWithin (fun s ↦ z (γ s) j) J t) J :=
      (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
        ((hΓc i j).mul (hy1 i).continuousOn).mul (hy1 j).continuousOn).neg
    have hint : (interior J).Nonempty := by
      obtain ⟨a, ha, b, hb, hab⟩ := hn.exists_lt
      exact (Set.nonempty_Ioo.2 hab).mono (interior_maximal (Set.Ioo_subset_Icc_self.trans (hJ.out ha hb)) isOpen_Ioo)
    have hcl : J ⊆ closure (interior J) := by
      rw [Convex.closure_interior_eq_closure_of_nonempty_interior (𝕜 := ℝ) hJ.convex hint]
      exact subset_closure
    refine Set.EqOn.of_subset_closure (s := interior J) (fun t ht ↦ ?_) hy2.continuousOn hrhs interior_subset hcl
    have htJ : t ∈ J := interior_subset ht
    -- the second derivative along the curve of a test
    have htest : ∀ f ∈ T, 0 ≤ ∑ i, z.coordDeriv i f (γ t) * derivWithin (derivWithin (fun s ↦ z (γ s) i) J) J t +
        ∑ i, ∑ j, z.coordDeriv i (z.coordDeriv j f) (γ t) * derivWithin (fun s ↦ z (γ s) i) J t * derivWithin (fun s ↦ z (γ s) j) J t := by
      intro f hf
      have hfγ : ContDiffOn ℝ ∞ (fun s ↦ f (γ s)) (interior J) :=
        contMDiffOn_iff_contDiffOn.1 (f.contMDiff.comp_contMDiffOn (hγ.mono interior_subset))
      have h1 := (FlatConvexity.convexOn_iff_deriv2_nonneg isOpen_interior hJ.convex.interior hfγ).1
        ((h f hf).subset interior_subset hJ.convex.interior) t ht
      rw [← derivWithin_derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ht)] at h1
      let F : (Fin n → ℝ) → ℝ := fun y ↦ f (e.symm y)
      have hF : ContDiffAt ℝ ∞ F (z (γ t)) :=
        (contMDiffOn_iff_contDiffOn.1 (f.contMDiff.comp_contMDiffOn z.contMDiffOn_symm)).contDiffAt
          (e.open_target.mem_nhds (e.map_source (hUz (hJU htJ))))
      have he : Set.EqOn (fun s ↦ f (γ s)) (fun s ↦ F (z (γ s))) J := fun s hs ↦
        congrArg f (e.left_inv (hUz (hJU hs))).symm
      rw [derivWithin_congr (fun s hs ↦ derivWithin_congr he (he hs)) (derivWithin_congr he (he htJ)),
        IntervalChecks.chain hJ hn hy htJ hF] at h1
      simp only [ChartCriterion.coordDeriv_coordDeriv z (hUz (hJU htJ))]
      exact h1
    -- the limit along the tests
    have hsign : ∀ s : ℝ, (s = 1 ∨ s = -1) → 0 ≤ s * derivWithin (derivWithin (fun s ↦ z (γ s) k) J) J t +
        s * ∑ i, ∑ j, Γ k i j (γ t) * derivWithin (fun s ↦ z (γ s) i) J t * derivWithin (fun s ↦ z (γ s) j) J t := by
      intro s hs
      have h1 := sum_nonneg_of_approx (ι := Fin n ⊕ Fin n × Fin n)
        (c := Sum.elim (fun i ↦ if i = k then s else 0) fun p ↦ s * Γ k p.1 p.2 (γ t))
        (a := Sum.elim (fun i ↦ derivWithin (derivWithin (fun s ↦ z (γ s) i) J) J t)
          fun p ↦ derivWithin (fun s ↦ z (γ s) p.1) J t * derivWithin (fun s ↦ z (γ s) p.2) J t) fun ε hε ↦ by
        obtain ⟨f, hf, h1, h2⟩ := hT (γ t) (hJU htJ) k s hs ε hε
        refine ⟨Sum.elim (fun i ↦ z.coordDeriv i f (γ t)) fun p ↦ z.coordDeriv p.1 (z.coordDeriv p.2 f) (γ t), ?_, ?_⟩
        · rintro (i | p)
          exacts [h1 i, h2 p.1 p.2]
        · simpa only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, mul_assoc] using htest f hf
      simpa only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, mul_assoc, Finset.mul_sum] using h1
    have h1 := hsign 1 (Or.inl rfl)
    have h2 := hsign (-1) (Or.inr rfl)
    change derivWithin (derivWithin (fun s ↦ z (γ s) k) J) J t = -_
    linarith
  refine ((isGeodesicOnInterval_tfae D hJ hγ).out 4 1).1 ?_
  exact fun t ht ↦ ⟨n, z, Γ, hΓ, hUz (hJU ht), fun k ↦ hchart k t ht⟩

end Curves

/-! ### Processes -/

section Processes

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- A martingale for the connection that stays in an open part `U` of the domain of local
coordinates is mapped to a local submartingale by every convex function on `U`. -/
theorem DarlingCriterion.isLocalSubmartingale_of_isConnectionMartingale (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {n : ℕ}
    (z : LocalCoordinates I S n) {U : Set S} (hU : IsOpen U) (hUz : U ⊆ z.source) {X : ℝ≥0 → Ω → S} (hX : IsConnectionMartingale D 𝓕 P X)
    (hXU : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ U) {f : S → ℝ} (hf : D.IsConvexOn f U) : IsLocalSubmartingale 𝓕 P fun t ω ↦ f (X t ω) := by
  have hXs := hX.isManifoldSemimartingale
  have hXz : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ z.source := hXU.mono fun ω hω t ↦ hUz (hω t)
  obtain ⟨Γ, hΓ⟩ := HessianConnection_exists_isChristoffelSymbol D z
  choose b hb using fun k ↦ (HessianConnection_exists_isHessianOn D z.toOpenPartialHomeomorph.open_source (contMDiffOn_coord z k)).1
  obtain ⟨hC, htfae⟩ := isConnectionMartingale_tfae_of_mem_source h𝓕 D hΓ hb hXs hXz
  choose C hC using hC
  have h3 := ((htfae C hC).out 1 3).1 hX
  obtain ⟨β, hβ⟩ := (HessianConnection_exists_isHessianOn D hU hf.1).1
  obtain ⟨L, hL⟩ := ChartCriterion.drift_hessian h𝓕 hΓ hXs hU hUz hXU hC h3 hf.1 hβ
  refine (SubmartDrift.iff_mono h𝓕 hL).2 ?_
  filter_upwards [PositiveMatrix.positive h𝓕 (ChartBracket.local_iff h𝓕 z hXs hXz).1 hC, hXs.continuous, hXU] with ω hω hc hu
  have h1 := hω (fun i j s ↦ β (X s ω) (z.coordVector i (X s ω)) (z.coordVector j (X s ω)))
    (fun i j ↦ (DarlingCriterion.continuousOn_components z hU hUz hf.1 hβ i j).comp_continuous hc hu)
    fun t v ↦ DarlingCriterion.components_nonneg z hU hf hβ (hu t) v
  exact h1.const_mul (by norm_num)

/-- Let the functions of the countable family `T` have, at every point of `U`, first and second
partial derivatives arbitrarily close to `± δ_{ik}` and `± Γ^k_{ij}`. A semimartingale that stays in
`U` and is mapped to a local submartingale by every function of `T` is a martingale for the
connection. -/
theorem DarlingCriterion.isConnectionMartingale_of_tests (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {n : ℕ} {z : LocalCoordinates I S n}
    {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D.hessian Γ) {U : Set S} (hUz : U ⊆ z.source) {T : Set C^∞⟮I, S; ℝ⟯}
    (hTc : T.Countable) (hT : ∀ y ∈ U, ∀ k : Fin n, ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ ε : ℝ, 0 < ε → ∃ f ∈ T,
      (∀ i, |z.coordDeriv i f y - (if i = k then s else 0)| < ε) ∧
        ∀ i j, |z.coordDeriv i (z.coordDeriv j f) y - s * Γ k i j y| < ε)
    {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) (hXU : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ U)
    (h : ∀ f ∈ T, IsLocalSubmartingale 𝓕 P fun t ω ↦ f (X t ω)) : IsConnectionMartingale D 𝓕 P X := by
  let e := z.toOpenPartialHomeomorph
  have hXz : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ z.source := hXU.mono fun ω hω t ↦ hUz (hω t)
  choose b hb using fun k ↦ (HessianConnection_exists_isHessianOn D e.open_source (contMDiffOn_coord z k)).1
  obtain ⟨hC, htfae⟩ := isConnectionMartingale_tfae_of_mem_source h𝓕 D hΓ hb hX hXz
  choose C hC using hC
  refine ((htfae C hC).out 3 1).1 fun k ↦ ?_
  choose M A hd using (ChartBracket.local_iff h𝓕 z hX hXz).1
  refine (ChartCriterion.martingale_iff h𝓕 z hX hXz hC (hΓ.contMDiffOn k) k (hd k)).2 ?_
  -- the tests in the coordinates and their partial derivatives
  let F : C^∞⟮I, S; ℝ⟯ → (Fin n → ℝ) → ℝ := fun f y ↦ f (e.symm y)
  have hF : ∀ f, ContDiffOn ℝ ∞ (F f) e.target := fun f ↦
    contMDiffOn_iff_contDiffOn.1 (f.contMDiff.comp_contMDiffOn z.contMDiffOn_symm)
  have hF1 : ∀ f i, ContDiffOn ℝ ∞ (partialDeriv i (F f)) e.target := fun f i ↦
    ((hF f).fderiv_of_isOpen e.open_target (by simp)).clm_apply contDiffOn_const
  have hF2 : ∀ f i j, ContDiffOn ℝ ∞ (partialDeriv i (partialDeriv j (F f))) e.target := fun f i j ↦
    ((hF1 f j).fderiv_of_isOpen e.open_target (by simp)).clm_apply contDiffOn_const
  -- the drift of every test increases
  have hmono : ∀ f ∈ T, ∀ᵐ ω ∂P, Monotone fun t ↦
      (∑ i, finiteVariationIntegral (fun s ω ↦ partialDeriv i (F f) (z (X s ω))) (A i) t ω) +
        1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j (F f)) (z (X s ω))) (C i j) t ω := by
    intro f hf
    obtain ⟨L, hL⟩ := ChartDrift.drift h𝓕 (Y := fun t ω ↦ z (X t ω)) hd hC e.open_target
      (hXz.mono fun ω hω t ↦ e.map_source (hω t)) (hF f)
    refine (SubmartDrift.iff_mono h𝓕 (IsContinuousSemimartingaleDecomposition.congr h𝓕 hL ?_ (Indistinguishable.refl P _)
      (Indistinguishable.refl P _))).1 (h f hf)
    filter_upwards [hXz] with ω hω t
    exact congrArg f (e.left_inv (hω t))
  filter_upwards [(ae_ball_iff hTc).2 hmono, hXU, hX.continuous, ae_all_iff.2 fun i ↦ (hd i).continuous_variation,
    ae_all_iff.2 fun i ↦ (hd i).hasLocallyFiniteVariation, (hd k).zero_variation,
    ae_all_iff.2 fun p : Fin n × Fin n ↦ StochasticEquations.IsSemimartingaleCovariation.continuous (hC p.1 p.2),
    ae_all_iff.2 fun p : Fin n × Fin n ↦ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hC p.1 p.2)]
    with ω hω hu hc cA vA zA cC vC
  have hz : ∀ t, X t ω ∈ z.source := fun t ↦ hUz (hu t)
  have hYc : Continuous fun t ↦ z (X t ω) := e.continuousOn.comp_continuous hc hz
  have hYt : ∀ t, z (X t ω) ∈ e.target := fun t ↦ e.map_source (hz t)
  have hΓc : ∀ i j, Continuous fun t ↦ Γ k i j (X t ω) := fun i j ↦ (hΓ.contMDiffOn k i j).continuousOn.comp_continuous hc hz
  -- the residual drift, with either sign, increases
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → Monotone fun t ↦
      s * (A k t ω + 1 / 2 * ∑ i, ∑ j, pathIntegral (fun u ↦ Γ k i j (X u ω)) (fun u ↦ C i j u ω) t) := by
    intro s hs
    have h1 := IntegralOrder.transfer (ι := Fin n ⊕ Fin n × Fin n) (Sum.elim (fun i t ↦ A i t ω) fun p t ↦ C p.1 p.2 t ω)
      (by rintro (i | p); exacts [cA i, cC p]) (by rintro (i | p); exacts [vA i, vC p])
      (Sum.elim (fun i _ ↦ if i = k then s else 0) fun p t ↦ s / 2 * Γ k p.1 p.2 (X t ω))
      (by rintro (i | p); exacts [continuous_const, continuous_const.mul (hΓc p.1 p.2)]) fun t ε hε ↦ by
        obtain ⟨f, hf, h1, h2⟩ := hT (X t ω) (hu t) k s hs ε hε
        refine ⟨Sum.elim (fun i t ↦ partialDeriv i (F f) (z (X t ω)))
          fun p t ↦ 1 / 2 * partialDeriv p.1 (partialDeriv p.2 (F f)) (z (X t ω)), ?_, ?_, ?_⟩
        · rintro (i | p)
          exacts [(hF1 f i).continuousOn.comp_continuous hYc hYt,
            continuous_const.mul ((hF2 f p.1 p.2).continuousOn.comp_continuous hYc hYt)]
        · rintro (i | p)
          · rw [abs_sub_comm]
            exact h1 i
          · have h3 := h2 p.1 p.2
            rw [ChartCriterion.coordDeriv_coordDeriv z (hz t)] at h3
            have h4 : s / 2 * Γ k p.1 p.2 (X t ω) - 1 / 2 * partialDeriv p.1 (partialDeriv p.2 (F f)) (z (X t ω)) =
                -(1 / 2 * (partialDeriv p.1 (partialDeriv p.2 (F f)) (z (X t ω)) - s * Γ k p.1 p.2 (X t ω))) := by ring
            simp only [Sum.elim_inr]
            rw [h4, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            have h5 : |partialDeriv p.1 (partialDeriv p.2 (F f)) (z (X t ω)) - s * Γ k p.1 p.2 (X t ω)| < ε := h3
            linarith
        · simpa only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, pathIntegral_const_mul, ← Finset.mul_sum,
            finiteVariationIntegral] using hω f hf
    have h2 : ∀ (i : Fin n) (t : ℝ≥0), pathIntegral (fun _ ↦ if i = k then s else 0) (fun t ↦ A i t ω) t =
        if i = k then s * A k t ω else 0 := by
      intro i t
      have h3 := pathIntegral_const_mul (if i = k then s else 0) (fun _ ↦ 1) (fun t ↦ A i t ω) t
      simp only [mul_one] at h3
      rw [h3]
      split_ifs with hik
      · subst hik
        rw [Internal.Semimartingales.pathIntegral_one (vA i) (cA i).isRightContinuous, zA, sub_zero]
      · rw [zero_mul]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, pathIntegral_const_mul, ← Finset.mul_sum, h2,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1
    refine (congrArg Monotone (funext fun t ↦ ?_)).mp h1
    ring
  intro t
  have h1 := key 1 (Or.inl rfl) (zero_le : (0 : ℝ≥0) ≤ t)
  have h2 := key (-1) (Or.inr rfl) (zero_le : (0 : ℝ≥0) ≤ t)
  simp only [pathIntegral_zero_time, Finset.sum_const_zero, mul_zero, add_zero, zA] at h1 h2
  change A k t ω = -(1 / 2 * ∑ i, ∑ j, pathIntegral (fun u ↦ Γ k i j (X u ω)) (fun u ↦ C i j u ω) t)
  linarith

end Processes

/-! ### The criterion -/

section ConvexityCriteria

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S]

/-- [kallenberg2021], Theorem 35.14 (Darling): every point `x` of `S` has an open neighborhood `U`
with both properties: (i) a smooth curve `γ` in `U`, on any interval `J`, is a geodesic iff `f ∘ γ`
is convex on `J` for every convex function `f` on `U`; (ii) a semimartingale `X` that almost surely
stays in `U` is a martingale iff `f ∘ X` is a local submartingale for every convex function `f` on
`U`. The convex functions on `U` are smooth on `U` and need not extend to `S`. The set `U` is the
same in both parts, for all curves, all filtered probability spaces that satisfy the usual
conditions, in one arbitrary universe `w`, and all processes. -/
theorem HessianConnection_exists_isOpen_isGeodesicOnInterval_and_isConnectionMartingale_iff (D : HessianConnection I S) (x : S) :
    ∃ U : Set S, IsOpen U ∧ x ∈ U ∧
      (∀ (J : Set ℝ) (γ : ℝ → S), J.OrdConnected → ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J → Set.MapsTo γ J U →
        (IsGeodesicOnInterval D γ J ↔ ∀ f : S → ℝ, D.IsConvexOn f U → ConvexOn ℝ J fun t ↦ f (γ t))) ∧
      ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous],
        𝓕.IsCompleteFor P → ∀ X : ℝ≥0 → Ω → S, IsManifoldSemimartingale I 𝓕 P X → (∀ᵐ ω ∂P, ∀ t, X t ω ∈ U) →
          (IsConnectionMartingale D 𝓕 P X ↔ ∀ f : S → ℝ, D.IsConvexOn f U → IsLocalSubmartingale 𝓕 P fun t ω ↦ f (X t ω)) := by
  obtain ⟨z, hxz⟩ := (exists_localCoordinates_mem_source (I := I) x).1
  obtain ⟨Γ, hΓ⟩ := HessianConnection_exists_isChristoffelSymbol D z
  obtain ⟨U, T, hU, hxU, hUz, hTc, hTconv, hT⟩ := ConvexJets.tests D x z hxz hΓ
  refine ⟨U, hU, hxU, fun J γ hJ hγ hJU ↦ ⟨fun h f hf ↦ ?_, fun h ↦ ?_⟩, fun Ω m P _ 𝓕 _ h𝓕 X hX hXU ↦ ⟨fun h f hf ↦ ?_, fun h ↦ ?_⟩⟩
  · exact DarlingCriterion.convexOn_of_isGeodesicOnInterval h hU hJU hf
  · exact DarlingCriterion.isGeodesicOnInterval_of_tests hΓ hUz hT hJ hγ hJU fun f hf ↦ h f (hTconv f hf)
  · exact DarlingCriterion.isLocalSubmartingale_of_isConnectionMartingale h𝓕 z hU hUz h hXU hf
  · exact DarlingCriterion.isConnectionMartingale_of_tests h𝓕 hΓ hUz hTc hT hX hXU fun f hf ↦ h f (hTconv f hf)

end ConvexityCriteria

end Kallenberg.Internal.StochasticGeometry
