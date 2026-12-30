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
public import Kallenberg.Internal.StochasticGeometry.IntervalChecks
public import Kallenberg.Internal.StochasticGeometry.LineConnection
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
-- opened for the private lemmas `coordDeriv_coordDeriv` and `contMDiffOn_coord`
import all Kallenberg.Internal.StochasticGeometry.ChristoffelForm
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof

/-! # Auxiliary results: Local solutions with prescribed velocity

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.GeodesicsAndConvexity`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Geodesics on open intervals by scalar tests -/

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The differential of a scalar function applied to the velocity of a curve is the derivative of
the function along the curve. -/
theorem GeodesicFlow.mvfderiv_velocity {γ : ℝ → S} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) {f : S → ℝ}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f (γ t)) :
    mvfderiv I f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = deriv (fun s ↦ f (γ s)) t := by
  have h := mvfderiv_comp_apply (I := I) (I' := 𝓘(ℝ, ℝ)) (f := γ) (g := f) t hf hγ (1 : ℝ)
  rw [mvfderiv_eq_fderiv] at h
  exact h.symm

/-- On an open set of times the velocity within the set is the ordinary velocity. -/
theorem GeodesicFlow.curveVelocityWithin_eq {γ : ℝ → S} {J : Set ℝ} (hJ : IsOpen J) {t : ℝ} (ht : t ∈ J) :
    curveVelocityWithin I γ J t = mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) := by
  rw [curveVelocityWithin, mfderivWithin_of_isOpen hJ ht]

variable [IsManifold I ∞ S]

/-- On an open interval, a curve is a geodesic iff it is smooth and `(f ∘ γ)'' = ∇f(γ̇, γ̇)` for
every smooth function `f`. -/
theorem GeodesicFlow.openAffine (D : HessianConnection I S) {γ : ℝ → S} {J : Set ℝ} (hJ : IsOpen J) (hJ' : J.OrdConnected) :
    IsGeodesicOn D γ J ↔ ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J ∧ ∀ t ∈ J, ∀ f : C^∞⟮I, S; ℝ⟯,
      deriv (deriv fun s ↦ f (γ s)) t =
        D.hessian f (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) := by
  constructor
  · rintro ⟨-, -, hc, hA⟩
    refine ⟨hc, fun t ht f ↦ ?_⟩
    obtain ⟨g, hg⟩ := exists_contMDiffMap_eventuallyEq 𝓘(ℝ, ℝ) hJ (f.contMDiff.comp_contMDiffOn hc) ht
    have hg' : g =ᶠ[𝓝 t] fun s ↦ f (γ s) := hg
    have h1 := congrArg (fun B : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] ℝ ↦ B (1 : ℝ) (1 : ℝ)) (hA f g t ht hg)
    have h2 : (flatConnection ℝ).hessian g t (1 : ℝ) (1 : ℝ) = deriv (deriv g) t := by
      rw [LineConnection.real_eval]
      ring
    rw [← hg'.deriv.deriv_eq, ← h2]
    exact h1
  · rintro ⟨hc, hA⟩
    refine ⟨hJ, hJ', hc, fun f g t ht hg ↦ ?_⟩
    have hg' : g =ᶠ[𝓝 t] fun s ↦ f (γ s) := hg
    refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
    let L : ℝ →L[ℝ] TangentSpace I (γ t) := mfderiv 𝓘(ℝ, ℝ) I γ t
    let B : TangentSpace I (γ t) →L[ℝ] TangentSpace I (γ t) →L[ℝ] ℝ := D.hessian f (γ t)
    have hL : ∀ r : ℝ, L r = r • L 1 := fun r ↦ by
      rw [← map_smul, smul_eq_mul, mul_one]
    have hB : ∀ r s : ℝ, B (L r) (L s) = B (L 1) (L 1) * (r * s) := fun r s ↦ by
      rw [hL r, hL s, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    have h1 : B (L 1) (L 1) = deriv (deriv g) t := by
      rw [hg'.deriv.deriv_eq]
      exact (hA t ht f).symm
    have h2 := LineConnection.real_eval g t u v
    rw [← h1] at h2
    exact h2.trans (hB u v).symm

end Affine

/-! ### The differential equation in a chart -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The vector field on pairs (position, velocity) of the equation `y'' = -∑ Γ_{ij}(y) y_i' y_j'` of
geodesics in local coordinates. -/
noncomputable def GeodesicFlow.field {n : ℕ} (z : LocalCoordinates I S n) (Γ : Fin n → Fin n → Fin n → S → ℝ)
    (w : (Fin n → ℝ) × (Fin n → ℝ)) : (Fin n → ℝ) × (Fin n → ℝ) :=
  (w.2, fun k ↦ -∑ i, ∑ j, Γ k i j (z.toOpenPartialHomeomorph.symm w.1) * w.2 i * w.2 j)

variable [IsManifold I ∞ S]

/-- The vector field of the equation of geodesics is smooth where the positions are in the target of
the chart. -/
theorem GeodesicFlow.contDiffOn_field {D : C^∞⟮I, S; ℝ⟯ → SmoothBilinearForm I S} {n : ℕ} {z : LocalCoordinates I S n}
    {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D Γ) :
    ContDiffOn ℝ ∞ (GeodesicFlow.field z Γ) (z.toOpenPartialHomeomorph.target ×ˢ Set.univ) := by
  have hG : ∀ k i j, ContDiffOn ℝ ∞ (fun y ↦ Γ k i j (z.toOpenPartialHomeomorph.symm y)) z.toOpenPartialHomeomorph.target :=
    fun k i j ↦ contMDiffOn_iff_contDiffOn.1
      ((hΓ.contMDiffOn k i j).comp z.contMDiffOn_symm fun y hy ↦ z.toOpenPartialHomeomorph.map_target hy)
  have hv : ∀ i, ContDiff ℝ ∞ fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ w.2 i := fun i ↦
    contDiff_pi.1 contDiff_snd i
  refine contDiff_snd.contDiffOn.prodMk (contDiffOn_pi.2 fun k ↦ ContDiffOn.neg ?_)
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_
  exact (((hG k i j).comp contDiff_fst.contDiffOn fun w hw ↦ hw.1).mul (hv i).contDiffOn).mul (hv j).contDiffOn

/-- A curve in the target of a chart that solves the equation of geodesics in this chart gives a
geodesic. -/
theorem GeodesicFlow.isGeodesicOn_of_hasDerivAt (D : HessianConnection I S) {n : ℕ} (z : LocalCoordinates I S n)
    {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D.hessian Γ) {a b : ℝ} {w : ℝ → (Fin n → ℝ) × (Fin n → ℝ)}
    (hw : ContDiffOn ℝ ∞ w (Set.Ioo a b)) (hwt : ∀ t ∈ Set.Ioo a b, (w t).1 ∈ z.toOpenPartialHomeomorph.target)
    (hd : ∀ t ∈ Set.Ioo a b, HasDerivAt w (GeodesicFlow.field z Γ (w t)) t) :
    IsGeodesicOn D (fun t ↦ z.toOpenPartialHomeomorph.symm (w t).1) (Set.Ioo a b) := by
  let e := z.toOpenPartialHomeomorph
  let y : ℝ → Fin n → ℝ := fun t ↦ (w t).1
  have hJ : IsOpen (Set.Ioo a b) := isOpen_Ioo
  have hy : ContDiffOn ℝ ∞ y (Set.Ioo a b) := contDiff_fst.comp_contDiffOn hw
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun t ↦ e.symm (y t)) (Set.Ioo a b) :=
    z.contMDiffOn_symm.comp (contMDiffOn_iff_contDiffOn.2 hy) hwt
  refine (GeodesicFlow.openAffine D hJ Set.ordConnected_Ioo).2 ⟨hc, fun t ht f ↦ ?_⟩
  have hJ' : (Set.Ioo a b).Nontrivial := by
    refine ⟨t, ht, (t + b) / 2, ⟨?_, ?_⟩, ?_⟩ <;> obtain ⟨h1, h2⟩ := ht
    · linarith
    · linarith
    · intro h
      linarith
  have hx : e.symm (y t) ∈ z.source := e.map_target (hwt t ht)
  have hzx : z (e.symm (y t)) = y t := e.right_inv (hwt t ht)
  -- the derivatives of the components
  have hy1 : ∀ s ∈ Set.Ioo a b, ∀ i, HasDerivAt (fun r ↦ y r i) ((w s).2 i) s := fun s hs i ↦
    hasDerivAt_pi.1 (hd s hs).fst i
  have hd1 : ∀ i, Set.EqOn (derivWithin (fun r ↦ y r i) (Set.Ioo a b)) (fun s ↦ (w s).2 i) (Set.Ioo a b) := fun i s hs ↦ by
    rw [derivWithin_of_isOpen hJ hs, (hy1 s hs i).deriv]
  have hd2 : ∀ k, derivWithin (derivWithin (fun r ↦ y r k) (Set.Ioo a b)) (Set.Ioo a b) t =
      -∑ i, ∑ j, Γ k i j (e.symm (y t)) * (w t).2 i * (w t).2 j := fun k ↦ by
    rw [derivWithin_congr (hd1 k) (hd1 k ht), derivWithin_of_isOpen hJ ht]
    exact (hasDerivAt_pi.1 (hd t ht).snd k).deriv
  -- the left side, by the chain rule
  have hF : ContDiffAt ℝ ∞ (fun u ↦ f (e.symm u)) (y t) :=
    (contMDiffOn_iff_contDiffOn.1 (f.contMDiff.comp_contMDiffOn z.contMDiffOn_symm)).contDiffAt (e.open_target.mem_nhds (hwt t ht))
  have hchain := IntervalChecks.chain (H := fun u ↦ f (e.symm u)) Set.ordConnected_Ioo hJ' hy ht hF
  have hleft : derivWithin (derivWithin (fun s ↦ f (e.symm (y s))) (Set.Ioo a b)) (Set.Ioo a b) t =
      deriv (deriv fun s ↦ f (e.symm (y s))) t := by
    rw [derivWithin_congr (fun s hs ↦ derivWithin_of_isOpen hJ hs) (derivWithin_of_isOpen hJ ht), derivWithin_of_isOpen hJ ht]
  -- the right side, in the coordinate frame
  have hvel : ∀ i, mvfderiv I (fun p ↦ z p i) (e.symm (y t)) (mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ e.symm (y s)) t (1 : ℝ)) = (w t).2 i := fun i ↦ by
    have h1 := GeodesicFlow.mvfderiv_velocity (γ := fun s ↦ e.symm (y s)) (t := t) (f := fun p ↦ z p i)
      ((hc.contMDiffAt (hJ.mem_nhds ht)).mdifferentiableAt (by simp))
      (((contMDiffOn_coord z i).contMDiffAt (e.open_source.mem_nhds hx)).mdifferentiableAt (by simp))
    refine h1.trans ?_
    have h2 : (fun s ↦ z (e.symm (y s)) i) =ᶠ[𝓝 t] fun s ↦ y s i := by
      filter_upwards [hJ.mem_nhds ht] with s hs
      exact congrFun (e.right_inv (hwt s hs)) i
    rw [h2.deriv_eq, (hy1 t ht i).deriv]
  change deriv (deriv fun s ↦ f (e.symm (y s))) t = _
  rw [← hleft, hchain]
  have hcd : ∀ k, z.coordDeriv k f (e.symm (y t)) = partialDeriv k (fun u ↦ f (e.symm u)) (y t) := fun k ↦ by
    rw [LocalCoordinates.coordDeriv, hzx]
  refine Eq.trans ?_ ((eq_sum_apply_coordVector z hx (D.hessian f (e.symm (y t))) _ _).trans
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [hvel i, hvel j, hΓ.apply_coordVector f _ hx, coordDeriv_coordDeriv z hx, hzx])).symm
  simp only [hcd, hd2, hd1 _ ht, sub_mul, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [neg_add_eq_sub]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Local solutions of the equation of geodesics in any chart, with prescribed initial time,
position and velocity. The solution `w` is the pair (position, velocity), and its position gives a
geodesic. -/
theorem GeodesicFlow.solve (D : HessianConnection I S) {n : ℕ} (z : LocalCoordinates I S n)
    {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D.hessian Γ) (t₀ : ℝ) {y₀ : Fin n → ℝ}
    (hy₀ : y₀ ∈ z.toOpenPartialHomeomorph.target) (v₀ : Fin n → ℝ) :
    ∃ ε > (0 : ℝ), ∃ w : ℝ → (Fin n → ℝ) × (Fin n → ℝ), w t₀ = (y₀, v₀) ∧ ContDiffOn ℝ ∞ w (Set.Ioo (t₀ - ε) (t₀ + ε)) ∧
      (∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), (w t).1 ∈ z.toOpenPartialHomeomorph.target ∧
        HasDerivAt w (GeodesicFlow.field z Γ (w t)) t) ∧
      IsGeodesicOn D (fun t ↦ z.toOpenPartialHomeomorph.symm (w t).1) (Set.Ioo (t₀ - ε) (t₀ + ε)) := by
  have hU : IsOpen (z.toOpenPartialHomeomorph.target ×ˢ (Set.univ : Set (Fin n → ℝ))) := z.toOpenPartialHomeomorph.open_target.prod isOpen_univ
  have hF := GeodesicFlow.contDiffOn_field hΓ
  have hF₀ : ContDiffAt ℝ 1 (GeodesicFlow.field z Γ) (y₀, v₀) :=
    (hF.contDiffAt (hU.mem_nhds ⟨hy₀, Set.mem_univ _⟩)).of_le (by simp)
  obtain ⟨w, hw₀, δ, hδ, hw⟩ := hF₀.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  have hcont : ContinuousAt w t₀ := (hw t₀ ⟨by linarith, by linarith⟩).continuousAt
  have hev : ∀ᶠ t in 𝓝 t₀, w t ∈ z.toOpenPartialHomeomorph.target ×ˢ (Set.univ : Set (Fin n → ℝ)) :=
    hcont.eventually_mem (hU.mem_nhds (by rw [hw₀]; exact ⟨hy₀, Set.mem_univ _⟩))
  obtain ⟨η, hη, hηw⟩ := Metric.eventually_nhds_iff.1 hev
  have hm : 0 < min δ η := lt_min hδ hη
  have h1 := min_le_left δ η
  have h2 := min_le_right δ η
  have hmem : ∀ t ∈ Set.Icc (t₀ - min δ η / 2) (t₀ + min δ η / 2), w t ∈ z.toOpenPartialHomeomorph.target ×ˢ (Set.univ : Set (Fin n → ℝ)) := by
    intro t ht
    refine hηw ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hder : ∀ t ∈ Set.Icc (t₀ - min δ η / 2) (t₀ + min δ η / 2), HasDerivAt w (GeodesicFlow.field z Γ (w t)) t := fun t ht ↦
    hw t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsm : ContDiffOn ℝ ∞ w (Set.Icc (t₀ - min δ η / 2) (t₀ + min δ η / 2)) :=
    ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤) (f := fun _ ↦ GeodesicFlow.field z Γ)
      (hF.comp contDiff_snd.contDiffOn fun p hp ↦ hp.2) (fun t ht ↦ (hder t ht).hasDerivWithinAt) hmem
  have hsm' := hsm.mono Set.Ioo_subset_Icc_self
  refine ⟨min δ η / 2, by linarith, w, hw₀, hsm', fun t ht ↦ ?_, ?_⟩
  · exact ⟨(hmem t (Set.Ioo_subset_Icc_self ht)).1, hder t (Set.Ioo_subset_Icc_self ht)⟩
  · exact GeodesicFlow.isGeodesicOn_of_hasDerivAt D z hΓ hsm' (fun t ht ↦ (hmem t (Set.Ioo_subset_Icc_self ht)).1)
      fun t ht ↦ hder t (Set.Ioo_subset_Icc_self ht)

omit [IsManifold I ∞ S] in
/-- A vector is the velocity of a curve, after transport to the same base point, if the coordinates
of both agree. -/
private lemma tangentSpaceCast_velocity_eq {n : ℕ} (z : LocalCoordinates I S n) {γ : ℝ → S} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t) {x : S} (h : γ t = x) (hx : x ∈ z.source) (u : TangentSpace I x)
    (hu : ∀ i, deriv (fun s ↦ z (γ s) i) t = mvfderiv I (fun p ↦ z p i) x u) :
    tangentSpaceCast I (γ t) x (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = u := by
  subst h
  change mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ) = u
  rw [CoordinateFrame.expand z hx (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)), CoordinateFrame.expand z hx u]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hu i, GeodesicFlow.mvfderiv_velocity hγ
    (((contMDiffOn_coord z i).contMDiffAt (z.toOpenPartialHomeomorph.open_source.mem_nhds hx)).mdifferentiableAt (by simp))]

end Chart

/-! ### Existence -/

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- For every tangent vector `u` at `x` there is a geodesic near time `0` with position `x` and
velocity `u` at time `0`. The velocity is transported along `γ 0 = x`. The last three clauses are
consequences in the form of scalar tests: for bilinear forms, first derivatives and second
derivatives. -/
theorem GeodesicFlow.exists_velocity [BoundarylessManifold I S] (D : HessianConnection I S) (x : S) (u : TangentSpace I x) :
    ∃ ε > (0 : ℝ), ∃ γ : ℝ → S, IsGeodesicOn D γ (Set.Ioo (-ε) ε) ∧ γ 0 = x ∧
      tangentSpaceCast I (γ 0) x (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) = u ∧
      (∀ b : ∀ p : S, TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ,
        b (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) = b x u u) ∧
      (∀ f : C^∞⟮I, S; ℝ⟯, deriv (fun s ↦ f (γ s)) 0 = mvfderiv I f x u) ∧
      ∀ f : C^∞⟮I, S; ℝ⟯, deriv (deriv fun s ↦ f (γ s)) 0 = D.hessian f x u u := by
  obtain ⟨z, hx⟩ := (exists_localCoordinates_mem_source (I := I) x).1
  obtain ⟨Γ, hΓ⟩ := HessianConnection_exists_isChristoffelSymbol D z
  obtain ⟨ε, hε, w, hw₀, -, hw, hgeo⟩ := GeodesicFlow.solve D z hΓ 0 (z.toOpenPartialHomeomorph.map_source hx)
    fun i ↦ mvfderiv I (fun p ↦ z p i) x u
  rw [zero_sub, zero_add] at hw hgeo
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
  let γ : ℝ → S := fun t ↦ z.toOpenPartialHomeomorph.symm (w t).1
  have hγ0 : γ 0 = x := by
    change z.toOpenPartialHomeomorph.symm (w 0).1 = x
    rw [hw₀]
    exact z.toOpenPartialHomeomorph.left_inv hx
  have hγd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 := (hgeo.2.2.1.contMDiffAt (isOpen_Ioo.mem_nhds h0)).mdifferentiableAt (by simp)
  have hvel : tangentSpaceCast I (γ 0) x (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) = u := by
    refine tangentSpaceCast_velocity_eq z hγd hγ0 hx u fun i ↦ ?_
    have h2 : (fun s ↦ z (γ s) i) =ᶠ[𝓝 0] fun s ↦ (w s).1 i := by
      filter_upwards [isOpen_Ioo.mem_nhds h0] with s hs
      exact congrFun (z.toOpenPartialHomeomorph.right_inv (hw s hs).1) i
    rw [h2.deriv_eq, (hasDerivAt_pi.1 (hw 0 h0).2.fst i).deriv]
    change (w 0).2 i = _
    rw [hw₀]
  have hscal : ∀ f : C^∞⟮I, S; ℝ⟯, deriv (deriv fun s ↦ f (γ s)) 0 =
      D.hessian f (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) := ((GeodesicFlow.openAffine D isOpen_Ioo Set.ordConnected_Ioo).1 hgeo).2 0 h0
  refine ⟨ε, hε, γ, hgeo, hγ0, hvel, ?_⟩
  clear_value γ
  subst hγ0
  have hvel' : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = u := hvel
  refine ⟨fun b ↦ by rw [hvel'], fun f ↦ ?_, fun f ↦ ?_⟩
  · rw [← hvel', GeodesicFlow.mvfderiv_velocity hγd (f.contMDiff.mdifferentiable (by simp) _)]
  · rw [← hvel']
    exact hscal f

/-- Existence of geodesics: for every tangent vector `u` at `x` there is a geodesic on an open
interval around `0` with `γ_0 = x` and `γ̇_0 = u`. The last condition is written with the
derivatives of `f ∘ γ`, for the smooth functions `f` on `S`. -/
theorem HessianConnection_exists_isGeodesicOn [BoundarylessManifold I S] (D : HessianConnection I S) (x : S) (u : TangentSpace I x) :
    ∃ ε > (0 : ℝ), ∃ γ : ℝ → S, IsGeodesicOn D γ (Set.Ioo (-ε) ε) ∧ γ 0 = x ∧ ∀ f : C^∞⟮I, S; ℝ⟯, deriv (fun s ↦ f (γ s)) 0 = mvfderiv I f x u := by
  obtain ⟨ε, hε, γ, h1, h2, -, -, h3, -⟩ := GeodesicFlow.exists_velocity D x u
  exact ⟨ε, hε, γ, h1, h2, h3⟩

end Existence

end Kallenberg.Internal.StochasticGeometry
