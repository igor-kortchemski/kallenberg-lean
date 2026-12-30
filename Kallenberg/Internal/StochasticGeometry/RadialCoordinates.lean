/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.VelocityFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Connected.Basic

/-! # Auxiliary results: Radial chart and uniqueness up to exit

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricGeodesics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Uniqueness of solutions, and local inverses -/

section Calculus

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- Two solutions of an autonomous equation with a continuously differentiable field on an open set
agree on an open connected set of times if they agree at one time. -/
private theorem eqOn_of_field {F : A → A} {O : Set A} (hO : IsOpen O) (hF : ContDiffOn ℝ 1 F O) {K : Set ℝ} (hK : IsOpen K)
    (hK' : IsPreconnected K) {f g : ℝ → A} (hf : ∀ t ∈ K, HasDerivAt f (F (f t)) t ∧ f t ∈ O)
    (hg : ∀ t ∈ K, HasDerivAt g (F (g t)) t ∧ g t ∈ O) {t₀ : ℝ} (ht₀ : t₀ ∈ K) (h : f t₀ = g t₀) : Set.EqOn f g K := by
  have hloc : ∀ t ∈ K, f t = g t → f =ᶠ[𝓝 t] g := fun t ht hfg ↦ by
    obtain ⟨C, N, hN, hLip⟩ := (hF.contDiffAt (hO.mem_nhds (hf t ht).2)).exists_lipschitzOnWith
    refine ODE_solution_unique_of_eventually (v := fun _ ↦ F) (s := fun _ ↦ N) (K := C) (.of_forall fun _ ↦ hLip) ?_ ?_ hfg
    · filter_upwards [hK.mem_nhds ht, (hf t ht).1.continuousAt.eventually_mem hN] with s hs hsN
      exact ⟨(hf s hs).1, hsN⟩
    · filter_upwards [hK.mem_nhds ht, (hg t ht).1.continuousAt.eventually_mem (hfg ▸ hN)] with s hs hsN
      exact ⟨(hg s hs).1, hsN⟩
  have hsub : K ⊆ {t | ∀ᶠ s in 𝓝 t, f s = g s} := by
    refine hK'.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨t₀, ht₀, hloc t₀ ht₀ h⟩ ?_
    rintro t ⟨htc, ht⟩
    refine hloc t ht ?_
    by_contra hne
    have h1 := ((hf t ht).1.continuousAt.ne_iff_eventually_ne (hg t ht).1.continuousAt).1 hne
    obtain ⟨s, hs, hs'⟩ := ((mem_closure_iff_frequently.1 htc).and_eventually h1).exists
    exact hs' (EventuallyEq.eq_of_nhds hs)
  exact fun t ht ↦ EventuallyEq.eq_of_nhds (hsub ht)

/-- A smooth map with derivative the identity at `0` has a smooth inverse `e`, defined on the image
of a small ball around `0`. -/
private theorem exists_inverse [CompleteSpace A] {g : A → A} {U : Set A} (hU : IsOpen U) (h0 : 0 ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    (hg' : HasFDerivAt g (ContinuousLinearMap.id ℝ A) 0) :
    ∃ (r : ℝ) (e : OpenPartialHomeomorph A A), 0 < r ∧ Metric.ball 0 r ⊆ U ∧ e.target = Metric.ball 0 r ∧ (∀ v, e.symm v = g v) ∧
      HasFDerivAt e (ContinuousLinearMap.id ℝ A) (g 0) ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target := by
  have hga : ContDiffAt ℝ ∞ g 0 := hg.contDiffAt (hU.mem_nhds h0)
  have hg1 : HasFDerivAt g ((ContinuousLinearEquiv.refl ℝ A : A ≃L[ℝ] A) : A →L[ℝ] A) 0 := hg'
  let d : OpenPartialHomeomorph A A := hga.toOpenPartialHomeomorph g hg1 (by simp)
  have hdg : ∀ v, d v = g v := fun v ↦ rfl
  have hd0 : (0 : A) ∈ d.source := hga.mem_toOpenPartialHomeomorph_source hg1 (by simp)
  have hinv : ∀ᶠ v in 𝓝 (0 : A), (fderiv ℝ g v).IsInvertible := by
    have h1 : ContinuousAt (fderiv ℝ g) 0 := (hg.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt (hU.mem_nhds h0)
    refine h1.eventually_mem (ContinuousLinearMap.isOpen_setOfPred_isInvertible.mem_nhds ?_)
    change (fderiv ℝ g 0).IsInvertible
    rw [hg1.fderiv]
    exact ContinuousLinearMap.isInvertible_equiv
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hU.eventually_mem h0).and ((d.open_source.eventually_mem hd0).and hinv))
  let e : OpenPartialHomeomorph A A := (d.restrOpen (Metric.ball 0 r) Metric.isOpen_ball).symm
  have het : e.target = Metric.ball 0 r := by
    change d.source ∩ Metric.ball 0 r = _
    exact Set.inter_eq_right.2 fun v hv ↦ (hball v hv).2.1
  have hes : ∀ v, e.symm v = g v := fun v ↦ rfl
  have hsm : ContDiffOn ℝ ∞ e.symm e.target := by
    rw [het]
    exact hg.mono fun v hv ↦ (hball v hv).1
  refine ⟨r, e, hr, fun v hv ↦ (hball v hv).1, het, hes, ?_, fun y hy ↦ ?_, hsm⟩
  · have h0t : (0 : A) ∈ e.target := by rw [het]; exact Metric.mem_ball_self hr
    have h1 : e (g 0) = 0 := e.right_inv h0t
    have h2 := e.symm.hasFDerivAt_symm (f' := ContinuousLinearEquiv.refl ℝ A) (a := g 0) (e.map_target h0t) (by
      change HasFDerivAt g _ (e (g 0))
      rw [h1]
      exact hg1)
    exact h2
  · have hy' : e y ∈ Metric.ball 0 r := het ▸ e.map_source hy
    obtain ⟨hyU, -, f', hf'⟩ := hball _ hy'
    have hd := hg.contDiffAt (hU.mem_nhds hyU)
    refine (e.symm.contDiffAt_symm (f₀' := f') hy ?_ hd).contDiffWithinAt
    rw [hf']
    exact (hd.differentiableAt (by simp)).hasFDerivAt

end Calculus

/-! ### The radial chart -/

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
variable [BoundarylessManifold I S]
variable {n : ℕ} {z : LocalCoordinates I S n} {Γ : Fin n → Fin n → Fin n → S → ℝ}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] in
/-- The field of the equation of geodesics is smooth over the target of the chart, for any smooth
coefficients. -/
private theorem contDiffOn_field_of_smooth (hΓ : ∀ k i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (Γ k i j) z.source) :
    ContDiffOn ℝ ∞ (GeodesicFlow.field z Γ) (z.toOpenPartialHomeomorph.target ×ˢ Set.univ) := by
  have hG : ∀ k i j, ContDiffOn ℝ ∞ (fun y ↦ Γ k i j (z.toOpenPartialHomeomorph.symm y)) z.toOpenPartialHomeomorph.target :=
    fun k i j ↦ contMDiffOn_iff_contDiffOn.1
      ((hΓ k i j).comp z.contMDiffOn_symm fun y hy ↦ z.toOpenPartialHomeomorph.map_target hy)
  have hv : ∀ i, ContDiff ℝ ∞ fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ w.2 i := fun i ↦ contDiff_pi.1 contDiff_snd i
  refine contDiff_snd.contDiffOn.prodMk (contDiffOn_pi.2 fun k ↦ ContDiffOn.neg ?_)
  refine ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ ?_
  exact (((hG k i j).comp contDiff_fst.contDiffOn fun w hw ↦ hw.1).mul (hv i).contDiffOn).mul (hv j).contDiffOn

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] in
/-- An affine change of time `τ ↦ t₀ + s τ` of a solution of the equation of geodesics is a
solution, with velocity multiplied by `s`. -/
private theorem hasDerivAt_rescale {w : ℝ → (Fin n → ℝ) × (Fin n → ℝ)} {t₀ s τ : ℝ}
    (hw : HasDerivAt w (GeodesicFlow.field z Γ (w (t₀ + s * τ))) (t₀ + s * τ)) :
    HasDerivAt (fun r ↦ ((w (t₀ + s * r)).1, s • (w (t₀ + s * r)).2))
      (GeodesicFlow.field z Γ ((w (t₀ + s * τ)).1, s • (w (t₀ + s * τ)).2)) τ := by
  have h1 : HasDerivAt (fun r : ℝ ↦ t₀ + s * r) s τ := by
    simpa using ((hasDerivAt_id τ).const_mul s).const_add t₀
  have h2 := HasDerivAt.scomp τ hw h1
  have h3 : HasDerivAt (fun r ↦ (w (t₀ + s * r)).1) (s • (GeodesicFlow.field z Γ (w (t₀ + s * τ))).1) τ :=
    (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt τ h2
  have h4 : HasDerivAt (fun r ↦ (w (t₀ + s * r)).2) (s • (GeodesicFlow.field z Γ (w (t₀ + s * τ))).2) τ :=
    (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt τ h2
  refine HasDerivAt.congr_deriv (HasDerivAt.prodMk h3 (HasDerivAt.const_smul s h4)) ?_
  refine Prod.ext rfl (funext fun k ↦ ?_)
  simp only [GeodesicFlow.field, Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  ring

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] in
/-- Radial coordinates at a point `x`, for smooth coefficients `Γ` in a chart `z`: a diffeomorphism
`e` between open sets of `ℝ^n`, with `e (z x) = 0` and derivative the identity at `z x`, that maps
every solution of the equation of geodesics which starts at `z x` at time `t₀` and stays in the
domain of `e` to the straight line `(t - t₀) v`, where `v` is the initial velocity. The solution is
defined on an open interval of any length. -/
theorem RadialCoordinates.exists_radialChart (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source)
    (hΓ : ∀ k i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (Γ k i j) z.source) :
    ∃ e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ),
      z x ∈ e.source ∧ e (z x) = 0 ∧
      HasFDerivAt e (ContinuousLinearMap.id ℝ _) (z x) ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ (J : Set ℝ) (t₀ : ℝ) (w : ℝ → (Fin n → ℝ) × (Fin n → ℝ)),
        IsOpen J → J.OrdConnected → t₀ ∈ J → (w t₀).1 = z x →
        (∀ t ∈ J, (w t).1 ∈ e.source ∧ HasDerivAt w (GeodesicFlow.field z Γ (w t)) t) →
        ∀ t ∈ J, e (w t).1 = (t - t₀) • (w t₀).2 := by
  obtain ⟨U, W, hU, h0U, hW, hW0, hs, hd⟩ := VelocityFlow.endpoint z hΓ (z.toOpenPartialHomeomorph.map_source hx)
  obtain ⟨r, e, hr, hrU, het, hes, he', hesm, hesm'⟩ := exists_inverse hU h0U hs hd
  have hg0 : (W 0 1).1 = z x := congrArg Prod.fst (hW0 1)
  have h0t : (0 : Fin n → ℝ) ∈ e.target := by rw [het]; exact Metric.mem_ball_self hr
  have hes0 : e.symm 0 = z x := (hes 0).trans hg0
  have hone : (1 : ℝ) ∈ Set.Ioo (-2 : ℝ) 2 := by constructor <;> norm_num
  have hzero : (0 : ℝ) ∈ Set.Ioo (-2 : ℝ) 2 := by constructor <;> norm_num
  have hsrc : ∀ y ∈ e.source, y ∈ z.toOpenPartialHomeomorph.target := fun y hy ↦ by
    have h1 : e y ∈ Metric.ball 0 r := het ▸ e.map_source hy
    have h2 := ((hW _ (hrU h1)).2 1 hone).1
    have h3 : (W (e y) 1).1 = y := (hes _).symm.trans (e.left_inv hy)
    rwa [h3] at h2
  refine ⟨e, hes0 ▸ e.map_target h0t, by rw [← hes0]; exact e.right_inv h0t, by rw [← hg0]; exact he', hesm, hesm', ?_⟩
  intro J t₀ w hJ hJ' ht₀ hw0 hw
  -- the identity at the times for which the vector `(t - t₀) v` is in the ball
  have key : ∀ t ∈ J, (t - t₀) • (w t₀).2 ∈ Metric.ball (0 : Fin n → ℝ) r → e (w t).1 = (t - t₀) • (w t₀).2 := by
    intro t ht hv
    let ℓ : ℝ → ℝ := fun τ ↦ t₀ + (t - t₀) * τ
    have hℓ : Continuous ℓ := by fun_prop
    have hK : IsPreconnected (ℓ ⁻¹' J ∩ Set.Ioo (-2 : ℝ) 2) := by
      refine Set.OrdConnected.isPreconnected (Set.OrdConnected.inter ⟨fun a ha b hb c hc ↦ ?_⟩ Set.ordConnected_Ioo)
      rcases le_total 0 (t - t₀) with h | h
      · exact hJ'.out ha hb ⟨by simp only [ℓ]; nlinarith [hc.1], by simp only [ℓ]; nlinarith [hc.2]⟩
      · exact hJ'.out hb ha ⟨by simp only [ℓ]; nlinarith [hc.2], by simp only [ℓ]; nlinarith [hc.1]⟩
    have hℓ0 : ℓ 0 = t₀ := by simp [ℓ]
    have hℓ1 : ℓ 1 = t := by simp [ℓ]
    have heq := eqOn_of_field (z.toOpenPartialHomeomorph.open_target.prod isOpen_univ)
      ((contDiffOn_field_of_smooth hΓ).of_le (by simp)) ((hJ.preimage hℓ).inter isOpen_Ioo) hK
      (f := fun τ ↦ ((w (ℓ τ)).1, (t - t₀) • (w (ℓ τ)).2)) (g := W ((t - t₀) • (w t₀).2))
      (fun τ hτ ↦ ⟨hasDerivAt_rescale (hw _ hτ.1).2, hsrc _ (hw _ hτ.1).1, Set.mem_univ _⟩)
      (fun τ hτ ↦ ⟨((hW _ (hrU hv)).2 τ hτ.2).2, ((hW _ (hrU hv)).2 τ hτ.2).1, Set.mem_univ _⟩)
      (t₀ := 0) ⟨by rw [Set.mem_preimage, hℓ0]; exact ht₀, hzero⟩ (by
        rw [hℓ0, hw0, (hW _ (hrU hv)).1])
    have h1 := congrArg Prod.fst (heq (x := 1) ⟨by rw [Set.mem_preimage, hℓ1]; exact ht, hone⟩)
    change (w (ℓ 1)).1 = _ at h1
    rw [hℓ1] at h1
    rw [h1, ← hes]
    exact e.right_inv (by rw [het]; exact hv)
  -- these times form an open and closed subset of `J`
  have hray : Continuous fun t : ℝ ↦ (t - t₀) • (w t₀).2 := by fun_prop
  have hsub : J ⊆ J ∩ (fun t : ℝ ↦ (t - t₀) • (w t₀).2) ⁻¹' Metric.ball 0 r := by
    refine hJ'.isPreconnected.subset_of_closure_inter_subset (hJ.inter (Metric.isOpen_ball.preimage hray))
      ⟨t₀, ht₀, ht₀, by simpa using hr⟩ ?_
    rintro t ⟨htc, ht⟩
    have hcont : ContinuousAt (fun s ↦ e (w s).1) t :=
      ContinuousAt.comp (f := fun s ↦ (w s).1) (e.continuousAt (hw t ht).1) (hw t ht).2.continuousAt.fst
    have h1 : e (w t).1 = (t - t₀) • (w t₀).2 := by
      by_contra hne
      have h2 := (hcont.ne_iff_eventually_ne hray.continuousAt).1 hne
      obtain ⟨s, hs, hs'⟩ := ((mem_closure_iff_frequently.1 htc).and_eventually h2).exists
      exact hs' (key s hs.1 hs.2)
    refine ⟨ht, ?_⟩
    rw [Set.mem_preimage, ← h1, ← het]
    exact e.map_source (hw t ht).1
  exact fun t ht ↦ key t ht (hsub ht).2

end Chart

end Kallenberg.Internal.StochasticGeometry
