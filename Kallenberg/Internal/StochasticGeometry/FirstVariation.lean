/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.ChartExistence
public import Kallenberg.Internal.StochasticGeometry.EnergyDerivative
public import Kallenberg.Internal.StochasticGeometry.KoszulSymbols
-- opened for the private lemma `contMDiffAt_velocity`
import all Kallenberg.Internal.StochasticGeometry.EnergyDerivative
-- opened for the private lemma `contMDiffOn_metricMatrix`
import all Kallenberg.Internal.StochasticGeometry.KoszulSymbols
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Auxiliary results: Coordinate first variation identity

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricGeodesics`: the
first variation of the energy in local coordinates. The geodesics of a metric are the curves that
solve, in all local coordinates, the equations with the coefficients `metricChristoffel`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.FirstVariation

/-! ### Calculus and algebra in coordinates -/

/-- The mixed second derivatives of a smooth function of two real variables agree, as derivatives of
the two partial derivatives. -/
private lemma exists_mixed {f : ℝ × ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ ∞ f (0, t)) :
    ∃ M : ℝ, HasDerivAt (fun s ↦ deriv (fun r ↦ f (s, r)) t) M 0 ∧ HasDerivAt (fun r ↦ deriv (fun s ↦ f (s, r)) 0) M t ∧
      HasDerivAt (deriv fun r ↦ f (0, r)) (deriv (deriv fun r ↦ f (0, r)) t) t := by
  have hd : ∀ᶠ p in 𝓝 ((0, t) : ℝ × ℝ), DifferentiableAt ℝ f p := by
    filter_upwards [(hf.of_le (m := 1) (by simp)).eventually (by simp)] with p hp
    exact hp.differentiableAt (by simp)
  have hD : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (0, t)) (0, t) :=
    ((hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hl : ∀ s r : ℝ, HasDerivAt (fun s : ℝ ↦ (s, r)) ((1, 0) : ℝ × ℝ) s := fun s r ↦
    (hasDerivAt_id s).prodMk (hasDerivAt_const s r)
  have hr : ∀ s r : ℝ, HasDerivAt (fun r : ℝ ↦ (s, r)) ((0, 1) : ℝ × ℝ) r := fun s r ↦
    (hasDerivAt_const r s).prodMk (hasDerivAt_id r)
  have hs1 : (fun s ↦ deriv (fun r ↦ f (s, r)) t) =ᶠ[𝓝 0] fun s ↦ fderiv ℝ f (s, t) (0, 1) := by
    filter_upwards [(hl 0 t).continuousAt.eventually hd] with s hs
    exact (hs.hasFDerivAt.comp_hasDerivAt t (hr s t)).deriv
  have hs2 : (fun r ↦ deriv (fun s ↦ f (s, r)) 0) =ᶠ[𝓝 t] fun r ↦ fderiv ℝ f (0, r) (1, 0) := by
    filter_upwards [(hr 0 t).continuousAt.eventually hd] with r hr'
    exact (hr'.hasFDerivAt.comp_hasDerivAt 0 (hl 0 r)).deriv
  have hs3 : (deriv fun r ↦ f (0, r)) =ᶠ[𝓝 t] fun r ↦ fderiv ℝ f (0, r) (0, 1) := by
    filter_upwards [(hr 0 t).continuousAt.eventually hd] with r hr'
    exact (hr'.hasFDerivAt.comp_hasDerivAt r (hr 0 r)).deriv
  have hsymm : fderiv ℝ (fderiv ℝ f) (0, t) (0, 1) (1, 0) = fderiv ℝ (fderiv ℝ f) (0, t) (1, 0) (0, 1) :=
    hf.isSymmSndFDerivAt (by simp) _ _
  have h1 := (hD.comp_hasDerivAt (0 : ℝ) (hl 0 t)).clm_apply (hasDerivAt_const (0 : ℝ) ((0, 1) : ℝ × ℝ))
  have h2 := (hD.comp_hasDerivAt t (hr 0 t)).clm_apply (hasDerivAt_const t ((1, 0) : ℝ × ℝ))
  have h3 := (hD.comp_hasDerivAt t (hr 0 t)).clm_apply (hasDerivAt_const t ((0, 1) : ℝ × ℝ))
  simp only [map_zero, add_zero] at h1 h2 h3
  rw [hsymm] at h2
  exact ⟨_, h1.congr_of_eventuallyEq hs1, h2.congr_of_eventuallyEq hs2,
    (h3.congr_of_eventuallyEq hs3).differentiableAt.hasDerivAt⟩

/-- The algebra of the first variation: the coefficients `D l i j` are the derivatives of the matrix
`g`, and `Γ` are the coefficients that they define. -/
private lemma sum_identity {n : ℕ} (g : Fin n → Fin n → ℝ) (D Γ : Fin n → Fin n → Fin n → ℝ) (v w a m : Fin n → ℝ)
    (hg : ∀ i j, g i j = g j i) (hD : ∀ l i j, D l i j = D l j i)
    (hΓ : ∀ l i j, 2 * ∑ k, g l k * Γ k i j = D i l j + D j i l - D l i j) :
    ∑ i, ∑ j, (((∑ l, D l i j * v l) * v i + g i j * a i) * w j + g i j * v i * m j) =
      (∑ i, ∑ j, (((∑ l, D l i j * w l) * v i + g i j * m i) * v j + g i j * v i * m j)) / 2 +
        ∑ l, w l * ∑ k, g l k * (a k + ∑ i, ∑ j, Γ k i j * v i * v j) := by
  have e1 : ∑ i, ∑ j, g i j * m i * v j = ∑ i, ∑ j, g i j * v i * m j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hg j i]; ring
  have e2 : ∑ l, w l * ∑ k, g l k * a k = ∑ i, ∑ j, g i j * a i * w j := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hg i j]; ring
  have e3 : ∑ l, w l * ∑ k, g l k * ∑ i, ∑ j, Γ k i j * v i * v j =
      ∑ l, ∑ i, ∑ j, (∑ k, g l k * Γ k i j) * (w l * v i * v j) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have e4 : ∑ i, ∑ j, (∑ l, D l i j * v l) * v i * w j = ∑ l, ∑ i, ∑ j, D i l j * (w l * v i * v j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hD i j l]; ring
  have e5 : ∑ l, ∑ i, ∑ j, D j i l * (w l * v i * v j) = ∑ l, ∑ i, ∑ j, D i l j * (w l * v i * v j) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hD i j l]; ring
  have e6 : ∑ i, ∑ j, (∑ l, D l i j * w l) * v i * v j = ∑ l, ∑ i, ∑ j, D l i j * (w l * v i * v j) := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have e7 : 2 * ∑ l, ∑ i, ∑ j, (∑ k, g l k * Γ k i j) * (w l * v i * v j) =
      ∑ l, ∑ i, ∑ j, D i l j * (w l * v i * v j) + ∑ l, ∑ i, ∑ j, D j i l * (w l * v i * v j) -
        ∑ l, ∑ i, ∑ j, D l i j * (w l * v i * v j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, hΓ]
    ring
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  rw [e1, e2, e3, e4, e6]
  rw [e5] at e7
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

/-- The derivative along a curve of a function that is smooth on the domain of local coordinates. -/
private lemma hasDerivAt_comp_curve (z : LocalCoordinates I S n) {c : ℝ → S} {s : ℝ} (hc : ContinuousAt c s) (hx : c s ∈ z.source)
    {v : Fin n → ℝ} (hv : ∀ i, HasDerivAt (fun r ↦ z (c r) i) (v i) s) {f : S → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f z.source) :
    HasDerivAt (fun r ↦ f (c r)) (∑ l, z.coordDeriv l f (c s) * v l) s := by
  let e := z.toOpenPartialHomeomorph
  let F : (Fin n → ℝ) → ℝ := fun y ↦ f (e.symm y)
  have hF : ContDiffAt ℝ ∞ F (e (c s)) :=
    (hf.comp z.contMDiffOn_symm fun y hy ↦ e.map_target hy).contDiffOn.contDiffAt (e.open_target.mem_nhds (e.map_source hx))
  have hF' : HasFDerivAt F (fderiv ℝ F (e (c s))) (e (c s)) := (hF.differentiableAt (by simp)).hasFDerivAt
  have hv' : HasDerivAt (fun r ↦ e (c r)) v s := hasDerivAt_pi.2 hv
  have hd : HasDerivAt (fun r ↦ F (e (c r))) (fderiv ℝ F (e (c s)) v) s :=
    HasFDerivAt.comp_hasDerivAt (f := fun r ↦ e (c r)) s hF' hv'
  have he : fderiv ℝ F (e (c s)) v = ∑ l, z.coordDeriv l f (c s) * v l := by
    have hsum : v = ∑ l, v l • (Pi.single l (1 : ℝ) : Fin n → ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  rw [← he]
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually_mem (e.open_source.mem_nhds hx)] with r hr
  change f (c r) = f (e.symm (e (c r)))
  rw [e.left_inv hr]

/-- The coordinates of the velocity of a curve are the derivatives of its coordinates. -/
private lemma mvfderiv_velocity (z : LocalCoordinates I S n) {c : ℝ → S} {s : ℝ} (hc : MDifferentiableAt 𝓘(ℝ, ℝ) I c s) (hx : c s ∈ z.source)
    (i : Fin n) : mvfderiv I (fun y ↦ z y i) (c s) (mfderiv 𝓘(ℝ, ℝ) I c s (1 : ℝ)) = deriv (fun r ↦ z (c r) i) s := by
  have hz : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ z y i) (c s) := by
    have hproj : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞ (fun v : Fin n → ℝ ↦ v i) := (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).contMDiff
    exact ((hproj.comp_contMDiffOn z.contMDiffOn).contMDiffAt
      (z.toOpenPartialHomeomorph.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  have h := mvfderiv_comp_apply (I := I) (I' := 𝓘(ℝ, ℝ)) (f := c) (g := fun y ↦ z y i) s hz hc (1 : ℝ)
  refine h.symm.trans ?_
  rw [mvfderiv_eq_fderiv]
  rfl

/-- The two families of curves of a smooth map of two variables are differentiable. -/
private lemma mdifferentiableAt_slices {h : ℝ → ℝ → S} {s t : ℝ}
    (hh : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (fun p : ℝ × ℝ ↦ h p.1 p.2) (s, t)) :
    MDifferentiableAt 𝓘(ℝ, ℝ) I (h s) t ∧ MDifferentiableAt 𝓘(ℝ, ℝ) I (fun r ↦ h r t) s := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 (fun r : ℝ ↦ (s, r)) t := (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
  have h2 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) 1 (fun r : ℝ ↦ (r, t)) s := (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
  exact ⟨(ContMDiffAt.comp t hh h1).mdifferentiableAt (by simp), (ContMDiffAt.comp s hh h2).mdifferentiableAt (by simp)⟩

/-! ### The equations of motion and the first variation -/

variable [IsManifold I ∞ S]

/-- The equations of motion `q̈^k = -∑_{i,j} Γ^k_{ij} q̇^i q̇^j` at the time `t`, for the
coordinates `q = z(γ)` of a curve `γ` and the coefficients `metricChristoffel` of the metric `ρ`.
They are meant for a time when `γ` is in the domain of the coordinates. -/
def IsMotionAt {n : ℕ} (z : LocalCoordinates I S n) (ρ : SmoothRiemannianMetric I S) (γ : ℝ → S) (t : ℝ) : Prop :=
  ∀ k, deriv (deriv fun r ↦ z (γ r) k) t =
    -∑ i, ∑ j, z.metricChristoffel ρ k i j (γ t) * deriv (fun r ↦ z (γ r) i) t * deriv (fun r ↦ z (γ r) j) t

/-- The residual of the equations of motion with the index lowered:
`∑_k ρ_{lk} (q̈^k + ∑_{i,j} Γ^k_{ij} q̇^i q̇^j)`, for the coordinates `q = z(γ)`. -/
noncomputable def residual (z : LocalCoordinates I S n) (ρ : SmoothRiemannianMetric I S) (γ : ℝ → S) (l : Fin n) (t : ℝ) : ℝ :=
  ∑ k, z.metricMatrix ρ (γ t) l k * (deriv (deriv fun r ↦ z (γ r) k) t +
    ∑ i, ∑ j, z.metricChristoffel ρ k i j (γ t) * deriv (fun r ↦ z (γ r) i) t * deriv (fun r ↦ z (γ r) j) t)

/-- The boundary function `ρ(∂_t h, ∂_s h)` at `s = 0` of a family of curves `h s`. It does not
depend on coordinates. -/
noncomputable def boundary (ρ : SmoothRiemannianMetric I S) (h : ℝ → ℝ → S) (t : ℝ) : ℝ :=
  ρ.inner (h 0 t) (mfderiv 𝓘(ℝ, ℝ) I (h 0) t (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ h s t) 0 (1 : ℝ))

/-- The equations of motion hold at a time iff the lowered residual vanishes, since the matrix of
the metric is invertible. -/
theorem motion_iff_residual (z : LocalCoordinates I S n) (ρ : SmoothRiemannianMetric I S) {γ : ℝ → S} {t : ℝ} (hx : γ t ∈ z.source) :
    IsMotionAt z ρ γ t ↔ ∀ l, residual z ρ γ l t = 0 := by
  let G := z.metricMatrix ρ (γ t)
  let u : Fin n → ℝ := fun k ↦ deriv (deriv fun r ↦ z (γ r) k) t +
    ∑ i, ∑ j, z.metricChristoffel ρ k i j (γ t) * deriv (fun r ↦ z (γ r) i) t * deriv (fun r ↦ z (γ r) j) t
  have h1 : IsMotionAt z ρ γ t ↔ u = 0 := by
    rw [funext_iff]
    exact forall_congr' fun k ↦ eq_neg_iff_add_eq_zero
  have h2 : (∀ l, residual z ρ γ l t = 0) ↔ G.mulVec u = 0 := by
    rw [funext_iff]
    rfl
  rw [h1, h2]
  refine ⟨fun h ↦ by rw [h, Matrix.mulVec_zero], fun h ↦ ?_⟩
  have h3 : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ (KoszulSymbols.unit ρ z hx)
  rw [← Matrix.one_mulVec u, ← h3, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

/-- The lowered residual at a time depends only on the curve near this time. -/
private lemma residual_congr (z : LocalCoordinates I S n) (ρ : SmoothRiemannianMetric I S) {γ η : ℝ → S} {t : ℝ} (h : γ =ᶠ[𝓝 t] η) (l : Fin n) :
    residual z ρ γ l t = residual z ρ η l t := by
  have h1 : ∀ k, (fun r ↦ z (γ r) k) =ᶠ[𝓝 t] fun r ↦ z (η r) k := fun k ↦ h.mono fun r hr ↦ by simp only [hr]
  simp only [residual, h.eq_of_nhds, (h1 _).deriv_eq, (h1 _).deriv.deriv_eq]

/-- The value of a metric at two tangent vectors, in terms of their coordinates. -/
private lemma inner_eq_sum (z : LocalCoordinates I S n) (ρ : SmoothRiemannianMetric I S) {x : S} (hx : x ∈ z.source) {u v : TangentSpace I x}
    {a b : Fin n → ℝ} (hu : ∀ i, mvfderiv I (fun y ↦ z y i) x u = a i) (hv : ∀ i, mvfderiv I (fun y ↦ z y i) x v = b i) :
    ρ.inner x u v = ∑ i, ∑ j, z.metricMatrix ρ x i j * a i * b j := by
  rw [eq_sum_apply_coordVector z hx (ρ.inner x) u v]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hu, hv, ← mul_assoc]
  rfl

/-- **First variation identity in local coordinates.** For a family of curves `h s`, smooth near
`(0, t)`, with `h 0 t` in the domain of the coordinates: the derivative in `t` of `ρ(∂_t h, ∂_s h)`
at `s = 0` is the derivative in `s` of the energy density, plus the sum of the products of the
coordinates of `∂_s h` and of the lowered residual of the equations of motion. -/
theorem hasDerivAt_boundary (ρ : SmoothRiemannianMetric I S) (z : LocalCoordinates I S n) {h : ℝ → ℝ → S} {t : ℝ}
    (hh : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ ↦ h p.1 p.2) (0, t)) (hx : h 0 t ∈ z.source) :
    HasDerivAt (boundary ρ h) (deriv (fun s ↦ EnergyDerivative.density ρ h s t) 0 +
      ∑ l, deriv (fun s ↦ z (h s t) l) 0 * residual z ρ (h 0) l t) t := by
  have ho : IsOpen z.source := z.toOpenPartialHomeomorph.open_source
  have hq : ∀ i, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ z (h p.1 p.2) i) (0, t) := fun i ↦ by
    have hproj : ContMDiff 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞ (fun v : Fin n → ℝ ↦ v i) := (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).contMDiff
    have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ z y i) (h 0 t) := (hproj.comp_contMDiffOn z.contMDiffOn).contMDiffAt (ho.mem_nhds hx)
    exact (ContMDiffAt.comp ((0, t) : ℝ × ℝ) h1 hh).contDiffAt
  have hl : ContinuousAt (fun s : ℝ ↦ ((s, t) : ℝ × ℝ)) 0 := by fun_prop
  have hr : ContinuousAt (fun r : ℝ ↦ ((0, r) : ℝ × ℝ)) t := by fun_prop
  have hct : ContinuousAt (h 0) t := ContinuousAt.comp (f := fun r : ℝ ↦ ((0, r) : ℝ × ℝ)) hh.continuousAt hr
  have hcs : ContinuousAt (fun s ↦ h s t) 0 := ContinuousAt.comp (f := fun s : ℝ ↦ ((s, t) : ℝ × ℝ)) hh.continuousAt hl
  let v : Fin n → ℝ := fun i ↦ deriv (fun r ↦ z (h 0 r) i) t
  let w : Fin n → ℝ := fun i ↦ deriv (fun s ↦ z (h s t) i) 0
  let a : Fin n → ℝ := fun i ↦ deriv (deriv fun r ↦ z (h 0 r) i) t
  let D : Fin n → Fin n → Fin n → ℝ := fun l i j ↦ z.coordDeriv l (fun y ↦ z.metricMatrix ρ y i j) (h 0 t)
  choose m hm1 hm2 hm3 using fun i ↦ exists_mixed (hq i)
  have hv : ∀ i, HasDerivAt (fun r ↦ z (h 0 r) i) (v i) t := fun i ↦
    (((hq i).differentiableAt (by simp)).comp t (f := fun r : ℝ ↦ ((0, r) : ℝ × ℝ)) (by fun_prop)).hasDerivAt
  have hw : ∀ i, HasDerivAt (fun s ↦ z (h s t) i) (w i) 0 := fun i ↦
    (((hq i).differentiableAt (by simp)).comp (0 : ℝ) (f := fun s : ℝ ↦ ((s, t) : ℝ × ℝ)) (by fun_prop)).hasDerivAt
  have hGt : ∀ i j, HasDerivAt (fun r ↦ z.metricMatrix ρ (h 0 r) i j) (∑ l, D l i j * v l) t := fun i j ↦
    hasDerivAt_comp_curve z hct hx hv (contMDiffOn_metricMatrix ρ z i j)
  have hGs : ∀ i j, HasDerivAt (fun s ↦ z.metricMatrix ρ (h s t) i j) (∑ l, D l i j * w l) 0 := fun i j ↦
    hasDerivAt_comp_curve z hcs hx hw (contMDiffOn_metricMatrix ρ z i j)
  have hnear : ∀ᶠ p in 𝓝 ((0, t) : ℝ × ℝ), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 1 (fun p : ℝ × ℝ ↦ h p.1 p.2) p ∧ h p.1 p.2 ∈ z.source := by
    have : IsManifold I 1 S := IsManifold.of_le (n := ∞) (by simp)
    exact ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hh.of_le (by simp))).and (hh.continuousAt.eventually_mem (ho.mem_nhds hx))
  -- the energy density in coordinates
  have hdens : (fun s ↦ EnergyDerivative.density ρ h s t) =ᶠ[𝓝 0] fun s ↦
      (∑ i, ∑ j, z.metricMatrix ρ (h s t) i j * deriv (fun r ↦ z (h s r) i) t * deriv (fun r ↦ z (h s r) j) t) / 2 := by
    filter_upwards [hl.eventually hnear] with s hs
    have h1 := mvfderiv_velocity z (mdifferentiableAt_slices hs.1).1 hs.2
    exact congrArg (· / 2) (inner_eq_sum z ρ hs.2 h1 h1)
  -- the boundary function in coordinates
  have hbound : boundary ρ h =ᶠ[𝓝 t] fun r ↦
      ∑ i, ∑ j, z.metricMatrix ρ (h 0 r) i j * deriv (fun r ↦ z (h 0 r) i) r * deriv (fun s ↦ z (h s r) j) 0 := by
    filter_upwards [hr.eventually hnear] with r hs
    exact inner_eq_sum z ρ hs.2 (mvfderiv_velocity z (mdifferentiableAt_slices hs.1).1 hs.2)
      (mvfderiv_velocity z (c := fun s ↦ h s r) (mdifferentiableAt_slices hs.1).2 hs.2)
  have hd1 : HasDerivAt (fun s ↦ EnergyDerivative.density ρ h s t)
      ((∑ i, ∑ j, (((∑ l, D l i j * w l) * v i + z.metricMatrix ρ (h 0 t) i j * m i) * v j + z.metricMatrix ρ (h 0 t) i j * v i * m j)) / 2) 0 :=
    (HasDerivAt.div_const (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      ((hGs i j).fun_mul (hm1 i)).fun_mul (hm1 j)) 2).congr_of_eventuallyEq hdens
  have hd2 : HasDerivAt (boundary ρ h)
      (∑ i, ∑ j, (((∑ l, D l i j * v l) * v i + z.metricMatrix ρ (h 0 t) i j * a i) * w j + z.metricMatrix ρ (h 0 t) i j * v i * m j)) t :=
    (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
      ((hGt i j).fun_mul (hm3 i)).fun_mul (hm2 j)).congr_of_eventuallyEq hbound
  rw [hd1.deriv]
  convert hd2 using 1
  refine (sum_identity (fun i j ↦ z.metricMatrix ρ (h 0 t) i j) D (fun k i j ↦ z.metricChristoffel ρ k i j (h 0 t)) v w a m
    (fun i j ↦ ρ.symm (h 0 t) _ _) (fun l i j ↦ ?_) fun l i j ↦ KoszulSymbols.lower ρ z hx l i j).symm
  exact congrArg (fun f ↦ z.coordDeriv l f (h 0 t)) (funext fun y ↦ ρ.symm y _ _)

/-- The boundary function is continuous at every time where the family is smooth, without
coordinates. -/
theorem continuousAt_boundary (ρ : SmoothRiemannianMetric I S) {h : ℝ → ℝ → S} {t : ℝ}
    (hh : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ ↦ h p.1 p.2) (0, t)) : ContinuousAt (boundary ρ h) t := by
  have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have : IsManifold I 2 S := IsManifold.of_le (n := ∞) h2
  have hv := EnergyDerivative.contMDiffAt_velocity (hh.of_le h2)
  have hswap : ∀ p : ℝ × ℝ, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) p := fun p ↦
    (contDiff_snd.prodMk contDiff_fst).contMDiff.contMDiffAt
  have hh' : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun p : ℝ × ℝ ↦ (fun r s ↦ h s r) p.1 p.2) (t, 0) :=
    ContMDiffAt.comp ((t, 0) : ℝ × ℝ) (hh.of_le h2) ((hswap (t, 0)).of_le h2)
  have hw0 := EnergyDerivative.contMDiffAt_velocity (h := fun r s ↦ h s r) hh'
  have hw : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I.tangent 1
      (fun p : ℝ × ℝ ↦ Bundle.TotalSpace.mk' E (E := (TangentSpace I : S → Type _)) (h p.1 p.2)
        (mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ h s p.2) p.1 (1 : ℝ))) (0, t) :=
    ContMDiffAt.comp_of_eq (x := ((0, t) : ℝ × ℝ)) hw0 ((hswap (0, t)).of_le (by simp)) rfl
  have hρ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) 1
      (fun p : ℝ × ℝ ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (h p.1 p.2) (ρ.inner (h p.1 p.2))) (0, t) :=
    ((ρ.contMDiff.of_le (by exact_mod_cast le_top)).contMDiffAt).comp ((0, t) : ℝ × ℝ) (hh.of_le (by simp))
  have happ := ContMDiffAt.clm_bundle_apply₂ (E₁ := (TangentSpace I : S → Type _)) (E₂ := (TangentSpace I : S → Type _))
    (E₃ := Bundle.Trivial S ℝ) (F₁ := E) (F₂ := E) (F₃ := ℝ) hρ hv hw
  have hsnd := (Bundle.contMDiffAt_totalSpace.1 happ).2
  have hr : ContinuousAt (fun r : ℝ ↦ ((0, r) : ℝ × ℝ)) t := by fun_prop
  exact ContinuousAt.comp (f := fun r : ℝ ↦ ((0, r) : ℝ × ℝ)) hsnd.continuousAt hr

/-- The boundary function vanishes at a time when the points `h s t` do not move. -/
theorem boundary_eq_zero (ρ : SmoothRiemannianMetric I S) {h : ℝ → ℝ → S} {t : ℝ} {x : S} (ht : ∀ᶠ s in 𝓝 (0 : ℝ), h s t = x) :
    boundary ρ h t = 0 := by
  have h1 : (fun s ↦ h s t) =ᶠ[𝓝 0] fun _ ↦ x := ht
  have h0 : mfderiv 𝓘(ℝ, ℝ) I (fun s ↦ h s t) 0 (1 : ℝ) = 0 := by
    rw [h1.mfderiv_eq, mfderiv_const, ContinuousLinearMap.comp_zero]
    rfl
  rw [boundary, h0]
  exact map_zero _

/-- **First variation formula.** For a smooth family of curves with fixed endpoints, the integral of
the derivative of the energy density is minus the integral of a function `r`, if `r` is given at
every interior time, in some local coordinates, by the products of the coordinates of `∂_s h` and of
the lowered residual of the equations of motion. -/
theorem integral_eq_neg (ρ : SmoothRiemannianMetric I S) {a b : ℝ} (hab : a ≤ b) {h : ℝ → ℝ → S}
    (hh : ∀ t ∈ Set.Icc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ ↦ h p.1 p.2) (0, t)) {x y : S}
    (hend : ∀ᶠ s in 𝓝 (0 : ℝ), h s a = x ∧ h s b = y) {r : ℝ → ℝ} (hr : ContinuousOn r (Set.Icc a b))
    (hloc : ∀ t ∈ Set.Ioo a b, ∃ (n : ℕ) (z : LocalCoordinates I S n), h 0 t ∈ z.source ∧
      r t = ∑ l, deriv (fun s ↦ z (h s t) l) 0 * residual z ρ (h 0) l t) :
    ∫ t in a..b, deriv (fun s ↦ EnergyDerivative.density ρ h s t) 0 = -∫ t in a..b, r t := by
  have hL := ((EnergyDerivative.differentiate ρ hab hh).1.intervalIntegrable_of_Icc (μ := volume) hab)
  have hr' := hr.intervalIntegrable_of_Icc (μ := volume) hab
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun t ht ↦ (continuousAt_boundary ρ (hh t ht)).continuousWithinAt)
    (fun t ht ↦ by
      obtain ⟨n, z, hx, hrt⟩ := hloc t ht
      have h2 := hasDerivAt_boundary ρ z (hh t (Set.Ioo_subset_Icc_self ht)) hx
      rwa [← hrt] at h2) (hL.add hr')
  rw [boundary_eq_zero ρ (hend.mono fun s hs ↦ hs.1), boundary_eq_zero ρ (hend.mono fun s hs ↦ hs.2), sub_zero,
    intervalIntegral.integral_add hL hr'] at h1
  linarith

/-! ### Variations in one chart and the criterion -/

omit [IsManifold I ∞ S] in
/-- The coordinates of a smooth curve are smooth at a time when the curve is in their domain. -/
private lemma contDiffAt_coord_curve (z : LocalCoordinates I S n) {γ : ℝ → S} {t : ℝ} (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t) (hx : γ t ∈ z.source) :
    ContDiffAt ℝ ∞ (fun r ↦ z (γ r)) t :=
  (ContMDiffAt.comp t (z.contMDiffOn.contMDiffAt (z.toOpenPartialHomeomorph.open_source.mem_nhds hx)) hγ).contDiffAt

/-- The lowered residual of a smooth curve is continuous at the times when the curve is in the
domain of the coordinates. -/
private lemma continuousAt_residual (z : LocalCoordinates I S n) (ρ : SmoothRiemannianMetric I S) {γ : ℝ → S} {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t) (hx : γ t ∈ z.source) (l : Fin n) : ContinuousAt (residual z ρ γ l) t := by
  have ho : z.source ∈ 𝓝 (γ t) := z.toOpenPartialHomeomorph.open_source.mem_nhds hx
  have hderiv : ∀ f : ℝ → ℝ, ContDiffAt ℝ ∞ f t → ContDiffAt ℝ ∞ (deriv f) t := fun f hf ↦
    (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hq : ∀ k, ContDiffAt ℝ ∞ (fun r ↦ z (γ r) k) t := fun k ↦ contDiffAt_pi.1 (contDiffAt_coord_curve z hγ hx) k
  have h1 : ∀ k, ContinuousAt (deriv fun r ↦ z (γ r) k) t := fun k ↦ (hderiv _ (hq k)).continuousAt
  have h2 : ∀ k, ContinuousAt (deriv (deriv fun r ↦ z (γ r) k)) t := fun k ↦ (hderiv _ (hderiv _ (hq k))).continuousAt
  have h3 : ∀ k, ContinuousAt (fun r ↦ z.metricMatrix ρ (γ r) l k) t := fun k ↦
    ContinuousAt.comp (g := fun x ↦ z.metricMatrix ρ x l k) ((contMDiffOn_metricMatrix ρ z l k).contMDiffAt ho).continuousAt hγ.continuousAt
  have h4 : ∀ k i j, ContinuousAt (fun r ↦ z.metricChristoffel ρ k i j (γ r)) t := fun k i j ↦
    ContinuousAt.comp (g := z.metricChristoffel ρ k i j) ((KoszulSymbols.smooth ρ z k i j).contMDiffAt ho).continuousAt hγ.continuousAt
  unfold residual
  fun_prop

omit [IsManifold I ∞ S] in
/-- The variation of a curve in the direction of one coordinate: `z(h s t) = z(γ t) + s φ(t) e_l`
for `s` near `0`. -/
private lemma chart_variation (z : LocalCoordinates I S n) {γ : ℝ → S} (l : Fin n) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {t : ℝ}
    (hγ : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t) (hx : γ t ∈ z.source) :
    let h : ℝ → ℝ → S := fun s t ↦ z.toOpenPartialHomeomorph.symm (z (γ t) + (s * φ t) • (Pi.single l (1 : ℝ) : Fin n → ℝ))
    ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ ↦ h p.1 p.2) (0, t) ∧ h 0 t = γ t ∧ (φ t = 0 → ∀ s, h s t = γ t) ∧
      ∀ i, deriv (fun s ↦ z (h s t) i) 0 = φ t * (Pi.single l (1 : ℝ) : Fin n → ℝ) i := by
  intro h
  let e := z.toOpenPartialHomeomorph
  let Q : ℝ × ℝ → Fin n → ℝ := fun p ↦ z (γ p.2) + (p.1 * φ p.2) • (Pi.single l (1 : ℝ) : Fin n → ℝ)
  have hQ : ContDiffAt ℝ ∞ Q (0, t) := by
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ z (γ p.2)) (0, t) :=
      ContDiffAt.comp (g := fun r ↦ z (γ r)) ((0, t) : ℝ × ℝ) (contDiffAt_coord_curve z hγ hx) contDiffAt_snd
    exact h1.add ((contDiff_fst.mul (hφ.comp contDiff_snd)).smul contDiff_const).contDiffAt
  have hQ0 : Q (0, t) = e (γ t) := by
    simp only [Q, zero_mul, zero_smul, add_zero]
    rfl
  have ht : e.target ∈ 𝓝 (e (γ t)) := e.open_target.mem_nhds (e.map_source hx)
  refine ⟨ContMDiffAt.comp_of_eq (x := ((0, t) : ℝ × ℝ)) (z.contMDiffOn_symm.contMDiffAt ht) hQ.contMDiffAt hQ0, ?_, fun h0 s ↦ ?_, fun i ↦ ?_⟩
  · exact (congrArg e.symm hQ0).trans (e.left_inv hx)
  · change e.symm (z (γ t) + (s * φ t) • (Pi.single l (1 : ℝ) : Fin n → ℝ)) = γ t
    rw [h0, mul_zero, zero_smul, add_zero]
    exact e.left_inv hx
  · have hc : ContinuousAt (fun s : ℝ ↦ Q (s, t)) 0 :=
      ContinuousAt.comp (f := fun s : ℝ ↦ ((s, t) : ℝ × ℝ)) hQ.continuousAt (by fun_prop)
    have hev : (fun s ↦ z (h s t) i) =ᶠ[𝓝 0] fun s ↦ z (γ t) i + s * φ t * (Pi.single l (1 : ℝ) : Fin n → ℝ) i := by
      filter_upwards [hc.eventually_mem (by rw [hQ0]; exact ht)] with s hs
      exact congrFun (e.right_inv hs) i
    rw [hev.deriv_eq]
    simp

/-- A geodesic of the metric satisfies the equations of motion in all local coordinates, at the
times when it is in their domain. Neither finite dimension, nor absence of boundary, nor separation
of the manifold is assumed. -/
theorem motion_of_isMetricGeodesicOn (ρ : SmoothRiemannianMetric I S) {γ : ℝ → S} {J : Set ℝ} (hγ : IsMetricGeodesicOn ρ γ J) {t₀ : ℝ} (ht₀ : t₀ ∈ J)
    (z : LocalCoordinates I S n) (hx : γ t₀ ∈ z.source) : IsMotionAt z ρ γ t₀ := by
  obtain ⟨ho, -, hg, hcrit⟩ := hγ
  rw [motion_iff_residual z ρ hx]
  by_contra! hne
  obtain ⟨l, hl⟩ := hne
  have hgt : ∀ t ∈ J, ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ t := fun t ht ↦ hg.contMDiffAt (ho.mem_nhds ht)
  let c := residual z ρ γ l t₀
  -- an interval around the time where the residual has a constant sign
  have hW : ∀ᶠ t in 𝓝 t₀, t ∈ J ∧ γ t ∈ z.source ∧ 0 < c * residual z ρ γ l t :=
    (ho.eventually_mem ht₀).and (((hgt t₀ ht₀).continuousAt.eventually_mem (z.toOpenPartialHomeomorph.open_source.mem_nhds hx)).and
      (((continuousAt_residual z ρ (hgt t₀ ht₀) hx l).const_mul c).eventually_const_lt (mul_self_pos.2 hl)))
  obtain ⟨ε, hε, hW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hW
  rw [Real.closedBall_eq_Icc] at hW
  set a := t₀ - ε
  set b := t₀ + ε
  have hab : a < b := by
    simp only [a, b]
    linarith
  -- the variation in the direction `l`, with a bump that vanishes at the endpoints
  let φ : ℝ → ℝ := fun t ↦ c * ((t - a) * (b - t))
  have hφ : ContDiff ℝ ∞ φ := by fun_prop
  let h : ℝ → ℝ → S := fun s t ↦ z.toOpenPartialHomeomorph.symm (z (γ t) + (s * φ t) • (Pi.single l (1 : ℝ) : Fin n → ℝ))
  have hvar : ∀ t ∈ Set.Icc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ ↦ h p.1 p.2) (0, t) ∧ h 0 t = γ t ∧
      (φ t = 0 → ∀ s, h s t = γ t) ∧ ∀ i, deriv (fun s ↦ z (h s t) i) 0 = φ t * (Pi.single l (1 : ℝ) : Fin n → ℝ) i := fun t ht ↦
    chart_variation z l hφ (hgt t (hW ht).1) (hW ht).2.1
  have hend : ∀ᶠ s in 𝓝 (0 : ℝ), h s a = γ a ∧ h s b = γ b := Eventually.of_forall fun s ↦
    ⟨(hvar a (Set.left_mem_Icc.2 hab.le)).2.2.1 (by simp [φ]) s, (hvar b (Set.right_mem_Icc.2 hab.le)).2.2.1 (by simp [φ]) s⟩
  let r : ℝ → ℝ := fun t ↦ φ t * residual z ρ γ l t
  have hr : ContinuousOn r (Set.Icc a b) := fun t ht ↦
    (hφ.continuous.continuousAt.mul (continuousAt_residual z ρ (hgt t (hW ht).1) (hW ht).2.1 l)).continuousWithinAt
  have h1 := integral_eq_neg ρ hab.le (fun t ht ↦ (hvar t ht).1) hend hr fun t ht ↦ by
    have ht' := Set.Ioo_subset_Icc_self ht
    refine ⟨n, z, ?_, ?_⟩
    · rw [(hvar t ht').2.1]
      exact (hW ht').2.1
    · have hγh : (h 0) =ᶠ[𝓝 t] γ := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu using (hvar u hu).2.1
      rw [Finset.sum_eq_single l]
      · rw [(hvar t ht').2.2.2 l, Pi.single_eq_same, mul_one, residual_congr z ρ hγh]
      · intro i _ hi
        rw [(hvar t ht').2.2.2 i, Pi.single_eq_of_ne hi, mul_zero, zero_mul]
      · exact fun hn ↦ (hn (Finset.mem_univ l)).elim
  have h2 := (hcrit a b hab.le (fun t ht ↦ (hW ht).1) h (fun t ht ↦ (hvar t ht).1) (fun t ht ↦ (hvar t ht).2.1) hend).unique
    (EnergyDerivative.differentiate ρ hab.le fun t ht ↦ (hvar t ht).1).2
  have h3 : 0 < ∫ t in a..b, r t := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hr.intervalIntegrable_of_Icc hab.le) (fun t ht ↦ ?_) hab
    have h4 : r t = (t - a) * (b - t) * (c * residual z ρ γ l t) := by
      simp only [r, φ]
      ring
    rw [h4]
    exact mul_pos (mul_pos (sub_pos.2 ht.1) (sub_pos.2 ht.2)) (hW (Set.Ioo_subset_Icc_self ht)).2.2
  linarith [h2.trans h1]

/-- **Coordinate criterion.** On an open interval, a smooth curve is a geodesic of the metric iff it
satisfies the equations of motion with the coefficients `metricChristoffel` in all local
coordinates, at the times when it is in their domain. -/
theorem criterion [FiniteDimensional ℝ E] [BoundarylessManifold I S] (ρ : SmoothRiemannianMetric I S) {γ : ℝ → S} {J : Set ℝ}
    (ho : IsOpen J) (hc : J.OrdConnected) (hg : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ J) :
    IsMetricGeodesicOn ρ γ J ↔ ∀ t ∈ J, ∀ n (z : LocalCoordinates I S n), γ t ∈ z.source → IsMotionAt z ρ γ t := by
  refine ⟨fun h t ht n z hx ↦ motion_of_isMetricGeodesicOn ρ h ht z hx, fun hm ↦ ⟨ho, hc, hg, fun a b hab hsub h hh h0 hend ↦ ?_⟩⟩
  have h1 := integral_eq_neg ρ hab hh hend (r := fun _ ↦ 0) continuousOn_const fun t ht ↦ by
    have ht' := Set.Ioo_subset_Icc_self ht
    obtain ⟨z, hx⟩ := (exists_localCoordinates_mem_source (I := I) (γ t)).1
    have hγh : (h 0) =ᶠ[𝓝 t] γ := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu using h0 u hu
    refine ⟨_, z, by rwa [h0 t ht'], (Finset.sum_eq_zero fun l _ ↦ ?_).symm⟩
    rw [residual_congr z ρ hγh, (motion_iff_residual z ρ hx).1 (hm t (hsub ht') _ z hx) l, mul_zero]
  have h2 := (EnergyDerivative.differentiate ρ hab hh).2
  simp only [intervalIntegral.integral_zero, neg_zero] at h1
  rwa [h1] at h2

end Kallenberg.Internal.StochasticGeometry.FirstVariation
