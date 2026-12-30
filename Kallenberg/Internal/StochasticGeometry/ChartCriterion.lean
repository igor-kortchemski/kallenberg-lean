/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.Internal.StochasticCalculus.BasicCovariationChecks
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.StochasticEquations.SolutionSemimartingaleIntegrals
public import Kallenberg.Internal.StochasticGeometry.AdaptedTests
public import Kallenberg.Internal.StochasticGeometry.ChartBracket
-- opened for the private lemma `continuous_comp_of_mem`
import all Kallenberg.Internal.StochasticGeometry.ChartBracket
public import Kallenberg.Internal.StochasticGeometry.ChartDrift
public import Kallenberg.Internal.StochasticGeometry.ChristoffelForm
-- opened for the private lemmas `coordDeriv_eventuallyEq` and `coordDeriv_coordDeriv`
import all Kallenberg.Internal.StochasticGeometry.ChristoffelForm
public import Kallenberg.Internal.StochasticGeometry.CompactStops
public import Kallenberg.Internal.StochasticGeometry.FiniteBracket
public import Kallenberg.Internal.StochasticGeometry.FrameComponents
public import Kallenberg.Internal.StochasticGeometry.IntegralOrder
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
public import Kallenberg.StochasticGeometry.ManifoldIntegrals

/-! # Auxiliary results: The chart martingale criterion

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CoordinateMartingales`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### The substitution of the drift along one path -/

section Paths

/-- Substitution of `a k = -1/2 ∑ p, G k p · c p` in `∑ k, g k · a k + 1/2 ∑ p, H p · c p`, for
continuous integrands and continuous paths `c p` of locally bounded variation. -/
private lemma path_substitution {ι κ : Type*} [Fintype ι] [Fintype κ] {c : ι → ℝ≥0 → ℝ} (hc : ∀ p, Continuous (c p))
    (hv : ∀ p, LocallyBoundedVariationOn (c p) Set.univ) {g : κ → ℝ≥0 → ℝ} {G : κ → ι → ℝ≥0 → ℝ} {H : ι → ℝ≥0 → ℝ}
    (hg : ∀ k, Continuous (g k)) (hG : ∀ k p, Continuous (G k p)) (hH : ∀ p, Continuous (H p)) (t : ℝ≥0) :
    (∑ k, pathIntegral (g k) (fun s ↦ -(1 / 2 * ∑ p, pathIntegral (G k p) (c p) s)) t) + 1 / 2 * ∑ p, pathIntegral (H p) (c p) t =
      1 / 2 * ∑ p, pathIntegral (fun s ↦ H p s - ∑ k, G k p s * g k s) (c p) t := by
  have hint : ∀ (p : ι) {v : ℝ≥0 → ℝ}, Continuous v → IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure (c p)) := by
    intro p v hv
    let _ := isLocallyFiniteMeasure_pathVariationMeasure (c p)
    exact hv.integrableOn_Ioc
  have h1 : ∀ k, pathIntegral (g k) (fun s ↦ -(1 / 2 * ∑ p, pathIntegral (G k p) (c p) s)) t =
      ∑ p, -(1 / 2 * pathIntegral (fun s ↦ G k p s * g k s) (c p) t) := by
    intro k
    have e1 : (fun s ↦ -(1 / 2 * ∑ p, pathIntegral (G k p) (c p) s)) =
        fun s ↦ ∑ p, pathIntegral (fun u ↦ (-(1 / 2)) * G k p u) (c p) s := by
      funext s
      simp only [pathIntegral_const_mul]
      rw [← Finset.mul_sum, neg_mul]
    rw [e1, IntegralOrder.weightedSum c (fun p u ↦ (-(1 / 2)) * G k p u) (g k) hc hv
      (fun p ↦ continuous_const.mul (hG k p)) (hg k) t]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← neg_mul, ← pathIntegral_const_mul]
    congr 1
    funext s
    ring
  have h2 : ∀ p, pathIntegral (fun s ↦ H p s - ∑ k, G k p s * g k s) (c p) t =
      pathIntegral (H p) (c p) t - ∑ k, pathIntegral (fun s ↦ G k p s * g k s) (c p) t := by
    intro p
    rw [pathIntegral_sub (w := fun s ↦ ∑ k, G k p s * g k s) (hv p) (hc p).isRightContinuous (hint p (hH p))
      (hint p (continuous_finsetSum _ fun k _ ↦ (hG k p).mul (hg k))),
      pathIntegral_finset_sum (v := fun k s ↦ G k p s * g k s) Finset.univ (hv p) (hc p).isRightContinuous
        fun k _ ↦ hint p ((hG k p).mul (hg k))]
  rw [Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_congr rfl fun p _ ↦ h2 p, Finset.sum_comm, Finset.sum_sub_distrib]
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]
  ring

end Paths

/-! ### Coordinate derivatives of germs -/

section Germs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Functions with the same germ at a point of the domain of the coordinates have partial
derivatives with the same germ there. -/
theorem ChartCriterion.coordDeriv_eventuallyEq {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) {f g : S → ℝ}
    (h : f =ᶠ[𝓝 x] g) (i : Fin n) : z.coordDeriv i f =ᶠ[𝓝 x] z.coordDeriv i g :=
  Kallenberg.Internal.StochasticGeometry.coordDeriv_eventuallyEq z hx h i

/-- The second partial derivative in local coordinates, at a point of their domain, is that of the
function read in the coordinates. -/
theorem ChartCriterion.coordDeriv_coordDeriv {n : ℕ} (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) (f : S → ℝ) (i j : Fin n) :
    z.coordDeriv i (z.coordDeriv j f) x =
      partialDeriv i (partialDeriv j fun y ↦ f (z.toOpenPartialHomeomorph.symm y)) (z x) :=
  Kallenberg.Internal.StochasticGeometry.coordDeriv_coordDeriv z hx f i j

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S]

/-- The components in local coordinates of the Hessian `β` of a function `f` that is smooth on an
open part `W` of their domain only: `β(∂_i, ∂_j) = ∂²_{ij} f - ∑_k Γ^k_{ij} ∂_k f` on `W`. -/
theorem ChartCriterion.isHessianOn_apply_coordVector {D : HessianConnection I S} {n : ℕ} {z : LocalCoordinates I S n}
    {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D.hessian Γ) {W : Set S} (hW : IsOpen W) (hWz : W ⊆ z.source)
    {f : S → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f W) {β : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hβ : D.IsHessianOn f W β) {x : S} (hx : x ∈ W) (i j : Fin n) :
    β x (z.coordVector i x) (z.coordVector j x) =
      z.coordDeriv i (z.coordDeriv j f) x - ∑ k, Γ k i j x * z.coordDeriv k f x := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_eventuallyEq I hW hf hx
  have h1 : ∀ k, z.coordDeriv k g =ᶠ[𝓝 x] z.coordDeriv k f := ChartCriterion.coordDeriv_eventuallyEq z (hWz hx) hg
  rw [hβ g x hx hg, hΓ.apply_coordVector g x (hWz hx) i j,
    (ChartCriterion.coordDeriv_eventuallyEq z (hWz hx) (h1 j) i).self_of_nhds]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [(h1 k).self_of_nhds])

/-- The components of the Hessian of the local coordinate `x^k` are `-Γ^k_{ij}` on the domain of the
coordinates. -/
theorem ChartCriterion.isHessianOn_coord {D : HessianConnection I S} {n : ℕ} {z : LocalCoordinates I S n}
    {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D.hessian Γ) {k : Fin n}
    {β : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} (hβ : D.IsHessianOn (fun x ↦ z x k) z.source β) {x : S}
    (hx : x ∈ z.source) (i j : Fin n) : β x (z.coordVector i x) (z.coordVector j x) = -Γ k i j x := by
  obtain ⟨⟨g, hg⟩, h⟩ := LocalCoordinates_IsChristoffelSymbol_eq_neg_hessian hΓ hx k
  rw [hβ g x hx hg, h g hg i j, neg_neg]

end Germs

section CoordinateCriteria

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-! ### The drift of the coordinates -/

/-- If `X^k + 1/2 ∑_{i,j} Γ^k_{ij}(X) · [X^i, X^j]` is a continuous local martingale, then it is the
martingale part of the coordinate `X^k`, whose part of locally finite variation is
`-1/2 ∑_{i,j} Γ^k_{ij}(X) · [X^i, X^j]`. Here the functions `G i j` stand for `Γ^k_{ij}`: they need
only be smooth on the domain. -/
theorem ChartCriterion.decomposition (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} (z : LocalCoordinates I S n) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) (hXz : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ z.source) {C : Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ z (X t ω) i) (fun t ω ↦ z (X t ω) j) (C i j))
    {G : Fin n → Fin n → S → ℝ} (hG : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (G i j) z.source) (k : Fin n)
    (h : IsContinuousLocalMartingale 𝓕 P fun t ω ↦ z (X t ω) k +
      1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ G i j (X s ω)) (C i j) t ω) :
    IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ z (X t ω) k)
      (fun t ω ↦ z (X t ω) k + 1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ G i j (X s ω)) (C i j) t ω)
      fun t ω ↦ -(1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ G i j (X s ω)) (C i j) t ω) := by
  have had : Adapted 𝓕 fun t ω ↦ z (X t ω) k := IsContinuousSemimartingale.adapted ((ChartBracket.local_iff h𝓕 z hX hXz).1 k)
  obtain ⟨r1, r2, r3⟩ := FiniteBracket.regularity
    (fun p : Fin n × Fin n ↦ StochasticEquations.IsSemimartingaleCovariation.continuous (hC p.1 p.2))
    (fun p ↦ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hC p.1 p.2))
    (fun p ↦ continuous_comp_of_mem hX hXz (hG p.1 p.2))
  simp only [Fintype.sum_prod_type] at r1 r2 r3
  refine ⟨had, h, fun t ↦ ?_, ?_, ?_, ?_, .of_forall fun ω t ↦ by ring⟩
  · have h1 := (had t).sub (h.stronglyAdapted t).measurable
    refine (congrArg (fun F : Ω → ℝ ↦ Measurable[𝓕 t] F) (funext fun ω ↦ ?_)).mp h1
    simp only [Pi.sub_apply]
    ring
  · filter_upwards [r1] with ω h1
    exact (continuous_const.mul h1).neg
  · filter_upwards [r2] with ω h1
    rw [h1]
    simp
  · filter_upwards [hasLocallyFiniteVariation_const_mul r3 (-(1 / 2))] with ω h1
    simpa only [neg_mul] using h1

/-- For any canonical decomposition `X^k = M + A` of a coordinate,
`X^k + 1/2 ∑_{i,j} Γ^k_{ij}(X) · [X^i, X^j]` is a continuous local martingale if and only if
`A = -1/2 ∑_{i,j} Γ^k_{ij}(X) · [X^i, X^j]`. The functions `G i j` stand for `Γ^k_{ij}`. -/
theorem ChartCriterion.martingale_iff (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} (z : LocalCoordinates I S n) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) (hXz : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ z.source) {C : Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ z (X t ω) i) (fun t ω ↦ z (X t ω) j) (C i j))
    {G : Fin n → Fin n → S → ℝ} (hG : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (G i j) z.source) (k : Fin n) {M A : ℝ≥0 → Ω → ℝ}
    (hd : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ z (X t ω) k) M A) :
    (IsContinuousLocalMartingale 𝓕 P fun t ω ↦ z (X t ω) k +
      1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ G i j (X s ω)) (C i j) t ω) ↔
      Indistinguishable P A fun t ω ↦ -(1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ G i j (X s ω)) (C i j) t ω) := by
  refine ⟨fun h ↦ (isContinuousSemimartingaleDecomposition_unique h𝓕 hd (ChartCriterion.decomposition h𝓕 z hX hXz hC hG k h)).2,
    fun h ↦ IsContinuousLocalMartingale.congr h𝓕 hd.isContinuousLocalMartingale ?_⟩
  filter_upwards [h, hd.indistinguishable] with ω h1 h2 t
  have h3 := h1 t
  have h4 := h2 t
  rw [h4, h3]
  ring

/-! ### The drift of a locally smooth test -/

/-- Substitution of the drift of the coordinates in the local Itô formula: let `X` stay in an open
part `W` of the domain of the coordinates `z`, and let every
`X^k + 1/2 ∑_{i,j} Γ^k_{ij}(X) · [X^i, X^j]` be a continuous local martingale. Then, for every
function `f` that is smooth on `W`, the process `f(X)` is a continuous semimartingale with the part
of locally finite variation `1/2 ∑_{i,j} (∂²_{ij} f - ∑_k Γ^k_{ij} ∂_k f)(X) · [X^i, X^j]`. The
functions `Γ k i j` need only be smooth on the domain. -/
theorem ChartCriterion.drift (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} (z : LocalCoordinates I S n) {Γ : Fin n → Fin n → Fin n → S → ℝ}
    (hΓ : ∀ k i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (Γ k i j) z.source) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) {W : Set S}
    (hW : IsOpen W) (hWz : W ⊆ z.source) (hXW : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ W) {C : Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ z (X t ω) i) (fun t ω ↦ z (X t ω) j) (C i j))
    (h : ∀ k, IsContinuousLocalMartingale 𝓕 P fun t ω ↦ z (X t ω) k +
      1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ Γ k i j (X s ω)) (C i j) t ω)
    {f : S → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f W) :
    ∃ L, IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ f (X t ω)) L fun t ω ↦
      1 / 2 * ∑ i, ∑ j, finiteVariationIntegral
        (fun s ω ↦ z.coordDeriv i (z.coordDeriv j f) (X s ω) - ∑ k, Γ k i j (X s ω) * z.coordDeriv k f (X s ω)) (C i j) t ω := by
  let e := z.toOpenPartialHomeomorph
  have hXz : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ z.source := hXW.mono fun ω hω t ↦ hWz (hω t)
  let φ : (Fin n → ℝ) → ℝ := fun y ↦ f (e.symm y)
  let U : Set (Fin n → ℝ) := e.target ∩ e.symm ⁻¹' W
  have hU : IsOpen U := e.isOpen_inter_preimage_symm hW
  have hYU : ∀ᵐ ω ∂P, ∀ t, z (X t ω) ∈ U := by
    filter_upwards [hXW] with ω hω t
    refine ⟨e.map_source (hWz (hω t)), ?_⟩
    change e.symm (e (X t ω)) ∈ W
    rw [e.left_inv (hWz (hω t))]
    exact hω t
  have hφ : ContDiffOn ℝ ∞ φ U :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp (z.contMDiffOn_symm.mono Set.inter_subset_left) fun y hy ↦ hy.2)
  have hφ1 : ∀ i, ContDiffOn ℝ ∞ (partialDeriv i φ) U := fun i ↦
    (hφ.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  have hφ2 : ∀ i j, ContDiffOn ℝ ∞ (partialDeriv i (partialDeriv j φ)) U := fun i j ↦
    ((hφ1 j).fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
  obtain ⟨L, hL⟩ := ChartDrift.drift h𝓕 (Y := fun t ω ↦ z (X t ω))
    (fun k ↦ ChartCriterion.decomposition h𝓕 z hX hXz hC (hΓ k) k (h k)) hC hU hYU hφ
  refine ⟨L, IsContinuousSemimartingaleDecomposition.congr h𝓕 hL ?_ (Indistinguishable.refl P _) ?_⟩
  · filter_upwards [hXz] with ω hω t
    change f (e.symm (e (X t ω))) = f (X t ω)
    rw [e.left_inv (hω t)]
  · have hYc : ∀ᵐ ω ∂P, Continuous fun t ↦ z (X t ω) := by
      filter_upwards [hX.continuous, hXz] with ω h1 h2
      exact e.continuousOn.comp_continuous h1 h2
    filter_upwards [hYc, hYU, hXz,
      ae_all_iff.2 fun p : Fin n × Fin n ↦ StochasticEquations.IsSemimartingaleCovariation.continuous (hC p.1 p.2),
      ae_all_iff.2 fun p : Fin n × Fin n ↦ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hC p.1 p.2),
      ae_all_iff.2 fun k ↦ ae_all_iff.2 fun p : Fin n × Fin n ↦ continuous_comp_of_mem hX hXz (hΓ k p.1 p.2)]
      with ω cY hY hz cC vC cΓ t
    have key := path_substitution (c := fun (p : Fin n × Fin n) s ↦ C p.1 p.2 s ω) cC vC
      (g := fun k s ↦ partialDeriv k φ (z (X s ω))) (G := fun k p s ↦ Γ k p.1 p.2 (X s ω))
      (H := fun p s ↦ partialDeriv p.1 (partialDeriv p.2 φ) (z (X s ω)))
      (fun k ↦ (hφ1 k).continuousOn.comp_continuous cY hY) cΓ
      (fun p ↦ (hφ2 p.1 p.2).continuousOn.comp_continuous cY hY) t
    simp only [Fintype.sum_prod_type] at key
    refine key.trans ?_
    simp only [finiteVariationIntegral]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ pathIntegral_congr _ fun s _ _ ↦ ?_)
    rw [ChartCriterion.coordDeriv_coordDeriv z (hz s) f i j]
    rfl

/-- The same substitution, with the Hessian `β` on `W` of the function `f` that is smooth on `W`
only: if every `X^k + 1/2 ∑_{i,j} Γ^k_{ij}(X) · [X^i, X^j]` is a continuous local martingale, then
`f(X)` is a continuous semimartingale with the part of locally finite variation
`1/2 ∑_{i,j} β_{ij}(X) · [X^i, X^j]`, where `β_{ij} = β(∂_i, ∂_j)`. -/
theorem ChartCriterion.drift_hessian (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {n : ℕ} {z : LocalCoordinates I S n}
    {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D.hessian Γ) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    {W : Set S} (hW : IsOpen W) (hWz : W ⊆ z.source) (hXW : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ W) {C : Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ z (X t ω) i) (fun t ω ↦ z (X t ω) j) (C i j))
    (h : ∀ k, IsContinuousLocalMartingale 𝓕 P fun t ω ↦ z (X t ω) k +
      1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ Γ k i j (X s ω)) (C i j) t ω)
    {f : S → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f W) {β : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hβ : D.IsHessianOn f W β) :
    ∃ L, IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ f (X t ω)) L fun t ω ↦
      1 / 2 * ∑ i, ∑ j, finiteVariationIntegral
        (fun s ω ↦ β (X s ω) (z.coordVector i (X s ω)) (z.coordVector j (X s ω))) (C i j) t ω := by
  obtain ⟨L, hL⟩ := ChartCriterion.drift h𝓕 z hΓ.contMDiffOn hX hW hWz hXW hC h hf
  refine ⟨L, IsContinuousSemimartingaleDecomposition.congr h𝓕 hL (Indistinguishable.refl P _) (Indistinguishable.refl P _) ?_⟩
  filter_upwards [hXW] with ω hω t
  simp only [finiteVariationIntegral]
  refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ pathIntegral_congr _ fun s _ _ ↦ ?_)
  exact (ChartCriterion.isHessianOn_apply_coordVector hΓ hW hWz hf hβ (hω s) i j).symm

/-! ### The criterion -/

/-- The coordinate condition for a martingale of the connection, by localization: the coordinates
are extended to smooth functions on the manifold near compact sets, in which the process stays up to
the times of a localizing sequence. -/
private lemma coordinate_of_isConnectionMartingale (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {n : ℕ} {z : LocalCoordinates I S n}
    {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D.hessian Γ) {X : ℝ≥0 → Ω → S}
    (hXz : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ z.source) {C : Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ z (X t ω) i) (fun t ω ↦ z (X t ω) j) (C i j))
    (h : IsConnectionMartingale D 𝓕 P X) (k : Fin n) :
    IsContinuousLocalMartingale 𝓕 P fun t ω ↦ z (X t ω) k +
      1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ Γ k i j (X s ω)) (C i j) t ω := by
  have hX := h.isManifoldSemimartingale
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  let hmeas : MeasurableSpace S := borel S
  have hborel : BorelSpace S := ⟨rfl⟩
  have ho : IsOpen z.source := z.toOpenPartialHomeomorph.open_source
  have hcoord : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ z y k) z.source :=
    (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) k).contMDiff.comp_contMDiffOn z.contMDiffOn
  obtain ⟨hsem, hiff⟩ := ChartBracket.local_iff h𝓕 z hX hXz
  obtain ⟨K, τ, -, hK, hτ, hin⟩ := CompactStops.exhaust (IsManifoldSemimartingale_adapted hX) hX.continuous ho hXz
  let N : ℝ≥0 → Ω → ℝ := fun t ω ↦ z (X t ω) k +
    1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ Γ k i j (X s ω)) (C i j) t ω
  change IsContinuousLocalMartingale 𝓕 P N
  have hN0 : ∀ ω, N 0 ω = z (X 0 ω) k := fun ω ↦ by simp [N, finiteVariationIntegral, pathIntegral_zero_time]
  have hNc : ∀ᵐ ω ∂P, Continuous fun t ↦ N t ω := by
    obtain ⟨r1, -, -⟩ := FiniteBracket.regularity
      (fun p : Fin n × Fin n ↦ StochasticEquations.IsSemimartingaleCovariation.continuous (hC p.1 p.2))
      (fun p ↦ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hC p.1 p.2))
      (fun p ↦ continuous_comp_of_mem hX hXz (hΓ.contMDiffOn k p.1 p.2))
    simp only [Fintype.sum_prod_type] at r1
    filter_upwards [r1, continuous_comp_of_mem hX hXz hcoord] with ω h1 h2
    exact h2.add (continuous_const.mul h1)
  refine ⟨(isLocalMartingale_iff_forall_stoppedProcess h𝓕 (hNc.mono fun ω h ↦ h.isRightContinuous) hτ).2 fun r ↦ ?_, hNc⟩
  -- the extension of the coordinate near the compact set, and its modified test
  obtain ⟨g, hg⟩ := SmoothCutoff.extend I (hK r).1 ho (hK r).2 hcoord
  obtain ⟨V, hV, hVm⟩ := h.exists_covariation g
  have hVe := ((hiff C hC _ (FrameComponents.two_component z (D.hessian g)) V).1 hV).2
  have h1 := IsContinuousLocalMartingale.sub_initial (isContinuousLocalMartingale_stoppedProcess h𝓕 hVm (hτ.isStoppingTime r))
  have h0 : IsContinuousLocalMartingale 𝓕 P fun _ ω ↦ z (X 0 ω) k :=
    (isCovariation_const (P := P) (IsContinuousSemimartingale.adapted (hsem k) 0)).1
  refine (IsContinuousLocalMartingale.congr h𝓕 (IsContinuousLocalMartingale.add h𝓕 h1 h0) ?_).toIsLocalMartingale
  filter_upwards [hVe, hin] with ω hVω hω t
  simp only [stoppedProcess_zero_time]
  simp only [stoppedProcess]
  have hle : (((min (t : WithTop ℝ≥0) (τ r ω)).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ τ r ω := by
    rw [coe_untopA_min]
    exact min_le_right _ _
  have hV0 : V 0 ω = 0 := by rw [hVω 0]; simp [finiteVariationIntegral, pathIntegral_zero_time]
  by_cases hτ0 : τ r ω = 0
  · have hs : (min (t : WithTop ℝ≥0) (τ r ω)).untopA = 0 := by
      rw [hτ0] at hle ⊢
      exact le_antisymm (WithTop.coe_le_coe.1 hle) zero_le
    rw [hs, hN0]
    ring
  · have hmem : ∀ u : ℝ≥0, (u : WithTop ℝ≥0) ≤ τ r ω → X u ω ∈ K r := fun u hu ↦ by
      rw [← stoppedProcess_eq_of_le (u := X) hu]
      exact hω r hτ0 u
    generalize (min (t : WithTop ℝ≥0) (τ r ω)).untopA = s at hle
    have hgz : ∀ y ∈ K r, g y = z y k := fun y hy ↦ hg.self_of_nhdsSet y hy
    have hsum : V s ω = -∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ Γ k i j (X s ω)) (C i j) s ω := by
      rw [hVω s]
      simp only [finiteVariationIntegral, ← Finset.sum_neg_distrib, ← pathIntegral_neg]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ pathIntegral_congr _ fun u _ hu ↦ ?_
      have hy := hmem u ((WithTop.coe_le_coe.2 hu).trans hle)
      rw [(LocalCoordinates_IsChristoffelSymbol_eq_neg_hessian hΓ ((hK r).2 hy) k).2 g
        (hg.filter_mono (nhds_le_nhdsSet hy)) i j, neg_neg]
    simp only [N]
    rw [hsum, hV0, hgz _ (hmem s hle), hgz _ (hmem 0 (by simp))]
    ring

/-- [kallenberg2021], Theorem 35.7, for a semimartingale `X` that almost surely stays in the domain
of the local coordinates `z = (f^1, …, f^n)`. Let `X^i = f^i(X)`, and let `Γ` be the Christoffel
symbols of the connection `D`. These conditions are equivalent: (i) `X` is a martingale for `D`;
(ii) `f^k(X) - ½ ∇f^k[X]` is a continuous local martingale, for every `k`; (iii)
`X^k + ½ ∑_{i,j} Γ^k_{ij}(X) · [X^i, X^j]` is a continuous local martingale, for every `k`.

The function `f^k` is only smooth on the domain, so `∇f^k` is a form there, given by `β k`; its
values outside the domain do not matter, since `X` does not go there. The covariations
`C i j = [X^i, X^j]` exist, as the `X^i` are semimartingales. -/
theorem isConnectionMartingale_tfae_of_mem_source (h𝓕 : 𝓕.IsCompleteFor P) (D : HessianConnection I S) {n : ℕ} {z : LocalCoordinates I S n}
    {Γ : Fin n → Fin n → Fin n → S → ℝ} (hΓ : z.IsChristoffelSymbol D.hessian Γ)
    {β : Fin n → ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} (hβ : ∀ k, D.IsHessianOn (fun x ↦ z x k) z.source (β k))
    {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) (hXz : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ z.source) :
    (∀ i j, ∃ C, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ z (X t ω) i) (fun t ω ↦ z (X t ω) j) C) ∧ ∀ C : Fin n → Fin n → ℝ≥0 → Ω → ℝ,
      (∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ z (X t ω) i) (fun t ω ↦ z (X t ω) j) (C i j)) → List.TFAE [
        IsConnectionMartingale D 𝓕 P X,
        ∀ k, ∃ V, IsManifoldCovariation I 𝓕 P X (β k) V ∧ IsContinuousLocalMartingale 𝓕 P fun t ω ↦ z (X t ω) k - V t ω / 2,
        ∀ k, IsContinuousLocalMartingale 𝓕 P fun t ω ↦ z (X t ω) k +
          1 / 2 * ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ Γ k i j (X s ω)) (C i j) t ω] := by
  obtain ⟨hsem, hiff⟩ := ChartBracket.local_iff h𝓕 z hX hXz
  refine ⟨fun i j ↦ (exists_isSemimartingaleCovariation_and_unique h𝓕 (hsem i) (hsem j)).1, fun C hC ↦ ?_⟩
  have hβs : ∀ k i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x ↦ β k x (z.coordVector i x) (z.coordVector j x)) z.source := fun k i j ↦
    (hΓ.contMDiffOn k i j).neg.congr fun x hx ↦ ChartCriterion.isHessianOn_coord hΓ (hβ k) hx i j
  -- the correction for `β k` is the opposite of the sum with the Christoffel symbols
  have hsum : ∀ k, Indistinguishable P (fun t ω ↦ ∑ i, ∑ j, finiteVariationIntegral
      (fun s ω ↦ β k (X s ω) (z.coordVector i (X s ω)) (z.coordVector j (X s ω))) (C i j) t ω)
      fun t ω ↦ -∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ Γ k i j (X s ω)) (C i j) t ω := by
    intro k
    filter_upwards [hXz] with ω hω t
    simp only [finiteVariationIntegral, ← Finset.sum_neg_distrib, ← pathIntegral_neg]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ pathIntegral_congr _ fun s _ _ ↦
      ChartCriterion.isHessianOn_coord hΓ (hβ k) (hω s) i j
  tfae_have 1 → 3 := fun h k ↦ coordinate_of_isConnectionMartingale h𝓕 hΓ hXz hC h k
  tfae_have 3 → 2 := by
    intro h k
    refine ⟨_, ChartBracket.isManifoldCovariation h𝓕 z hX hXz hC (hβs k), IsContinuousLocalMartingale.congr h𝓕 (h k) ?_⟩
    filter_upwards [hsum k] with ω h1 t
    have h2 := h1 t
    rw [h2]
    ring
  tfae_have 2 → 3 := by
    intro h k
    obtain ⟨V, hV, hVm⟩ := h k
    refine IsContinuousLocalMartingale.congr h𝓕 hVm ?_
    filter_upwards [((hiff C hC _ (hβs k) V).1 hV).2.trans (hsum k)] with ω h1 t
    have h2 := h1 t
    rw [h2]
    ring
  tfae_have 3 → 1 := by
    intro h
    refine ⟨hX, fun f ↦ ?_⟩
    have ho : IsOpen z.source := z.toOpenPartialHomeomorph.open_source
    obtain ⟨L, hL⟩ := ChartCriterion.drift_hessian h𝓕 hΓ hX ho subset_rfl hXz hC h f.contMDiff.contMDiffOn
      ((HessianConnection_exists_isHessianOn D ho f.contMDiff.contMDiffOn).2.2 f)
    refine ⟨_, ChartBracket.isManifoldCovariation h𝓕 z hX hXz hC (FrameComponents.two_component z (D.hessian f)),
      IsContinuousLocalMartingale.congr h𝓕 hL.isContinuousLocalMartingale ?_⟩
    filter_upwards [hL.indistinguishable] with ω h1 t
    have h2 := h1 t
    rw [h2]
    ring
  tfae_finish

end CoordinateCriteria

end Kallenberg.Internal.StochasticGeometry
