/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticGeometry.ChartCriterion
public import Kallenberg.Internal.StochasticGeometry.DriftChain
public import Kallenberg.Internal.StochasticGeometry.DriftVersions
public import Kallenberg.Internal.StochasticGeometry.FormBundles
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Drift in a spanning family of differentials

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.LocalCharacteristics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-! ### The derivative of an identity between differentials -/

section Tensors

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A smooth function read in local coordinates is smooth on their image. -/
private lemma contDiffOn_symm {n : ℕ} (z : LocalCoordinates I S n) (f : C^∞⟮I, S; ℝ⟯) :
    ContDiffOn ℝ ∞ (fun y ↦ f (z.toOpenPartialHomeomorph.symm y)) z.toOpenPartialHomeomorph.target :=
  contMDiffOn_iff_contDiffOn.1 (f.contMDiff.comp_contMDiffOn z.contMDiffOn_symm)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The product rule for `a ∂_j g` in local coordinates. -/
private lemma partialDeriv_mul_partialDeriv {n : ℕ} (z : LocalCoordinates I S n) (a g : C^∞⟮I, S; ℝ⟯) {x : S} (hx : x ∈ z.source)
    (i j : Fin n) :
    DifferentiableAt ℝ (fun y ↦ a (z.toOpenPartialHomeomorph.symm y) *
        partialDeriv j (fun y ↦ g (z.toOpenPartialHomeomorph.symm y)) y) (z x) ∧
      partialDeriv i (fun y ↦ a (z.toOpenPartialHomeomorph.symm y) *
        partialDeriv j (fun y ↦ g (z.toOpenPartialHomeomorph.symm y)) y) (z x) =
        a x * z.coordDeriv i (z.coordDeriv j g) x + z.coordDeriv i a x * z.coordDeriv j g x := by
  let e := z.toOpenPartialHomeomorph
  have hex : e x ∈ e.target := e.map_source hx
  have ha : DifferentiableAt ℝ (fun y ↦ a (e.symm y)) (e x) :=
    ((contDiffOn_symm z a).contDiffAt (e.open_target.mem_nhds hex)).differentiableAt (by simp)
  have hg : ContDiffOn ℝ ∞ (partialDeriv j fun y ↦ g (e.symm y)) e.target :=
    ((contDiffOn_symm z g).fderiv_of_isOpen e.open_target (by simp)).clm_apply contDiffOn_const
  have hg' : DifferentiableAt ℝ (partialDeriv j fun y ↦ g (e.symm y)) (e x) :=
    (hg.contDiffAt (e.open_target.mem_nhds hex)).differentiableAt (by simp)
  refine ⟨ha.mul hg', ?_⟩
  rw [ChartCriterion.coordDeriv_coordDeriv z hx g i j]
  change fderiv ℝ (fun y ↦ a (e.symm y) * partialDeriv j (fun y ↦ g (e.symm y)) y) (e x) (Pi.single i 1) = _
  rw [fderiv_fun_mul ha hg']
  simp only [add_apply, smul_apply, smul_eq_mul, e.left_inv hx]
  change _ + partialDeriv j (fun y ↦ g (e.symm y)) (e x) * partialDeriv i (fun y ↦ a (e.symm y)) (e x) = _
  rw [mul_comm (partialDeriv j _ _)]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The identity `p df = ∑ i, a i dg i`, differentiated in local coordinates. -/
private lemma coordDeriv_identity {n : ℕ} {p f : C^∞⟮I, S; ℝ⟯} {a g : Fin n → C^∞⟮I, S; ℝ⟯}
    (he : ∀ (x : S) (u : TangentSpace I x), p x * mvfderiv I f x u = ∑ i, a i x * mvfderiv I (g i) x u)
    {d : ℕ} (z : LocalCoordinates I S d) :
    (∀ x ∈ z.source, ∀ j, p x * z.coordDeriv j f x = ∑ k, a k x * z.coordDeriv j (g k) x) ∧
      ∀ x ∈ z.source, ∀ i j, p x * z.coordDeriv i (z.coordDeriv j f) x + z.coordDeriv i p x * z.coordDeriv j f x =
        ∑ k, (a k x * z.coordDeriv i (z.coordDeriv j (g k)) x + z.coordDeriv i (a k) x * z.coordDeriv j (g k) x) := by
  have h1 : ∀ x ∈ z.source, ∀ j, p x * z.coordDeriv j f x = ∑ k, a k x * z.coordDeriv j (g k) x := by
    intro x hx j
    have hd : ∀ q : C^∞⟮I, S; ℝ⟯, mvfderiv I q x (z.coordVector j x) = z.coordDeriv j q x := fun q ↦
      (mvfderiv_coordVector z hx j).2 q (q.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
    simpa only [hd] using he x (z.coordVector j x)
  refine ⟨h1, fun x hx i j ↦ ?_⟩
  let e := z.toOpenPartialHomeomorph
  have hev : (fun y ↦ p (e.symm y) * partialDeriv j (fun y ↦ f (e.symm y)) y) =ᶠ[𝓝 (e x)]
      fun y ↦ ∑ k, a k (e.symm y) * partialDeriv j (fun y ↦ g k (e.symm y)) y := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with y hy
    have h2 := h1 (e.symm y) (e.map_target hy) j
    simp only [LocalCoordinates.coordDeriv] at h2
    rwa [show z.toOpenPartialHomeomorph (e.symm y) = y from e.right_inv hy] at h2
  rw [← (partialDeriv_mul_partialDeriv z p f hx i j).2]
  refine (partialDeriv_eq_of_eventuallyEq i hev).trans ?_
  have hs := fderiv_fun_sum (u := Finset.univ) fun k _ ↦ (partialDeriv_mul_partialDeriv z (a k) (g k) hx i j).1
  refine (congrArg (fun F : (Fin d → ℝ) →L[ℝ] ℝ ↦ F (Pi.single i 1)) hs).trans ?_
  simp only [sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ (partialDeriv_mul_partialDeriv z (a k) (g k) hx i j).2

/-- If `p df = ∑ i, a i dg i`, then `p ∇f + dp ⊗ df = ∑ i, (a i ∇g i + da i ⊗ dg i)`, on the vectors
of a coordinate frame. -/
private lemma hessian_identity_coordVector [BoundarylessManifold I S] [T2Space S] (D : HessianConnection I S) {n : ℕ}
    {p f : C^∞⟮I, S; ℝ⟯} {a g : Fin n → C^∞⟮I, S; ℝ⟯}
    (he : ∀ (x : S) (u : TangentSpace I x), p x * mvfderiv I f x u = ∑ i, a i x * mvfderiv I (g i) x u)
    {d : ℕ} (z : LocalCoordinates I S d) {x : S} (hx : x ∈ z.source) (i j : Fin d) :
    p x * D.hessian f x (z.coordVector i x) (z.coordVector j x) +
        mvfderiv I p x (z.coordVector i x) * mvfderiv I f x (z.coordVector j x) =
      ∑ k, (a k x * D.hessian (g k) x (z.coordVector i x) (z.coordVector j x) +
        mvfderiv I (a k) x (z.coordVector i x) * mvfderiv I (g k) x (z.coordVector j x)) := by
  obtain ⟨Γ, hΓ⟩ := HessianConnection_exists_isChristoffelSymbol D z
  obtain ⟨h1, h2⟩ := coordDeriv_identity he z
  have hd : ∀ (l : Fin d) (q : C^∞⟮I, S; ℝ⟯), mvfderiv I q x (z.coordVector l x) = z.coordDeriv l q x := fun l q ↦
    (mvfderiv_coordVector z hx l).2 q (q.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
  simp only [hd, hΓ.apply_coordVector _ x hx]
  have h3 : p x * ∑ l, Γ l i j x * z.coordDeriv l f x = ∑ k, a k x * ∑ l, Γ l i j x * z.coordDeriv l (g k) x := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_left_comm, h1 x hx l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ mul_left_comm _ _ _
  have h4 := h2 x hx i j
  calc _ = (p x * z.coordDeriv i (z.coordDeriv j f) x + z.coordDeriv i p x * z.coordDeriv j f x) -
        p x * ∑ l, Γ l i j x * z.coordDeriv l f x := by ring
    _ = _ := by
      rw [h4, h3, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- If `p df = ∑ i, a i dg i`, then `p ∇f + dp ⊗ df = ∑ i, (a i ∇g i + da i ⊗ dg i)`, for bundled
forms `T` and `T' i` equal to the tensor products. -/
private lemma bundled_identity [BoundarylessManifold I S] [T2Space S] (D : HessianConnection I S) {n : ℕ}
    {p f : C^∞⟮I, S; ℝ⟯} {a g : Fin n → C^∞⟮I, S; ℝ⟯}
    (he : ∀ (x : S) (u : TangentSpace I x), p x * mvfderiv I f x u = ∑ i, a i x * mvfderiv I (g i) x u)
    {T : SmoothBilinearForm I S} {T' : Fin n → SmoothBilinearForm I S}
    (hT : ∀ (x : S) (u v : TangentSpace I x), T x u v = mvfderiv I p x u * mvfderiv I f x v)
    (hT' : ∀ (i : Fin n) (x : S) (u v : TangentSpace I x), T' i x u v = mvfderiv I (a i) x u * mvfderiv I (g i) x v) :
    FormBundles.mulTwo p (D.hessian f) + T = ∑ i, (FormBundles.mulTwo (a i) (D.hessian (g i)) + T' i) := by
  have hsum : ∀ (b : Fin n → SmoothBilinearForm I S) (x : S) (u v : TangentSpace I x), (∑ i, b i) x u v = ∑ i, b i x u v := by
    intro b x u v
    let ev : SmoothBilinearForm I S →+ ℝ :=
      { toFun := fun c ↦ c x u v
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl }
    exact map_sum ev b Finset.univ
  ext1 x
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  obtain ⟨z, hx⟩ := (exists_localCoordinates_mem_source (I := I) x).1
  rw [eq_sum_apply_coordVector z hx ((FormBundles.mulTwo p (D.hessian f) + T) x) u v,
    eq_sum_apply_coordVector z hx ((∑ i, (FormBundles.mulTwo (a i) (D.hessian (g i)) + T' i)) x) u v]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg (· * _) ?_
  rw [hsum]
  have hl : ∀ (q h : C^∞⟮I, S; ℝ⟯) (R : SmoothBilinearForm I S) (u v : TangentSpace I x),
      (FormBundles.mulTwo q (D.hessian h) + R) x u v = q x * D.hessian h x u v + R x u v := fun _ _ _ _ _ ↦ rfl
  simp only [hl, hT, hT']
  exact hessian_identity_coordVector D he z hx i j

end Tensors

/-! ### The drift of a weighted differential -/

section Drift

variable [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
  {X : ℝ≥0 → Ω → S} {D : HessianConnection I S}

/-- The part of locally finite variation of the Stratonovich integral `∫ p(X) ∘ d(f(X))`, by means
of the drift process `A` of `f`. -/
private lemma decomposition_term (h𝓕 : 𝓕.IsCompleteFor P) {p f : C^∞⟮I, S; ℝ⟯} {A V Q J : ℝ≥0 → Ω → ℝ}
    (hf : IsConnectionDriftProcess D 𝓕 P X f A) (hV : IsManifoldCovariation I 𝓕 P X (fun x ↦ D.hessian f x) V)
    (hQ : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ p (X t ω)) (fun t ω ↦ f (X t ω)) Q)
    (hJ : IsStratonovichIntegral 𝓕 P (fun t ω ↦ f (X t ω)) (fun t ω ↦ p (X t ω)) J) :
    ∃ L, IsContinuousSemimartingaleDecomposition 𝓕 P J L fun t ω ↦ finiteVariationIntegral (fun s ω ↦ p (X s ω)) A t ω +
      (finiteVariationIntegral (fun s ω ↦ p (X s ω)) V t ω + Q t ω) / 2 := by
  obtain ⟨M, hM⟩ := DriftVersions.decomp h𝓕 hf hV
  obtain ⟨L, hL⟩ := DriftChain.fisk h𝓕 hM hJ hQ
  refine ⟨L, IsContinuousSemimartingaleDecomposition.congr h𝓕 hL (Indistinguishable.refl P _) (Indistinguishable.refl P _) ?_⟩
  filter_upwards [hf.isManifoldSemimartingale.continuous, hf.continuous, hf.hasLocallyFiniteVariation, hV.continuous,
    hV.hasLocallyFiniteVariation] with ω cX cA vA cV vV t
  have hint : ∀ c : ℝ≥0 → ℝ, IntegrableOn (fun s ↦ p (X s ω)) (Set.Ioc 0 t) (pathVariationMeasure c) := by
    intro c
    let _ := isLocallyFiniteMeasure_pathVariationMeasure c
    exact (p.contMDiff.continuous.comp cX).integrableOn_Ioc
  have h1 : finiteVariationIntegral (fun s ω ↦ p (X s ω)) (fun t ω ↦ V t ω / 2 + A t ω) t ω =
      1 / 2 * finiteVariationIntegral (fun s ω ↦ p (X s ω)) V t ω + finiteVariationIntegral (fun s ω ↦ p (X s ω)) A t ω := by
    simp only [finiteVariationIntegral]
    rw [← pathIntegral_const_mul_integrator (1 / 2) _ vV cV.isRightContinuous t,
      ← pathIntegral_add_integrator (locallyBoundedVariationOn_const_mul vV (1 / 2)) (continuous_const.mul cV).isRightContinuous vA
        cA.isRightContinuous (hint _) (hint _)]
    refine congrArg (fun c ↦ pathIntegral _ c t) (funext fun s ↦ ?_)
    ring
  rw [h1]
  ring

/-- If `p df = ∑ i, a i dg i`, then the drift processes `A` of `f` and `B i` of `g i` satisfy
`p(X) · A = ∑ i, a i(X) · B i` almost surely, at all times together: the drift of a semimartingale
for a connection is determined by its values on a family of functions whose differentials span the
cotangent spaces. -/
theorem DriftCoframe.weighted (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} {p f : C^∞⟮I, S; ℝ⟯} {a g : Fin n → C^∞⟮I, S; ℝ⟯}
    {A : ℝ≥0 → Ω → ℝ} {B : Fin n → ℝ≥0 → Ω → ℝ}
    (hf : IsConnectionDriftProcess D 𝓕 P X f A)
    (hg : ∀ i, IsConnectionDriftProcess D 𝓕 P X (g i) (B i))
    (he : ∀ x u, p x * mvfderiv I f x u = ∑ i, a i x * mvfderiv I (g i) x u) :
    Indistinguishable P (finiteVariationIntegral (fun t ω ↦ p (X t ω)) A)
      (fun t ω ↦ ∑ i, finiteVariationIntegral (fun s ω ↦ a i (X s ω)) (B i) t ω) := by
  have hX := hf.isManifoldSemimartingale
  obtain ⟨W, hW, hWsmul⟩ := exists_linearMap_isManifoldCovariation h𝓕 hX
  -- the bundled tensor products and their brackets
  have htensor : ∀ q h : C^∞⟮I, S; ℝ⟯, ∃ T : SmoothBilinearForm I S,
      (∀ (x : S) (u v : TangentSpace I x), T x u v = mvfderiv I q x u * mvfderiv I h x v) ∧
        IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ q (X t ω)) (fun t ω ↦ h (X t ω)) (W T) := by
    intro q h
    obtain ⟨α, hα⟩ := exists_smoothOneForm_eq_mvfderiv q
    obtain ⟨β, hβ⟩ := exists_smoothOneForm_eq_mvfderiv h
    obtain ⟨T, hT⟩ := exists_smoothBilinearForm_eq_tensorForm α β
    refine ⟨T, fun x u v ↦ by rw [(hT x).2 u v, hα, hβ], (isManifoldCovariation_tensorForm_iff h𝓕 hX q h (W T)).1 ?_⟩
    have hTe : (fun x ↦ T x) = tensorForm I (fun x ↦ mvfderiv I q x) fun x ↦ mvfderiv I h x := by
      funext x
      rw [(hT x).1, tensorForm, tensorForm, hα, hβ]
    rw [← hTe]
    exact hW T
  obtain ⟨T, hT, hTQ⟩ := htensor p f
  choose T' hT' hTQ' using fun i ↦ htensor (a i) (g i)
  -- the two sums of Stratonovich integrals and their parts of locally finite variation
  obtain ⟨hJex, hJeq⟩ := indistinguishable_sum_stratonovichIntegral_of_sum_eq h𝓕 hX
  obtain ⟨J, hJ⟩ := hJex p f
  choose J' hJ' using fun i ↦ hJex (a i) (g i)
  have hJJ' : Indistinguishable P J fun t ω ↦ ∑ i, J' i t ω := by
    simpa using hJeq 1 n (fun _ ↦ p) (fun _ ↦ f) a g (fun x u ↦ by simpa using he x u) (fun _ ↦ J) J' (fun _ ↦ hJ) hJ'
  obtain ⟨L, hL⟩ := decomposition_term h𝓕 hf (hW (D.hessian f)) hTQ hJ
  obtain ⟨L', hL'⟩ := DriftChain.sum h𝓕 fun i ↦ decomposition_term h𝓕 (hg i) (hW (D.hessian (g i))) (hTQ' i) (hJ' i)
  have hdrift := (isContinuousSemimartingaleDecomposition_unique h𝓕
    (IsContinuousSemimartingaleDecomposition.congr h𝓕 hL hJJ' (Indistinguishable.refl P _) (Indistinguishable.refl P _)) hL').2
  have hforms := congrArg W (bundled_identity D he hT hT')
  simp only [map_add, map_sum] at hforms
  filter_upwards [hdrift, hWsmul] with ω h1 h2 t
  have h3 := congrFun (congrFun hforms t) ω
  simp only [Pi.add_apply, Finset.sum_apply] at h3
  rw [h2.1 p (D.hessian f) (FormBundles.mulTwo p (D.hessian f)) (fun _ ↦ rfl) t,
    Finset.sum_congr rfl fun i _ ↦ congrArg (· + W (T' i) t ω)
      (h2.1 (a i) (D.hessian (g i)) (FormBundles.mulTwo (a i) (D.hessian (g i))) (fun _ ↦ rfl) t)] at h3
  have h4 := h1 t
  rw [Finset.sum_add_distrib, ← Finset.sum_div, h3] at h4
  exact add_right_cancel h4

end Drift

end Kallenberg.Internal.StochasticGeometry
