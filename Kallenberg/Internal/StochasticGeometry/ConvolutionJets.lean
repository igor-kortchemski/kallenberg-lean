/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.TraceClocks
public import Kallenberg.StochasticGeometry.RateProblemLaws
public import Kallenberg.StochasticGeometry.MaximalDiffusions
public import Kallenberg.Internal.LargeDeviations.LargeDeviationPaths
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
-- `import all` for the private `mvfderiv_eq_sum`
import all Kallenberg.Internal.StochasticGeometry.CovFromHessian

/-! # Auxiliary results: Averaging smooth tests against short increments

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.InvariantDiffusions`.

The main result `ConvolutionJets.average` averages a smooth function with compact support on a Lie
group over the increments of a continuous Lévy process on short time intervals: the averages are
smooth, and their first derivatives and Hessians at the identity converge to those of the function.
The average is an integral `x ↦ ∫ f (x g) ν(dg)` for a finite measure `ν`, and all its partial
derivatives in local coordinates are computed under the integral. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Pointwise Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Integrals of families of smooth functions -/

section Families

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] {n : ℕ} {U : Set (Fin n → ℝ)} {F : (Fin n → ℝ) → G → ℝ}

variable (I) in
/-- A function `F y g` that is jointly smooth for `y` in `U`, and vanishes for `g` outside a compact
set that can be chosen locally uniformly in `y`. -/
private structure IsLocalFamily (U : Set (Fin n → ℝ)) (F : (Fin n → ℝ) → G → ℝ) : Prop where
  smooth : ContMDiffOn (𝓘(ℝ, Fin n → ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry F) (U ×ˢ Set.univ)
  supp : ∀ y ∈ U, ∃ V ∈ 𝓝 y, ∃ K : Set G, IsCompact K ∧ ∀ y' ∈ V, ∀ g ∉ K, F y' g = 0

/-- The partial derivative in the first variable. -/
private noncomputable def partialFamily (i : Fin n) (F : (Fin n → ℝ) → G → ℝ) : (Fin n → ℝ) → G → ℝ :=
  fun y g ↦ partialDeriv i (fun y ↦ F y g) y

private lemma IsLocalFamily.contMDiffAt (hF : IsLocalFamily I U F) (hU : IsOpen U) {y : Fin n → ℝ} (hy : y ∈ U) (g : G) :
    ContMDiffAt (𝓘(ℝ, Fin n → ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry F) (y, g) :=
  hF.smooth.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hy, trivial⟩)

private lemma IsLocalFamily.differentiableAt (hF : IsLocalFamily I U F) (hU : IsOpen U) {y : Fin n → ℝ} (hy : y ∈ U) (g : G) :
    DifferentiableAt ℝ (fun y ↦ F y g) y := by
  have h : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, ℝ) ∞ (fun y ↦ F y g) y :=
    (hF.contMDiffAt hU hy g).comp y (contMDiffAt_id.prodMk contMDiffAt_const)
  exact h.contDiffAt.differentiableAt (by simp)

private lemma IsLocalFamily.continuous (hF : IsLocalFamily I U F) (hU : IsOpen U) {y : Fin n → ℝ} (hy : y ∈ U) : Continuous (F y) :=
  continuous_iff_continuousAt.2 fun g ↦
    (hF.contMDiffAt hU hy g).continuousAt.comp (f := fun g : G ↦ (y, g)) (by fun_prop)

private lemma IsLocalFamily.bounded (hF : IsLocalFamily I U F) (hU : IsOpen U) {y : Fin n → ℝ} (hy : y ∈ U) :
    ∃ V ∈ 𝓝 y, V ⊆ U ∧ ∃ C : ℝ, ∀ y' ∈ V, ∀ g, ‖F y' g‖ ≤ C := by
  obtain ⟨V, hV, K, hK, h0⟩ := hF.supp y hy
  obtain ⟨W, hW, hWV, hWc⟩ := local_compact_nhds (inter_mem hV (hU.mem_nhds hy))
  obtain ⟨C, hC⟩ := (hWc.prod hK).exists_bound_of_continuousOn
    (hF.smooth.continuousOn.mono (Set.prod_mono (hWV.trans Set.inter_subset_right) (Set.subset_univ K)))
  refine ⟨W, hW, hWV.trans Set.inter_subset_right, max C 0, fun y' hy' g ↦ ?_⟩
  by_cases hg : g ∈ K
  · exact (hC (y', g) ⟨hy', hg⟩).trans (le_max_left _ _)
  · rw [h0 y' (hWV hy').1 g hg, norm_zero]
    exact le_max_right _ _

private lemma IsLocalFamily.partial [IsManifold I ∞ G] (hF : IsLocalFamily I U F) (hU : IsOpen U) (i : Fin n) :
    IsLocalFamily I U (partialFamily i F) where
  smooth := by
    rintro ⟨y, g⟩ ⟨hy, -⟩
    have : IsManifold I 1 G := IsManifold.of_le (n := ∞) (by simp)
    have hf : ContMDiffAt ((𝓘(ℝ, Fin n → ℝ).prod I).prod 𝓘(ℝ, Fin n → ℝ)) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry fun (q : (Fin n → ℝ) × G) (y : Fin n → ℝ) ↦ F y q.2) ((y, g), y) :=
      (hF.contMDiffAt hU hy g).comp ((y, g), y) (contMDiffAt_snd.prodMk (contMDiffAt_snd.comp _ contMDiffAt_fst))
    have h := ContMDiffAt.mfderiv (I := 𝓘(ℝ, Fin n → ℝ)) (I' := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, Fin n → ℝ).prod I) (m := ∞) (n := ∞)
      (x₀ := (y, g)) (fun (q : (Fin n → ℝ) × G) (y : Fin n → ℝ) ↦ F y q.2) (fun q ↦ q.1) hf contMDiffAt_fst (by simp)
    simp only [mfderiv_eq_fderiv] at h
    have h1 := inTangentCoordinates_model_space (I := 𝓘(ℝ, Fin n → ℝ)) (I' := 𝓘(ℝ, ℝ)) (fun q : (Fin n → ℝ) × G ↦ q.1)
      (fun q ↦ F q.1 q.2) (fun q ↦ fderiv ℝ (fun y ↦ F y q.2) q.1) (y, g)
    have h2 : ContMDiffAt (𝓘(ℝ, Fin n → ℝ).prod I) 𝓘(ℝ, (Fin n → ℝ) →L[ℝ] ℝ) ∞
        (fun q : (Fin n → ℝ) × G ↦ fderiv ℝ (fun y ↦ F y q.2) q.1) (y, g) := by
      rw [← h1]
      exact h
    exact (h2.clm_apply (contMDiffAt_const (c := (Pi.single i (1 : ℝ) : Fin n → ℝ)))).contMDiffWithinAt
  supp := by
    intro y hy
    obtain ⟨V, hV, K, hK, h0⟩ := hF.supp y hy
    refine ⟨interior V, interior_mem_nhds.2 hV, K, hK, fun y' hy' g hg ↦ ?_⟩
    have h : (fun y ↦ F y g) =ᶠ[𝓝 y'] fun _ ↦ 0 := by
      filter_upwards [isOpen_interior.mem_nhds hy'] with w hw using h0 w (interior_subset hw) g hg
    simp only [partialFamily, partialDeriv]
    rw [h.fderiv_eq]
    simp

/-- A linear map on `ℝ^n` in terms of its values on the unit vectors. -/
private lemma fderiv_eq_sum (f : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) :
    fderiv ℝ f y = ∑ i, partialDeriv i f y • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) := by
  refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext fun i x ↦ ?_)
  have h : (Pi.single i x : Fin n → ℝ) = x • Pi.single i (1 : ℝ) := by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  simp only [ContinuousLinearMap.coe_coe, partialDeriv, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [h, map_smul, smul_eq_mul, mul_comm]

variable [MeasurableSpace G] [BorelSpace G] [IsManifold I ∞ G]

/-- Differentiation under the integral. -/
private lemma IsLocalFamily.hasFDerivAt_integral (hF : IsLocalFamily I U F) (hU : IsOpen U) (ν : Measure G) [IsFiniteMeasure ν]
    {y : Fin n → ℝ} (hy : y ∈ U) :
    HasFDerivAt (fun y ↦ ∫ g, F y g ∂ν)
      (∑ i, (∫ g, partialFamily i F y g ∂ν) • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)) y := by
  have hint : ∀ {F' : (Fin n → ℝ) → G → ℝ}, IsLocalFamily I U F' → Integrable (F' y) ν := by
    intro F' hF'
    obtain ⟨V, hV, -, C, hC⟩ := hF'.bounded hU hy
    exact Integrable.of_bound (hF'.continuous hU hy).aestronglyMeasurable C (Eventually.of_forall (hC y (mem_of_mem_nhds hV)))
  choose V hV hVU C hC using fun i ↦ (hF.partial hU i).bounded hU hy
  let F' : (Fin n → ℝ) → G → (Fin n → ℝ) →L[ℝ] ℝ := fun y g ↦ ∑ i, partialFamily i F y g • ContinuousLinearMap.proj i
  have hF'int : Integrable (F' y) ν := integrable_finsetSum _ fun i _ ↦ (hint (hF.partial hU i)).smul_const _
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := ν) (F := F) (F' := F') (x₀ := y) (s := (⋂ i, V i) ∩ U)
    (bound := fun _ ↦ ∑ i, C i * ‖(ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)‖)
    (inter_mem (iInter_mem.2 hV) (hU.mem_nhds hy))
    ((hU.mem_nhds hy |> fun h ↦ mem_of_superset h fun w hw ↦ (hF.continuous hU hw).aestronglyMeasurable)) (hint hF)
    hF'int.aestronglyMeasurable
    (Eventually.of_forall fun g w hw ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC i w (Set.mem_iInter.1 hw.1 i) g) (norm_nonneg _)))
    (integrable_const _)
    (Eventually.of_forall fun g w hw ↦ by
      simpa only [F', partialFamily, ← fderiv_eq_sum] using (hF.differentiableAt hU hw.2 g).hasFDerivAt)
  convert h using 1
  simp only [F']
  rw [integral_finsetSum _ fun i _ ↦ (hint (hF.partial hU i)).smul_const _]
  exact Finset.sum_congr rfl fun i _ ↦ (integral_smul_const _ _).symm

/-- The partial derivatives of the integral. -/
private lemma IsLocalFamily.partialDeriv_integral (hF : IsLocalFamily I U F) (hU : IsOpen U) (ν : Measure G) [IsFiniteMeasure ν]
    {y : Fin n → ℝ} (hy : y ∈ U) (i : Fin n) :
    partialDeriv i (fun y ↦ ∫ g, F y g ∂ν) y = ∫ g, partialFamily i F y g ∂ν := by
  rw [partialDeriv, (hF.hasFDerivAt_integral hU ν hy).fderiv]
  simp [Pi.single_apply]

private lemma contDiffOn_integral_nat (hU : IsOpen U) (ν : Measure G) [IsFiniteMeasure ν] (m : ℕ) :
    ∀ F : (Fin n → ℝ) → G → ℝ, IsLocalFamily I U F → ContDiffOn ℝ m (fun y ↦ ∫ g, F y g ∂ν) U := by
  induction m with
  | zero =>
    intro F hF
    exact contDiffOn_zero.2 fun y hy ↦ (hF.hasFDerivAt_integral hU ν hy).continuousAt.continuousWithinAt
  | succ m ih =>
    intro F hF
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun y hy ↦ (hF.hasFDerivAt_integral hU ν hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr (f := fun y ↦ ∑ i, (∫ g, partialFamily i F y g ∂ν) • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ))
      ?_ fun y hy ↦ (hF.hasFDerivAt_integral hU ν hy).fderiv
    exact ContDiffOn.sum fun i _ ↦ (ih _ (hF.partial hU i)).smul contDiffOn_const

/-- The integral of a family is smooth. -/
private lemma IsLocalFamily.contDiffOn_integral (hF : IsLocalFamily I U F) (hU : IsOpen U) (ν : Measure G) [IsFiniteMeasure ν] :
    ContDiffOn ℝ ∞ (fun y ↦ ∫ g, F y g ∂ν) U :=
  contDiffOn_infty.2 fun m ↦ contDiffOn_integral_nat hU ν m F hF

end Families

/-! ### First and second derivatives in local coordinates -/

section Jets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}

private lemma tendsto_mvfderiv (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source) {u : ℕ → C^∞⟮I, S; ℝ⟯} {f : C^∞⟮I, S; ℝ⟯}
    (h : ∀ i, Tendsto (fun k ↦ z.coordDeriv i (u k) x) atTop (𝓝 (z.coordDeriv i f x))) :
    Tendsto (fun k ↦ mvfderiv I (u k) x) atTop (𝓝 (mvfderiv I f x)) := by
  have hdecomp : ∀ g : C^∞⟮I, S; ℝ⟯,
      mvfderiv I g x = ∑ i, z.coordDeriv i g x • mvfderiv I (fun y ↦ z y i) x := by
    intro g
    ext w
    rw [mvfderiv_eq_sum z hx (g.contMDiff.mdifferentiableAt (by simp)) w]
    simp only [sum_apply, smul_apply, smul_eq_mul]
  simp only [hdecomp]
  exact tendsto_finsetSum _ fun i _ ↦ (h i).smul_const _

variable [IsManifold I ∞ S]

omit [IsManifold I ∞ S] in
private lemma form_eq_sum (z : LocalCoordinates I S n) {x : S} (hx : x ∈ z.source)
    (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    b = ∑ i, ∑ j, b (z.coordVector i x) (z.coordVector j x) •
      (mvfderiv I (fun y ↦ z y i) x).smulRight (mvfderiv I (fun y ↦ z y j) x) := by
  ext v w
  rw [eq_sum_apply_coordVector z hx b v w]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

/-- The Hessian for a connection depends continuously on the first and second partial derivatives in
local coordinates. -/
private lemma tendsto_hessian [FiniteDimensional ℝ E] [T2Space S] (D : HessianConnection I S) (z : LocalCoordinates I S n) {x : S}
    (hx : x ∈ z.source) {u : ℕ → C^∞⟮I, S; ℝ⟯} {f : C^∞⟮I, S; ℝ⟯}
    (h : ∀ i, Tendsto (fun k ↦ z.coordDeriv i (u k) x) atTop (𝓝 (z.coordDeriv i f x)))
    (h' : ∀ i j, Tendsto (fun k ↦ z.coordDeriv i (z.coordDeriv j (u k)) x) atTop (𝓝 (z.coordDeriv i (z.coordDeriv j f) x))) :
    Tendsto (fun k ↦ D.hessian (u k) x) atTop (𝓝 (D.hessian f x)) := by
  obtain ⟨Γ, hΓ⟩ := Kallenberg.HessianConnection.exists_isChristoffelSymbol D z
  have hb : ∀ i j, Tendsto (fun k ↦ D.hessian (u k) x (z.coordVector i x) (z.coordVector j x)) atTop
      (𝓝 (D.hessian f x (z.coordVector i x) (z.coordVector j x))) := by
    intro i j
    simp only [hΓ.apply_coordVector _ x hx i j]
    exact (h' i j).sub (tendsto_finsetSum _ fun k _ ↦ (h k).const_mul _)
  rw [form_eq_sum z hx (D.hessian f x)]
  refine Tendsto.congr (fun k ↦ (form_eq_sum z hx (D.hessian (u k) x)).symm) ?_
  exact tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ (hb i j).smul_const _

end Jets

/-! ### Averages of a function over right translations -/

section Translations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G] {n : ℕ}

/-- The function `(y, g) ↦ f (x g)`, where `x` has the coordinates `y`. -/
private def translateFamily (z : LocalCoordinates I G n) (f : C^∞⟮I, G; ℝ⟯) : (Fin n → ℝ) → G → ℝ :=
  fun y g ↦ f (z.toOpenPartialHomeomorph.symm y * g)

private lemma isLocalFamily_translate (z : LocalCoordinates I G n) (f : C^∞⟮I, G; ℝ⟯) (hf : HasCompactSupport f) :
    IsLocalFamily I z.toOpenPartialHomeomorph.target (translateFamily z f) where
  smooth := f.contMDiff.comp_contMDiffOn
    ((z.contMDiffOn_symm.comp contMDiffOn_fst fun _ hp ↦ hp.1).mul contMDiffOn_snd)
  supp := by
    intro y hy
    have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
    let e := z.toOpenPartialHomeomorph
    obtain ⟨W, hW, hWV, hWc⟩ := local_compact_nhds (e.open_target.mem_nhds hy)
    refine ⟨W, hW, (e.symm '' W)⁻¹ * tsupport f, (hWc.image_of_continuousOn (e.continuousOn_symm.mono hWV)).inv.mul hf,
      fun y' hy' g hg ↦ by_contra fun h ↦ hg ?_⟩
    exact ⟨(e.symm y')⁻¹, Set.inv_mem_inv.2 (Set.mem_image_of_mem _ hy'), e.symm y' * g, subset_tsupport _ h, inv_mul_cancel_left _ _⟩

variable [FiniteDimensional ℝ E] [BoundarylessManifold I G] [MeasurableSpace G] [BorelSpace G]

/-- The function `x ↦ ∫ f (x g) ν(dg)` is smooth, for a smooth function `f` with compact support on
a Lie group and a finite measure `ν`. -/
theorem ConvolutionJets.contMDiff_integral_mul (f : C^∞⟮I, G; ℝ⟯) (hf : HasCompactSupport f) (ν : Measure G) [IsFiniteMeasure ν] :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x ↦ ∫ g, f (x * g) ∂ν := by
  intro x
  obtain ⟨⟨z, hx⟩, -⟩ := Kallenberg.Internal.StochasticGeometry.exists_localCoordinates_mem_source (I := I) x
  let e := z.toOpenPartialHomeomorph
  have h := (isLocalFamily_translate z f hf).contDiffOn_integral e.open_target ν
  have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ ((fun y ↦ ∫ g, translateFamily z f y g ∂ν) ∘ e) x :=
    (h.contMDiffOn.comp z.contMDiffOn e.mapsTo).contMDiffAt (e.open_source.mem_nhds hx)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds hx] with w hw
  simp only [Function.comp_apply, translateFamily]
  rw [show z.toOpenPartialHomeomorph.symm (e w) = w from e.left_inv hw]

/-- The average as a smooth function. -/
private noncomputable def averageMap (f : C^∞⟮I, G; ℝ⟯) (hf : HasCompactSupport f) (ν : Measure G) [IsFiniteMeasure ν] : C^∞⟮I, G; ℝ⟯ :=
  ⟨fun x ↦ ∫ g, f (x * g) ∂ν, ConvolutionJets.contMDiff_integral_mul f hf ν⟩

omit [FiniteDimensional ℝ E] [BoundarylessManifold I G] in
private lemma coordDeriv_integral (z : LocalCoordinates I G n) (f : C^∞⟮I, G; ℝ⟯) (hf : HasCompactSupport f) (ν : Measure G)
    [IsFiniteMeasure ν] {x : G} (hx : x ∈ z.source) (i : Fin n) :
    z.coordDeriv i (fun x ↦ ∫ g, f (x * g) ∂ν) x = ∫ g, partialFamily i (translateFamily z f) (z x) g ∂ν :=
  (isLocalFamily_translate z f hf).partialDeriv_integral z.toOpenPartialHomeomorph.open_target ν
    (z.toOpenPartialHomeomorph.map_source hx) i

omit [FiniteDimensional ℝ E] [BoundarylessManifold I G] in
private lemma coordDeriv_coordDeriv_integral (z : LocalCoordinates I G n) (f : C^∞⟮I, G; ℝ⟯) (hf : HasCompactSupport f) (ν : Measure G)
    [IsFiniteMeasure ν] {x : G} (hx : x ∈ z.source) (i j : Fin n) :
    z.coordDeriv i (z.coordDeriv j (fun x ↦ ∫ g, f (x * g) ∂ν)) x =
      ∫ g, partialFamily i (partialFamily j (translateFamily z f)) (z x) g ∂ν := by
  let e := z.toOpenPartialHomeomorph
  have hF := (isLocalFamily_translate z f hf).partial e.open_target j
  have hy : e x ∈ e.target := e.map_source hx
  rw [← hF.partialDeriv_integral e.open_target ν hy i]
  have h : (fun y ↦ z.coordDeriv j (fun x ↦ ∫ g, f (x * g) ∂ν) (e.symm y)) =ᶠ[𝓝 (e x)]
      fun y ↦ ∫ g, partialFamily j (translateFamily z f) y g ∂ν := by
    filter_upwards [e.open_target.mem_nhds hy] with y hy
    rw [coordDeriv_integral z f hf ν (e.map_target hy) j, show z.toOpenPartialHomeomorph (e.symm y) = y from e.right_inv hy]
  simp only [LocalCoordinates.coordDeriv, partialDeriv] at h ⊢
  rw [h.fderiv_eq]

/-- If the finite measures `ν k` converge weakly to the unit mass at the identity, then the first
derivatives and the Hessians at the identity of the averages `x ↦ ∫ f (x g) ν k(dg)` converge to
those of `f`. -/
theorem ConvolutionJets.tendsto_integral_mul [T2Space G] (D : HessianConnection I G) (f : C^∞⟮I, G; ℝ⟯) (hf : HasCompactSupport f)
    (ν : ℕ → Measure G) [∀ k, IsFiniteMeasure (ν k)]
    (hν : ∀ φ : G → ℝ, Continuous φ → (∃ C, ∀ g, ‖φ g‖ ≤ C) → Tendsto (fun k ↦ ∫ g, φ g ∂ν k) atTop (𝓝 (φ 1)))
    (u : ℕ → C^∞⟮I, G; ℝ⟯) (hu : ∀ k x, u k x = ∫ g, f (x * g) ∂ν k) :
    Tendsto (fun k ↦ mvfderiv I (u k) 1) atTop (𝓝 (mvfderiv I f 1)) ∧
      Tendsto (fun k ↦ D.hessian (u k) 1) atTop (𝓝 (D.hessian f 1)) := by
  obtain ⟨⟨z, hx⟩, -⟩ := Kallenberg.Internal.StochasticGeometry.exists_localCoordinates_mem_source (I := I) (1 : G)
  let e := z.toOpenPartialHomeomorph
  have hy : z 1 ∈ e.target := e.map_source hx
  have hu' : ∀ k, (u k : G → ℝ) = fun x ↦ ∫ g, f (x * g) ∂ν k := fun k ↦ funext (hu k)
  -- the function itself is the average for the unit mass
  have hf' : (f : G → ℝ) = fun x ↦ ∫ g, f (x * g) ∂(Measure.dirac (1 : G)) := by
    funext x
    rw [integral_dirac, mul_one]
  have hF := isLocalFamily_translate z f hf
  have hlim : ∀ {F : (Fin (Module.finrank ℝ E) → ℝ) → G → ℝ}, IsLocalFamily I e.target F →
      Tendsto (fun k ↦ ∫ g, F (z 1) g ∂ν k) atTop (𝓝 (∫ g, F (z 1) g ∂(Measure.dirac (1 : G)))) := by
    intro F hF
    obtain ⟨V, hV, -, C, hC⟩ := hF.bounded e.open_target hy
    rw [integral_dirac]
    exact hν _ (hF.continuous e.open_target hy) ⟨C, hC _ (mem_of_mem_nhds hV)⟩
  have h1 : ∀ i, Tendsto (fun k ↦ z.coordDeriv i (u k) 1) atTop (𝓝 (z.coordDeriv i f 1)) := by
    intro i
    have h := hlim (hF.partial e.open_target i)
    rw [← coordDeriv_integral z f hf _ hx i, ← hf'] at h
    refine h.congr fun k ↦ ?_
    rw [← coordDeriv_integral z f hf _ hx i, hu' k]
  have h2 : ∀ i j, Tendsto (fun k ↦ z.coordDeriv i (z.coordDeriv j (u k)) 1) atTop (𝓝 (z.coordDeriv i (z.coordDeriv j f) 1)) := by
    intro i j
    have h := hlim ((hF.partial e.open_target j).partial e.open_target i)
    rw [← coordDeriv_coordDeriv_integral z f hf _ hx i j, ← hf'] at h
    refine h.congr fun k ↦ ?_
    rw [← coordDeriv_coordDeriv_integral z f hf _ hx i j, hu' k]
  exact ⟨tendsto_mvfderiv z hx h1, tendsto_hessian D z hx h1 h2⟩

end Translations

/-! ### Short increments of a continuous Lévy process -/

section Increments

/-- The averages of a continuous function on shrinking intervals converge to its value at zero. -/
private lemma tendsto_average_Ioc {Φ : ℝ≥0 → ℝ} (hΦ : Continuous Φ) {h : ℕ → ℝ≥0} (h0 : ∀ k, 0 < h k) (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun k ↦ (∫ s in Set.Ioc 0 (h k), Φ s ∂lebesgueNNReal) / (h k : ℝ)) atTop (𝓝 (Φ 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.1 hΦ.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hh δ hδ
  refine ⟨N, fun k hk ↦ ?_⟩
  have hpos : (0 : ℝ) < h k := h0 k
  have hvol : lebesgueNNReal (Set.Ioc 0 (h k)) = (h k : ENNReal) := by
    rw [Internal.JumpProcess.lebesgueNNReal_Ioc, ENNReal.coe_zero, tsub_zero]
  have hreal : lebesgueNNReal.real (Set.Ioc 0 (h k)) = h k := by
    rw [measureReal_def, hvol, ENNReal.coe_toReal]
  have hsub : ∫ s in Set.Ioc 0 (h k), (Φ s - Φ 0) ∂lebesgueNNReal = (∫ s in Set.Ioc 0 (h k), Φ s ∂lebesgueNNReal) - h k * Φ 0 := by
    rw [integral_sub (Internal.LargeDeviations.integrableOn_Ioc_lebesgueNNReal hΦ _)
      (Internal.LargeDeviations.integrableOn_Ioc_lebesgueNNReal continuous_const _), setIntegral_const, hreal, smul_eq_mul]
  have hle : ‖∫ s in Set.Ioc 0 (h k), (Φ s - Φ 0) ∂lebesgueNNReal‖ ≤ ε / 2 * h k := by
    rw [← hreal]
    refine norm_setIntegral_le_of_norm_le_const (by rw [hvol]; exact ENNReal.coe_lt_top) fun s hs ↦ ?_
    rw [← dist_eq_norm]
    refine (hδ' (lt_of_le_of_lt ?_ (hN k hk))).le
    rw [NNReal.dist_eq, NNReal.dist_eq, NNReal.coe_zero, sub_zero, sub_zero, abs_of_nonneg s.coe_nonneg, abs_of_nonneg (h k).coe_nonneg]
    exact_mod_cast hs.2
  rw [dist_eq_norm, show (∫ s in Set.Ioc 0 (h k), Φ s ∂lebesgueNNReal) / (h k : ℝ) - Φ 0 =
    (∫ s in Set.Ioc 0 (h k), (Φ s - Φ 0) ∂lebesgueNNReal) / h k by rw [hsub]; field_simp, norm_div, Real.norm_of_nonneg hpos.le,
    div_lt_iff₀ hpos]
  exact hle.trans_lt (by gcongr; linarith)

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω}

/-- A version of the increments from time zero with all paths continuous. -/
private lemma exists_version {X : ℝ≥0 → Ω → G} (hX : IsContinuousLeftLevyProcess X 𝓕 P) :
    ∃ Y : ℝ≥0 → Ω → G, (∀ ω, Continuous fun s ↦ Y s ω) ∧ (∀ s, Measurable (Y s)) ∧ (∀ ω, Y 0 ω = 1) ∧
      ∀ s, ∀ᵐ ω ∂P, Y s ω = (X 0 ω)⁻¹ * X s ω := by
  classical
  let N : Set Ω := toMeasurable P {ω | ¬ Continuous fun t ↦ X t ω}
  have hN : P N = 0 := (measure_toMeasurable _).trans (ae_iff.1 hX.continuous)
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hm : ∀ t, Measurable (X t) := fun t ↦ (hX.hasFilteredIndepIncrements.adapted t).mono (𝓕.le t) le_rfl
  refine ⟨fun s ω ↦ if ω ∈ N then 1 else (X 0 ω)⁻¹ * X s ω, fun ω ↦ ?_, fun s ↦ ?_, fun ω ↦ ?_, fun s ↦ ?_⟩
  · by_cases h : ω ∈ N
    · simp only [h, ite_true]
      exact continuous_const
    · simp only [h, ite_false]
      have hc : Continuous fun t ↦ X t ω := by_contra fun hc ↦ h (subset_toMeasurable _ _ hc)
      exact continuous_const.mul hc
  · exact Measurable.ite hNm measurable_const ((hm 0).inv.mul (hm s))
  · by_cases h : ω ∈ N <;> simp [h]
  · have h : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 hN
    filter_upwards [h] with ω hω
    simp only [hω, ite_false]

/-- The law of the increment from time zero at a uniform time in `(0, h]`. -/
private noncomputable def incrementMeasure (Y : ℝ≥0 → Ω → G) (P : Measure Ω) (h : ℝ≥0) : Measure G :=
  h⁻¹ • ((lebesgueNNReal.restrict (Set.Ioc 0 h)).prod P).map (Function.uncurry Y)

variable [IsProbabilityMeasure P]

omit [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [SecondCountableTopology G] [BorelSpace G] in
private lemma isFiniteMeasure_incrementMeasure (Y : ℝ≥0 → Ω → G) (h : ℝ≥0) : IsFiniteMeasure (incrementMeasure Y P h) := by
  have : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc 0 h)) := isFiniteMeasure_restrict.2 (by
    rw [Internal.JumpProcess.lebesgueNNReal_Ioc, ENNReal.coe_zero, tsub_zero]
    exact ENNReal.coe_ne_top)
  unfold incrementMeasure
  infer_instance

omit [Group G] [IsTopologicalGroup G] [SecondCountableTopology G] in
private lemma integral_incrementMeasure {Y : ℝ≥0 → Ω → G} (hY : Measurable (Function.uncurry Y)) (h : ℝ≥0) {φ : G → ℝ} (hφ : Continuous φ)
    (hb : ∃ C, ∀ g, ‖φ g‖ ≤ C) :
    ∫ g, φ g ∂(incrementMeasure Y P h) = (∫ s in Set.Ioc 0 h, ∫ ω, φ (Y s ω) ∂P ∂lebesgueNNReal) / (h : ℝ) := by
  have : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc 0 h)) := isFiniteMeasure_restrict.2 (by
    rw [Internal.JumpProcess.lebesgueNNReal_Ioc, ENNReal.coe_zero, tsub_zero]
    exact ENNReal.coe_ne_top)
  obtain ⟨C, hC⟩ := hb
  rw [incrementMeasure, integral_smul_nnreal_measure, integral_map hY.aemeasurable hφ.aestronglyMeasurable,
    integral_prod (fun p ↦ φ (Function.uncurry Y p)) (Integrable.of_bound (hφ.measurable.comp hY).aestronglyMeasurable C (Eventually.of_forall fun _ ↦ hC _)),
    NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, div_eq_inv_mul]
  rfl

end Increments

section Main

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {Ω : Type*}
  {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

omit [𝓕.IsRightContinuous] in
/-- The averages of a smooth function `f` with compact support over the increments `X_0⁻¹ X_s`, for
`s` in `(0, h]` with `h = 1 / (n + 1)`, are smooth functions, and their first derivatives and
Hessians at the identity converge to those of `f`. Here `X` is a continuous Lévy process in a Lie
group. -/
theorem ConvolutionJets.average {X : ℝ≥0 → Ω → G} (hX : IsContinuousLeftLevyProcess X 𝓕 P) (D : HessianConnection I G)
    (f : C^∞⟮I, G; ℝ⟯) (hf : HasCompactSupport f) :
    ∃ u : ℕ → C^∞⟮I, G; ℝ⟯, (∀ (n : ℕ) (x : G),
      let h : ℝ≥0 := ((n : ℝ≥0) + 1)⁻¹
      u n x = (∫ s in Set.Ioc 0 h, ∫ ω, f (x * ((X 0 ω)⁻¹ * X s ω)) ∂P ∂lebesgueNNReal) / (h : ℝ)) ∧
      Tendsto (fun n ↦ mvfderiv I (u n) 1) atTop (𝓝 (mvfderiv I f 1)) ∧
      Tendsto (fun n ↦ D.hessian (u n) 1) atTop (𝓝 (D.hessian f 1)) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace G := Manifold.locallyCompact_of_finiteDimensional I
  have : TopologicalSpace.MetrizableSpace G := TopologicalSpace.metrizableSpace_of_t3_secondCountable G
  obtain ⟨Y, hYc, hYm, hY0, hYX⟩ := exists_version hX
  have hY : Measurable (Function.uncurry Y) := measurable_uncurry_of_continuous_of_measurable hYc hYm
  let h : ℕ → ℝ≥0 := fun n ↦ ((n : ℝ≥0) + 1)⁻¹
  have h0 : ∀ n, 0 < h n := fun n ↦ by positivity
  have hh : Tendsto h atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    simpa [h, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hfin : ∀ n, IsFiniteMeasure (incrementMeasure Y P (h n)) := fun n ↦ isFiniteMeasure_incrementMeasure Y (h n)
  obtain ⟨C, hC⟩ := hf.exists_bound_of_continuous f.contMDiff.continuous
  refine ⟨fun n ↦ averageMap f hf (incrementMeasure Y P (h n)), fun n x ↦ ?_, ?_⟩
  · change ∫ g, f (x * g) ∂(incrementMeasure Y P (h n)) = _
    rw [integral_incrementMeasure hY (h n) (φ := fun g ↦ f (x * g)) (f.contMDiff.continuous.comp (continuous_const.mul continuous_id))
      ⟨C, fun g ↦ hC _⟩]
    congr 2
    funext s
    exact integral_congr_ae ((hYX s).mono fun ω hω ↦ by simp only [hω])
  · refine ConvolutionJets.tendsto_integral_mul D f hf (fun n ↦ incrementMeasure Y P (h n)) (fun φ hφ hb ↦ ?_) _ fun _ _ ↦ rfl
    simp only [integral_incrementMeasure hY _ hφ hb]
    obtain ⟨C, hC⟩ := hb
    have hΦ : Continuous fun s ↦ ∫ ω, φ (Y s ω) ∂P :=
      continuous_of_dominated (bound := fun _ ↦ C) (fun s ↦ (hφ.measurable.comp (hYm s)).aestronglyMeasurable)
        (fun s ↦ Eventually.of_forall fun ω ↦ hC _) (integrable_const _) (Eventually.of_forall fun ω ↦ hφ.comp (hYc ω))
    have := tendsto_average_Ioc hΦ h0 hh
    simpa only [hY0, integral_const, probReal_univ, one_smul] using this

end Main

end Kallenberg.Internal.StochasticGeometry
