/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
import Kallenberg.Internal.StochasticGeometry.AtlasSeries
-- `import all` for the private `mvfderiv_congr_of_eventuallyEq`
import all Kallenberg.Internal.StochasticGeometry.GermHessian
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.Normed.Group.Bounded

/-! # Auxiliary results: Countable tests controlling measurable coefficients

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.RateProblemLaws`. -/

@[expose] public section

open Filter Function Manifold MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology Manifold Uniformity

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.DenseJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- The differential operator `f ↦ ½ c(∇f) + df(a)`. -/
noncomputable def op (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (f : C^∞⟮I, S; ℝ⟯) (x : S) : ℝ :=
  (1 / 2 : ℝ) * c x (D.hessian f x) + mvfderiv I f x (a x)

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- The component `x ↦ p x * df_x(∂_i)` is smooth when `p` is supported in the coordinate domain. -/
private lemma oneEntry_contMDiff {d : ℕ} (p : C^∞⟮I, S; ℝ⟯)
    (z : LocalCoordinates I S d) (f : C^∞⟮I, S; ℝ⟯) (i : Fin d)
    (hp : tsupport p ⊆ z.source) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x ↦ p x * mvfderiv I f x (z.coordVector i x) := by
  obtain ⟨α, hα⟩ := exists_smoothOneForm_eq_mvfderiv (I := I) (S := S) f
  have hcomp : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x ↦ α x (z.coordVector i x)) z.source :=
    FrameComponents.one_component z α i
  have hw := AtlasSeries.weight (I := I) (S := S) (q := p) (U := z.source)
    z.toOpenPartialHomeomorph.open_source hp hcomp
  simpa [hα] using hw

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- The component `x ↦ p x * (D.hessian f)_x(∂_i, ∂_j)` is smooth when `p` is supported in the
coordinate domain. -/
private lemma twoEntry_contMDiff {d : ℕ} (p : C^∞⟮I, S; ℝ⟯)
    (z : LocalCoordinates I S d) (D : HessianConnection I S) (f : C^∞⟮I, S; ℝ⟯)
    (i j : Fin d) (hp : tsupport p ⊆ z.source) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      fun x ↦ p x * D.hessian f x (z.coordVector i x) (z.coordVector j x) := by
  have hcomp : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x ↦ D.hessian f x (z.coordVector i x) (z.coordVector j x)) z.source :=
    FrameComponents.two_component z (D.hessian f) i j
  exact AtlasSeries.weight (I := I) (S := S) (q := p) (U := z.source)
    z.toOpenPartialHomeomorph.open_source hp hcomp

/-- The indexing type of the continuous functions encoding a smooth compactly supported test
function: its value, its weighted coordinate-frame derivatives, and its weighted Hessian-frame
components. -/
private abbrev EntryIndex (d : ℕ) : Type :=
  Option (ℕ × (Fin d ⊕ Fin (d * d)))

universe u

/-- The product of continuous-function spaces in which compactly supported smooth functions are
encoded. -/
private abbrev EntrySpace (S : Type u) [TopologicalSpace S] (d : ℕ) : Type u :=
  EntryIndex d → C(S, ℝ)

/-- Encoding of a smooth function by its value and the countably many weighted coordinate-frame
components of its differential and Hessian. -/
private noncomputable def encode {d : ℕ} (p : ℕ → C^∞⟮I, S; ℝ⟯)
    (z : ℕ → LocalCoordinates I S d) (D : HessianConnection I S)
    (hps : ∀ r, tsupport (p r) ⊆ (z r).source)
    (f : C^∞⟮I, S; ℝ⟯) : EntrySpace S d :=
  fun j ↦
    match j with
    | none => ⟨fun x ↦ f x, f.contMDiff.continuous⟩
    | some (r, Sum.inl i) =>
        ⟨fun x ↦ p r x * mvfderiv I f x ((z r).coordVector i x),
          (oneEntry_contMDiff (p r) (z r) f i (hps r)).continuous⟩
    | some (r, Sum.inr k) =>
        let q := finProdFinEquiv.symm k
        ⟨fun x ↦ p r x * D.hessian f x ((z r).coordVector q.1 x) ((z r).coordVector q.2 x),
          (twoEntry_contMDiff (p r) (z r) D f q.1 q.2 (hps r)).continuous⟩

omit [BoundarylessManifold I S] [T2Space S] in
/-- The compactly supported smooth functions admit a sequence which is dense for the encoding of
values, weighted differentials and weighted Hessians on compact sets. -/
private lemma exists_dense_lift {d : ℕ} (p : ℕ → C^∞⟮I, S; ℝ⟯)
    (z : ℕ → LocalCoordinates I S d) (D : HessianConnection I S)
    (hps : ∀ r, tsupport (p r) ⊆ (z r).source) :
    ∃ G : ℕ → {f : C^∞⟮I, S; ℝ⟯ // HasCompactSupport (f : S → ℝ)},
      ∀ (f : {f : C^∞⟮I, S; ℝ⟯ // HasCompactSupport (f : S → ℝ)})
        (J0 : Finset (EntryIndex d)) (Cset : EntryIndex d → Set S)
        (_hCset : ∀ j ∈ J0, IsCompact (Cset j)) (δ : EntryIndex d → ℝ)
        (_hδ : ∀ j ∈ J0, 0 < δ j),
        ∃ k, ∀ j ∈ J0, ∀ x ∈ Cset j,
          |(encode p z D hps (G k).1 j) x - (encode p z D hps f.1 j) x| < δ j := by
  classical
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  let imageSet : Set (EntrySpace S d) :=
    Set.range fun f : {f : C^∞⟮I, S; ℝ⟯ // HasCompactSupport (f : S → ℝ)} =>
      encode p z D hps f.1
  let zeroComp : {f : C^∞⟮I, S; ℝ⟯ // HasCompactSupport (f : S → ℝ)} :=
    ⟨0, HasCompactSupport.zero⟩
  have : Nonempty imageSet := ⟨⟨encode p z D hps zeroComp.1, ⟨zeroComp, rfl⟩⟩⟩
  let ds : ℕ → imageSet := TopologicalSpace.denseSeq imageSet
  have hds : DenseRange ds := TopologicalSpace.denseRange_denseSeq imageSet
  choose lift hlift using fun k => (ds k).2
  refine ⟨lift, ?_⟩
  intro f J0 Cset _hCset δ _hδ
  let target : EntrySpace S d := encode p z D hps f.1
  let targetSub : imageSet := ⟨target, ⟨f, rfl⟩⟩
  let U : Set (EntrySpace S d) :=
    {g | ∀ j ∈ J0, ∀ x ∈ Cset j, |g j x - target j x| < δ j}
  have hcomponent : ∀ j ∈ J0,
      {h : C(S, ℝ) | ∀ x ∈ Cset j, |h x - target j x| < δ j} ∈ 𝓝 (target j) := by
    intro j hj
    let V : Set (ℝ × ℝ) := {q | |q.1 - q.2| < δ j}
    have hV : V ∈ 𝓤 ℝ := by
      simpa [V, Real.dist_eq] using (Metric.dist_mem_uniformity (α := ℝ) (_hδ j hj))
    have hE : {fg : C(S, ℝ) × C(S, ℝ) | ∀ x ∈ Cset j, (fg.1 x, fg.2 x) ∈ V} ∈
        𝓤 (C(S, ℝ)) :=
      (ContinuousMap.hasBasis_compactConvergenceUniformity (α := S) (β := ℝ)).mem_of_mem
        (i := (Cset j, V)) ⟨_hCset j hj, hV⟩
    have hball := UniformSpace.ball_mem_nhds (target j) hE
    refine Filter.mem_of_superset hball ?_
    intro h hh x hx
    have hxV : (target j x, h x) ∈ V := hh x hx
    have hlt : |target j x - h x| < δ j := hxV
    rwa [abs_sub_comm] at hlt
  have hU : U ∈ 𝓝 target := by
    rw [nhds_pi]
    let t : ∀ j, Set (C(S, ℝ)) := fun j =>
      if hj : j ∈ J0 then {h : C(S, ℝ) | ∀ x ∈ Cset j, |h x - target j x| < δ j}
      else Set.univ
    have ht : ∀ j ∈ J0, t j ∈ 𝓝 (target j) := by
      intro j hj
      simpa [t, hj] using hcomponent j hj
    have hpi : Set.pi (↑J0 : Set (EntryIndex d)) t ∈ Filter.pi (fun j => 𝓝 (target j)) :=
      Filter.pi_mem_pi J0.finite_toSet ht
    refine Filter.mem_of_superset hpi ?_
    intro g hg j hj x hx
    have hgj : ∀ x ∈ Cset j, |g j x - target j x| < δ j := by
      simpa [t, hj] using hg j hj
    exact hgj x hx
  have hUsub : {y : imageSet | y.1 ∈ U} ∈ 𝓝 targetSub :=
    (continuous_subtype_val (p := fun y : EntrySpace S d => y ∈ imageSet)).tendsto targetSub hU
  obtain ⟨k, hk⟩ := hds.mem_nhds hUsub
  refine ⟨k, ?_⟩
  intro j hj x hx
  have hkU : (ds k).1 ∈ U := hk
  have hLift : (ds k).1 = encode p z D hps (lift k).1 := (hlift k).symm
  rw [hLift] at hkU
  exact hkU j hj x hx

/-- The index type used to interleave dense tests with coordinate functions and tensor forms. -/
private abbrev CombinedIndex (d : ℕ) : Type :=
  ℕ × Option (Fin d ⊕ Fin (d * d))

/-- If `enum` is a surjection onto `S`, then the preimages of a finite set of indices are contained
in an initial segment, and a nonnegative sum over them is bounded by the sum over that initial
segment. -/
private lemma sum_pre_le {ι : Type*} (enum : ℕ → ι) (henum : Surjective enum)
    (S : Finset ι) (n : ℕ)
    (hn : ∀ t ∈ S, Classical.choose (henum t) < n) (h : ℕ → ℝ)
    (hh : ∀ l, 0 ≤ h l) :
    ∑ t ∈ S, h (Classical.choose (henum t)) ≤ ∑ l ∈ Finset.range n, h l := by
  classical
  let pre : ι → ℕ := fun t ↦ Classical.choose (henum t)
  have hpre_enum : ∀ t, enum (pre t) = t := fun t ↦ Classical.choose_spec (henum t)
  have hinj : Set.InjOn pre (↑S) := by
    intro s₁ _ s₂ _ hEq
    have : enum (pre s₁) = enum (pre s₂) := by rw [hEq]
    simpa [hpre_enum] using this
  have himage : S.image pre ⊆ Finset.range n := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨t, ht, rfl⟩
    exact Finset.mem_range.mpr (hn t ht)
  calc
    ∑ t ∈ S, h (pre t) = ∑ l ∈ S.image pre, h l := by
      rw [Finset.sum_image]
      intro x hx y hy hxy
      exact hinj hx hy hxy
    _ ≤ ∑ l ∈ Finset.range n, h l :=
      Finset.sum_le_sum_of_subset_of_nonneg himage fun l _ _ ↦ hh l

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- The differential of a difference of smooth functions is the difference of the differentials. -/
private lemma mvfderiv_sub_smooth (f g : C^∞⟮I, S; ℝ⟯) (x : S) :
    mvfderiv I (f - g) x = mvfderiv I f x - mvfderiv I g x := by
  rw [ContMDiffMap.coe_sub,
    mvfderiv_sub (f.contMDiff.mdifferentiableAt (by simp)) (g.contMDiff.mdifferentiableAt (by simp))]

/-- A sum over a finite type injected into another finite type is bounded by the full sum, for a
nonnegative function. -/
private lemma sum_comp_le_sum_univ {α β : Type*} [Fintype α] [Fintype β]
    (j : α → β) (hj : Function.Injective j) (h : β → ℝ) (hh : ∀ b, 0 ≤ h b) :
    (∑ a, h (j a)) ≤ ∑ b, h b := by
  classical
  calc
    ∑ a, h (j a) = ∑ b ∈ Finset.univ.image j, h b := by
      rw [Finset.sum_image]
      intro a _ a' _ hEq
      exact hj hEq
    _ ≤ ∑ b, h b :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun b _ ↦ Finset.mem_univ b) fun b _ _ ↦ hh b

/-- A chosen smooth one-form equal to the differential of a smooth function. -/
private noncomputable def oneFormOf (f : C^∞⟮I, S; ℝ⟯) : SmoothOneForm I S :=
  Classical.choose (exists_smoothOneForm_eq_mvfderiv (I := I) (S := S) f)

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- The chosen one-form of `oneFormOf` is the differential pointwise. -/
private lemma oneFormOf_apply (f : C^∞⟮I, S; ℝ⟯) (x : S) :
    oneFormOf f x = mvfderiv I f x :=
  Classical.choose_spec (exists_smoothOneForm_eq_mvfderiv (I := I) (S := S) f) x

/-- A chosen smooth bilinear form equal to the tensor product of the differentials of two smooth
functions. -/
private noncomputable def tensorOf (f g : C^∞⟮I, S; ℝ⟯) : SmoothBilinearForm I S :=
  Classical.choose (exists_smoothBilinearForm_eq_tensorForm (I := I) (S := S)
    (oneFormOf f) (oneFormOf g))

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- The chosen tensor form of `tensorOf` is the tensor product of the differentials pointwise. -/
private lemma tensorOf_apply_form (f g : C^∞⟮I, S; ℝ⟯) (x : S) :
    tensorOf f g x = tensorForm I (fun y ↦ mvfderiv I f y) (fun y ↦ mvfderiv I g y) x := by
  unfold tensorOf
  have h := (Classical.choose_spec (exists_smoothBilinearForm_eq_tensorForm (I := I) (S := S)
    (oneFormOf f) (oneFormOf g)) x).1
  rw [h]
  ext u v
  simp [tensorForm, oneFormOf_apply]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- A bound for `df_x(a x)` on a compact set covered by an atlas prefix, from bounds on the
weighted coordinate-frame components of `df`. -/
private lemma deriv_bound_of_atlas {d : ℕ} (p : ℕ → C^∞⟮I, S; ℝ⟯)
    (z : ℕ → LocalCoordinates I S d) (φ : ℕ → Fin d → C^∞⟮I, S; ℝ⟯)
    (hps : ∀ r, tsupport (p r) ⊆ (z r).source)
    (hφ : ∀ r i, ∀ᶠ y in 𝓝ˢ (tsupport (p r)), φ r i y = z r y i)
    (a : ∀ x : S, TangentSpace I x) (R : ℕ) (K : Set S)
    (hsum : ∀ x ∈ K, (∑ r ∈ Finset.range R, p r x) = 1)
    (h : C^∞⟮I, S; ℝ⟯) (M : ℝ)
    (hM : ∀ r ∈ Finset.range R, ∀ i : Fin d, ∀ x ∈ K,
      |p r x * mvfderiv I h x ((z r).coordVector i x)| ≤ M)
    {x : S} (hx : x ∈ K) :
    |mvfderiv I h x (a x)| ≤
      M * ∑ r ∈ Finset.range R, ∑ i : Fin d, |mvfderiv I (φ r i) x (a x)| := by
  classical
  choose coeff hval hrep using fun r ↦
    AtlasSeries.oneForm_representation (z r) (φ r) (p r) (hps r) (hφ r) (oneFormOf h)
  have hcoeff : ∀ r ∈ Finset.range R, ∀ i : Fin d, |coeff r i x| ≤ M := by
    intro r hr i
    rw [hval r i x, oneFormOf_apply]
    exact hM r hr i x hx
  calc
    |mvfderiv I h x (a x)|
        = |∑ r ∈ Finset.range R, p r x * mvfderiv I h x (a x)| := by
          rw [← Finset.sum_mul, hsum x hx, one_mul]
    _ ≤ ∑ r ∈ Finset.range R, |p r x * mvfderiv I h x (a x)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ Finset.range R,
          |∑ i : Fin d, coeff r i x * mvfderiv I (φ r i) x (a x)| := by
          apply Finset.sum_congr rfl
          intro r _
          have hr := hrep r x (a x)
          rw [oneFormOf_apply] at hr
          rw [hr]
    _ ≤ ∑ r ∈ Finset.range R,
          ∑ i : Fin d, |coeff r i x * mvfderiv I (φ r i) x (a x)| := by
          apply Finset.sum_le_sum
          intro r _
          exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ Finset.range R,
          ∑ i : Fin d, |coeff r i x| * |mvfderiv I (φ r i) x (a x)| := by
          simp only [abs_mul]
    _ ≤ ∑ r ∈ Finset.range R,
          ∑ i : Fin d, M * |mvfderiv I (φ r i) x (a x)| := by
          apply Finset.sum_le_sum
          intro r hr
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_right (hcoeff r hr i) (abs_nonneg _)
    _ = M * ∑ r ∈ Finset.range R, ∑ i : Fin d, |mvfderiv I (φ r i) x (a x)| := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.mul_sum]

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- A bound for `c_x(b x)` on a compact set covered by an atlas prefix, from bounds on the
weighted coordinate-frame components of `b`. -/
private lemma c_bound_of_atlas {d : ℕ} (p : ℕ → C^∞⟮I, S; ℝ⟯)
    (z : ℕ → LocalCoordinates I S d) (φ : ℕ → Fin d → C^∞⟮I, S; ℝ⟯)
    (hps : ∀ r, tsupport (p r) ⊆ (z r).source)
    (hφ : ∀ r i, ∀ᶠ y in 𝓝ˢ (tsupport (p r)), φ r i y = z r y i)
    (T : ℕ → Fin (d * d) → SmoothBilinearForm I S)
    (hT : ∀ r k x,
      T r k x = tensorForm I
        (fun y ↦ mvfderiv I (φ r (finProdFinEquiv.symm k).1) y)
        (fun y ↦ mvfderiv I (φ r (finProdFinEquiv.symm k).2) y) x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (R : ℕ) (K : Set S)
    (hsum : ∀ x ∈ K, (∑ r ∈ Finset.range R, p r x) = 1)
    (b : SmoothBilinearForm I S) (M : ℝ)
    (hM : ∀ r ∈ Finset.range R, ∀ k : Fin (d * d), ∀ x ∈ K,
      |p r x * b x ((z r).coordVector (finProdFinEquiv.symm k).1 x)
        ((z r).coordVector (finProdFinEquiv.symm k).2 x)| ≤ M)
    {x : S} (hx : x ∈ K) :
    |c x (b x)| ≤ M * ∑ r ∈ Finset.range R, ∑ k : Fin (d * d), |c x (T r k x)| := by
  classical
  choose coeff hval hrep using fun r ↦
    AtlasSeries.bilinearForm_representation_fin (z r) (φ r) (p r) (hps r) (hφ r) b
  have hform : ∀ r,
      p r x • b x = ∑ k : Fin (d * d), coeff r k x • T r k x := by
    intro r
    ext u v
    have hrepuv := hrep r x u v
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
    rw [hrepuv]
    apply Finset.sum_congr rfl
    intro k _
    rw [hT r k x]
    rfl
  have hcoeff : ∀ r ∈ Finset.range R, ∀ k : Fin (d * d), |coeff r k x| ≤ M := by
    intro r hr k
    rw [hval r k x]
    exact hM r hr k x hx
  calc
    |c x (b x)| = |(∑ r ∈ Finset.range R, p r x) * c x (b x)| := by
          rw [hsum x hx, one_mul]
    _ = |∑ r ∈ Finset.range R, p r x * c x (b x)| := by
          rw [Finset.sum_mul]
    _ = |∑ r ∈ Finset.range R, c x (p r x • b x)| := by
          congr 1
          apply Finset.sum_congr rfl
          intro r _
          rw [map_smul, smul_eq_mul]
    _ = |∑ r ∈ Finset.range R, ∑ k : Fin (d * d), coeff r k x * c x (T r k x)| := by
          congr 1
          apply Finset.sum_congr rfl
          intro r _
          rw [hform r, map_sum]
          apply Finset.sum_congr rfl
          intro k _
          rw [map_smul, smul_eq_mul]
    _ ≤ ∑ r ∈ Finset.range R,
          |∑ k : Fin (d * d), coeff r k x * c x (T r k x)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.range R,
          ∑ k : Fin (d * d), |coeff r k x * c x (T r k x)| := by
          apply Finset.sum_le_sum
          intro r _
          exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ r ∈ Finset.range R,
          ∑ k : Fin (d * d), |coeff r k x| * |c x (T r k x)| := by
          simp only [abs_mul]
    _ ≤ ∑ r ∈ Finset.range R,
          ∑ k : Fin (d * d), M * |c x (T r k x)| := by
          apply Finset.sum_le_sum
          intro r hr
          apply Finset.sum_le_sum
          intro k _
          exact mul_le_mul_of_nonneg_right (hcoeff r hr k) (abs_nonneg _)
    _ = M * ∑ r ∈ Finset.range R, ∑ k : Fin (d * d), |c x (T r k x)| := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.mul_sum]

/-- The dense-tests statement in the nonempty case. -/
private lemma dense_nonempty [Nonempty S] (D : HessianConnection I S)
    (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) :
    ∃ (F : ℕ → C^∞⟮I, S; ℝ⟯) (B : ℕ → SmoothBilinearForm I S),
      (∀ i, HasCompactSupport (F i)) ∧
      ∀ K : Set S, IsCompact K →
        let w := fun (n : ℕ) (x : S) ↦
          1 + ∑ i ∈ Finset.range n, (|mvfderiv I (F i) x (a x)| + |c x (B i x)|)
        ∃ n, (∀ (f : C^∞⟮I, S; ℝ⟯) (ε : ℝ), 0 < ε → ∃ j, ∀ x ∈ K,
          |F j x - f x| ≤ ε ∧ |op D a c (F j) x - op D a c f x| ≤ ε * w n x) ∧
          (∀ (f : C^∞⟮I, S; ℝ⟯) (b : SmoothBilinearForm I S), ∃ L : ℝ, ∀ x ∈ K,
            |mvfderiv I f x (a x)| + |c x (b x)| ≤ L * w n x) := by
  classical
  let d : ℕ := Module.finrank ℝ E
  obtain ⟨p, z, χ, hp_nonneg, hp_supp, hχ_coord, hp_sum⟩ :=
    AtlasSeries.atlas (I := I) (S := S)
  let hps : ∀ r, tsupport (p r) ⊆ (z r).source := fun r ↦ (hp_supp r).2
  have hpc : ∀ r, HasCompactSupport (p r) := fun r ↦ (hp_supp r).1
  have hq_exists : ∀ r, ∃ q : C^∞⟮I, S; ℝ⟯, HasCompactSupport q ∧
      tsupport q ⊆ (z r).source ∧ (∀ y, q y ∈ Set.Icc (0 : ℝ) 1) ∧
        ∀ᶠ y in 𝓝ˢ (tsupport (p r)), q y = 1 := by
    intro r
    exact SmoothCutoff.cutoff I (hpc r).isCompact (z r).toOpenPartialHomeomorph.open_source
      (hps r)
  choose q hqc hqs hqI hq1 using hq_exists
  let φ : ℕ → Fin d → C^∞⟮I, S; ℝ⟯ := fun r i ↦ q r * χ r i
  have hφ_compact : ∀ r i, HasCompactSupport (φ r i : S → ℝ) := by
    intro r i
    have hm : HasCompactSupport ((q r : S → ℝ) * (χ r i : S → ℝ)) :=
      HasCompactSupport.mul_right (f' := (χ r i : S → ℝ)) (hqc r)
    simpa [φ] using hm
  have hφ_coord : ∀ r i, ∀ᶠ y in 𝓝ˢ (tsupport (p r)), φ r i y = z r y i := by
    intro r i
    filter_upwards [hq1 r, hχ_coord r i] with y hyq hyχ
    simp [φ, hyq, hyχ]
  let T : ℕ → Fin (d * d) → SmoothBilinearForm I S := fun r k ↦
    let ij := finProdFinEquiv.symm k
    tensorOf (φ r ij.1) (φ r ij.2)
  have hT : ∀ r k x, T r k x = tensorForm I
      (fun y ↦ mvfderiv I (φ r (finProdFinEquiv.symm k).1) y)
      (fun y ↦ mvfderiv I (φ r (finProdFinEquiv.symm k).2) y) x := by
    intro r k x
    simpa [T] using tensorOf_apply_form (φ r (finProdFinEquiv.symm k).1)
      (φ r (finProdFinEquiv.symm k).2) x
  obtain ⟨G, hG⟩ := exists_dense_lift (I := I) (S := S) p z D hps
  let Idx := CombinedIndex d
  obtain ⟨enum, henum⟩ := exists_surjective_nat Idx
  let Fseq : ℕ → C^∞⟮I, S; ℝ⟯ := fun l ↦
    match (enum l).2 with
    | none => (G (enum l).1).1
    | some (Sum.inl i) => φ (enum l).1 i
    | some (Sum.inr _) => 0
  let Bseq : ℕ → SmoothBilinearForm I S := fun l ↦
    match (enum l).2 with
    | some (Sum.inr k) => T (enum l).1 k
    | _ => 0
  have hF_compact : ∀ l, HasCompactSupport (Fseq l : S → ℝ) := by
    intro l
    cases htag : (enum l).2 with
    | none =>
        have h := (G (enum l).1).2
        simpa [Fseq, htag] using h
    | some tag =>
        cases tag with
        | inl i =>
            have h := hφ_compact (enum l).1 i
            simpa [Fseq, htag] using h
        | inr k =>
            have h0 : HasCompactSupport ((0 : C^∞⟮I, S; ℝ⟯) : S → ℝ) := by
              simpa using (HasCompactSupport.zero : HasCompactSupport (fun _ : S ↦ (0 : ℝ)))
            simpa [Fseq, htag] using h0
  refine ⟨Fseq, Bseq, hF_compact, ?_⟩
  intro K hK
  let w : ℕ → S → ℝ := fun n x ↦
    1 + ∑ i ∈ Finset.range n, (|mvfderiv I (Fseq i) x (a x)| + |c x (Bseq i x)|)
  change ∃ n, (∀ (f : C^∞⟮I, S; ℝ⟯) (ε : ℝ), 0 < ε → ∃ j, ∀ x ∈ K,
    |Fseq j x - f x| ≤ ε ∧ |op D a c (Fseq j) x - op D a c f x| ≤ ε * w n x) ∧
    (∀ (f : C^∞⟮I, S; ℝ⟯) (b : SmoothBilinearForm I S), ∃ L : ℝ, ∀ x ∈ K,
      |mvfderiv I f x (a x)| + |c x (b x)| ≤ L * w n x)
  obtain ⟨R, hR⟩ := hp_sum K hK
  have hsumK : ∀ x ∈ K, (∑ r ∈ Finset.range R, p r x) = 1 :=
    fun x hx ↦ hR R le_rfl x hx
  let Cchart : Set S := ⋃ r ∈ Finset.range R, tsupport (p r)
  have hCchart_compact : IsCompact Cchart := by
    simpa only [Cchart] using
      (Finset.range R).isCompact_biUnion (f := fun r ↦ tsupport (p r))
        (fun r _ ↦ (hpc r).isCompact)
  let tags : Finset Idx :=
    (Finset.range R).product (Finset.univ : Finset (Option (Fin d ⊕ Fin (d * d))))
  let pre : Idx → ℕ := fun t ↦ Classical.choose (henum t)
  have hpre_enum : ∀ t, enum (pre t) = t := fun t ↦ Classical.choose_spec (henum t)
  let n : ℕ := (∑ t ∈ tags, pre t) + 1
  have hpre_lt : ∀ t ∈ tags, pre t < n := by
    intro t ht
    have hle : pre t ≤ ∑ u ∈ tags, pre u :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) ht
    dsimp [n]
    omega
  have htags_sum : ∀ (h : ℕ → ℝ),
      (∑ t ∈ tags, h (pre t)) =
        ∑ r ∈ Finset.range R, ∑ u : Option (Fin d ⊕ Fin (d * d)), h (pre (r, u)) := by
    intro h
    dsimp [tags]
    rw [Finset.sum_product]
  have hcoord_sum : ∀ x : S,
      (∑ r ∈ Finset.range R, ∑ i : Fin d, |mvfderiv I (φ r i) x (a x)|) ≤
        ∑ l ∈ Finset.range n, |mvfderiv I (Fseq l) x (a x)| := by
    intro x
    let h : ℕ → ℝ := fun l ↦ |mvfderiv I (Fseq l) x (a x)|
    have hrow : ∀ r : ℕ,
        (∑ i : Fin d, h (pre (r, some (Sum.inl i)))) ≤
          ∑ u : Option (Fin d ⊕ Fin (d * d)), h (pre (r, u)) := by
      intro r
      let j : Fin d → Option (Fin d ⊕ Fin (d * d)) := fun i ↦ some (Sum.inl i)
      have hj : Function.Injective j := by
        intro i i' hii
        exact Sum.inl.inj (Option.some.inj hii)
      exact sum_comp_le_sum_univ j hj (fun u ↦ h (pre (r, u)))
        (fun _ ↦ abs_nonneg _)
    have hcoord_eq : ∀ r i, h (pre (r, some (Sum.inl i))) =
        |mvfderiv I (φ r i) x (a x)| := by
      intro r i
      have he := hpre_enum (r, some (Sum.inl i))
      simp [h, Fseq, he]
    calc
      (∑ r ∈ Finset.range R, ∑ i : Fin d, |mvfderiv I (φ r i) x (a x)|)
          = ∑ r ∈ Finset.range R, ∑ i : Fin d, h (pre (r, some (Sum.inl i))) := by
              apply Finset.sum_congr rfl
              intro r _
              apply Finset.sum_congr rfl
              intro i _
              exact (hcoord_eq r i).symm
      _ ≤ ∑ r ∈ Finset.range R,
            ∑ u : Option (Fin d ⊕ Fin (d * d)), h (pre (r, u)) := by
              apply Finset.sum_le_sum
              intro r _
              exact hrow r
      _ = ∑ t ∈ tags, h (pre t) := (htags_sum h).symm
      _ ≤ ∑ l ∈ Finset.range n, h l := by
              apply sum_pre_le enum henum tags n hpre_lt h (fun _ ↦ abs_nonneg _)
  have htensor_sum : ∀ x : S,
      (∑ r ∈ Finset.range R, ∑ k : Fin (d * d), |c x (T r k x)|) ≤
        ∑ l ∈ Finset.range n, |c x (Bseq l x)| := by
    intro x
    let h : ℕ → ℝ := fun l ↦ |c x (Bseq l x)|
    have hrow : ∀ r : ℕ,
        (∑ k : Fin (d * d), h (pre (r, some (Sum.inr k)))) ≤
          ∑ u : Option (Fin d ⊕ Fin (d * d)), h (pre (r, u)) := by
      intro r
      let j : Fin (d * d) → Option (Fin d ⊕ Fin (d * d)) := fun k ↦ some (Sum.inr k)
      have hj : Function.Injective j := by
        intro k k' hkk
        exact Sum.inr.inj (Option.some.inj hkk)
      exact sum_comp_le_sum_univ j hj (fun u ↦ h (pre (r, u)))
        (fun _ ↦ abs_nonneg _)
    have htensor_eq : ∀ r k, h (pre (r, some (Sum.inr k))) = |c x (T r k x)| := by
      intro r k
      have he := hpre_enum (r, some (Sum.inr k))
      simp [h, Bseq, he]
    calc
      (∑ r ∈ Finset.range R, ∑ k : Fin (d * d), |c x (T r k x)|)
          = ∑ r ∈ Finset.range R, ∑ k : Fin (d * d), h (pre (r, some (Sum.inr k))) := by
              apply Finset.sum_congr rfl
              intro r _
              apply Finset.sum_congr rfl
              intro k _
              exact (htensor_eq r k).symm
      _ ≤ ∑ r ∈ Finset.range R,
            ∑ u : Option (Fin d ⊕ Fin (d * d)), h (pre (r, u)) := by
              apply Finset.sum_le_sum
              intro r _
              exact hrow r
      _ = ∑ t ∈ tags, h (pre t) := (htags_sum h).symm
      _ ≤ ∑ l ∈ Finset.range n, h l := by
              apply sum_pre_le enum henum tags n hpre_lt h (fun _ ↦ abs_nonneg _)
  have hw_ge_one : ∀ x : S, 1 ≤ w n x := by
    intro x
    dsimp [w]
    have hsum_nonneg : 0 ≤ ∑ l ∈ Finset.range n,
        (|mvfderiv I (Fseq l) x (a x)| + |c x (Bseq l x)|) :=
      Finset.sum_nonneg fun l _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hSd_w : ∀ x : S,
      (∑ r ∈ Finset.range R, ∑ i : Fin d, |mvfderiv I (φ r i) x (a x)|) ≤ w n x := by
    intro x
    have h1 := hcoord_sum x
    have h2 : (∑ l ∈ Finset.range n, |mvfderiv I (Fseq l) x (a x)|) ≤
        ∑ l ∈ Finset.range n, (|mvfderiv I (Fseq l) x (a x)| + |c x (Bseq l x)|) :=
      Finset.sum_le_sum fun l _ ↦ le_add_of_nonneg_right (abs_nonneg _)
    have h3 : (∑ l ∈ Finset.range n,
        (|mvfderiv I (Fseq l) x (a x)| + |c x (Bseq l x)|)) ≤ w n x := by
      dsimp [w]
      linarith [hw_ge_one x]
    exact le_trans h1 (le_trans h2 h3)
  have hSc_w : ∀ x : S,
      (∑ r ∈ Finset.range R, ∑ k : Fin (d * d), |c x (T r k x)|) ≤ w n x := by
    intro x
    have h1 := htensor_sum x
    have h2 : (∑ l ∈ Finset.range n, |c x (Bseq l x)|) ≤
        ∑ l ∈ Finset.range n, (|mvfderiv I (Fseq l) x (a x)| + |c x (Bseq l x)|) :=
      Finset.sum_le_sum fun l _ ↦ le_add_of_nonneg_left (abs_nonneg _)
    have h3 : (∑ l ∈ Finset.range n,
        (|mvfderiv I (Fseq l) x (a x)| + |c x (Bseq l x)|)) ≤ w n x := by
      dsimp [w]
      linarith [hw_ge_one x]
    exact le_trans h1 (le_trans h2 h3)
  let J0 : Finset (EntryIndex d) :=
    insert none (((Finset.range R).product
      (Finset.univ : Finset (Fin d ⊕ Fin (d * d)))).image
        fun p ↦ (some (p.1, p.2) : EntryIndex d))
  let Cset : EntryIndex d → Set S := fun j ↦
    match j with
    | none => K
    | some _ => Cchart
  have hCset : ∀ j ∈ J0, IsCompact (Cset j) := by
    intro j _
    cases j with
    | none => simpa [Cset] using hK
    | some p => simpa [Cset] using hCchart_compact
  have hmem_one : ∀ r ∈ Finset.range R, ∀ i : Fin d,
      (some (r, Sum.inl i) : EntryIndex d) ∈ J0 := by
    intro r hr i
    apply Finset.mem_insert.mpr
    right
    apply Finset.mem_image.mpr
    refine ⟨(r, Sum.inl i), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨hr, Finset.mem_univ _⟩
  have hmem_two : ∀ r ∈ Finset.range R, ∀ k : Fin (d * d),
      (some (r, Sum.inr k) : EntryIndex d) ∈ J0 := by
    intro r hr k
    apply Finset.mem_insert.mpr
    right
    apply Finset.mem_image.mpr
    refine ⟨(r, Sum.inr k), ?_, rfl⟩
    exact Finset.mem_product.mpr ⟨hr, Finset.mem_univ _⟩
  have hmem_none : (none : EntryIndex d) ∈ J0 := Finset.mem_insert_self _ _
  have hp_zero_of_not_C : ∀ r ∈ Finset.range R, ∀ x ∉ Cchart, p r x = 0 := by
    intro r hr x hx
    by_contra hne
    have hxC : x ∈ Cchart := by
      simp only [Cchart]
      exact Set.mem_iUnion₂.mpr ⟨r, hr, subset_closure (Function.mem_support.mpr hne)⟩
    exact hx hxC
  refine ⟨n, ?_, ?_⟩
  · intro f ε hε
    obtain ⟨qf, hqf_comp, -, -, hqf_one⟩ :=
      SmoothCutoff.cutoff I hK isOpen_univ (subset_univ K)
    let g : C^∞⟮I, S; ℝ⟯ := qf * f
    have hg_compact : HasCompactSupport (g : S → ℝ) := by
      have hm := HasCompactSupport.mul_right (f' := (f : S → ℝ)) hqf_comp
      simpa [g] using hm
    have hqf_at : ∀ x ∈ K, qf x = 1 := by
      intro x hx
      exact (hqf_one.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
    have hg_eq : ∀ x ∈ K, g x = f x := by
      intro x hx
      simp [g, hqf_at x hx]
    have hg_deriv : ∀ x ∈ K, mvfderiv I g x = mvfderiv I f x := by
      intro x hx
      have hev : (g : S → ℝ) =ᶠ[𝓝 x] (f : S → ℝ) := by
        filter_upwards [hqf_one.filter_mono (nhds_le_nhdsSet hx)] with y hy
        simp [g, hy]
      exact mvfderiv_congr_of_eventuallyEq hev
    have hg_hess : ∀ x ∈ K, D.hessian g x = D.hessian f x := by
      intro x hx
      apply HessianConnection_hessian_congr D
      filter_upwards [hqf_one.filter_mono (nhds_le_nhdsSet hx)] with y hy
      simp [g, hy]
    let δ0 : ℝ := ε / 4
    have hδ0 : 0 < δ0 := by positivity
    let δ : EntryIndex d → ℝ := fun _ ↦ δ0
    obtain ⟨k, hk⟩ := hG ⟨g, hg_compact⟩ J0 Cset hCset δ (fun _ _ ↦ hδ0)
    let j : ℕ := pre (k, none)
    let diffFun : C^∞⟮I, S; ℝ⟯ := Fseq j - g
    have hFj : Fseq j = (G k).1 := by
      have he := hpre_enum (k, none)
      simp [Fseq, j, he]
    have hsmall_one : ∀ r ∈ Finset.range R, ∀ i : Fin d, ∀ x ∈ K,
        |p r x * mvfderiv I diffFun x ((z r).coordVector i x)| ≤ δ0 := by
      intro r hr i x hxK
      by_cases hxC : x ∈ Cchart
      · let jentry : EntryIndex d := some (r, Sum.inl i)
        have hjmem : jentry ∈ J0 := hmem_one r hr i
        have hclose : |(encode p z D hps (G k).1 jentry) x -
            (encode p z D hps g jentry) x| < δ0 := by
          simpa [δ] using hk jentry hjmem x (by simpa [Cset, jentry] using hxC)
        have hdiff : diffFun = (G k).1 - g := by
          simp [diffFun, hFj]
        have hEq : p r x * mvfderiv I diffFun x ((z r).coordVector i x) =
            (encode p z D hps (G k).1 jentry) x -
              (encode p z D hps g jentry) x := by
          rw [hdiff, mvfderiv_sub_smooth]
          simp [jentry, encode, sub_apply, mul_sub]
        rw [hEq]
        exact le_of_lt hclose
      · have hp0 : p r x = 0 := hp_zero_of_not_C r hr x hxC
        simp [hp0, hδ0.le]
    have hsmall_two : ∀ r ∈ Finset.range R, ∀ k' : Fin (d * d), ∀ x ∈ K,
        |p r x * D.hessian diffFun x
          ((z r).coordVector (finProdFinEquiv.symm k').1 x)
          ((z r).coordVector (finProdFinEquiv.symm k').2 x)| ≤ δ0 := by
      intro r hr k' x hxK
      by_cases hxC : x ∈ Cchart
      · let jentry : EntryIndex d := some (r, Sum.inr k')
        have hjmem : jentry ∈ J0 := hmem_two r hr k'
        have hclose : |(encode p z D hps (G k).1 jentry) x -
            (encode p z D hps g jentry) x| < δ0 := by
          simpa [δ] using hk jentry hjmem x (by simpa [Cset, jentry] using hxC)
        have hEq : p r x * D.hessian diffFun x
            ((z r).coordVector (finProdFinEquiv.symm k').1 x)
            ((z r).coordVector (finProdFinEquiv.symm k').2 x) =
            (encode p z D hps (G k).1 jentry) x -
              (encode p z D hps g jentry) x := by
          simp [jentry, encode, diffFun, hFj, mul_sub]
        rw [hEq]
        exact le_of_lt hclose
      · have hp0 : p r x = 0 := hp_zero_of_not_C r hr x hxC
        simp [hp0, hδ0.le]
    refine ⟨j, ?_⟩
    intro x hxK
    constructor
    · have hclose : |(G k).1 x - g x| < δ0 := by
        have hc := hk none hmem_none x (by simpa [Cset] using hxK)
        simpa [encode, δ] using hc
      have hval : |Fseq j x - f x| < δ0 := by
        rw [hFj, ← hg_eq x hxK]
        exact hclose
      exact le_trans (le_of_lt hval) (by dsimp [δ0]; linarith)
    · have hder := deriv_bound_of_atlas p z φ hps hφ_coord a R K hsumK
        diffFun δ0 hsmall_one hxK
      have hcb := c_bound_of_atlas p z φ hps hφ_coord T hT c R K hsumK
        (D.hessian diffFun) δ0 hsmall_two hxK
      have hder_w : |mvfderiv I diffFun x (a x)| ≤ δ0 * w n x :=
        le_trans hder (mul_le_mul_of_nonneg_left (hSd_w x) hδ0.le)
      have hcb_w : |c x (D.hessian diffFun x)| ≤ δ0 * w n x :=
        le_trans hcb (mul_le_mul_of_nonneg_left (hSc_w x) hδ0.le)
      have hhess_form : D.hessian diffFun = D.hessian (Fseq j) - D.hessian g := by
        simp [diffFun]
      have hc_sub : c x (D.hessian diffFun x) =
          c x (D.hessian (Fseq j) x) - c x (D.hessian g x) := by
        rw [hhess_form]
        simp
      have hder_sub : mvfderiv I diffFun x (a x) =
          mvfderiv I (Fseq j) x (a x) - mvfderiv I g x (a x) := by
        change mvfderiv I (Fseq j - g) x (a x) =
          mvfderiv I (Fseq j) x (a x) - mvfderiv I g x (a x)
        rw [mvfderiv_sub_smooth]
        simp
      have hop_diff : op D a c (Fseq j) x - op D a c f x =
          (1 / 2 : ℝ) * c x (D.hessian diffFun x) + mvfderiv I diffFun x (a x) := by
        unfold op
        rw [show D.hessian f x = D.hessian g x from (hg_hess x hxK).symm,
          show mvfderiv I f x = mvfderiv I g x from (hg_deriv x hxK).symm,
          hc_sub, hder_sub]
        ring
      rw [hop_diff]
      have htri : |(1 / 2 : ℝ) * c x (D.hessian diffFun x) + mvfderiv I diffFun x (a x)|
          ≤ |(1 / 2 : ℝ) * c x (D.hessian diffFun x)| +
            |mvfderiv I diffFun x (a x)| := abs_add_le _ _
      have hhalf : |(1 / 2 : ℝ) * c x (D.hessian diffFun x)| =
          (1 / 2 : ℝ) * |c x (D.hessian diffFun x)| := by
        rw [abs_mul]
        norm_num
      have hstep : |(1 / 2 : ℝ) * c x (D.hessian diffFun x)| +
          |mvfderiv I diffFun x (a x)| ≤ (1 / 2 : ℝ) * (δ0 * w n x) + δ0 * w n x := by
        rw [hhalf]
        exact add_le_add (mul_le_mul_of_nonneg_left hcb_w (by norm_num)) hder_w
      have hfinal : (1 / 2 : ℝ) * (δ0 * w n x) + δ0 * w n x ≤ ε * w n x := by
        have hw0 : 0 ≤ w n x := by linarith [hw_ge_one x]
        calc
          (1 / 2 : ℝ) * (δ0 * w n x) + δ0 * w n x = (3 / 8) * ε * w n x := by
            dsimp [δ0]
            ring
          _ ≤ 1 * ε * w n x := by
            apply mul_le_mul_of_nonneg_right _ hw0
            nlinarith [hε]
          _ = ε * w n x := by ring
      exact le_trans htri (le_trans hstep hfinal)
  · intro f b
    choose cf hcf_val hcf_rep using fun r ↦
      AtlasSeries.oneForm_representation (z r) (φ r) (p r) (hps r) (hφ_coord r)
        (oneFormOf f)
    choose cb hcb_val hcb_rep using fun r ↦
      AtlasSeries.bilinearForm_representation_fin (z r) (φ r) (p r) (hps r)
        (hφ_coord r) b
    have hcf_bound : ∀ r i, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, |cf r i x| ≤ C := by
      intro r i
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
        (cf r i).contMDiff.continuous.continuousOn
      refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
      have hx' : ‖cf r i x‖ ≤ C := hC x hx
      rw [Real.norm_eq_abs] at hx'
      exact le_trans hx' (le_max_left _ _)
    choose Ccf hCcf using hcf_bound
    have hcb_bound : ∀ r k, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, |cb r k x| ≤ C := by
      intro r k
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
        (cb r k).contMDiff.continuous.continuousOn
      refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
      have hx' : ‖cb r k x‖ ≤ C := hC x hx
      rw [Real.norm_eq_abs] at hx'
      exact le_trans hx' (le_max_left _ _)
    choose Ccb hCcb using hcb_bound
    let M1 : ℝ := ∑ r ∈ Finset.range R, ∑ i : Fin d, Ccf r i
    let M2 : ℝ := ∑ r ∈ Finset.range R, ∑ k : Fin (d * d), Ccb r k
    have hM1_nonneg : 0 ≤ M1 :=
      Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun i _ ↦ (hCcf r i).1
    have hM2_nonneg : 0 ≤ M2 :=
      Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun k _ ↦ (hCcb r k).1
    have hCcf_le : ∀ r ∈ Finset.range R, ∀ i : Fin d, Ccf r i ≤ M1 := by
      intro r hr i
      have hinner : Ccf r i ≤ ∑ j : Fin d, Ccf r j :=
        Finset.single_le_sum (fun j _ ↦ (hCcf r j).1) (Finset.mem_univ i)
      have houter : (∑ j : Fin d, Ccf r j) ≤ M1 :=
        Finset.single_le_sum
          (fun r' _ ↦ Finset.sum_nonneg fun j _ ↦ (hCcf r' j).1) hr
      exact le_trans hinner houter
    have hCcb_le : ∀ r ∈ Finset.range R, ∀ k : Fin (d * d), Ccb r k ≤ M2 := by
      intro r hr k
      have hinner : Ccb r k ≤ ∑ j : Fin (d * d), Ccb r j :=
        Finset.single_le_sum (fun j _ ↦ (hCcb r j).1) (Finset.mem_univ k)
      have houter : (∑ j : Fin (d * d), Ccb r j) ≤ M2 :=
        Finset.single_le_sum
          (fun r' _ ↦ Finset.sum_nonneg fun j _ ↦ (hCcb r' j).1) hr
      exact le_trans hinner houter
    have hfM : ∀ r ∈ Finset.range R, ∀ i : Fin d, ∀ x ∈ K,
        |p r x * mvfderiv I f x ((z r).coordVector i x)| ≤ M1 := by
      intro r hr i x hx
      have hvalx := hcf_val r i x
      rw [oneFormOf_apply] at hvalx
      rw [← hvalx]
      exact le_trans ((hCcf r i).2 x hx) (hCcf_le r hr i)
    have hbM : ∀ r ∈ Finset.range R, ∀ k : Fin (d * d), ∀ x ∈ K,
        |p r x * b x ((z r).coordVector (finProdFinEquiv.symm k).1 x)
          ((z r).coordVector (finProdFinEquiv.symm k).2 x)| ≤ M2 := by
      intro r hr k x hx
      have hvalx := hcb_val r k x
      rw [← hvalx]
      exact le_trans ((hCcb r k).2 x hx) (hCcb_le r hr k)
    refine ⟨M1 + M2, ?_⟩
    intro x hxK
    have hdf := deriv_bound_of_atlas p z φ hps hφ_coord a R K hsumK f M1 hfM hxK
    have hcb := c_bound_of_atlas p z φ hps hφ_coord T hT c R K hsumK b M2 hbM hxK
    calc
      |mvfderiv I f x (a x)| + |c x (b x)|
          ≤ M1 * (∑ r ∈ Finset.range R,
              ∑ i : Fin d, |mvfderiv I (φ r i) x (a x)|) +
            M2 * (∑ r ∈ Finset.range R,
              ∑ k : Fin (d * d), |c x (T r k x)|) := add_le_add hdf hcb
      _ ≤ M1 * w n x + M2 * w n x := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left (hSd_w x) hM1_nonneg)
              (mul_le_mul_of_nonneg_left (hSc_w x) hM2_nonneg)
      _ = (M1 + M2) * w n x := by ring

/-- On every compact set, an atlas prefix controls the differential and the second-order
contractions; among compactly supported smooth tests, the associated values and second-order
operators are dense in this weighted topology. -/
theorem dense (D : HessianConnection I S) (a : ∀ x : S, TangentSpace I x)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) :
    ∃ (F : ℕ → C^∞⟮I, S; ℝ⟯) (B : ℕ → SmoothBilinearForm I S),
      (∀ i, HasCompactSupport (F i)) ∧
      ∀ K : Set S, IsCompact K →
        let w := fun (n : ℕ) (x : S) ↦
          1 + ∑ i ∈ Finset.range n, (|mvfderiv I (F i) x (a x)| + |c x (B i x)|)
        ∃ n, (∀ (f : C^∞⟮I, S; ℝ⟯) (ε : ℝ), 0 < ε → ∃ j, ∀ x ∈ K,
          |F j x - f x| ≤ ε ∧ |op D a c (F j) x - op D a c f x| ≤ ε * w n x) ∧
          (∀ (f : C^∞⟮I, S; ℝ⟯) (b : SmoothBilinearForm I S), ∃ L : ℝ, ∀ x ∈ K,
            |mvfderiv I f x (a x)| + |c x (b x)| ≤ L * w n x) := by
  by_cases hS : Nonempty S
  · exact dense_nonempty (I := I) (S := S) D a c
  · have : IsEmpty S := ⟨fun x ↦ hS ⟨x⟩⟩
    refine ⟨fun _ ↦ (0 : C^∞⟮I, S; ℝ⟯), fun _ ↦ (0 : SmoothBilinearForm I S), ?_, ?_⟩
    · intro i
      simpa using (HasCompactSupport.zero : HasCompactSupport (fun _ : S ↦ (0 : ℝ)))
    · intro K hK
      refine ⟨0, ?_, ?_⟩
      · intro f ε hε
        refine ⟨0, ?_⟩
        intro x hx
        exact (IsEmpty.false x).elim
      · intro f b
        refine ⟨0, ?_⟩
        intro x hx
        exact (IsEmpty.false x).elim

end Kallenberg.Internal.StochasticGeometry.DenseJets
