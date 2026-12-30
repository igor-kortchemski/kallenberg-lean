/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.DefinitionsLieDerivatives
import Kallenberg.StochasticGeometry.ConnectionCalculus
import Kallenberg.StochasticGeometry.MetricCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Auxiliary results: Forms as finite sums of products of differentials

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.VectorFieldsAndForms`.

The main step is the existence of finitely many smooth functions on a manifold, compact or not,
whose differentials have no common zero among the nonzero tangent vectors. They are linear
combinations, with generic coefficients, of the infinitely many functions "coordinate times cut-off
function" of a locally finite cover. That almost all coefficients are suitable follows from a count
of dimensions. -/

@[expose] public section

open Filter Manifold MeasureTheory
open scoped Topology Manifold

universe w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Generic coefficients -/

section Generic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Let `w` be a differentiable family of vectors with finitely many coordinates, with fewer than
`r` parameters. For almost all choices of `r` linear forms, no nonzero vector of the family is a
common zero. -/
private lemma volume_setOf_exists_sum_eq_zero {α : Type*} [Fintype α] {r : ℕ} (hr : Module.finrank ℝ V < r) {s : Set V} {w : V → α → ℝ}
    (hw : ∀ k, DifferentiableOn ℝ (fun p ↦ w p k) s) :
    volume {a : α → Fin r → ℝ | ∃ p ∈ s, (∃ k, w p k ≠ 0) ∧ ∀ j, ∑ k, a k j * w p k = 0} = 0 := by
  classical
  -- if the coordinate `m` of the vector is not zero, then the coefficients of index `m` are determined by the others
  let Ψ (m : α) (q : V × ({k : α // k ≠ m} → Fin r → ℝ)) : α → Fin r → ℝ := fun k j ↦
    if h : k = m then -(∑ l : {k : α // k ≠ m}, q.2 l j * w q.1 l) / w q.1 m else q.2 ⟨k, h⟩ j
  let t (m : α) : Set (V × ({k : α // k ≠ m} → Fin r → ℝ)) := {q | q.1 ∈ s ∧ w q.1 m ≠ 0}
  have hsub : {a : α → Fin r → ℝ | ∃ p ∈ s, (∃ k, w p k ≠ 0) ∧ ∀ j, ∑ k, a k j * w p k = 0} ⊆ ⋃ m, Ψ m '' t m := by
    rintro a ⟨p, hp, ⟨m, hm⟩, ha⟩
    refine Set.mem_iUnion.2 ⟨m, (p, fun l ↦ a l), ⟨hp, hm⟩, ?_⟩
    funext k j
    by_cases h : k = m
    · subst h
      have h1 : a k j * w p k + ∑ l : {i : α // i ≠ k}, a l j * w p l = 0 := by
        rw [← ha j, Fintype.sum_eq_add_sum_subtype_ne (fun i ↦ a i j * w p i) k]
      simp only [Ψ, dite_true]
      rw [div_eq_iff hm]
      linarith
    · simp only [Ψ, dite_eq_right h]
  refine measure_mono_null hsub (measure_iUnion_null fun m ↦ ?_)
  have hd : DifferentiableOn ℝ (Ψ m) (t m) := by
    have hw' (k : α) : DifferentiableOn ℝ (fun q : V × ({k : α // k ≠ m} → Fin r → ℝ) ↦ w q.1 k) (t m) :=
      (hw k).comp differentiable_fst.differentiableOn fun q hq ↦ hq.1
    have hq' (l : {k : α // k ≠ m}) (j : Fin r) :
        DifferentiableOn ℝ (fun q : V × ({k : α // k ≠ m} → Fin r → ℝ) ↦ q.2 l j) (t m) := by fun_prop
    have hne : ∀ q ∈ t m, w q.1 m ≠ 0 := fun q hq ↦ hq.2
    refine differentiableOn_pi.2 fun k ↦ differentiableOn_pi.2 fun j ↦ ?_
    by_cases h : k = m
    · simp only [Ψ, dite_eq_left h, div_eq_mul_inv]
      exact (DifferentiableOn.fun_sum fun l _ ↦ (hq' l j).fun_mul (hw' l)).fun_neg.fun_mul ((hw' m).fun_inv hne)
    · simp only [Ψ, dite_eq_right h]
      exact hq' ⟨k, h⟩ j
  have hdim : dimH (Ψ m '' t m) < Module.finrank ℝ (α → Fin r → ℝ) := by
    refine (hd.dimH_image_le.trans (dimH_mono (Set.subset_univ _))).trans_lt ?_
    rw [Real.dimH_univ_eq_finrank, Nat.cast_lt]
    have h1 : 0 < Fintype.card α := Fintype.card_pos_iff.2 ⟨m⟩
    have h2 : Fintype.card {k : α // k ≠ m} + 1 = Fintype.card α := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    rw [← h2, add_mul, one_mul]
    omega
  exact measure_zero_of_dimH_lt (d := (Module.finrank ℝ (α → Fin r → ℝ) : NNReal))
    (by simpa using Measure.absolutelyContinuous_isAddHaarMeasure _ _) (by simpa using hdim)

/-- Countably many families of vectors with finitely many coordinates each, with fewer than `r`
parameters, have a common choice of `r` linear forms without nonzero common zeros. The coefficients
are chosen at random. -/
private lemma exists_forall_sum_ne_zero {κ P : Type*} [Countable P] {r : ℕ} (hr : Module.finrank ℝ V < r) (J : P → Finset κ) (s : P → Set V)
    (w : P → V → κ → ℝ) (hw : ∀ p, ∀ k ∈ J p, DifferentiableOn ℝ (fun v ↦ w p v k) (s p)) :
    ∃ a : κ → Fin r → ℝ, ∀ p, ∀ v ∈ s p, (∃ k ∈ J p, w p v k ≠ 0) → ∃ j, ∑ k ∈ J p, a k j * w p v k ≠ 0 := by
  let ν : Measure (Fin r → ℝ) := volume.restrict (Set.univ.pi fun _ ↦ Set.Icc 0 1)
  have hν : IsProbabilityMeasure ν := ⟨by rw [Measure.restrict_apply_univ, volume_pi_pi]; simp⟩
  let μ : Measure (κ → Fin r → ℝ) := Measure.infinitePi fun _ ↦ ν
  have hac (p : P) : Measure.pi (fun _ : J p ↦ ν) ≪ (volume : Measure (J p → Fin r → ℝ)) := by
    rw [volume_pi, ← Measure.restrict_pi_pi]
    exact Measure.restrict_le_self.absolutelyContinuous
  have hnull (p : P) : ∀ᵐ a ∂μ, ∀ v ∈ s p, (∃ k ∈ J p, w p v k ≠ 0) → ∃ j, ∑ k ∈ J p, a k j * w p v k ≠ 0 := by
    have h := hac p (volume_setOf_exists_sum_eq_zero hr (s := s p) (w := fun v (k : J p) ↦ w p v k) fun k ↦ hw p k k.2)
    rw [← Measure.infinitePi_map_restrict (fun _ : κ ↦ ν)] at h
    have h' := measure_eq_zero_iff_ae_notMem.1 h
    filter_upwards [ae_of_ae_map (Finset.measurable_restrict _).aemeasurable h'] with a ha v hv ⟨k, hk, hk'⟩
    by_contra! hc
    refine ha ⟨v, hv, ⟨⟨k, hk⟩, hk'⟩, fun j ↦ ?_⟩
    rw [← hc j, ← Finset.sum_coe_sort (J p)]
    rfl
  exact (ae_all_iff.2 hnull).exists

end Generic

/-! ### Finitely many functions whose differentials separate the tangent vectors -/

section Differentials

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type w} [TopologicalSpace S] [ChartedSpace H S]

/-- Functions that agree near a point have the same differential there. -/
private lemma mvfderiv_eq_of_eventuallyEq {f g : S → ℝ} {x : S} (h : f =ᶠ[𝓝 x] g) (v : TangentSpace I x) : mvfderiv I f x v = mvfderiv I g x v := by
  rw [mvfderiv, mvfderiv, h.mfderiv_eq]
  rfl

/-- A local coordinate is a smooth function. -/
private lemma contMDiffOn_coordinate {n : ℕ} (z : LocalCoordinates I S n) (k : Fin n) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ z y k) z.source :=
  (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) k).contMDiff.comp_contMDiffOn z.contMDiffOn

/-- The differential of a finite linear combination of smooth functions. -/
private lemma mvfderiv_sum_mul {κ : Type*} (J : Finset κ) (a : κ → ℝ) (g : κ → C^∞⟮I, S; ℝ⟯) (x : S) (v : TangentSpace I x) :
    mvfderiv I (fun y ↦ ∑ k ∈ J, a k * g k y) x v = ∑ k ∈ J, a k * mvfderiv I (g k) x v := by
  classical
  have hg (k : κ) : MDifferentiableAt I 𝓘(ℝ, ℝ) (g k) x := (g k).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hm (k : κ) : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ a k * g k y) x :=
    (contMDiff_const.mul (g k).contMDiff).contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
  have hs (J : Finset κ) : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y ↦ ∑ k ∈ J, a k * g k y) x :=
    (contMDiff_finsetSum fun k _ ↦ contMDiff_const.mul (g k).contMDiff).contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
  induction J using Finset.induction_on with
  | empty => simp [mvfderiv_const]
  | insert k J hk ih =>
    simp only [Finset.sum_insert hk]
    rw [mvfderiv_fun_add (hm k) (hs J), add_apply, ih, mvfderiv_fun_mul mdifferentiableAt_const (hg k)]
    simp [mvfderiv_const]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

variable (I S) in
/-- There is a locally finite family of smooth functions, in general infinite, whose differentials
have no common zero among the nonzero tangent vectors: the coordinates of a locally finite cover,
times cut-off functions. -/
private lemma exists_locallyFinite_forall_mvfderiv_eq_zero : ∃ (κ : Type w) (g : κ → C^∞⟮I, S; ℝ⟯), LocallyFinite (fun k ↦ Function.support (g k)) ∧
    ∀ (x : S) (v : TangentSpace I x), (∀ k, mvfderiv I (g k) x v = 0) → v = 0 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace H S
  choose z hz using fun x : S ↦ (Kallenberg.exists_localCoordinates_mem_source (I := I) x).1
  have ho (x : S) : IsOpen (z x).source := (z x).toOpenPartialHomeomorph.open_source
  obtain ⟨ι, b, hb⟩ := SmoothBumpCovering.exists_isSubordinate I (s := Set.univ) isClosed_univ (U := fun x ↦ (z x).source) fun x _ ↦ (ho x).mem_nhds (hz x)
  have hg (k : ι × Fin (Module.finrank ℝ E)) : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x ↦ b k.1 x • z (b.c k.1) x k.2 :=
    contMDiff_of_tsupport fun x hx ↦ (b k.1).contMDiff.contMDiffAt.smul
      ((contMDiffOn_coordinate (z (b.c k.1)) k.2).contMDiffAt ((ho _).mem_nhds (hb k.1 (tsupport_smul_subset_left _ _ hx))))
  refine ⟨ι × Fin (Module.finrank ℝ E), fun k ↦ ⟨_, hg k⟩, fun x ↦ ?_, fun x v hv ↦ ?_⟩
  · obtain ⟨t, ht, hf⟩ := b.locallyFinite x
    refine ⟨t, ht, (hf.prod Set.finite_univ).subset ?_⟩
    rintro k ⟨y, hy, hyt⟩
    exact ⟨⟨y, Function.support_smul_subset_left _ _ hy, hyt⟩, Set.mem_univ _⟩
  · have hx : x ∈ (z (b.c (b.ind x trivial))).source := hb.support_subset _ (b.mem_support_ind x trivial)
    rw [CoordinateFrame.expand _ hx v]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h : mvfderiv I (fun y ↦ z (b.c (b.ind x trivial)) y i) x v = 0 := by
      rw [← hv (b.ind x trivial, i)]
      refine mvfderiv_eq_of_eventuallyEq ?_ v
      filter_upwards [b.eventuallyEq_one x trivial] with y hy
      change _ = b (b.ind x trivial) y • z (b.c (b.ind x trivial)) y i
      rw [hy, Pi.one_apply, one_smul]
    rw [h, zero_smul]

variable (I S) in
/-- On a smooth manifold of dimension `n`, compact or not, there are `2 n + 1` smooth functions
whose differentials have no common zero among the nonzero tangent vectors. So they form an immersion
into `ℝ^(2 n + 1)`. -/
theorem FiniteFormSums.exists_forall_mvfderiv_eq_zero : ∃ f : Fin (2 * Module.finrank ℝ E + 1) → C^∞⟮I, S; ℝ⟯,
    ∀ (x : S) (v : TangentSpace I x), (∀ j, mvfderiv I (f j) x v = 0) → v = 0 := by
  obtain ⟨κ, g, hlf, hg⟩ := exists_locallyFinite_forall_mvfderiv_eq_zero I S
  set n := Module.finrank ℝ E
  choose W hW hfin using hlf
  choose z hz using fun x : S ↦ (Kallenberg.exists_localCoordinates_mem_source (I := I) x).1
  obtain ⟨t, htc, htU⟩ := TopologicalSpace.countable_cover_nhds (f := fun x ↦ interior (W x) ∩ (z x).source) fun x ↦
    inter_mem (interior_mem_nhds.2 (hW x)) ((z x).toOpenPartialHomeomorph.open_source.mem_nhds (hz x))
  have ht : Countable t := htc.to_subtype
  let J (p : t) : Finset κ := (hfin p).toFinset
  -- the differential of `g k` at the point with coordinates `q.1`, on the vector with coordinates `q.2`
  let w (p : t) (q : (Fin n → ℝ) × (Fin n → ℝ)) (k : κ) : ℝ :=
    ∑ i, q.2 i * partialDeriv i (fun y ↦ g k ((z p).toOpenPartialHomeomorph.symm y)) q.1
  have hw (p : t) (k : κ) : DifferentiableOn ℝ (fun q ↦ w p q k) ((z p).toOpenPartialHomeomorph.target ×ˢ Set.univ) := by
    have ho := (z p).toOpenPartialHomeomorph.open_target
    have h1 : ContDiffOn ℝ ∞ (fun y ↦ g k ((z p).toOpenPartialHomeomorph.symm y)) (z p).toOpenPartialHomeomorph.target :=
      ((g k).contMDiff.comp_contMDiffOn (z p).contMDiffOn_symm).contDiffOn
    have h2 : DifferentiableOn ℝ (fderiv ℝ fun y ↦ g k ((z p).toOpenPartialHomeomorph.symm y)) (z p).toOpenPartialHomeomorph.target :=
      (h1.fderiv_of_isOpen (m := ∞) ho (by simp)).differentiableOn (by simp)
    refine DifferentiableOn.fun_sum fun i _ ↦ DifferentiableOn.fun_mul (by fun_prop) ?_
    exact (h2.comp differentiable_fst.differentiableOn fun q hq ↦ hq.1).clm_apply (differentiableOn_const _)
  obtain ⟨a, ha⟩ := exists_forall_sum_ne_zero (r := 2 * n + 1) (by simp; omega) J (fun p ↦ (z p).toOpenPartialHomeomorph.target ×ˢ Set.univ) w
    fun p k _ ↦ hw p k
  have hlf : LocallyFinite fun k ↦ Function.support (g k) := fun x ↦ ⟨W x, hW x, hfin x⟩
  have hf (j : Fin (2 * n + 1)) : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x ↦ ∑ᶠ k, a k j * g k x :=
    contMDiff_finsum (fun k ↦ contMDiff_const.mul (g k).contMDiff) (hlf.subset fun k ↦ Function.support_mul_subset_right _ _)
  refine ⟨fun j ↦ ⟨_, hf j⟩, fun x v hv ↦ ?_⟩
  by_contra hv0
  obtain ⟨p, hp, hxW, hxz⟩ : ∃ p ∈ t, x ∈ interior (W p) ∩ (z p).source := by
    have := Set.mem_univ x
    rw [← htU] at this
    simpa only [Set.mem_iUnion, exists_prop] using this
  have hzero (k : κ) (hk : k ∉ J ⟨p, hp⟩) (y : S) (hy : y ∈ W p) : g k y = 0 := by
    by_contra h
    exact hk ((hfin p).mem_toFinset.2 ⟨y, h, hy⟩)
  have hWx : W p ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 hxW
  obtain ⟨k, hk⟩ : ∃ k, mvfderiv I (g k) x v ≠ 0 := by
    by_contra! h
    exact hv0 (hg x v h)
  have hkJ : k ∈ J ⟨p, hp⟩ := by
    by_contra h
    refine hk ((mvfderiv_eq_of_eventuallyEq (g := fun _ ↦ 0) (eventually_of_mem hWx (hzero k h)) v).trans ?_)
    simp [mvfderiv_const]
  -- the vector `v` in coordinates
  have hwx (l : κ) : w ⟨p, hp⟩ (z p x, fun i ↦ mvfderiv I (fun y ↦ z p y i) x v) l = mvfderiv I (g l) x v := by
    conv_rhs => rw [CoordinateFrame.expand (z p) hxz v, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, (Kallenberg.mvfderiv_coordVector (z p) hxz i).2 _ ((g l).contMDiff.contMDiffAt.mdifferentiableAt (by simp)), smul_eq_mul]
    rfl
  obtain ⟨j, hj⟩ := ha ⟨p, hp⟩ (z p x, fun i ↦ mvfderiv I (fun y ↦ z p y i) x v) ⟨(z p).toOpenPartialHomeomorph.map_source hxz, trivial⟩
    ⟨k, hkJ, by rwa [hwx]⟩
  refine hj ?_
  simp only [hwx]
  rw [← mvfderiv_sum_mul, ← hv j]
  refine mvfderiv_eq_of_eventuallyEq (eventually_of_mem hWx fun y hy ↦ ?_) v
  refine (finsum_eq_sum_of_support_subset _ fun l hl ↦ ?_).symm
  by_contra h
  exact hl (by simp [hzero l h y hy])

end Differentials

/-! ### The coefficients -/

section Coefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- If the differentials of the smooth functions `f^1, …, f^N` have no common zero among the nonzero
tangent vectors, then there are smooth vector fields `V_1, …, V_N` with `v = ∑ i, df^i(v) V_i` for
every tangent vector `v`. They are the gradients of the `f^i` for the metric `∑ i, df^i ⊗ df^i`. -/
theorem FiniteFormSums.exists_forall_eq_sum_smul {N : ℕ} (f : Fin N → C^∞⟮I, S; ℝ⟯)
    (hf : ∀ (x : S) (v : TangentSpace I x), (∀ i, mvfderiv I (f i) x v = 0) → v = 0) :
    ∃ V : Fin N → Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯, ∀ (x : S) (v : TangentSpace I x), v = ∑ i, mvfderiv I (f i) x v • V i x := by
  choose α hα using fun i ↦ Kallenberg.exists_smoothOneForm_eq_mvfderiv (I := I) (S := S) (f i)
  choose B hB using fun i ↦ Kallenberg.exists_smoothBilinearForm_eq_tensorForm (α i) (α i)
  have hG (x : S) (u v : TangentSpace I x) : (∑ i, B i) x u v = ∑ i, mvfderiv I (f i) x u * mvfderiv I (f i) x v := by
    have h : (∑ i, B i) x = ∑ i, B i x := by
      have h' := map_sum (ContMDiffSection.coeAddHom I (E →L[ℝ] E →L[ℝ] ℝ) ∞ fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) B Finset.univ
      exact (congrFun h' x).trans (Finset.sum_apply _ _ _)
    rw [h, sum_apply, sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(hB i x).2, hα]
  obtain ⟨ρ, hρ⟩ := Kallenberg.exists_smoothRiemannianMetric_eq (∑ i, B i) (fun x u v ↦ by simp only [hG, mul_comm]) fun x u hu ↦ by
    rw [hG]
    have h0 : ∀ i ∈ Finset.univ, 0 ≤ mvfderiv I (f i) x u * mvfderiv I (f i) x u := fun i _ ↦ mul_self_nonneg _
    refine (Finset.sum_nonneg h0).lt_of_ne fun h ↦ hu (hf x u fun i ↦ ?_)
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg h0).1 h.symm i (Finset.mem_univ i))
  have hρ' (x : S) (u v : TangentSpace I x) : ρ.inner x u v = ∑ i, mvfderiv I (f i) x u * mvfderiv I (f i) x v := by
    rw [← hG, ← hρ]
    rfl
  choose V hV using fun i ↦ Kallenberg.exists_smoothVectorField_eq_metricGradient ρ (f i)
  refine ⟨V, fun x v ↦ (PositiveMetric.invertible ρ x).injective ?_⟩
  ext u
  rw [map_sum, sum_apply, hρ']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_apply, smul_eq_mul, (Kallenberg.eq_metricGradient_iff ρ (f i) x (V i x)).1 (hV i x)]

end Coefficients

/-! ### Forms as finite sums -/

section FiniteSums

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (S : Type*) [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- In the setting of [kallenberg2021], Lemma A7.2, there are finitely many smooth functions
`f^1, …, f^N` on `S` that serve for every smooth one-form and every smooth bilinear form. Every
smooth one-form is a sum `∑ i, a_i df^i`, and every smooth bilinear form is a sum
`∑ i, ∑ j, c_{ij} df^i ⊗ df^j`, with smooth coefficients `a_i` and `c_{ij}` on `S`. The same
functions `f^i` serve in both tensor factors. All functions are defined on the whole of `S`. It is
not needed that `S` be compact. -/
theorem exists_forall_form_eq_sum_mvfderiv : ∃ (N : ℕ) (f : Fin N → C^∞⟮I, S; ℝ⟯),
    (∀ α : SmoothOneForm I S, ∃ a : Fin N → C^∞⟮I, S; ℝ⟯, ∀ x, α x = ∑ i, a i x • mvfderiv I (f i) x) ∧
      ∀ b : SmoothBilinearForm I S, ∃ c : Fin N → Fin N → C^∞⟮I, S; ℝ⟯,
        ∀ x, b x = ∑ i, ∑ j, c i j x • tensorForm I (fun y ↦ mvfderiv I (f i) y) (fun y ↦ mvfderiv I (f j) y) x := by
  obtain ⟨f, hf⟩ := FiniteFormSums.exists_forall_mvfderiv_eq_zero I S
  obtain ⟨V, hV⟩ := FiniteFormSums.exists_forall_eq_sum_smul f hf
  refine ⟨_, f, fun α ↦ ⟨fun i ↦ ⟨fun x ↦ α x (V i x), fun x ↦ ?_⟩, fun x ↦ ?_⟩, fun b ↦
    ⟨fun i j ↦ ⟨fun x ↦ b x (V i x) (V j x), fun x ↦ LieTensor.contMDiffAt_apply b ((V i).contMDiff x) ((V j).contMDiff x)⟩, fun x ↦ ?_⟩⟩
  · have h := (α.contMDiff x).clm_bundle_apply (E₁ := (TangentSpace I : S → Type _)) (E₂ := fun _ : S ↦ ℝ) (v := fun y ↦ V i y) ((V i).contMDiff x)
    exact (Bundle.contMDiffAt_totalSpace.1 h).2
  · ext v
    conv_lhs => rw [hV x v, map_sum]
    rw [sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    rfl
  · ext u v
    conv_lhs => rw [hV x u, hV x v]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, tensorForm, ContinuousLinearMap.smulRight_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change _ = b x (V i x) (V j x) * _
    ring

end FiniteSums

end Kallenberg.Internal.StochasticGeometry
