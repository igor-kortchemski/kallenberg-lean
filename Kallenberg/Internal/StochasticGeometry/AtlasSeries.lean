/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionChecks
public import Kallenberg.Internal.StochasticGeometry.ChartExistence
public import Kallenberg.Internal.StochasticGeometry.CoordinateFrame
public import Kallenberg.Internal.StochasticGeometry.FrameComponents
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
public import Mathlib.Geometry.Manifold.BumpFunction
public import Mathlib.Topology.Bases

/-! # Auxiliary results: Locally finite expansions of forms

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldIntegrals`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace AtlasSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The product of a smooth function `q` and a function `f` that is smooth on an open set containing
the topological support of `q` is smooth on the whole manifold. The values of `f` outside the open
set do not matter. -/
theorem weight {q : C^∞⟮I, S; ℝ⟯} {U : Set S} (ho : IsOpen U) (hq : tsupport q ⊆ U) {f : S → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y ↦ q y * f y := by
  refine contMDiff_of_tsupport fun y hy ↦ ?_
  have hsupp : Function.support (fun y ↦ q y * f y) ⊆ Function.support (q : S → ℝ) := by
    intro y hy hq0
    exact hy (by simp [hq0])
  have hyU : y ∈ U := hq (closure_mono hsupp hy)
  exact q.contMDiff.contMDiffAt.mul (hf.contMDiffAt (ho.mem_nhds hyU))

/-- Expansion of a tangent vector in a coordinate frame, multiplied by a smooth function `p`
supported in the domain of the coordinates. The coordinates are replaced by smooth functions `F i`
on the manifold that agree with them near the support of `p`, so that the formula holds at every
point. -/
theorem expand {n : ℕ} (z : LocalCoordinates I S n) (F : Fin n → C^∞⟮I, S; ℝ⟯) (p : C^∞⟮I, S; ℝ⟯)
    (hp : tsupport p ⊆ z.source) (hF : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport p), F i y = z y i) (x : S)
    (u : TangentSpace I x) :
    p x • u = ∑ i, (p x * mvfderiv I (F i) x u) • z.coordVector i x := by
  by_cases hx : x ∈ tsupport p
  · have hd : ∀ i, mvfderiv I (F i) x = mvfderiv I (fun y ↦ z y i) x := by
      intro i
      have h : (F i : S → ℝ) =ᶠ[𝓝 x] fun y ↦ z y i := (hF i).filter_mono (nhds_le_nhdsSet hx)
      rw [mvfderiv, mvfderiv, h.mfderiv_eq]
      ext v
      rfl
    conv_lhs => rw [CoordinateFrame.expand z (hp hx) u]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hd i, smul_smul]
  · have h0 : p x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [h0]

section Forms

variable [IsManifold I ∞ S]

/-- Global representation of a localized one-form: if `p` is supported in the domain of coordinates,
and the smooth functions `F i` agree with the coordinates near the support of `p`, then
`p α = ∑ i, a i dF i` on the whole manifold, with the smooth coefficients `a i = p α(∂_i)`. -/
theorem oneForm_representation {n : ℕ} (z : LocalCoordinates I S n) (F : Fin n → C^∞⟮I, S; ℝ⟯)
    (p : C^∞⟮I, S; ℝ⟯) (hp : tsupport p ⊆ z.source)
    (hF : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport p), F i y = z y i) (α : SmoothOneForm I S) :
    ∃ a : Fin n → C^∞⟮I, S; ℝ⟯, (∀ i x, a i x = p x * α x (z.coordVector i x)) ∧
      ∀ (x : S) (u : TangentSpace I x), p x * α x u = ∑ i, a i x * mvfderiv I (F i) x u := by
  refine ⟨fun i ↦ ⟨fun x ↦ p x * α x (z.coordVector i x),
    weight z.toOpenPartialHomeomorph.open_source hp (FrameComponents.one_component z α i)⟩,
    fun _ _ ↦ rfl, fun x u ↦ ?_⟩
  have h := congrArg (α x) (expand z F p hp hF x u)
  rw [map_smul, map_sum, smul_eq_mul] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  change _ = p x * α x (z.coordVector i x) * _
  ring

/-- Global representation of a localized bilinear form: if `p` is supported in the domain of
coordinates, and the smooth functions `F i` agree with the coordinates near the support of `p`, then
`p b = ∑ i, ∑ j, a i j (dF i ⊗ dF j)` on the whole manifold, with the smooth coefficients
`a i j = p b(∂_i, ∂_j)`. -/
theorem bilinearForm_representation {n : ℕ} (z : LocalCoordinates I S n) (F : Fin n → C^∞⟮I, S; ℝ⟯)
    (p : C^∞⟮I, S; ℝ⟯) (hp : tsupport p ⊆ z.source)
    (hF : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport p), F i y = z y i) (b : SmoothBilinearForm I S) :
    ∃ a : Fin n → Fin n → C^∞⟮I, S; ℝ⟯,
      (∀ i j x, a i j x = p x * b x (z.coordVector i x) (z.coordVector j x)) ∧
      ∀ (x : S) (u v : TangentSpace I x),
        p x * b x u v = ∑ i, ∑ j, a i j x * (mvfderiv I (F i) x u * mvfderiv I (F j) x v) := by
  refine ⟨fun i j ↦ ⟨fun x ↦ p x * b x (z.coordVector i x) (z.coordVector j x),
    weight z.toOpenPartialHomeomorph.open_source hp (FrameComponents.two_component z b i j)⟩,
    fun _ _ _ ↦ rfl, fun x u v ↦ ?_⟩
  change _ = ∑ i, ∑ j, p x * b x (z.coordVector i x) (z.coordVector j x) * _
  by_cases hx : x ∈ tsupport p
  · have hd : ∀ i, mvfderiv I (F i) x = mvfderiv I (fun y ↦ z y i) x := by
      intro i
      have h : (F i : S → ℝ) =ᶠ[𝓝 x] fun y ↦ z y i := (hF i).filter_mono (nhds_le_nhdsSet hx)
      rw [mvfderiv, mvfderiv, h.mfderiv_eq]
      ext v
      rfl
    rw [eq_sum_apply_coordVector z (hp hx) (b x) u v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hd i, hd j, mul_assoc]
  · have h0 : p x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [h0]

/-- The representation of `AtlasSeries.bilinearForm_representation` as a single sum over
`Fin (n * n)`, the form in which `IsManifoldCovariation` uses it. The pair `(i, j)` is encoded by
`finProdFinEquiv`. -/
theorem bilinearForm_representation_fin {n : ℕ} (z : LocalCoordinates I S n)
    (F : Fin n → C^∞⟮I, S; ℝ⟯) (p : C^∞⟮I, S; ℝ⟯) (hp : tsupport p ⊆ z.source)
    (hF : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport p), F i y = z y i) (b : SmoothBilinearForm I S) :
    ∃ a : Fin (n * n) → C^∞⟮I, S; ℝ⟯,
      (∀ k x, a k x = p x * b x (z.coordVector (finProdFinEquiv.symm k).1 x)
        (z.coordVector (finProdFinEquiv.symm k).2 x)) ∧
      ∀ (x : S) (u v : TangentSpace I x),
        p x * b x u v = ∑ k, a k x * (mvfderiv I (F (finProdFinEquiv.symm k).1) x u *
          mvfderiv I (F (finProdFinEquiv.symm k).2) x v) := by
  obtain ⟨a, ha, hsum⟩ := bilinearForm_representation z F p hp hF b
  refine ⟨fun k ↦ a (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2,
    fun k x ↦ ha _ _ x, fun x u v ↦ ?_⟩
  rw [hsum x u v, ← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv.symm fun q : Fin n × Fin n ↦
    a q.1 q.2 x * (mvfderiv I (F q.1) x u * mvfderiv I (F q.2) x v)).symm

end Forms

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]

/-- Near every point there are local coordinates and a bump function supported in their domain. -/
private lemma exists_bump (x : S) :
    ∃ (z : LocalCoordinates I S (Module.finrank ℝ E)) (b : C^∞⟮I, S; ℝ⟯),
      (∀ y, b y ∈ Set.Icc (0 : ℝ) 1) ∧ HasCompactSupport b ∧ tsupport b ⊆ z.source ∧
        ∀ᶠ y in 𝓝 x, b y = 1 := by
  obtain ⟨z, hz⟩ := (exists_localCoordinates_mem_source (I := I) x).1
  obtain ⟨b, h1, h2, h3, h4⟩ := SmoothCutoff.cutoff I (isCompact_singleton (x := x))
    z.toOpenPartialHomeomorph.open_source (Set.singleton_subset_iff.2 hz)
  rw [nhdsSet_singleton] at h4
  exact ⟨z, b, h3, h1, h2, h4⟩

variable [SecondCountableTopology S]

/-- A countable atlas with a locally finite smooth partition of unity: nonnegative smooth functions
`p r` of compact support, each supported in the domain of local coordinates `z r`, and smooth
functions `F r i` on the manifold that agree with the coordinates `z r` near the support of `p r`.
On a given compact set, the sum of the first `m` functions `p r` is `1` for all large `m`. -/
theorem atlas [Nonempty S] :
    ∃ (p : ℕ → C^∞⟮I, S; ℝ⟯) (z : ℕ → LocalCoordinates I S (Module.finrank ℝ E))
      (F : ℕ → Fin (Module.finrank ℝ E) → C^∞⟮I, S; ℝ⟯),
      (∀ r x, 0 ≤ p r x) ∧ (∀ r, HasCompactSupport (p r) ∧ tsupport (p r) ⊆ (z r).source) ∧
      (∀ r i, ∀ᶠ y in 𝓝ˢ (tsupport (p r)), F r i y = z r y i) ∧
      ∀ K : Set S, IsCompact K → ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ K, (∑ r ∈ Finset.range m, p r x) = 1 := by
  choose Z B hB hBc hBs hB1 using fun x : S ↦ exists_bump (I := I) x
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.countable_cover_nhds
    (f := fun x ↦ interior {y | B x y = 1}) fun x ↦ interior_mem_nhds.2 (hB1 x)
  have hTne : T.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty S›
    have hx : x ∈ ⋃ x ∈ T, interior {y | B x y = 1} := hT ▸ Set.mem_univ x
    obtain ⟨t, ht, -⟩ := Set.mem_iUnion₂.1 hx
    exact ⟨t, ht⟩
  obtain ⟨e, he⟩ := hTc.exists_eq_range hTne
  let p : ℕ → C^∞⟮I, S; ℝ⟯ := fun r ↦
    ⟨fun x ↦ B (e r) x * ∏ s ∈ Finset.range r, (1 - B (e s) x),
      (B (e r)).contMDiff.mul (ContMDiff.prod fun s _ ↦ contMDiff_const.sub (B (e s)).contMDiff)⟩
  have hp : ∀ r x, p r x = B (e r) x * ∏ s ∈ Finset.range r, (1 - B (e s) x) := fun _ _ ↦ rfl
  have hsupp : ∀ r, Function.support (p r) ⊆ Function.support (B (e r)) := by
    intro r x hx h0
    exact hx (by rw [hp, h0, zero_mul])
  have hts : ∀ r, tsupport (p r) ⊆ tsupport (B (e r)) := fun r ↦ closure_mono (hsupp r)
  have hpc : ∀ r, HasCompactSupport (p r) := fun r ↦ (hBc (e r)).mono (hsupp r)
  have hps : ∀ r, tsupport (p r) ⊆ (Z (e r)).source := fun r ↦ (hts r).trans (hBs (e r))
  have hcoord : ∀ (r : ℕ) (i : Fin (Module.finrank ℝ E)),
      ∃ g : C^∞⟮I, S; ℝ⟯, ∀ᶠ y in 𝓝ˢ (tsupport (p r)), g y = Z (e r) y i := by
    intro r i
    have hproj : ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) 𝓘(ℝ, ℝ) ∞
        (fun v : Fin (Module.finrank ℝ E) → ℝ ↦ v i) :=
      (contDiff_apply ℝ (fun _ : Fin (Module.finrank ℝ E) ↦ ℝ) i).contMDiff
    exact SmoothCutoff.extend I (hpc r) (Z (e r)).toOpenPartialHomeomorph.open_source (hps r)
      (hproj.comp_contMDiffOn (Z (e r)).contMDiffOn)
  choose F hF using hcoord
  refine ⟨p, fun r ↦ Z (e r), F, fun r x ↦ ?_, fun r ↦ ⟨hpc r, hps r⟩, hF, fun K hK ↦ ?_⟩
  · rw [hp]
    exact mul_nonneg (hB (e r) x).1 (Finset.prod_nonneg fun s _ ↦ sub_nonneg.2 (hB (e s) x).2)
  · have hcover : K ⊆ ⋃ r, interior {y | B (e r) y = 1} := by
      intro x _
      have hx : x ∈ ⋃ x ∈ T, interior {y | B x y = 1} := hT ▸ Set.mem_univ x
      obtain ⟨t, ht, hxt⟩ := Set.mem_iUnion₂.1 hx
      rw [he] at ht
      obtain ⟨r, rfl⟩ := ht
      exact Set.mem_iUnion.2 ⟨r, hxt⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover _ (fun _ ↦ isOpen_interior) hcover
    refine ⟨t.sup id + 1, fun m hm x hx ↦ ?_⟩
    obtain ⟨r, hr, hxr⟩ := Set.mem_iUnion₂.1 (ht hx)
    have hone : B (e r) x = 1 := interior_subset (s := {y | B (e r) y = 1}) hxr
    have hrm : r ∈ Finset.range m := by
      have h : r ≤ t.sup id := Finset.le_sup (f := id) hr
      exact Finset.mem_range.2 (by omega)
    have hzero : ∏ s ∈ Finset.range m, (1 - B (e s) x) = 0 :=
      Finset.prod_eq_zero hrm (by rw [hone, sub_self])
    simp only [hp]
    have h := Finset.prod_one_sub_ordered (Finset.range m) (fun s ↦ B (e s) x)
    rw [hzero] at h
    have hprod : ∀ r ∈ Finset.range m,
        (∏ s ∈ Finset.range m with s < r, (1 - B (e s) x)) =
          ∏ s ∈ Finset.range r, (1 - B (e s) x) := by
      intro r hr
      congr 1
      ext s
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans (Finset.mem_range.mp hr), h⟩⟩
    calc
      ∑ r ∈ Finset.range m, B (e r) x * ∏ s ∈ Finset.range r, (1 - B (e s) x)
          = ∑ r ∈ Finset.range m,
              B (e r) x * ∏ s ∈ Finset.range m with s < r, (1 - B (e s) x) :=
            Finset.sum_congr rfl fun r hr ↦ by rw [hprod r hr]
      _ = 1 := (sub_eq_zero.mp h.symm).symm

end AtlasSeries

end Kallenberg.Internal.StochasticGeometry
