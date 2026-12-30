/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.CoordinateDefinitions
public import Mathlib.Topology.NhdsSet

/-! # Auxiliary results: Smooth extension from a chart

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldFoundations`. -/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Given a compact set `K` contained in an open set `U` of a smooth Hausdorff manifold modelled on
a finite-dimensional space, there is a smooth cutoff function equal to `1` near `K`, supported in
`U`, with values in `[0, 1]` and compact support. -/
theorem SmoothCutoff.cutoff [IsManifold I ∞ S] [T2Space S] {K U : Set S} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ q : C^∞⟮I, S; ℝ⟯, HasCompactSupport q ∧ tsupport q ⊆ U ∧
      (∀ y, q y ∈ Set.Icc (0 : ℝ) 1) ∧ ∀ᶠ y in 𝓝ˢ K, q y = 1 := by
  classical
  have h_exists : ∀ x : K, ∃ f : SmoothBumpFunction I x.1, tsupport f ⊆ U := by
    intro x
    have hUx : U ∈ 𝓝 x.1 := hU.mem_nhds (hKU x.2)
    rcases (SmoothBumpFunction.nhds_basis_tsupport (I := I) x.1).mem_iff.mp hUx with ⟨f, -, hfU⟩
    exact ⟨f, hfU⟩
  let f : (x : K) → SmoothBumpFunction I x.1 := fun x => Classical.choose (h_exists x)
  have hfU : ∀ x : K, tsupport (f x) ⊆ U := fun x => Classical.choose_spec (h_exists x)
  let W : K → Set S := fun x => interior {y : S | f x y = 1}
  have hWopen : ∀ x : K, IsOpen (W x) := fun _ => isOpen_interior
  have hxW : ∀ x : K, x.1 ∈ W x := by
    intro x
    change x.1 ∈ interior {y : S | f x y = 1}
    rw [mem_interior_iff_mem_nhds]
    exact (f x).eventuallyEq_one
  have hcover : K ⊆ ⋃ x : K, W x := by
    intro y hy
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, hxW ⟨y, hy⟩⟩
  rcases hK.elim_finite_subcover W hWopen hcover with ⟨t, ht⟩
  let C : Set S := ⋃ x ∈ t, tsupport (f x)
  have hCU : C ⊆ U := by
    intro y hy
    rcases mem_iUnion₂.mp hy with ⟨x, _, hx⟩
    exact hfU x hx
  have hCcompact : IsCompact C := by
    simpa only [C] using
      t.isCompact_biUnion (f := fun x : K => tsupport (f x))
        (fun x _ => (f x).hasCompactSupport.isCompact)
  have hCclosed : IsClosed C := hCcompact.isClosed
  let qfun : S → ℝ := fun y => 1 - ∏ x ∈ t, (1 - f x y)
  have hq_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ qfun := by
    refine contMDiff_const.sub ?_
    refine ContMDiff.prod ?_
    intro x _
    exact contMDiff_const.sub (f x).contMDiff
  let q : C^∞⟮I, S; ℝ⟯ := ⟨qfun, hq_smooth⟩
  have hq_zero : ∀ y, y ∉ C → q y = 0 := by
    intro y hyC
    have hprod : (∏ x ∈ t, (1 - f x y)) = 1 := by
      refine Finset.prod_eq_one ?_
      intro x hx
      have hxy : f x y = 0 := by
        refine image_eq_zero_of_notMem_tsupport ?_
        intro hmem
        exact hyC (mem_iUnion₂.mpr ⟨x, hx, hmem⟩)
      rw [hxy, sub_zero]
    change qfun y = 0
    simp [qfun, hprod]
  have hsupp : Function.support q ⊆ C := by
    intro y hy
    by_contra hyC
    exact hy (hq_zero y hyC)
  have htsupp : tsupport q ⊆ C := closure_minimal hsupp hCclosed
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · exact HasCompactSupport.intro' hCcompact hCclosed hq_zero
  · exact htsupp.trans hCU
  · intro y
    have hfactors : ∀ x ∈ t, (1 - f x y) ∈ Set.Icc (0 : ℝ) 1 := by
      intro x _
      have hf : f x y ∈ Set.Icc (0 : ℝ) 1 := (f x).mem_Icc
      constructor <;> linarith [hf.1, hf.2]
    have hnonneg : 0 ≤ ∏ x ∈ t, (1 - f x y) :=
      Finset.prod_nonneg fun x hx => (hfactors x hx).1
    have hleone : (∏ x ∈ t, (1 - f x y)) ≤ 1 :=
      Finset.prod_le_one₀ (fun x hx => (hfactors x hx).1) (fun x hx => (hfactors x hx).2)
    change qfun y ∈ Set.Icc (0 : ℝ) 1
    simp only [qfun]
    constructor <;> linarith
  · have hVopen : IsOpen (⋃ x ∈ t, W x) := isOpen_biUnion fun x _ => hWopen x
    have hVmem : (⋃ x ∈ t, W x) ∈ 𝓝ˢ K := hVopen.mem_nhdsSet.mpr ht
    filter_upwards [hVmem] with y hy
    rcases mem_iUnion₂.mp hy with ⟨x, hx, hyW⟩
    have hyW' : y ∈ interior {z : S | f x z = 1} := hyW
    have hfx : f x y = 1 := by
      rcases mem_interior.mp hyW' with ⟨t', ht', -, hyt'⟩
      exact ht' hyt'
    have hprod : (∏ x ∈ t, (1 - f x y)) = 0 := by
      refine Finset.prod_eq_zero hx ?_
      rw [hfx, sub_self]
    change qfun y = 1
    simp [qfun, hprod]

/-- A function that is smooth on an open set `U` extends, near a compact subset `K ⊆ U`, to a
globally smooth function on the manifold. -/
theorem SmoothCutoff.extend [IsManifold I ∞ S] [T2Space S] {K U : Set S} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) {f : S → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) :
    ∃ g : C^∞⟮I, S; ℝ⟯, ∀ᶠ y in 𝓝ˢ K, g y = f y := by
  classical
  rcases SmoothCutoff.cutoff I hK hU hKU with ⟨q, -, hqU, -, hqone⟩
  let gfun : S → ℝ := fun y => q y * f y
  have hsupp_g : Function.support gfun ⊆ Function.support (q : S → ℝ) := by
    intro y hy hq0
    exact hy (by simp [gfun, hq0])
  have hg_smooth : ContMDiff I 𝓘(ℝ, ℝ) ∞ gfun := by
    refine contMDiff_of_tsupport fun y hy => ?_
    have hyU : y ∈ U := hqU (closure_mono hsupp_g hy)
    have hq_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (q : S → ℝ) y := q.contMDiff.contMDiffAt
    have hf_at : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f y := hf.contMDiffAt (hU.mem_nhds hyU)
    exact hq_at.mul hf_at
  let g : C^∞⟮I, S; ℝ⟯ := ⟨gfun, hg_smooth⟩
  refine ⟨g, ?_⟩
  filter_upwards [hqone] with y hy
  change gfun y = f y
  simp [gfun, hy]

/-- A function that is smooth on an open set `U` agrees, near any point of `U`, with a smooth
function on `S`. -/
theorem exists_contMDiffMap_eventuallyEq [IsManifold I ∞ S] [T2Space S]
    {f : S → ℝ} {U : Set S} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x : S} (hx : x ∈ U) :
    ∃ g : C^∞⟮I, S; ℝ⟯, ∀ᶠ y in 𝓝 x, g y = f y := by
  rcases SmoothCutoff.extend I isCompact_singleton hU (Set.singleton_subset_iff.mpr hx) hf with ⟨g, hg⟩
  rw [nhdsSet_singleton] at hg
  exact ⟨g, hg⟩

end Kallenberg.Internal.StochasticGeometry
