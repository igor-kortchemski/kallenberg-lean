/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Slice retractions and compact extensions

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CharacteristicChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
variable [BoundarylessManifold I S]
variable [T2Space S] [SecondCountableTopology S]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S'] [BoundarylessManifold I' S'] {φ : S' → S}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] [IsManifold I' ∞ S'] in
/-- A smooth immersion admits local left inverses: near every point of its domain there is an open
neighborhood in the target on which a smooth map inverts it. -/
theorem SliceExtension.localLeft (hφ : IsImmersion I' I ∞ φ) (x : S') :
    ∃ (U : Set S) (r : S → S'), IsOpen U ∧ φ x ∈ U ∧ ContMDiffOn I I' ∞ r U ∧
      ∀ᶠ y in 𝓝 x, r (φ y) = y := by
  let h := hφ.isImmersionAt x
  let domExt : PartialEquiv S' E' := h.domChart.extend I'
  let codExt : PartialEquiv S E := h.codChart.extend I
  let V : Set E := h.equiv.symm ⁻¹' (Prod.fst ⁻¹' interior domExt.target)
  have hVopen : IsOpen V := by
    have hcont : Continuous (fun y : E ↦ (h.equiv.symm y).1) :=
      continuous_fst.comp h.equiv.symm.continuous
    exact isOpen_interior.preimage hcont
  let U : Set S := h.codChart.source ∩ codExt ⁻¹' V
  have hUopen : IsOpen U := by
    have hcont : ContinuousOn codExt h.codChart.source := by
      simpa only [codExt, OpenPartialHomeomorph.extend_source] using h.codChart.continuousOn_extend
    exact hcont.isOpen_inter_preimage h.codChart.open_source hVopen
  -- `x` maps into the interior of the extended domain chart target.
  let Φ : PartialDiffeomorph I' I' S' H' ∞ :=
    { toPartialEquiv := h.domChart.toPartialEquiv
      open_source := h.domChart.open_source
      open_target := h.domChart.open_target
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas }
  have hx_dom : x ∈ h.domChart.source := h.mem_domChart_source
  have hloc : IsLocalDiffeomorphAt I' I' ∞ (Φ : S' → H') x := by
    exact PartialDiffeomorph.isLocalDiffeomorphAt (𝕜 := ℝ) (E := E') (F := E') (H₁ := H') (H₂ := H')
      (I := I') (J := I') (M := S') (N := H') (n := ∞) (φ := Φ) hx_dom
  have hInt_dom : I'.IsInteriorPoint (h.domChart x) := by
    have h0 : I'.IsInteriorPoint (Φ x) :=
      (hloc.isInteriorPoint_iff (by simp)).mp BoundarylessManifold.isInteriorPoint
    exact h0
  have hI_dom : I' (h.domChart x) ∈ interior (range I') := by
    simpa only [ModelWithCorners.IsInteriorPoint, extChartAt_self_apply] using hInt_dom
  have hdom_interior : domExt x ∈ interior domExt.target := by
    have hmem := h.domChart.mem_interior_extend_target (h.domChart.map_source hx_dom) hI_dom
    exact hmem
  -- The value of the candidate retraction.
  let r : S → S' := fun y ↦ domExt.symm (Prod.fst (h.equiv.symm (codExt y)))
  -- `φ x ∈ U`.
  have hφx_cod : φ x ∈ h.codChart.source := h.mem_codChart_source
  have hφx_V : codExt (φ x) ∈ V := by
    have hx_left : (h.domChart.extend I').symm ((h.domChart.extend I') x) = x := by
      have hx' : x ∈ (h.domChart.extend I').source := by
        rw [OpenPartialHomeomorph.extend_source]; exact hx_dom
      exact (h.domChart.extend I').left_inv hx'
    have hw := h.writtenInCharts (interior_subset hdom_interior)
    have hw' : codExt (φ x) = h.equiv (domExt x, 0) := by
      change (h.codChart.extend I) (φ x) = h.equiv ((h.domChart.extend I') x, 0)
      have h' := hw
      simp only [domExt, Function.comp_apply, hx_left] at h'
      exact h'
    change h.equiv.symm (codExt (φ x)) ∈ Prod.fst ⁻¹' interior domExt.target
    rw [hw']
    simpa only [ContinuousLinearEquiv.symm_apply_apply, Set.mem_preimage] using hdom_interior
  have hφxU : φ x ∈ U := ⟨hφx_cod, hφx_V⟩
  -- Smoothness of `r` on `U`.
  have hdom_symm : ContMDiffOn 𝓘(ℝ, E') I' ∞ domExt.symm domExt.target := by
    simpa only [domExt, OpenPartialHomeomorph.extend_target'] using
      contMDiffOn_extend_symm (I := I') (𝕜 := ℝ) (n := ∞) h.domChart_mem_maximalAtlas
  have hr : ContMDiffOn I I' ∞ r U := by
    intro y hy
    have hycod : y ∈ h.codChart.source := hy.1
    have hyV : codExt y ∈ V := hy.2
    have hcod_at : ContMDiffAt I 𝓘(ℝ, E) ∞ codExt y :=
      OpenPartialHomeomorph.contMDiffAt_extend h.codChart_mem_maximalAtlas hycod
    have he_at : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E' × h.complement) ∞ (h.equiv.symm : E → E' × h.complement) (codExt y) :=
      h.equiv.symm.contDiff.contMDiff.contMDiffAt
    have hfst_at : ContMDiffAt 𝓘(ℝ, E' × h.complement) 𝓘(ℝ, E') ∞ (Prod.fst : E' × h.complement → E') (h.equiv.symm (codExt y)) :=
      (ContinuousLinearMap.fst ℝ E' h.complement).contMDiff.contMDiffAt
    have h1 : ContMDiffAt I 𝓘(ℝ, E') ∞ (fun z ↦ Prod.fst (h.equiv.symm (codExt z))) y :=
      hfst_at.comp y (he_at.comp y hcod_at)
    let z : E' := Prod.fst (h.equiv.symm (codExt y))
    have hz : z ∈ interior domExt.target := hyV
    have hdom_at : ContMDiffAt 𝓘(ℝ, E') I' ∞ domExt.symm z :=
      hdom_symm.contMDiffAt (mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset)
    exact (hdom_at.comp y h1).contMDiffWithinAt
  -- The local left inverse property.
  have hleft : ∀ᶠ y in 𝓝 x, r (φ y) = y := by
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ h.domChart.source :=
      h.domChart.open_source.mem_nhds hx_dom
    have hdom_at : ContMDiffAt I' 𝓘(ℝ, E') ∞ domExt x :=
      OpenPartialHomeomorph.contMDiffAt_extend h.domChart_mem_maximalAtlas hx_dom
    have h2 : ∀ᶠ y in 𝓝 x, domExt y ∈ interior domExt.target :=
      hdom_at.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hdom_interior)
    filter_upwards [h1, h2] with y hy1 hy2
    have hy1' : y ∈ (h.domChart.extend I').source := by
      rw [OpenPartialHomeomorph.extend_source]; exact hy1
    have hleft_inv : (h.domChart.extend I').symm ((h.domChart.extend I') y) = y :=
      (h.domChart.extend I').left_inv hy1'
    have hw := h.writtenInCharts (interior_subset hy2)
    have hw' : codExt (φ y) = h.equiv (domExt y, 0) := by
      change (h.codChart.extend I) (φ y) = h.equiv ((h.domChart.extend I') y, 0)
      have h' := hw
      simp only [domExt, Function.comp_apply, hleft_inv] at h'
      exact h'
    change domExt.symm (Prod.fst (h.equiv.symm (codExt (φ y)))) = y
    rw [hw']
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hleft_inv
  exact ⟨U, r, hUopen, hφxU, hr, hleft⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] [IsManifold I' ∞ S'] in
/-- A smooth embedding admits local left inverses on neighborhoods in the target: near every point
of its domain there is an open neighborhood in the target on which a smooth map inverts it, and it
inverts the embedding on the whole preimage of that neighborhood. -/
theorem SliceExtension.slice (hφ : IsSmoothEmbedding I' I ∞ φ) (x : S') :
    ∃ (U : Set S) (r : S → S'), IsOpen U ∧ φ x ∈ U ∧ ContMDiffOn I I' ∞ r U ∧
      ∀ y, φ y ∈ U → r (φ y) = y := by
  obtain ⟨U₀, r, hU₀, hφxU₀, hr, hleft⟩ := SliceExtension.localLeft hφ.isImmersion x
  have hmem : {y : S' | r (φ y) = y} ∈ 𝓝 x := hleft
  obtain ⟨W, hWsub, hWopen, hxW⟩ := mem_nhds_iff.mp hmem
  obtain ⟨U₁, hU₁open, hU₁pre⟩ := hφ.isEmbedding.isInducing.isOpen_iff.mp hWopen
  refine ⟨U₁ ∩ U₀, r, hU₁open.inter hU₀, ⟨?_, hφxU₀⟩, hr.mono inter_subset_right, ?_⟩
  · change x ∈ φ ⁻¹' U₁
    rw [hU₁pre]
    exact hxW
  · intro y hy
    rw [Set.mem_inter_iff] at hy
    have hyW : y ∈ W := by
      rw [← hU₁pre]
      exact hy.1
    exact hWsub hyW

omit [BoundarylessManifold I S] [SecondCountableTopology S] in
/-- Given a smooth embedding and a point of its domain, there is a globally smooth map on the
ambient manifold that is a left inverse of the embedding on the preimage of an open neighborhood of
the image of the point. -/
private lemma SliceExtension.globalSection (hφ : IsSmoothEmbedding I' I ∞ φ) (x : S') :
    ∃ (r' : C^∞⟮I, S; I', S'⟯) (W : Set S), IsOpen W ∧ φ x ∈ W ∧
      ∀ y, φ y ∈ W → r' (φ y) = y := by
  classical
  have hφ_cont : Continuous φ := hφ.isImmersion.contMDiff.continuous
  obtain ⟨U, r, hUopen, hφxU, hr, hr_left⟩ := SliceExtension.slice hφ x
  have hry₀ : r (φ x) = x := hr_left x hφxU
  let y₀ : S := φ x
  let e' : OpenPartialHomeomorph S' H' := chartAt H' x
  have he'_atlas : e' ∈ IsManifold.maximalAtlas I' ∞ S' := IsManifold.chart_mem_maximalAtlas (I := I') (x := x)
  have hx_src : x ∈ e'.source := mem_chart_source H' x
  let c : H' := e' x
  let p₀ : E' := I' c
  have hp₀_int : p₀ ∈ interior (e'.extend I').target := by
    have hI_x : I'.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
    have hI_x' : I' (e' x) ∈ interior (range I') := by
      change extChartAt I' x x ∈ interior (range I')
      exact hI_x
    have h := e'.mem_interior_extend_target (mem_chart_target H' x) hI_x'
    exact h
  obtain ⟨ε, hεpos, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp₀_int)
  let V₀ : Set S := U ∩ r ⁻¹' e'.source
  have hV₀open : IsOpen V₀ := hr.continuousOn.isOpen_inter_preimage hUopen e'.open_source
  have hy₀V₀ : y₀ ∈ V₀ := ⟨hφxU, by rw [Set.mem_preimage, hry₀]; exact hx_src⟩
  let gfun : S → E' := fun y => I' (e' (r y))
  have hgfun : ContMDiffOn I 𝓘(ℝ, E') ∞ gfun V₀ := by
    have he'_smooth : ContMDiffOn I' I' ∞ e' e'.source :=
      contMDiffOn_of_mem_maximalAtlas he'_atlas
    have hre' : ContMDiffOn I I' ∞ (fun y => e' (r y)) V₀ :=
      he'_smooth.comp (hr.mono inter_subset_left) (fun y hy => hy.2)
    have hI'_smooth : ContMDiff I' 𝓘(ℝ, E') ∞ I' := ModelWithCorners.contMDiff (I := I')
    simpa only [gfun, Function.comp_def] using hI'_smooth.comp_contMDiffOn hre'
  let V : Set S := V₀ ∩ gfun ⁻¹' Metric.ball p₀ ε
  have hVopen : IsOpen V := hgfun.continuousOn.isOpen_inter_preimage hV₀open Metric.isOpen_ball
  have hgfun_y₀ : gfun y₀ = p₀ := by
    dsimp only [gfun, y₀]
    rw [hry₀]
  have hy₀V : y₀ ∈ V := ⟨hy₀V₀, by
    rw [Set.mem_preimage, hgfun_y₀]
    exact Metric.mem_ball_self hεpos⟩
  obtain ⟨q₁, -, hq₁_supp, hq₁_Icc, hq₁_one_set⟩ :=
    SmoothCutoff.cutoff I (isCompact_singleton (x := y₀)) hVopen
      (Set.singleton_subset_iff.mpr hy₀V)
  have hq₁_one : ∀ᶠ y in 𝓝 y₀, q₁ y = 1 := by
    simpa only [nhdsSet_singleton] using hq₁_one_set
  let h : S → E' := fun y =>
    p₀ + q₁ y • (if hy : y ∈ V then (gfun y - p₀) else 0)
  have hh_smooth : ContMDiff I 𝓘(ℝ, E') ∞ h := by
    refine contMDiff_of_locally_contMDiffOn fun y => ?_
    by_cases hyV : y ∈ V
    · refine ⟨V, hVopen, hyV, ?_⟩
      have hgV : ContMDiffOn I 𝓘(ℝ, E') ∞ gfun V := hgfun.mono inter_subset_left
      have hqV : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun z => q₁ z) V := q₁.contMDiff.contMDiffOn
      have hsmooth : ContMDiffOn I 𝓘(ℝ, E') ∞
          (fun z => p₀ + q₁ z • (gfun z - p₀)) V :=
        contMDiffOn_const.add (hqV.smul (hgV.sub contMDiffOn_const))
      refine hsmooth.congr ?_
      intro z hz
      simp only [h, dite_eq_left hz]
    · refine ⟨(tsupport q₁)ᶜ, (isClosed_tsupport q₁).isOpen_compl, ?_, ?_⟩
      · intro hmem
        exact hyV (hq₁_supp hmem)
      · have hconst : ContMDiffOn I 𝓘(ℝ, E') ∞ (fun _ : S => p₀) (tsupport q₁)ᶜ :=
          contMDiffOn_const
        refine hconst.congr ?_
        intro z hz
        have hq0 : q₁ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp only [h, hq0, zero_smul, add_zero]
  have hh_ball : ∀ y, h y ∈ Metric.ball p₀ ε := by
    intro y
    by_cases hyV : y ∈ V
    · have hg_in : gfun y ∈ Metric.ball p₀ ε := hyV.2
      have hp_in : p₀ ∈ Metric.ball p₀ ε := Metric.mem_ball_self hεpos
      have hq0 : 0 ≤ q₁ y := (hq₁_Icc y).1
      have hq1 : q₁ y ≤ 1 := (hq₁_Icc y).2
      have hconv : (1 - q₁ y) • p₀ + q₁ y • gfun y ∈ Metric.ball p₀ ε :=
        (convex_ball p₀ ε) hp_in hg_in (sub_nonneg.mpr hq1) hq0 (by ring)
      have heq : (1 - q₁ y) • p₀ + q₁ y • gfun y = p₀ + q₁ y • (gfun y - p₀) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [heq] at hconv
      simpa only [h, dite_eq_left hyV] using hconv
    · have hq0 : q₁ y = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hmem => hyV (hq₁_supp hmem))
      have : h y = p₀ := by simp only [h, hq0, zero_smul, add_zero]
      rw [this]
      exact Metric.mem_ball_self hεpos
  have hh_range : ∀ y, h y ∈ range I' := by
    intro y
    have htarget : h y ∈ (e'.extend I').target :=
      interior_subset (hball (hh_ball y))
    rw [OpenPartialHomeomorph.extend_target'] at htarget
    obtain ⟨c', -, hc'⟩ := htarget
    exact ⟨c', hc'⟩
  have hh_target : ∀ y, I'.symm (h y) ∈ e'.target := by
    intro y
    have htarget : h y ∈ (e'.extend I').target :=
      interior_subset (hball (hh_ball y))
    rw [OpenPartialHomeomorph.extend_target'] at htarget
    obtain ⟨c', hc', hc'eq⟩ := htarget
    have hsymm : I'.symm (h y) = c' := by rw [← hc'eq, I'.left_inv]
    rwa [hsymm]
  let r' : S → S' := fun y => e'.symm (I'.symm (h y))
  have hr'_cont : ContMDiff I I' ∞ r' := by
    have hIsymm : ContMDiff I I' ∞ (fun y => I'.symm (h y)) :=
      (ModelWithCorners.contMDiffOn_symm (I := I') (n := ∞)).comp_contMDiff hh_smooth hh_range
    have he'_symm : ContMDiffOn I' I' ∞ e'.symm e'.target :=
      contMDiffOn_symm_of_mem_maximalAtlas he'_atlas
    exact he'_symm.comp_contMDiff hIsymm hh_target
  let r'_bundle : C^∞⟮I, S; I', S'⟯ := ⟨r', hr'_cont⟩
  obtain ⟨W₁, hW₁sub, hW₁open, hy₀W₁⟩ := mem_nhds_iff.mp hq₁_one
  let W : Set S := W₁ ∩ V
  have hWopen : IsOpen W := hW₁open.inter hVopen
  have hy₀W : y₀ ∈ W := ⟨hy₀W₁, hy₀V⟩
  have hWsubV : W ⊆ V := inter_subset_right
  have hWsubW₁ : W ⊆ W₁ := inter_subset_left
  have hr'_eq_r : ∀ y ∈ W, r' y = r y := by
    intro y hy
    have hyV : y ∈ V := hWsubV hy
    have hyV₀ : y ∈ V₀ := hyV.1
    have hq1 : q₁ y = 1 := hW₁sub (hWsubW₁ hy)
    have hh : h y = I' (e' (r y)) := by
      simp only [h, dite_eq_left hyV, hq1, one_smul]
      abel
    change e'.symm (I'.symm (h y)) = r y
    rw [hh, I'.left_inv]
    exact e'.left_inv hyV₀.2
  refine ⟨r'_bundle, W, hWopen, hy₀W, ?_⟩
  intro y hyW
  have hyV : φ y ∈ V := hWsubV hyW
  change r' (φ y) = y
  rw [hr'_eq_r (φ y) hyW, hr_left y hyV.1.1]

omit [BoundarylessManifold I S] [IsManifold I' ∞ S'] in
/-- A smooth function on a compact subset of an embedded submanifold extends to a globally smooth
function on the ambient manifold. -/
theorem SliceExtension.extend (hφ : IsSmoothEmbedding I' I ∞ φ) {K : Set S'} (hK : IsCompact K)
    (f : C^∞⟮I', S'; ℝ⟯) : ∃ g : C^∞⟮I, S; ℝ⟯, ∀ x ∈ K, g (φ x) = f x := by
  classical
  have hφ_cont : Continuous φ := hφ.isImmersion.contMDiff.continuous
  have hφ_inj : Function.Injective φ := hφ.isEmbedding.injective
  let t : S → Set ℝ := fun y ↦
    if h : ∃ x ∈ K, φ x = y then {f h.choose} else Set.univ
  have ht : ∀ y, Convex ℝ (t y) := by
    intro y
    dsimp only [t]
    split_ifs with h
    · exact convex_singleton _
    · exact convex_univ
  have hloc : ∀ y₀ : S, ∃ U ∈ 𝓝 y₀, ∃ g₀ : S → ℝ, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ g₀ U ∧
      ∀ y ∈ U, g₀ y ∈ t y := by
    intro y₀
    by_cases hy₀ : y₀ ∈ φ '' K
    · obtain ⟨x₀, -, rfl⟩ := hy₀
      obtain ⟨U, r, hUopen, hφx₀U, hr, hr_left⟩ := SliceExtension.slice hφ x₀
      refine ⟨U, hUopen.mem_nhds hφx₀U, fun y ↦ f (r y), ?_, ?_⟩
      · exact f.contMDiff.comp_contMDiffOn hr
      · intro y hyU
        dsimp only [t]
        by_cases hyK : ∃ x ∈ K, φ x = y
        · rw [dite_eq_left hyK]
          obtain ⟨x, hxK, rfl⟩ := hyK
          have hry : r (φ x) = x := hr_left x hyU
          have hchoose : (Exists.choose (show ∃ z ∈ K, φ z = φ x from ⟨x, hxK, rfl⟩)) = x := by
            have hspec := (Exists.choose_spec (show ∃ z ∈ K, φ z = φ x from ⟨x, hxK, rfl⟩)).2
            exact hφ_inj hspec
          rw [Set.mem_singleton_iff]
          change f (r (φ x)) = f (Exists.choose (show ∃ z ∈ K, φ z = φ x from ⟨x, hxK, rfl⟩))
          rw [hry, hchoose]
        · rw [dite_eq_right hyK]
          exact Set.mem_univ _
    · have hclosed : IsClosed (φ '' K) := (hK.image hφ_cont).isClosed
      refine ⟨(φ '' K)ᶜ, hclosed.isOpen_compl.mem_nhds hy₀, fun _ ↦ 0, ?_, ?_⟩
      · exact contMDiff_const.contMDiffOn
      · intro y hyU
        dsimp only [t]
        rw [Set.mem_compl_iff] at hyU
        rw [dite_eq_right (by rintro ⟨x, hxK, hxy⟩; exact hyU ⟨x, hxK, hxy⟩)]
        exact Set.mem_univ _
  have sliceExtensionLocallyCompact : LocallyCompactSpace S :=
    Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (I := I) (F := ℝ)
    (n := (⊤ : ℕ∞)) ht hloc
  refine ⟨g, fun x hxK ↦ ?_⟩
  have hmem : ∃ z ∈ K, φ z = φ x := ⟨x, hxK, rfl⟩
  have hgx : g (φ x) ∈ t (φ x) := hg (φ x)
  rw [show t (φ x) = {f hmem.choose} by simp only [t, dite_eq_left hmem]] at hgx
  have hfx := Set.mem_singleton_iff.mp hgx
  have hchoose : hmem.choose = x := hφ_inj hmem.choose_spec.2
  rwa [hchoose] at hfx

omit [BoundarylessManifold I S] [SecondCountableTopology S] in
/-- The pull-back of a smooth bilinear form on an embedded submanifold extends to a smooth
bilinear form on the ambient manifold: every bilinear form on the submanifold is locally the
pull-back of an ambient one. -/
theorem SliceExtension.form (hφ : IsSmoothEmbedding I' I ∞ φ) (b : SmoothBilinearForm I' S')
    (x : S') : ∃ B : SmoothBilinearForm I S, ∀ᶠ y in 𝓝 x, pullbackBilinearForm I' I φ B y = b y := by
  classical
  obtain ⟨r', W, hWopen, hφxW, hr'_left⟩ := SliceExtension.globalSection hφ x
  obtain ⟨q, -, -, -, hq_one_set⟩ :=
    SmoothCutoff.cutoff I (isCompact_singleton (x := φ x)) hWopen
      (Set.singleton_subset_iff.mpr hφxW)
  have hq_one : ∀ᶠ y in 𝓝 (φ x), q y = 1 := by
    simpa only [nhdsSet_singleton] using hq_one_set
  obtain ⟨B_pull, hB_pull⟩ := FormPullback.exists_smoothBilinearForm_eq_pullback r' b
  let B : SmoothBilinearForm I S := FormBundles.mulTwo q B_pull
  refine ⟨B, ?_⟩
  have hφ_cont : Continuous φ := hφ.isImmersion.contMDiff.continuous
  have hφ_smooth : ContMDiff I' I ∞ φ := hφ.isImmersion.contMDiff
  have h1 : ∀ᶠ y in 𝓝 x, φ y ∈ W :=
    hφ_cont.continuousAt.preimage_mem_nhds (hWopen.mem_nhds hφxW)
  have h2 : ∀ᶠ y in 𝓝 x, q (φ y) = 1 :=
    hφ_cont.continuousAt.tendsto.eventually hq_one
  filter_upwards [h1, h2] with y hyW hqy
  have heq : (r' ∘ φ) =ᶠ[𝓝 y] id := by
    have hWn : W ∈ 𝓝 (φ y) := hWopen.mem_nhds hyW
    have hpre : ∀ᶠ z in 𝓝 y, φ z ∈ W := hφ_cont.continuousAt.tendsto.eventually hWn
    filter_upwards [hpre] with z hz
    change r' (φ z) = z
    exact hr'_left z hz
  have hmf : (mfderiv I I' (r' : S → S') (φ y)).comp (mfderiv I' I φ y) =
      ContinuousLinearMap.id ℝ (TangentSpace I' y) := by
    have hcomp := mfderiv_comp (f := φ) (g := (r' : S → S')) y
      (r'.contMDiff.mdifferentiableAt (by simp))
      (hφ_smooth.mdifferentiableAt (by simp))
    rw [← hcomp]
    have hmf_eq : mfderiv I' I' (r' ∘ φ) y = mfderiv I' I' id y := by
      have h := Filter.EventuallyEq.mfderiv_eq (I := I') (I' := I') (f := id) (f₁ := (r' ∘ φ)) heq
      rw [h, mfderiv_id]
      ext w
      rfl
    rw [hmf_eq, mfderiv_id]
  have hmf_apply : ∀ w : TangentSpace I' y,
      tangentSpaceCast I' (r' (φ y)) y
        (mfderiv I I' (r' : S → S') (φ y) (mfderiv I' I φ y w)) = w := by
    intro w
    have hw := DFunLike.congr_fun hmf w
    change (mfderiv I I' (r' : S → S') (φ y) (mfderiv I' I φ y w) :
      TangentSpace I' (r' (φ y))) = (w : TangentSpace I' (r' (φ y))) at hw
    change (mfderiv I I' (r' : S → S') (φ y) (mfderiv I' I φ y w) :
      TangentSpace I' (r' (φ y))) = (w : TangentSpace I' (r' (φ y)))
    exact hw
  ext u v
  simp only [pullbackBilinearForm, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply]
  rw [show B (φ y) = B_pull (φ y) by
    simp only [B, FormBundles.mulTwo_apply, hqy, one_smul]]
  rw [(hB_pull (φ y)).2 (mfderiv I' I φ y u) (mfderiv I' I φ y v),
    hr'_left y hyW]
  change b y (tangentSpaceCast I' (r' (φ y)) y
      (mfderiv I I' (r' : S → S') (φ y) (mfderiv I' I φ y u)))
    (tangentSpaceCast I' (r' (φ y)) y
      (mfderiv I I' (r' : S → S') (φ y) (mfderiv I' I φ y v))) = b y u v
  rw [hmf_apply u, hmf_apply v]

omit [BoundarylessManifold I S] [SecondCountableTopology S] in
/-- The pull-back of a smooth one-form on an embedded submanifold extends to a smooth one-form on
the ambient manifold: every one-form on the submanifold is locally the pull-back of an ambient
one. -/
theorem SliceExtension.one (hφ : IsSmoothEmbedding I' I ∞ φ) (b : SmoothOneForm I' S')
    (x : S') : ∃ B : SmoothOneForm I S, ∀ᶠ y in 𝓝 x, pullbackOneForm I' I φ B y = b y := by
  classical
  obtain ⟨r', W, hWopen, hφxW, hr'_left⟩ := SliceExtension.globalSection hφ x
  obtain ⟨q, -, -, -, hq_one_set⟩ :=
    SmoothCutoff.cutoff I (isCompact_singleton (x := φ x)) hWopen
      (Set.singleton_subset_iff.mpr hφxW)
  have hq_one : ∀ᶠ y in 𝓝 (φ x), q y = 1 := by
    simpa only [nhdsSet_singleton] using hq_one_set
  obtain ⟨B_pull, hB_pull⟩ := FormPullback.exists_smoothOneForm_eq_pullback r' b
  let B : SmoothOneForm I S := FormBundles.mulOne q B_pull
  refine ⟨B, ?_⟩
  have hφ_cont : Continuous φ := hφ.isImmersion.contMDiff.continuous
  have hφ_smooth : ContMDiff I' I ∞ φ := hφ.isImmersion.contMDiff
  have h1 : ∀ᶠ y in 𝓝 x, φ y ∈ W :=
    hφ_cont.continuousAt.preimage_mem_nhds (hWopen.mem_nhds hφxW)
  have h2 : ∀ᶠ y in 𝓝 x, q (φ y) = 1 :=
    hφ_cont.continuousAt.tendsto.eventually hq_one
  filter_upwards [h1, h2] with y hyW hqy
  have heq : (r' ∘ φ) =ᶠ[𝓝 y] id := by
    have hWn : W ∈ 𝓝 (φ y) := hWopen.mem_nhds hyW
    have hpre : ∀ᶠ z in 𝓝 y, φ z ∈ W := hφ_cont.continuousAt.tendsto.eventually hWn
    filter_upwards [hpre] with z hz
    change r' (φ z) = z
    exact hr'_left z hz
  have hmf : (mfderiv I I' (r' : S → S') (φ y)).comp (mfderiv I' I φ y) =
      ContinuousLinearMap.id ℝ (TangentSpace I' y) := by
    have hcomp := mfderiv_comp (f := φ) (g := (r' : S → S')) y
      (r'.contMDiff.mdifferentiableAt (by simp))
      (hφ_smooth.mdifferentiableAt (by simp))
    rw [← hcomp]
    have hmf_eq : mfderiv I' I' (r' ∘ φ) y = mfderiv I' I' id y := by
      have h := Filter.EventuallyEq.mfderiv_eq (I := I') (I' := I') (f := id) (f₁ := (r' ∘ φ)) heq
      rw [h, mfderiv_id]
      ext w
      rfl
    rw [hmf_eq, mfderiv_id]
  have hmf_apply : ∀ w : TangentSpace I' y,
      tangentSpaceCast I' (r' (φ y)) y
        (mfderiv I I' (r' : S → S') (φ y) (mfderiv I' I φ y w)) = w := by
    intro w
    have hw := DFunLike.congr_fun hmf w
    change (mfderiv I I' (r' : S → S') (φ y) (mfderiv I' I φ y w) :
      TangentSpace I' (r' (φ y))) = (w : TangentSpace I' (r' (φ y))) at hw
    change (mfderiv I I' (r' : S → S') (φ y) (mfderiv I' I φ y w) :
      TangentSpace I' (r' (φ y))) = (w : TangentSpace I' (r' (φ y)))
    exact hw
  ext u
  simp only [pullbackOneForm, ContinuousLinearMap.comp_apply]
  rw [show B (φ y) = B_pull (φ y) by
    simp only [B, FormBundles.mulOne_apply, hqy, one_smul]]
  rw [(hB_pull (φ y)).2 (mfderiv I' I φ y u), hr'_left y hyW]
  change b y (tangentSpaceCast I' (r' (φ y)) y
      (mfderiv I I' (r' : S → S') (φ y) (mfderiv I' I φ y u))) = b y u
  rw [hmf_apply u]

end Kallenberg.Internal.StochasticGeometry
