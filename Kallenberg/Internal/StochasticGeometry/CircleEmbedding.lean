/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.CoordinateDefinitions
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! # Auxiliary results: Straightening the circle inclusion

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldFoundations`. -/

@[expose] public section

open Manifold
open scoped NNReal Topology Manifold
open Topology

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.CircleEmbedding

local instance circleEmbeddingFinrankRealComplexFact : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  ⟨Complex.finrank_real_complex⟩

private abbrev E := EuclideanSpace ℝ (Fin 1)

private noncomputable def radial (w : ℂ) : Circle :=
  if hw : w = 0 then 1 else
    ⟨‖w‖⁻¹ • w, by
      change ‖w‖⁻¹ • w ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀]
      exact norm_ne_zero_iff.mpr hw⟩

@[simp] private lemma radial_coe_eq (w : ℂ) (hw : w ≠ 0) : (radial w : ℂ) = ‖w‖⁻¹ • w := by
  simp [radial, hw]

@[simp] private lemma radial_self (z : Circle) : radial (z : ℂ) = z := by
  have h1 : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  have hz : (z : ℂ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at h1
    norm_num at h1
  apply Subtype.ext
  rw [radial_coe_eq _ hz, h1, inv_one, one_smul]

private lemma radial_smul_eq (z : Circle) (s : ℝ) (hs : -1 < s) :
    radial ((1 + s) • (z : ℂ)) = z := by
  have hpos : (0 : ℝ) < 1 + s := by linarith
  have hw : (1 + s) • (z : ℂ) ≠ 0 := by
    intro h
    have hnorm : ‖(1 + s) • (z : ℂ)‖ = 1 + s := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, Circle.norm_coe z, mul_one]
    rw [h, norm_zero] at hnorm
    linarith
  apply Subtype.ext
  rw [radial_coe_eq _ hw]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, Circle.norm_coe z, mul_one,
      smul_smul, inv_mul_cancel₀ (ne_of_gt hpos), one_smul]

private lemma norm_smul_circle_sub_one (z : Circle) (s : ℝ) (hs : -1 < s) :
    ‖(1 + s) • (z : ℂ)‖ - 1 = s := by
  have hpos : (0 : ℝ) < 1 + s := by linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, Circle.norm_coe z, mul_one]
  ring

private lemma norm_smul_circle_pos (z : Circle) (s : ℝ) (hs : -1 < s) :
    0 < ‖(1 + s) • (z : ℂ)‖ := by
  have hpos : (0 : ℝ) < 1 + s := by linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, Circle.norm_coe z, mul_one]
  exact hpos

private lemma contMDiffOn_radial : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 1) ∞ radial {w : ℂ | w ≠ 0} := by
  let U : TopologicalSpace.Opens ℂ := ⟨{w : ℂ | w ≠ 0}, isOpen_ne⟩
  let F : ℂ → ℂ := fun z => ‖z‖⁻¹ • z
  have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : U => F w) := by
    intro w
    rw [contMDiffAt_subtype_iff, contMDiffAt_iff_contDiffAt]
    have hw : (w : ℂ) ≠ 0 := w.2
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) (w : ℂ) := contDiffAt_norm ℝ hw
    have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖⁻¹) (w : ℂ) :=
      h1.inv (norm_ne_zero_iff.mpr hw)
    exact h2.smul contDiffAt_id
  have hsphere : ∀ x : U, F x ∈ Metric.sphere (0 : ℂ) 1 := by
    intro x
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr x.2
  have hcod := hf.codRestrict_sphere (n := 1) hsphere
  have hcod' : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ (fun w : U => radial (w : ℂ)) := by
    refine hcod.congr ?_
    intro w
    apply Subtype.ext
    change (radial (w : ℂ) : ℂ) = F w
    exact radial_coe_eq (w : ℂ) w.2
  intro w hw
  have h_at : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ (fun x : U => radial (x : ℂ)) ⟨w, hw⟩ :=
    hcod' ⟨w, hw⟩
  exact (contMDiffAt_subtype_iff.mp h_at).contMDiffWithinAt

private def ambientSource (c : OpenPartialHomeomorph Circle E) : Set ℂ :=
  {w : ℂ | w ≠ 0 ∧ radial w ∈ c.source}

private def ambientTarget (c : OpenPartialHomeomorph Circle E) (e : (E × ℝ) ≃L[ℝ] ℂ) : Set ℂ :=
  e '' (c.target ×ˢ Set.Ioi (-1))

private noncomputable def ambientToFun (c : OpenPartialHomeomorph Circle E)
    (e : (E × ℝ) ≃L[ℝ] ℂ) (w : ℂ) : ℂ :=
  e (c (radial w), ‖w‖ - 1)

private noncomputable def ambientInvFun (c : OpenPartialHomeomorph Circle E)
    (e : (E × ℝ) ≃L[ℝ] ℂ) (v : ℂ) : ℂ :=
  (1 + (e.symm v).2) • ((c.symm (e.symm v).1 : Circle) : ℂ)

private lemma map_source' (c : OpenPartialHomeomorph Circle E) (e : (E × ℝ) ≃L[ℝ] ℂ)
    {w : ℂ} (hw : w ∈ ambientSource c) : ambientToFun c e w ∈ ambientTarget c e := by
  refine ⟨(c (radial w), ‖w‖ - 1), ⟨c.map_source hw.2, ?_⟩, rfl⟩
  rw [Set.mem_Ioi]
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw.1
  linarith

private lemma symm_mem_target (c : OpenPartialHomeomorph Circle E) (e : (E × ℝ) ≃L[ℝ] ℂ)
    {v : ℂ} (hv : v ∈ ambientTarget c e) : e.symm v ∈ c.target ×ˢ Set.Ioi (-1) := by
  rcases hv with ⟨p, hp, rfl⟩
  simpa using hp

private lemma map_target' (c : OpenPartialHomeomorph Circle E) (e : (E × ℝ) ≃L[ℝ] ℂ)
    {v : ℂ} (hv : v ∈ ambientTarget c e) : ambientInvFun c e v ∈ ambientSource c := by
  have hp := symm_mem_target c e hv
  set u := (e.symm v).1
  set s := (e.symm v).2
  have hu : u ∈ c.target := hp.1
  have hs : -1 < s := hp.2
  have hzsrc : c.symm u ∈ c.source := c.map_target hu
  have hw : ambientInvFun c e v = (1 + s) • ((c.symm u : Circle) : ℂ) := rfl
  have hrad : radial (ambientInvFun c e v) = c.symm u := by
    rw [hw]; exact radial_smul_eq (c.symm u) s hs
  have hne : ambientInvFun c e v ≠ 0 := by
    rw [hw]
    intro h
    have := norm_smul_circle_pos (c.symm u) s hs
    rw [h, norm_zero] at this
    linarith
  exact ⟨hne, by rw [hrad]; exact hzsrc⟩

private lemma left_inv' (c : OpenPartialHomeomorph Circle E) (e : (E × ℝ) ≃L[ℝ] ℂ)
    {w : ℂ} (hw : w ∈ ambientSource c) : ambientInvFun c e (ambientToFun c e w) = w := by
  have h1 : e.symm (ambientToFun c e w) = (c (radial w), ‖w‖ - 1) := by
    simp [ambientToFun]
  change (1 + (e.symm (ambientToFun c e w)).2) • ((c.symm (e.symm (ambientToFun c e w)).1 : Circle) : ℂ) = w
  rw [h1, c.left_inv hw.2]
  rw [radial_coe_eq w hw.1]
  rw [show (1 : ℝ) + (‖w‖ - 1) = ‖w‖ by ring, smul_smul]
  rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw.1), one_smul]

private lemma right_inv' (c : OpenPartialHomeomorph Circle E) (e : (E × ℝ) ≃L[ℝ] ℂ)
    {v : ℂ} (hv : v ∈ ambientTarget c e) : ambientToFun c e (ambientInvFun c e v) = v := by
  have hp := symm_mem_target c e hv
  set u := (e.symm v).1
  set s := (e.symm v).2
  have hu : u ∈ c.target := hp.1
  have hs : -1 < s := hp.2
  have hrad : radial ((1 + s) • ((c.symm u : Circle) : ℂ)) = c.symm u :=
    radial_smul_eq (c.symm u) s hs
  have hnorm : ‖(1 + s) • ((c.symm u : Circle) : ℂ)‖ - 1 = s :=
    norm_smul_circle_sub_one (c.symm u) s hs
  have hc : c (c.symm u) = u := c.right_inv hu
  have : ambientInvFun c e v = (1 + s) • ((c.symm u : Circle) : ℂ) := rfl
  rw [this, ambientToFun, hrad, hc, hnorm]
  exact e.apply_symm_apply v

private lemma isOpen_source (c : OpenPartialHomeomorph Circle E) : IsOpen (ambientSource c) := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hU : {w : ℂ | w ≠ 0} ∈ 𝓝 w := isOpen_ne.mem_nhds hw.1
  have hcont : ContinuousAt radial w := contMDiffOn_radial.continuousOn.continuousAt hU
  have hmem : radial ⁻¹' c.source ∈ 𝓝 w := hcont.preimage_mem_nhds (c.open_source.mem_nhds hw.2)
  filter_upwards [hU, hmem] with x hx1 hx2 using ⟨hx1, hx2⟩

private lemma isOpen_target (c : OpenPartialHomeomorph Circle E) (e : (E × ℝ) ≃L[ℝ] ℂ) :
    IsOpen (ambientTarget c e) := by
  have hT : IsOpen (c.target ×ˢ Set.Ioi (-1 : ℝ)) := c.open_target.prod isOpen_Ioi
  exact e.toHomeomorph.isOpenMap _ hT

private lemma continuousOn_toFun (c : OpenPartialHomeomorph Circle E) (e : (E × ℝ) ≃L[ℝ] ℂ) :
    ContinuousOn (ambientToFun c e) (ambientSource c) := by
  have hrad : ContinuousOn radial (ambientSource c) :=
    contMDiffOn_radial.continuousOn.mono (fun w hw => hw.1)
  have hc : ContinuousOn (fun w : ℂ => c (radial w)) (ambientSource c) :=
    c.continuousOn.comp hrad (fun w hw => hw.2)
  have hnorm : ContinuousOn (fun w : ℂ => ‖w‖ - 1) (ambientSource c) :=
    (continuous_norm.sub continuous_const).continuousOn
  have hpair : ContinuousOn (fun w : ℂ => (c (radial w), ‖w‖ - 1)) (ambientSource c) :=
    hc.prodMk hnorm
  exact e.continuous.comp_continuousOn hpair

private lemma continuousOn_invFun (c : OpenPartialHomeomorph Circle E) (e : (E × ℝ) ≃L[ℝ] ℂ) :
    ContinuousOn (ambientInvFun c e) (ambientTarget c e) := by
  have hInv : ContinuousOn (fun p : E × ℝ => (1 + p.2) • ((c.symm p.1 : Circle) : ℂ))
      (c.target ×ˢ Set.Ioi (-1 : ℝ)) := by
    have hcs : ContinuousOn (fun p : E × ℝ => c.symm p.1) (c.target ×ˢ Set.Ioi (-1 : ℝ)) :=
      c.symm.continuousOn.comp continuousOn_fst (fun p hp => hp.1)
    have hcoe : ContinuousOn (fun p : E × ℝ => ((c.symm p.1 : Circle) : ℂ))
        (c.target ×ˢ Set.Ioi (-1 : ℝ)) :=
      continuous_subtype_val.comp_continuousOn hcs
    have hscalar : ContinuousOn (fun p : E × ℝ => 1 + p.2) (c.target ×ˢ Set.Ioi (-1 : ℝ)) :=
      (continuous_const.add continuous_snd).continuousOn
    exact hscalar.smul hcoe
  have hsymm : ContinuousOn (fun v : ℂ => e.symm v) (ambientTarget c e) :=
    e.symm.continuous.continuousOn
  exact hInv.comp hsymm (fun v hv => symm_mem_target c e hv)

private lemma contMDiffOn_toFun (c : OpenPartialHomeomorph Circle E) (e : (E × ℝ) ≃L[ℝ] ℂ)
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ambientToFun c e) (ambientSource c) := by
  have hc_smooth : ContMDiffOn (𝓡 1) (𝓡 1) ∞ c c.source :=
    contMDiffOn_of_mem_maximalAtlas hc
  have hradS : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 1) ∞ radial (ambientSource c) :=
    contMDiffOn_radial.mono (fun w hw => hw.1)
  have hcomp : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 1) ∞ (fun w => c (radial w)) (ambientSource c) :=
    hc_smooth.comp hradS (fun w hw => hw.2)
  have hnorm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ (fun w : ℂ => ‖w‖ - 1) (ambientSource c) := by
    have h0 : ContDiffOn ℝ ∞ (fun w : ℂ => ‖w‖) {w : ℂ | w ≠ 0} := by
      exact (contDiffOn_id (𝕜 := ℝ) (n := ∞) (E := ℂ)).norm ℝ
        (fun x (hx : x ∈ {w : ℂ | w ≠ 0}) => hx)
    have h1 : ContDiffOn ℝ ∞ (fun w : ℂ => ‖w‖ - 1) (ambientSource c) :=
      (h0.mono (fun w hw => hw.1)).sub contDiffOn_const
    exact contMDiffOn_iff_contDiffOn.mpr h1
  have hpair : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℝ) ∞
      (fun w : ℂ => (c (radial w), ‖w‖ - 1)) (ambientSource c) :=
    ContMDiffOn.prodMk_space hcomp hnorm
  have he : ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℂ) ∞ (e : (E × ℝ) → ℂ) :=
    e.contDiff.contMDiff
  exact he.comp_contMDiffOn hpair

private lemma contMDiffOn_invFun (c : OpenPartialHomeomorph Circle E) (e : (E × ℝ) ≃L[ℝ] ℂ)
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (ambientInvFun c e) (ambientTarget c e) := by
  have hc_symm : ContMDiffOn (𝓡 1) (𝓡 1) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hc
  have hcoe := contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)
  have hInv : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℂ) ∞
      (fun p : E × ℝ => (1 + p.2) • ((c.symm p.1 : Circle) : ℂ))
      (c.target ×ˢ Set.Ioi (-1 : ℝ)) := by
    have hfst : ContMDiff 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞ (Prod.fst : E × ℝ → E) :=
      (ContinuousLinearMap.fst ℝ E ℝ).contMDiff
    have hcs : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, E) ∞ (fun p : E × ℝ => c.symm p.1)
        (c.target ×ˢ Set.Ioi (-1 : ℝ)) :=
      hc_symm.comp hfst.contMDiffOn (fun p hp => hp.1)
    have hcoe' : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℂ) ∞
        (fun p : E × ℝ => ((c.symm p.1 : Circle) : ℂ)) (c.target ×ˢ Set.Ioi (-1 : ℝ)) :=
      hcoe.comp_contMDiffOn hcs
    have hscalar : ContMDiffOn 𝓘(ℝ, E × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : E × ℝ => 1 + p.2)
        (c.target ×ˢ Set.Ioi (-1 : ℝ)) := by
      have h1 : ContDiff ℝ ∞ (fun _ : E × ℝ => (1 : ℝ)) := contDiff_const
      have h2 : ContDiff ℝ ∞ (fun p : E × ℝ => p.2) :=
        (ContinuousLinearMap.snd ℝ E ℝ).contDiff
      exact (h1.add h2).contMDiff.contMDiffOn
    exact hscalar.smul hcoe'
  have hsymm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E × ℝ) ∞ (e.symm : ℂ → E × ℝ) :=
    e.symm.contDiff.contMDiff
  exact hInv.comp hsymm.contMDiffOn (fun v hv => symm_mem_target c e hv)

private noncomputable def ambientChart (c : OpenPartialHomeomorph Circle E)
    (e : (E × ℝ) ≃L[ℝ] ℂ) : OpenPartialHomeomorph ℂ ℂ where
  toFun := ambientToFun c e
  invFun := ambientInvFun c e
  source := ambientSource c
  target := ambientTarget c e
  map_source' := fun _ hw => map_source' c e hw
  map_target' := fun _ hv => map_target' c e hv
  left_inv' := fun _ hw => left_inv' c e hw
  right_inv' := fun _ hv => right_inv' c e hv
  open_source := isOpen_source c
  open_target := isOpen_target c e
  continuousOn_toFun := continuousOn_toFun c e
  continuousOn_invFun := continuousOn_invFun c e

private lemma ambientChart_mem_maximalAtlas (c : OpenPartialHomeomorph Circle E)
    (e : (E × ℝ) ≃L[ℝ] ℂ)
    (hc : c ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle) :
    ambientChart c e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ ℂ := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn (ambientChart c e) ?_ ?_
  · exact contMDiffOn_toFun c e hc
  · exact contMDiffOn_invFun c e hc

private lemma circle_mem_ambientSource (c : OpenPartialHomeomorph Circle E)
    {z : Circle} (hz : z ∈ c.source) : (z : ℂ) ∈ ambientSource c := by
  have h1 : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
  have hz0 : (z : ℂ) ≠ 0 := by
    intro h
    rw [h, norm_zero] at h1
    norm_num at h1
  exact ⟨hz0, by rw [radial_self]; exact hz⟩

private lemma ambientToFun_circle (c : OpenPartialHomeomorph Circle E)
    (e : (E × ℝ) ≃L[ℝ] ℂ) (z : Circle) :
    ambientToFun c e (z : ℂ) = e (c z, 0) := by
  simp [ambientToFun, radial_self]

end Kallenberg.Internal.StochasticGeometry.CircleEmbedding

namespace Kallenberg.Internal.StochasticGeometry

open Kallenberg.Internal.StochasticGeometry.CircleEmbedding

/-- Check of the class of manifolds: the unit circle of `ℂ`, with the structure of Mathlib, is in
the class, and it is a submanifold of `ℂ`. -/
theorem isManifold_circle :
    IsManifold (𝓡 1) ∞ Circle ∧ BoundarylessManifold (𝓡 1) Circle ∧ T2Space Circle ∧
      SecondCountableTopology Circle ∧
      IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle ↦ (z : ℂ)) := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  refine ⟨?_, IsEmbedding.subtypeVal⟩
  refine IsImmersionOfComplement.isImmersion (F := ℝ) ?_
  intro x
  let e : (E × ℝ) ≃L[ℝ] ℂ :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self,
        Complex.finrank_real_complex])
  let c : OpenPartialHomeomorph Circle E := chartAt E x
  have hc : c ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle := IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ c.source := mem_chart_source E x
  have hfx : (x : ℂ) ∈ (ambientChart c e).source := circle_mem_ambientSource c hx
  have hsource : c.source ⊆ (fun z : Circle ↦ (z : ℂ)) ⁻¹' (ambientChart c e).source :=
    fun z hz => circle_mem_ambientSource c hz
  have hwritten : Set.EqOn
      ((ambientChart c e).extend 𝓘(ℝ, ℂ) ∘ (fun z : Circle ↦ (z : ℂ)) ∘ (c.extend (𝓡 1)).symm)
      (e ∘ fun u : E => (u, 0))
      (c.extend (𝓡 1)).target := by
    intro u hu
    have hu' : u ∈ c.target := by
      simpa [OpenPartialHomeomorph.extend_target] using hu
    have hsymm : (c.extend (𝓡 1)).symm u = c.symm u := by
      simp
    simp only [Function.comp_apply, hsymm]
    have hleft : (ambientChart c e).extend 𝓘(ℝ, ℂ) ((c.symm u : Circle) : ℂ) =
        ambientToFun c e ((c.symm u : Circle) : ℂ) := by
      rw [OpenPartialHomeomorph.extend_coe]
      simp [ambientChart]
    rw [hleft, ambientToFun_circle c e (c.symm u), c.right_inv hu']
  exact IsImmersionAtOfComplement.mk_of_charts e c (ambientChart c e) hx hfx hc
    (ambientChart_mem_maximalAtlas c e hc) hsource hwritten

end Kallenberg.Internal.StochasticGeometry
