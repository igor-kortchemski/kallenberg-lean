/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-! # Auxiliary results: Local frame tests for smooth tensors

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricGeodesics`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section FrameCalculusInstances

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The normed group of continuous linear forms, named to help instance search. -/
noncomputable local instance frameCalculusNormedAddCommGroupDual :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

/-- The normed group of continuous bilinear forms, named to help instance search. -/
noncomputable local instance frameCalculusNormedAddCommGroupDoubleDual :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

/-- The normed space of continuous linear forms, named to help instance search. -/
noncomputable local instance frameCalculusNormedSpaceDual :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

/-- The normed space of continuous bilinear forms, named to help instance search. -/
noncomputable local instance frameCalculusNormedSpaceDoubleDual :
    NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

end FrameCalculusInstances

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A family of continuous bilinear forms on the tangent spaces that is smooth along smooth local
sections is the underlying family of a smooth bilinear form. -/
theorem FrameCalculus.exists_smoothBilinearForm_eq (B : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (h : ∀ (x : S) (v w : ∀ y : S, TangentSpace I y),
      (∀ᶠ z in 𝓝 x, ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, v y⟩ : TangentBundle I S)) z) →
      (∀ᶠ z in 𝓝 x, ContMDiffAt I I.tangent ∞ (fun y ↦ (⟨y, w y⟩ : TangentBundle I S)) z) →
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ B y (v y) (w y)) x) :
    ∃ b : SmoothBilinearForm I S, ∀ x, b x = B x := by
  classical
  have hB_smooth : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : S ↦ Bundle.TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (B x)) := by
    intro x₀
    let e := trivializationAt E (TangentSpace I) x₀
    let eH := trivializationAt (E →L[ℝ] ℝ)
      (fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x₀
    let eB := trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
      (fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀
    have hx0 : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    have hx0B : x₀ ∈ eB.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
    rw [Bundle.Trivialization.contMDiffAt_section_iff (s := B) eB hx0B]
    let n := Module.finrank ℝ E
    let basis : Module.Basis (Fin n) ℝ E := Module.finBasis ℝ E
    let coord : Fin n → (E →L[ℝ] ℝ) := fun i ↦
      LinearMap.toContinuousLinearMap (basis.coord i)
    let L : Fin n → Fin n → (E →L[ℝ] E →L[ℝ] ℝ) := fun i j ↦
      (coord i).smulRight (coord j)
    have hcoord_apply (i : Fin n) (u : E) : coord i u = basis.repr u i := by
      simp [coord]
    have hdecomp (A : E →L[ℝ] E →L[ℝ] ℝ) :
        A = ∑ i, ∑ j, (A (basis i) (basis j)) • L i j := by
      ext u v
      conv_lhs => rw [← basis.sum_repr u]
      conv_lhs => rw [← basis.sum_repr v]
      simp only [sum_apply, smul_apply, Finset.mul_sum,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul, map_sum, map_smul,
        coord, L]
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hcoord_apply i u, hcoord_apply j v]
      ring
    let s : Fin n → (∀ y : S, TangentSpace I y) := fun i ↦ e.localFrame basis i
    have hlocal (i : Fin n) : ∀ᶠ z in 𝓝 x₀,
        ContMDiffAt I I.tangent ∞ (fun y : S ↦ (⟨y, s i y⟩ : TangentBundle I S)) z := by
      filter_upwards [e.open_baseSet.mem_nhds hx0] with z hz
      have hz' := contMDiffAt_localFrame_of_mem (I := I) (n := ∞) (e := e) (b := basis) i hz
      simpa [s, Bundle.TotalSpace.mk'] using hz'
    have hcoord (i j : Fin n) :
        ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y : S ↦ B y (s i y) (s j y)) x₀ :=
      h x₀ (s i) (s j) (hlocal i) (hlocal j)
    have heH_apply (y : S) (hy : y ∈ e.baseSet) (A : TangentSpace I y →L[ℝ] ℝ) :
        eH.continuousLinearMapAt ℝ y A = A.comp (e.symmL ℝ y) := by
      have hyH : y ∈ eH.baseSet := by
        change y ∈ e.baseSet ∩ (trivializationAt ℝ (fun _ : S ↦ ℝ) x₀).baseSet
        exact ⟨hy, trivial⟩
      rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ eH hyH A]
      change (trivializationAt (E →L[ℝ] ℝ)
        (fun x : S ↦ TangentSpace I x →L[ℝ] ℝ) x₀ ⟨y, A⟩).2 = A.comp (e.symmL ℝ y)
      rw [hom_trivializationAt_apply]
      dsimp only
      rw [ContinuousLinearMap.inCoordinates]
      ext u
      simp [Bundle.Trivial.continuousLinearMapAt_trivialization, e]
    have heB_apply (y : S) (hy : y ∈ e.baseSet) (u w : E) :
        (eB ⟨y, B y⟩).2 u w = B y (e.symmL ℝ y u) (e.symmL ℝ y w) := by
      change (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x : S ↦ TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x₀
        ⟨y, B y⟩).2 u w = B y (e.symmL ℝ y u) (e.symmL ℝ y w)
      rw [hom_trivializationAt_apply]
      dsimp only
      rw [ContinuousLinearMap.inCoordinates]
      simp only [ContinuousLinearMap.comp_apply]
      rw [heH_apply y hy (B y (e.symmL ℝ y u))]
      rfl
    have hs_apply (i : Fin n) (y : S) (hy : y ∈ e.baseSet) :
        s i y = e.symmL ℝ y (basis i) := by
      simp [s, Bundle.Trivialization.basisAt, Module.Basis.map_apply, hy]
    have heventual : (fun y : S ↦ (eB ⟨y, B y⟩).2) =ᶠ[𝓝 x₀]
        (fun y : S ↦ ∑ i, ∑ j, (B y (s i y) (s j y)) • L i j) := by
      filter_upwards [e.open_baseSet.mem_nhds hx0] with y hy
      rw [hdecomp (eB ⟨y, B y⟩).2]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [heB_apply y hy (basis i) (basis j), ← hs_apply i y hy, ← hs_apply j y hy]
    have hRHS : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
        (fun y : S ↦ ∑ i, ∑ j, (B y (s i y) (s j y)) • L i j) x₀ := by
      refine ContMDiffAt.sum fun i _ ↦ ?_
      refine ContMDiffAt.sum fun j _ ↦ ?_
      exact (hcoord i j).smul contMDiffAt_const
    exact hRHS.congr_of_eventuallyEq heventual
  exact ⟨⟨B, hB_smooth⟩, fun _ ↦ rfl⟩

/-- Every tangent vector at a point of a smooth Hausdorff manifold extends to a global smooth
vector field, with the prescribed value at that point. -/
theorem FrameCalculus.exists_contMDiffSection_eq [T2Space S] (x : S) (u : TangentSpace I x) :
    ∃ V : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯, V x = u := by
  classical
  obtain ⟨s, hs_mem, hs_smooth⟩ :=
    FiberBundle.exists_contMDiffOn_extend (I := I) (F := E) (V := TangentSpace I) (k := ∞) u
  have hK : IsCompact ({x} : Set S) := isCompact_singleton
  have hKU : ({x} : Set S) ⊆ interior s :=
    Set.singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hs_mem)
  obtain ⟨q, -, hq_tsupp, -, hq_one⟩ :=
    SmoothCutoff.cutoff I hK isOpen_interior hKU
  have hq_eq_one : q x = 1 := hq_one.self_of_nhdsSet x rfl
  let Vfun : ∀ y : S, TangentSpace I y := fun y ↦ q y • FiberBundle.extend E u y
  have hV_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Vfun) := by
    have hψ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y : S ↦ (q : S → ℝ) y) (interior s) :=
      q.contMDiff.contMDiffOn
    have hss : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (T% (FiberBundle.extend E u)) (interior s) :=
      hs_smooth.mono interior_subset
    have hsmul := ContMDiffOn.smul_section_of_tsupport (u := interior s)
      (s := FiberBundle.extend E u) (ψ := fun y : S ↦ (q : S → ℝ) y)
      hψ isOpen_interior hq_tsupp hss
    simpa [Vfun, Pi.smul_apply] using hsmul
  refine ⟨⟨Vfun, hV_smooth⟩, ?_⟩
  change q x • FiberBundle.extend E u x = u
  rw [FiberBundle.extend_apply_self, hq_eq_one, one_smul]

end Kallenberg.Internal.StochasticGeometry
