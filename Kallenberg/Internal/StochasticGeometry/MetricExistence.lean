/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
import Kallenberg.Internal.StochasticGeometry.GradientField
public import Kallenberg.Internal.StochasticGeometry.PositiveMetric
-- opened for the private lemma `bilinearForm_frame_apply`
import all Kallenberg.Internal.StochasticGeometry.GradientField

/-! # Auxiliary results: Gluing local positive forms

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MetricCalculus`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold Bundle

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S]

/-- The normed group of continuous linear forms on `E`, named to shorten instance search. -/
noncomputable local instance metricExistenceNormedAddCommGroupDual :
    NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

/-- The normed group of continuous bilinear forms on `E`, named to shorten instance search. -/
noncomputable local instance metricExistenceNormedAddCommGroupDoubleDual :
    NormedAddCommGroup (E →L[ℝ] (E →L[ℝ] ℝ)) := inferInstance

/-- The normed space of continuous linear forms on `E`, named to shorten instance search. -/
noncomputable local instance metricExistenceNormedSpaceDual :
    NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

/-- The normed space of continuous bilinear forms on `E`, named to shorten instance search. -/
noncomputable local instance metricExistenceNormedSpaceDoubleDual :
    NormedSpace ℝ (E →L[ℝ] (E →L[ℝ] ℝ)) := inferInstance

noncomputable local instance metricExistenceContinuousAddDual (x : S) :
    ContinuousAdd (TangentSpace I x →L[ℝ] ℝ) :=
  (inferInstance : IsTopologicalAddGroup (TangentSpace I x →L[ℝ] ℝ)).toContinuousAdd

noncomputable local instance metricExistenceContinuousAddDoubleDual (x : S) :
    ContinuousAdd (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)) :=
  (inferInstance : IsTopologicalAddGroup (TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ))).toContinuousAdd

private abbrev bil (I : ModelWithCorners ℝ E H) (S : Type*) [TopologicalSpace S] [ChartedSpace H S] (x : S) :=
  TangentSpace I x →L[ℝ] (TangentSpace I x →L[ℝ] ℝ)

private noncomputable def modelForm : E →L[ℝ] E →L[ℝ] ℝ :=
  let b := Module.finBasis ℝ E
  ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight (LinearMap.toContinuousLinearMap (b.coord i))

private lemma modelForm_apply (u v : E) :
    modelForm u v = ∑ i, (Module.finBasis ℝ E).repr u i * (Module.finBasis ℝ E).repr v i := by
  simp [modelForm, ContinuousLinearMap.smulRight_apply, Module.Basis.coord_apply]

private lemma modelForm_symm (u v : E) : modelForm u v = modelForm v u := by
  simp [modelForm_apply, mul_comm]

private lemma modelForm_pos (u : E) (hu : u ≠ 0) : 0 < modelForm u u := by
  rw [modelForm_apply]
  have hne : (Module.finBasis ℝ E).repr u ≠ 0 := by
    intro h
    exact hu ((Module.finBasis ℝ E).repr.map_eq_zero_iff.mp h)
  have hex : ∃ i, (Module.finBasis ℝ E).repr u i ≠ 0 := by
    by_contra h
    apply hne
    ext i
    by_contra hi
    exact h ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  have hpos : 0 < ((Module.finBasis ℝ E).repr u i) ^ 2 := sq_pos_of_ne_zero hi
  exact Finset.sum_pos' (fun j _ => by simpa [sq] using sq_nonneg ((Module.finBasis ℝ E).repr u j))
    ⟨i, Finset.mem_univ i, by simpa [sq] using hpos⟩

private noncomputable def localForm (x₀ x : S) : bil (I := I) S x :=
  let e := trivializationAt E (TangentSpace I) x₀
  let A := e.continuousLinearMapAt ℝ x
  ∑ i,
    let c : TangentSpace I x →L[ℝ] ℝ :=
      (LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord i)).comp A
    c.smulRight c

private lemma localForm_apply (x₀ x : S) (u v : TangentSpace I x) :
    localForm (I := I) x₀ x u v =
      modelForm (E := E) ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x u)
        ((trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt ℝ x v) := by
  simp [localForm, modelForm_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply]

private lemma localForm_contMDiffOn (x₀ : S) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] (E →L[ℝ] ℝ))) ∞
      (fun x : S ↦ Bundle.TotalSpace.mk' (E →L[ℝ] (E →L[ℝ] ℝ)) x (localForm (I := I) x₀ x))
      (trivializationAt E (TangentSpace I) x₀).baseSet := by
  let e := trivializationAt E (TangentSpace I) x₀
  let F := E →L[ℝ] (E →L[ℝ] ℝ)
  let e₃ := trivializationAt F (bil (I := I) S) x₀
  have hbase : e₃.baseSet = e.baseSet := by
    simp [e₃, e, F, hom_trivializationAt_baseSet]
  have hsub : e.baseSet ⊆ e₃.baseSet := hbase ▸ subset_rfl
  have hiff := Bundle.Trivialization.contMDiffOn_section_iff (IB := I) (n := ∞)
    (e := e₃) (s := fun x ↦ localForm (I := I) x₀ x) (a := e.baseSet) e.open_baseSet hsub
  refine hiff.mpr ?_
  refine ContMDiffOn.congr (contMDiffOn_const (c := modelForm (E := E))) ?_
  intro x hx
  ext u v
  have hx' : x ∈ e.baseSet := hx
  rw [bilinearForm_frame_apply x₀ x hx' (localForm (I := I) x₀ x) u v, ← e.symmL_apply (R := ℝ) hx' u,
    ← e.symmL_apply (R := ℝ) hx' v, localForm_apply, e.continuousLinearMapAt_symmL hx' u,
    e.continuousLinearMapAt_symmL hx' v]

private lemma localForm_symm (x₀ x : S) (u v : TangentSpace I x) :
    localForm (I := I) x₀ x u v = localForm (I := I) x₀ x v u := by
  rw [localForm_apply, localForm_apply, modelForm_symm]

private lemma localForm_pos (x₀ x : S)
    (hx : x ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (u : TangentSpace I x) (hu : u ≠ 0) :
    0 < localForm (I := I) x₀ x u u := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hAu : e.continuousLinearMapAt ℝ x u ≠ 0 := by
    intro h
    apply hu
    calc
      u = e.symmL ℝ x (e.continuousLinearMapAt ℝ x u) := (e.symmL_continuousLinearMapAt hx u).symm
      _ = 0 := by simp [h]
  rw [localForm_apply]
  exact modelForm_pos _ hAu

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
private lemma convex_setOf_bilinear (x : S) :
    Convex ℝ {L : bil (I := I) S x |
      (∀ u v, L u v = L v u) ∧ (∀ u, u ≠ 0 → 0 < L u u)} := by
  intro L₁ h₁ L₂ h₂ a b ha hb hab
  constructor
  · intro u v
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [h₁.1 u v, h₂.1 u v]
  · intro u hu
    have hp₁ : 0 < L₁ u u := h₁.2 u hu
    have hp₂ : 0 < L₂ u u := h₂.2 u hu
    simp only [add_apply, smul_apply, smul_eq_mul]
    by_cases ha0 : a = 0
    · subst a
      have hb1 : b = 1 := by linarith
      subst b
      simpa using hp₂
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hterm : 0 < a * L₁ u u := mul_pos hapos hp₁
      have hnonneg : 0 ≤ b * L₂ u u := mul_nonneg hb (le_of_lt hp₂)
      linarith

/-- Check of `SmoothRiemannianMetric`: every manifold of the class has a Riemannian metric. -/
theorem nonempty_smoothRiemannianMetric [T2Space S] [SecondCountableTopology S] :
    Nonempty (SmoothRiemannianMetric I S) := by
  classical
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have : SigmaCompactSpace S := inferInstance
  let t : ∀ x, Set (bil (I := I) S x) := fun x ↦
    {L | (∀ u v, L u v = L v u) ∧ (∀ u, u ≠ 0 → 0 < L u u)}
  have hconv : ∀ x, Convex ℝ (t x) := fun x ↦ convex_setOf_bilinear (I := I) x
  have hloc : ∀ x₀ : S, ∃ U ∈ 𝓝 x₀, ∃ (s_loc : (x : S) → bil (I := I) S x),
      CMDiff[U] ∞ (fun x : S ↦ Bundle.TotalSpace.mk' (E →L[ℝ] (E →L[ℝ] ℝ)) x (s_loc x)) ∧
        ∀ y ∈ U, s_loc y ∈ t y := by
    intro x₀
    let e := trivializationAt E (TangentSpace I) x₀
    refine ⟨e.baseSet, e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀),
      fun x ↦ localForm (I := I) x₀ x, ?_, ?_⟩
    · exact localForm_contMDiffOn (I := I) x₀
    · intro y hy
      exact ⟨localForm_symm x₀ y, fun u hu ↦ localForm_pos x₀ y hy u hu⟩
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := I) (M := S)
    (F_fiber := E →L[ℝ] (E →L[ℝ] ℝ)) (V := bil (I := I) S) t hconv hloc
  have hsymm : ∀ (x : S) (u v : TangentSpace I x), s x u v = s x v u :=
    fun x u v ↦ (hs x).1 u v
  have hpos : ∀ (x : S) (u : TangentSpace I x), u ≠ 0 → 0 < s x u u :=
    fun x u hu ↦ (hs x).2 u hu
  obtain ⟨ρ, _⟩ := exists_smoothRiemannianMetric_eq (I := I) (S := S) s hsymm hpos
  exact ⟨ρ⟩

end Kallenberg.Internal.StochasticGeometry
