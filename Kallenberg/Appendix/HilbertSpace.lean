/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Measure.Groups
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Bases
public import Kallenberg.Internal.Measure.HilbertSpace

/-! # Hilbert spaces and projections

[kallenberg2021], A2.4, A3.7, A4.7, A4.9, A4.12.

Further auxiliary results from the appendices of the book. -/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace

universe u

/-- [kallenberg2021], Lemma A2.4 (ii). The metric induces the given topology,
and its bounded sets are exactly the sets with compact closure. -/
theorem Kallenberg.exists_metricSpace_bounded_iff_isCompact_closure
    (S : Type u) [t : TopologicalSpace S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [T2Space S] :
    ∃ m : MetricSpace S, m.toUniformSpace.toTopologicalSpace = t ∧
      @TopologicalSpace.SeparableSpace S m.toUniformSpace.toTopologicalSpace ∧
      @CompleteSpace S m.toUniformSpace ∧
      ∀ s : Set S, @Bornology.IsBounded S m.toBornology s ↔ IsCompact (closure s) := by
  obtain ⟨m, htop, hprop⟩ := Kallenberg.Internal.Measure.exists_metricSpace_properSpace S
  subst htop
  exact ⟨m, rfl, inferInstance, inferInstance, fun s =>
    ⟨fun hs => hs.isCompact_closure, fun hs => hs.isBounded.subset subset_closure⟩⟩

/-- [kallenberg2021], Lemma A3.7 (iii), uniqueness of the coefficients.
Unconditional sums express the book's expansion, including for uncountable bases. -/
theorem Kallenberg.hilbertBasis_hasSum_coefficients_eq
    {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ι ℝ H) {x : H} {c : ι → ℝ}
    (hc : HasSum (fun i ↦ c i • b i) x) :
    c = fun i ↦ ⟪x, b i⟫_ℝ := by
  classical
  funext i
  have hi : HasSum (fun j ↦ if j = i then c i else 0) ⟪b i, x⟫_ℝ := by
    have hm := hc.mapL (innerSL ℝ (b i))
    simp only [innerSL_apply_apply] at hm
    convert hm using 1
    ext j
    simp only [inner_smul_right]
    rw [orthonormal_iff_ite.mp b.orthonormal i j]
    by_cases h : i = j <;> simp [h, eq_comm]
  calc
    c i = ⟪b i, x⟫_ℝ := (hi.unique (hasSum_ite_eq i (c i))).symm
    _ = ⟪x, b i⟫_ℝ := real_inner_comm _ _

/-- [kallenberg2021], Lemma A4.7 (iii). The sum of the projections onto two
orthogonal closed subspaces is the projection onto their closed direct sum. -/
theorem Kallenberg.starProjection_add_starProjection_of_orthogonal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M N : ClosedSubmodule ℝ H) (h : M.toSubmodule ⟂ N.toSubmodule) :
    M.toSubmodule.starProjection + N.toSubmodule.starProjection =
      (M ⊔ N).toSubmodule.starProjection := by
  ext x
  change M.toSubmodule.starProjection x + N.toSubmodule.starProjection x =
    (M ⊔ N).toSubmodule.starProjection x
  apply ((M ⊔ N).toSubmodule.eq_starProjection_of_mem_orthogonal ?_ ?_).symm
  · exact (M.toSubmodule ⊔ N.toSubmodule).le_topologicalClosure (Submodule.add_mem_sup
      (M.toSubmodule.starProjection_apply_mem x) (N.toSubmodule.starProjection_apply_mem x))
  · change x - (M.toSubmodule.starProjection x + N.toSubmodule.starProjection x) ∈
      (M.toSubmodule ⊔ N.toSubmodule).topologicalClosureᗮ
    rw [Submodule.orthogonal_closure, ← Submodule.inf_orthogonal]
    constructor
    · change x - (M.toSubmodule.starProjection x + N.toSubmodule.starProjection x) ∈
        M.toSubmoduleᗮ
      have hMx := M.toSubmodule.sub_starProjection_mem_orthogonal x
      have hNx := h.symm (N.toSubmodule.starProjection_apply_mem x)
      simpa only [sub_add_eq_sub_sub] using M.toSubmoduleᗮ.sub_mem hMx hNx
    · change x - (M.toSubmodule.starProjection x + N.toSubmodule.starProjection x) ∈
        N.toSubmoduleᗮ
      have hNx := N.toSubmodule.sub_starProjection_mem_orthogonal x
      have hMx := h (M.toSubmodule.starProjection_apply_mem x)
      have hz := N.toSubmoduleᗮ.sub_mem hNx hMx
      convert hz using 1
      abel

/-- [kallenberg2021], Lemma A4.7, (iii) ⇒ (i) and the identification of `R`: if the sum of the
orthogonal projections onto closed subspaces `M` and `N` is the orthogonal projection onto a
closed subspace `R`, then `M ⊥ N` and `R` is the algebraic sum `M ⊕ N`. -/
theorem Kallenberg.orthogonal_and_eq_sup_of_starProjection_add_eq
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M N R : ClosedSubmodule ℝ H)
    (h : M.toSubmodule.starProjection + N.toSubmodule.starProjection =
      R.toSubmodule.starProjection) :
    M.toSubmodule ⟂ N.toSubmodule ∧ R.toSubmodule = M.toSubmodule ⊔ N.toSubmodule := by
  have hx : ∀ x, M.toSubmodule.starProjection x + N.toSubmodule.starProjection x =
      R.toSubmodule.starProjection x := fun x => by
    rw [← h]
    rfl
  have hx' : ∀ x, N.toSubmodule.starProjection x + M.toSubmodule.starProjection x =
      R.toSubmodule.starProjection x := fun x => by
    rw [add_comm]
    exact hx x
  have hMN : ∀ x ∈ M.toSubmodule, N.toSubmodule.starProjection x = 0 := fun x hxM =>
    Kallenberg.Internal.Measure.starProjection_eq_zero_of_add_eq hx hxM
  have hNM : ∀ x ∈ N.toSubmodule, M.toSubmodule.starProjection x = 0 := fun x hxN =>
    Kallenberg.Internal.Measure.starProjection_eq_zero_of_add_eq hx' hxN
  refine ⟨fun x hxM => ?_,
    le_antisymm (fun r hr => ?_) (sup_le (fun x hxM => ?_) fun x hxN => ?_)⟩
  · have hz := N.toSubmodule.sub_starProjection_mem_orthogonal x
    rwa [hMN x hxM, sub_zero] at hz
  · rw [← R.toSubmodule.starProjection_eq_self_iff.mpr hr, ← hx r]
    exact Submodule.add_mem_sup (M.toSubmodule.starProjection_apply_mem r)
      (N.toSubmodule.starProjection_apply_mem r)
  · apply R.toSubmodule.starProjection_eq_self_iff.mp
    rw [← hx x, M.toSubmodule.starProjection_eq_self_iff.mpr hxM, hMN x hxM, add_zero]
  · apply R.toSubmodule.starProjection_eq_self_iff.mp
    rw [← hx x, N.toSubmodule.starProjection_eq_self_iff.mpr hxN, hNM x hxN, zero_add]

/-- [kallenberg2021], Lemma A4.9, equivalence of (i) and (ii). -/
theorem ClosedSubmodule.le_iff_starProjection_comp_eq_right
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M N : ClosedSubmodule ℝ H) :
    N ≤ M ↔ M.toSubmodule.starProjection ∘L N.toSubmodule.starProjection =
      N.toSubmodule.starProjection := by
  constructor
  · intro h
    ext x
    exact M.toSubmodule.starProjection_eq_self_iff.mpr
      (h (N.toSubmodule.starProjection_apply_mem x))
  · intro h x hx
    have hx' : M.toSubmodule.starProjection x = x := by
      have hcomp := congrArg (fun T : H →L[ℝ] H ↦ T x) h
      simpa only [ContinuousLinearMap.comp_apply,
        N.toSubmodule.starProjection_eq_self_iff.mpr hx] using hcomp
    exact M.toSubmodule.starProjection_eq_self_iff.mp hx'

/-- [kallenberg2021], Lemma A4.9, equivalence of (ii) and (iii). -/
theorem ClosedSubmodule.starProjection_comp_eq_right_iff_comp_eq_left
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M N : ClosedSubmodule ℝ H) :
    M.toSubmodule.starProjection ∘L N.toSubmodule.starProjection =
        N.toSubmodule.starProjection ↔
      N.toSubmodule.starProjection ∘L M.toSubmodule.starProjection =
        N.toSubmodule.starProjection := by
  constructor <;> intro h
  · ext x
    apply ext_inner_right ℝ
    intro y
    have hy : M.toSubmodule.starProjection (N.toSubmodule.starProjection y) =
        N.toSubmodule.starProjection y := by
      simpa only [ContinuousLinearMap.comp_apply] using
        congrArg (fun T : H →L[ℝ] H ↦ T y) h
    calc
      ⟪N.toSubmodule.starProjection (M.toSubmodule.starProjection x), y⟫_ℝ =
          ⟪M.toSubmodule.starProjection x, N.toSubmodule.starProjection y⟫_ℝ :=
        N.toSubmodule.inner_starProjection_left_eq_right _ _
      _ = ⟪x, M.toSubmodule.starProjection (N.toSubmodule.starProjection y)⟫_ℝ :=
        M.toSubmodule.inner_starProjection_left_eq_right _ _
      _ = ⟪x, N.toSubmodule.starProjection y⟫_ℝ := by rw [hy]
      _ = ⟪N.toSubmodule.starProjection x, y⟫_ℝ :=
        (N.toSubmodule.inner_starProjection_left_eq_right _ _).symm
  · ext x
    apply ext_inner_right ℝ
    intro y
    have hy : N.toSubmodule.starProjection (M.toSubmodule.starProjection y) =
        N.toSubmodule.starProjection y := by
      simpa only [ContinuousLinearMap.comp_apply] using
        congrArg (fun T : H →L[ℝ] H ↦ T y) h
    calc
      ⟪M.toSubmodule.starProjection (N.toSubmodule.starProjection x), y⟫_ℝ =
          ⟪N.toSubmodule.starProjection x, M.toSubmodule.starProjection y⟫_ℝ :=
        M.toSubmodule.inner_starProjection_left_eq_right _ _
      _ = ⟪x, N.toSubmodule.starProjection (M.toSubmodule.starProjection y)⟫_ℝ :=
        N.toSubmodule.inner_starProjection_left_eq_right _ _
      _ = ⟪x, N.toSubmodule.starProjection y⟫_ℝ := by rw [hy]
      _ = ⟪N.toSubmodule.starProjection x, y⟫_ℝ :=
        (N.toSubmodule.inner_starProjection_left_eq_right _ _).symm

/-- [kallenberg2021], Lemma A4.9, equivalence of (iii) and (iv). -/
theorem ClosedSubmodule.starProjection_comp_eq_left_iff_forall_norm_apply_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M N : ClosedSubmodule ℝ H) :
    N.toSubmodule.starProjection ∘L M.toSubmodule.starProjection =
        N.toSubmodule.starProjection ↔
      ∀ x : H, ‖N.toSubmodule.starProjection x‖ ≤ ‖M.toSubmodule.starProjection x‖ := by
  constructor
  · intro h x
    have hx : N.toSubmodule.starProjection (M.toSubmodule.starProjection x) =
        N.toSubmodule.starProjection x := by
      simpa only [ContinuousLinearMap.comp_apply] using
        congrArg (fun T : H →L[ℝ] H ↦ T x) h
    rw [← hx]
    exact N.toSubmodule.norm_starProjection_apply_le _
  · intro h
    have hle : N ≤ M := by
      intro x hx
      apply (M.toSubmodule.mem_iff_norm_starProjection x).mpr
      apply le_antisymm (M.toSubmodule.norm_starProjection_apply_le x)
      calc
        ‖x‖ = ‖N.toSubmodule.starProjection x‖ :=
          (N.toSubmodule.norm_starProjection_apply hx).symm
        _ ≤ ‖M.toSubmodule.starProjection x‖ := h x
    exact N.toSubmodule.starProjection_comp_starProjection_of_le hle

/-- [kallenberg2021], Lemma A4.9, equivalence of (iv) and (i). -/
theorem ClosedSubmodule.forall_norm_starProjection_apply_le_iff_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (M N : ClosedSubmodule ℝ H) :
    (∀ x : H, ‖N.toSubmodule.starProjection x‖ ≤ ‖M.toSubmodule.starProjection x‖) ↔
      N ≤ M := by
  constructor
  · intro h x hx
    apply (M.toSubmodule.mem_iff_norm_starProjection x).mpr
    apply le_antisymm (M.toSubmodule.norm_starProjection_apply_le x)
    calc
      ‖x‖ = ‖N.toSubmodule.starProjection x‖ :=
        (N.toSubmodule.norm_starProjection_apply hx).symm
      _ ≤ ‖M.toSubmodule.starProjection x‖ := h x
  · intro h
    exact (ClosedSubmodule.starProjection_comp_eq_left_iff_forall_norm_apply_le M N).mp
      (N.toSubmodule.starProjection_comp_starProjection_of_le h)

/-- [kallenberg2021], Lemma A4.12, from (i) to (ii). -/
theorem Kallenberg.isClosable_tendsto_zero
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : X →ₗ.[ℝ] Y) (hA : A.IsClosable) (x : ℕ → A.domain) (y : Y)
    (hx : Tendsto (fun n ↦ (x n : X)) atTop (𝓝 0))
    (hy : Tendsto (fun n ↦ A (x n)) atTop (𝓝 y)) : y = 0 := by
  obtain ⟨A', hA'⟩ := hA
  have hlim : Tendsto (fun n ↦ ((x n : X), A (x n))) atTop (𝓝 (0, y)) := by
    rw [nhds_prod_eq]
    exact hx.prodMk hy
  have hmem : (0, y) ∈ A.graph.topologicalClosure := by
    apply mem_closure_of_tendsto hlim
    exact Eventually.of_forall fun n ↦ A.mem_graph (x n)
  have hmem' : (0, y) ∈ A'.graph := by
    rw [← hA']
    exact hmem
  exact A'.graph_fst_eq_zero_snd hmem' rfl

/-- [kallenberg2021], Lemma A4.12, from (ii) to (i). -/
theorem Kallenberg.isClosable_of_tendsto_zero
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : X →ₗ.[ℝ] Y)
    (h : ∀ (x : ℕ → A.domain) (y : Y),
      Tendsto (fun n ↦ (x n : X)) atTop (𝓝 0) →
      Tendsto (fun n ↦ A (x n)) atTop (𝓝 y) → y = 0) : A.IsClosable := by
  refine ⟨A.graph.topologicalClosure.toLinearPMap, ?_⟩
  rw [Submodule.toLinearPMap_graph_eq]
  rintro ⟨x, y⟩ hxy rfl
  obtain ⟨z, hz, hzlim⟩ := mem_closure_iff_seq_limit.mp hxy
  choose u hu₁ hu₂ using fun n ↦ A.mem_graph_iff.mp (hz n)
  apply h u y
  · simpa only [hu₁] using hzlim.fst_nhds
  · simpa only [hu₂] using hzlim.snd_nhds
