/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticGeometry.CompactOperator
public import Kallenberg.Internal.StochasticGeometry.HessianChain
-- `import all` for the private `mvfderiv_smoothComp`
import all Kallenberg.Internal.StochasticGeometry.HessianChain
import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
import Kallenberg.StochasticGeometry.ConnectionCalculus

/-! # Auxiliary results: The cut-off coordinate generator

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.MaximalDiffusions`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticGeometry.DenseJets

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry.ChartCoefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- A coordinate component is smooth on the domain of the coordinates. -/
private lemma coord_contMDiffOn {d : ℕ} (z : LocalCoordinates I S d) (i : Fin d) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ z y i) z.source := by
  have hproj : ContDiff ℝ ∞ (fun v : Fin d → ℝ ↦ v i) :=
    contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i
  exact hproj.contMDiff.comp_contMDiffOn z.contMDiffOn

/-- Around a point of an open set in a locally compact space there are open sets `V ⊆ closure V ⊆ U`
with `closure U` compact and contained in the open set. -/
private lemma exists_open_pair [LocallyCompactSpace S] [T2Space S] {O : Set S} (hO : IsOpen O) {x : S}
    (hx : x ∈ O) :
    ∃ U V : Set S, x ∈ V ∧ IsOpen V ∧ closure V ⊆ U ∧ IsOpen U ∧
      IsCompact (closure U) ∧ closure U ⊆ O := by
  obtain ⟨K, hKnhds, hKO, hKcomp⟩ := local_compact_nhds (hO.mem_nhds hx)
  have hKclosed : IsClosed K := hKcomp.isClosed
  have hxint : x ∈ interior K := mem_interior_iff_mem_nhds.mpr hKnhds
  obtain ⟨C, hCnhds, hCU, hCcomp⟩ :=
    local_compact_nhds ((isOpen_interior (s := K)).mem_nhds hxint)
  refine ⟨interior K, interior C, mem_interior_iff_mem_nhds.mpr hCnhds, isOpen_interior,
    ?_, isOpen_interior, ?_, ?_⟩
  · calc
      closure (interior C) ⊆ closure C := closure_mono interior_subset
      _ = C := hCcomp.isClosed.closure_eq
      _ ⊆ interior K := hCU
  · exact hKcomp.of_isClosed_subset isClosed_closure (closure_minimal interior_subset hKclosed)
  · calc
      closure (interior K) ⊆ closure K := closure_mono interior_subset
      _ = K := hKclosed.closure_eq
      _ ⊆ O := hKO

/-- A smooth function on the manifold, multiplied in coordinates by a smooth plateau supported in
the coordinate target and extended by zero, is smooth with compact support on `ℝ^d`. -/
private lemma transport_contDiff_hasCompactSupport {d : ℕ} (z : LocalCoordinates I S d)
    {q : (Fin d → ℝ) → ℝ} (hq : ContDiff ℝ ∞ q) (hqsupp : tsupport q ⊆ z.toOpenPartialHomeomorph.target)
    (hqcomp : HasCompactSupport q) {f : S → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContDiff ℝ ∞ (z.toOpenPartialHomeomorph.target.indicator
        (fun ξ : Fin d → ℝ ↦ q ξ * f (z.toOpenPartialHomeomorph.symm ξ))) ∧
      HasCompactSupport (z.toOpenPartialHomeomorph.target.indicator
        (fun ξ : Fin d → ℝ ↦ q ξ * f (z.toOpenPartialHomeomorph.symm ξ))) := by
  classical
  let e := z.toOpenPartialHomeomorph
  let g : (Fin d → ℝ) → ℝ := e.target.indicator fun ξ ↦ q ξ * f (e.symm ξ)
  have hg_smooth : ContDiff ℝ ∞ g := by
    rw [← contMDiff_iff_contDiff]
    intro ξ
    by_cases hξ : ξ ∈ e.target
    · have hsymm : ContMDiffAt 𝓘(ℝ, Fin d → ℝ) I ∞ e.symm ξ :=
        z.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hξ)
      have hprod : ContMDiffAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℝ) ∞ (fun η ↦ q η * f (e.symm η)) ξ :=
        hq.contMDiff.contMDiffAt.mul (hf.contMDiffAt.comp ξ hsymm)
      refine hprod.congr_of_eventuallyEq ?_
      filter_upwards [e.open_target.mem_nhds hξ] with η hη
      simp [g, Set.indicator_of_mem hη]
    · have hq0 : q =ᶠ[𝓝 ξ] 0 :=
        (notMem_tsupport_iff_eventuallyEq).1 (fun h ↦ hξ (hqsupp h))
      have hg0 : g =ᶠ[𝓝 ξ] 0 := by
        filter_upwards [hq0] with η hη
        by_cases hηt : η ∈ e.target
        · simp [g, Set.indicator_of_mem hηt, hη]
        · simp [g, Set.indicator_of_notMem hηt]
      exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hg0
  have hg_comp : HasCompactSupport g := by
    refine HasCompactSupport.intro' hqcomp (isClosed_tsupport q) ?_
    intro ξ hξ
    have hq0 : q ξ = 0 := image_eq_zero_of_notMem_tsupport hξ
    by_cases hξt : ξ ∈ e.target
    · simp [g, Set.indicator_of_mem hξt, hq0]
    · simp [g, Set.indicator_of_notMem hξt]
  exact ⟨hg_smooth, hg_comp⟩

/-- The entry `c(dF^i ⊗ dF^j)` of a smooth tensor field is smooth. -/
private lemma tensor_entry_contMDiff [IsManifold I ∞ S] {d : ℕ} (c : ∀ x : S,
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hc : IsSmoothTensorField I c) (F : Fin d → C^∞⟮I, S; ℝ⟯) (i j : Fin d) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ c y (tensorForm I (fun z ↦ mvfderiv I (F i) z)
        (fun z ↦ mvfderiv I (F j) z) y)) := by
  obtain ⟨αi, hαi⟩ := exists_smoothOneForm_eq_mvfderiv (I := I) (S := S) (F i)
  obtain ⟨αj, hαj⟩ := exists_smoothOneForm_eq_mvfderiv (I := I) (S := S) (F j)
  obtain ⟨b, hb⟩ := Kallenberg.Internal.StochasticGeometry.exists_smoothBilinearForm_eq_tensorForm
    (I := I) (S := S) αi αj
  have hfun : (fun y ↦ c y (b y)) =
      fun y ↦ c y (tensorForm I (fun z ↦ mvfderiv I (F i) z)
        (fun z ↦ mvfderiv I (F j) z) y) := by
    funext y
    congr 1
    rw [(hb y).1]
    change (αi y).smulRight (αj y) =
      (mvfderiv I (F i) y).smulRight (mvfderiv I (F j) y)
    rw [hαi y, hαj y]
  rw [← hfun]
  exact hc b

/-- Nonnegative on positive semidefinite forms implies that `c` is unchanged when the two arguments
of a tensor product are swapped. -/
private lemma tensor_entry_symm {d : ℕ} (c : ∀ x : S,
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hn : ∀ x (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), (∀ u, 0 ≤ b u u) → 0 ≤ c x b)
    (F : Fin d → C^∞⟮I, S; ℝ⟯) (y : S) (i j : Fin d) :
    c y (tensorForm I (fun z ↦ mvfderiv I (F i) z) (fun z ↦ mvfderiv I (F j) z) y) =
      c y (tensorForm I (fun z ↦ mvfderiv I (F j) z) (fun z ↦ mvfderiv I (F i) z) y) := by
  let B₁ : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    tensorForm I (fun z ↦ mvfderiv I (F i) z) (fun z ↦ mvfderiv I (F j) z) y
  let B₂ : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    tensorForm I (fun z ↦ mvfderiv I (F j) z) (fun z ↦ mvfderiv I (F i) z) y
  let Δ : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := B₁ - B₂
  have hzero_diag : ∀ u : TangentSpace I y, Δ u u = 0 := by
    intro u
    simp only [Δ, B₁, B₂, tensorForm, sub_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, smul_eq_mul]
    ring
  have hdiag : ∀ u : TangentSpace I y, 0 ≤ Δ u u := by
    intro u
    simp [hzero_diag u]
  have hdiagneg : ∀ u : TangentSpace I y, 0 ≤ (-Δ) u u := by
    intro u
    change 0 ≤ -(Δ u u)
    simp [hzero_diag u]
  have hle1 : 0 ≤ c y Δ := hn y Δ hdiag
  have hle2 : 0 ≤ c y (-Δ) := hn y (-Δ) hdiagneg
  have hneg : c y (-Δ) = -c y Δ := map_neg (c y) Δ
  have hzero : c y Δ = 0 := by linarith
  have hsub : c y Δ = c y B₁ - c y B₂ := map_sub (c y) B₁ B₂
  linarith

/-- The quadratic form `v ↦ ∑_{i,j} v^i v^j c(dF^i ⊗ dF^j)` is nonnegative. -/
private lemma tensor_entry_quadratic_nonneg {d : ℕ} (c : ∀ x : S,
      (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hn : ∀ x (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), (∀ u, 0 ≤ b u u) → 0 ≤ c x b)
    (F : Fin d → C^∞⟮I, S; ℝ⟯) (y : S) (v : Fin d → ℝ) :
    0 ≤ ∑ i, ∑ j, v i * v j *
      c y (tensorForm I (fun z ↦ mvfderiv I (F i) z) (fun z ↦ mvfderiv I (F j) z) y) := by
  let lam : ∀ z : S, TangentSpace I z →L[ℝ] ℝ := fun z ↦ ∑ i, v i • mvfderiv I (F i) z
  let B : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ := tensorForm I lam lam y
  have hdiag : ∀ u : TangentSpace I y, 0 ≤ B u u := by
    intro u
    simp [B, tensorForm, mul_self_nonneg]
  have hcB : 0 ≤ c y B := hn y B hdiag
  have hlam (u : TangentSpace I y) :
      lam y u = ∑ i, v i * mvfderiv I (F i) y u := by
    simp only [lam, sum_apply, smul_apply, smul_eq_mul]
  have hBsum : B = ∑ i, ∑ j, (v i * v j) •
      tensorForm I (fun z ↦ mvfderiv I (F i) z) (fun z ↦ mvfderiv I (F j) z) y := by
    ext u w
    simp only [B, tensorForm, ContinuousLinearMap.smulRight_apply, sum_apply, smul_apply,
      smul_eq_mul]
    rw [hlam u, hlam w, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hBsum] at hcB
  have hmap : c y (∑ i, ∑ j, (v i * v j) •
      tensorForm I (fun z ↦ mvfderiv I (F i) z) (fun z ↦ mvfderiv I (F j) z) y) =
      ∑ i, ∑ j, v i * v j *
        c y (tensorForm I (fun z ↦ mvfderiv I (F i) z) (fun z ↦ mvfderiv I (F j) z) y) := by
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hmap] at hcB
  exact hcB

/-- Algebraic rearrangement in the expansion of the operator on a composite function. -/
private lemma op_combine {d : ℕ} (p c m : Fin d → ℝ) (q a : Fin d → Fin d → ℝ) :
    (1 / 2 : ℝ) * ((∑ i, p i * c i) + ∑ i, ∑ j, q i j * a i j) + ∑ i, p i * m i =
      (∑ i, p i * ((1 / 2 : ℝ) * c i + m i)) + 1 / 2 * ∑ i, ∑ j, q i j * a i j := by
  have h1 : (1 / 2 : ℝ) * (∑ i, p i * c i) = ∑ i, (1 / 2 : ℝ) * (p i * c i) :=
    Finset.mul_sum _ _ _
  have h2 : (∑ i, p i * ((1 / 2 : ℝ) * c i + m i)) =
      ∑ i, ((1 / 2 : ℝ) * (p i * c i) + p i * m i) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [mul_add, h1, h2, Finset.sum_add_distrib]
  ring

/-- The operator `f ↦ ½ c(∇f) + df(a)` applied to a smooth composite of smooth functions. -/
private lemma op_smoothComp_eq [IsManifold I ∞ S] {d : ℕ} (D : HessianConnection I S)
    (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (F : Fin d → C^∞⟮I, S; ℝ⟯) (y : S) (x₀ : Fin d → ℝ) (g : (Fin d → ℝ) → ℝ)
    (hg : ContDiff ℝ ∞ g) (hF : ∀ i, (F i : S → ℝ) y = x₀ i) :
    op D a c (smoothComp g hg F) y =
      (∑ i, partialDeriv i g x₀ *
          ((1 / 2 : ℝ) * c y (D.hessian (F i) y) + mvfderiv I (F i) y (a y))) +
        1 / 2 * ∑ i, ∑ j, partialDeriv i (partialDeriv j g) x₀ *
          c y (tensorForm I (fun w ↦ mvfderiv I (F i) w) (fun w ↦ mvfderiv I (F j) w) y) := by
  let h := smoothComp g hg F
  have hFzy : (fun k ↦ (F k : C^∞⟮I, S; ℝ⟯) y) = x₀ := funext hF
  have hhess : D.hessian h y =
      ∑ i, (partialDeriv i g x₀) • D.hessian (F i) y +
        ∑ i, ∑ j, (partialDeriv i (partialDeriv j g) x₀) •
          tensorForm I (fun w ↦ mvfderiv I (F i) w) (fun w ↦ mvfderiv I (F j) w) y := by
    change D.hessian (smoothComp g hg F) y = _
    ext u v
    rw [Kallenberg.HessianConnection.hessian_smoothComp D hg F y u v]
    simp only [sum_apply, smul_apply, smul_eq_mul, add_apply,
      ContinuousLinearMap.smulRight_apply, tensorForm, hFzy]
  have hche : c y (D.hessian h y) =
      (∑ i, partialDeriv i g x₀ * c y (D.hessian (F i) y)) +
        ∑ i, ∑ j, partialDeriv i (partialDeriv j g) x₀ *
          c y (tensorForm I (fun w ↦ mvfderiv I (F i) w) (fun w ↦ mvfderiv I (F j) w) y) := by
    rw [hhess]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
  have hmv : mvfderiv I h y (a y) =
      ∑ i, partialDeriv i g x₀ * mvfderiv I (F i) y (a y) := by
    change mvfderiv I (smoothComp g hg F : S → ℝ) y (a y) = _
    rw [Kallenberg.Internal.StochasticGeometry.mvfderiv_smoothComp hg F y (a y)]
    simp only [hFzy]
  change (1 / 2 : ℝ) * c y (D.hessian h y) + mvfderiv I h y (a y) = _
  rw [hche, hmv]
  exact op_combine (fun i ↦ partialDeriv i g x₀) (fun i ↦ c y (D.hessian (F i) y))
    (fun i ↦ mvfderiv I (F i) y (a y))
    (fun i j ↦ partialDeriv i (partialDeriv j g) x₀)
    (fun i j ↦ c y (tensorForm I (fun w ↦ mvfderiv I (F i) w)
      (fun w ↦ mvfderiv I (F j) w) y))

/-- Helper for [kallenberg2021], Corollary 35.18: locally, the operator `op D a c` is a
second-order coordinate operator with smooth compactly supported coefficients, the diffusion
matrix being positive semidefinite. -/
theorem chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
    (D : HessianConnection I S)
    (a : Cₛ^∞⟮I; E, (TangentSpace I : S → Type _)⟯)
    (c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (hc : IsSmoothTensorField I c)
    (hn : ∀ x (b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ), (∀ u, 0 ≤ b u u) → 0 ≤ c x b)
    (x : S) :
    ∃ (d : ℕ) (z : LocalCoordinates I S d) (U V : Set S)
      (A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b : (Fin d → ℝ) → Fin d → ℝ),
      x ∈ V ∧ IsOpen V ∧ closure V ⊆ U ∧ IsOpen U ∧ IsCompact (closure U) ∧
        closure U ⊆ z.source ∧ (∀ i j, ContDiff ℝ ∞ fun y ↦ A y i j) ∧
        HasCompactSupport A ∧ (∀ y, (A y).PosSemidef) ∧
        ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
        ∀ y ∈ closure U, ∀ (f : C^∞⟮I, S; ℝ⟯) (g : (Fin d → ℝ) → ℝ),
          ContDiff ℝ ∞ g → (∀ᶠ w in 𝓝 y, f w = g (z w)) →
            op D a c f y = secondOrderOperator (A (z y)) (b (z y)) g (z y) := by
  let chartCoefficientsLocallyCompact : LocallyCompactSpace S :=
    Manifold.locallyCompact_of_finiteDimensional I
  let d := Module.finrank ℝ E
  obtain ⟨z, hxz⟩ : ∃ z : LocalCoordinates I S d, x ∈ z.source :=
    (Kallenberg.exists_localCoordinates_mem_source (I := I) x).1
  obtain ⟨U, V, hxV, hVopen, hVU, hUopen, hUcomp, hUz⟩ :=
    exists_open_pair (S := S) z.toOpenPartialHomeomorph.open_source hxz
  have hcoord : ∀ i : Fin d, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y ↦ z y i) z.source :=
    fun i ↦ coord_contMDiffOn z i
  choose F hF using fun i : Fin d ↦
    SmoothCutoff.extend I hUcomp z.toOpenPartialHomeomorph.open_source hUz (hcoord i)
  let bS : Fin d → S → ℝ := fun i y ↦ op D a c (F i) y
  let AS : Fin d → Fin d → S → ℝ := fun i j y ↦
    c y (tensorForm I (fun z ↦ mvfderiv I (F i) z) (fun z ↦ mvfderiv I (F j) z) y)
  have hbS_smooth : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (bS i) :=
    fun i ↦ (CompactOperator.calculus D a c hc (F i)).1
  have hAS_smooth : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (AS i j) :=
    fun i j ↦ tensor_entry_contMDiff c hc F i j
  have hAS_symm : ∀ i j (y : S), AS i j y = AS j i y :=
    fun i j y ↦ tensor_entry_symm c hn F y i j
  have hAS_psd : ∀ y : S, (Matrix.of fun i j ↦ AS i j y).PosSemidef := by
    intro y
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · refine Matrix.IsHermitian.ext ?_
      intro i j
      simp only [Matrix.of_apply, star_trivial]
      exact (hAS_symm i j y).symm
    · intro v
      simp only [star_trivial]
      rw [Matrix.dot_mulVec_eq_sum_sum]
      have hsum : (∑ j, ∑ i, v i * (Matrix.of fun i j ↦ AS i j y) i j * v j) =
          ∑ i, ∑ j, v i * v j * AS i j y := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        simp only [Matrix.of_apply]
        ring
      rw [hsum]
      exact tensor_entry_quadratic_nonneg c hn F y v
  let Kz : Set (Fin d → ℝ) := z.toOpenPartialHomeomorph '' closure U
  have hKz_comp : IsCompact Kz :=
    hUcomp.image_of_continuousOn (z.toOpenPartialHomeomorph.continuousOn.mono hUz)
  have hKz_subset : Kz ⊆ z.toOpenPartialHomeomorph.target := by
    intro ξ hξ
    rcases hξ with ⟨y, hy, rfl⟩
    exact z.toOpenPartialHomeomorph.map_source (hUz hy)
  obtain ⟨q, hq_comp_bdl, hq_supp_bdl, hq_range_bdl, hq_one_bdl⟩ :=
    SmoothCutoff.cutoff (𝓘(ℝ, Fin d → ℝ)) hKz_comp z.toOpenPartialHomeomorph.open_target hKz_subset
  let qfun : (Fin d → ℝ) → ℝ := q
  have hq_smooth : ContDiff ℝ ∞ qfun := q.contMDiff.contDiff
  have hq_comp : HasCompactSupport qfun := hq_comp_bdl
  have hq_supp : tsupport qfun ⊆ z.toOpenPartialHomeomorph.target := hq_supp_bdl
  have hq_range : ∀ ξ, qfun ξ ∈ Set.Icc (0 : ℝ) 1 := hq_range_bdl
  have hq_one : ∀ᶠ ξ in 𝓝ˢ Kz, qfun ξ = 1 := hq_one_bdl
  let bcoord : (Fin d → ℝ) → Fin d → ℝ := fun ξ i ↦
    z.toOpenPartialHomeomorph.target.indicator
      (fun η ↦ qfun η * bS i (z.toOpenPartialHomeomorph.symm η)) ξ
  let Acoord : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun ξ ↦
    Matrix.of fun i j ↦
      z.toOpenPartialHomeomorph.target.indicator
        (fun η ↦ qfun η * AS i j (z.toOpenPartialHomeomorph.symm η)) ξ
  have hb_entry : ∀ i, ContDiff ℝ ∞ fun ξ ↦ bcoord ξ i := by
    intro i
    simpa [bcoord] using
      (transport_contDiff_hasCompactSupport z hq_smooth hq_supp hq_comp (hbS_smooth i)).1
  have hb_smooth : ContDiff ℝ ∞ bcoord := contDiff_pi.mpr hb_entry
  have hA_entry : ∀ i j, ContDiff ℝ ∞ fun ξ ↦ Acoord ξ i j := by
    intro i j
    simpa [Acoord] using
      (transport_contDiff_hasCompactSupport z hq_smooth hq_supp hq_comp (hAS_smooth i j)).1
  have hb_comp : HasCompactSupport bcoord := by
    refine HasCompactSupport.intro' hq_comp (isClosed_tsupport qfun) ?_
    intro ξ hξ
    have hq0 : qfun ξ = 0 := image_eq_zero_of_notMem_tsupport hξ
    funext i
    by_cases hξt : ξ ∈ z.toOpenPartialHomeomorph.target
    · simp [bcoord, Set.indicator_of_mem hξt, hq0]
    · simp [bcoord, Set.indicator_of_notMem hξt]
  have hA_comp : HasCompactSupport Acoord := by
    refine HasCompactSupport.intro' hq_comp (isClosed_tsupport qfun) ?_
    intro ξ hξ
    have hq0 : qfun ξ = 0 := image_eq_zero_of_notMem_tsupport hξ
    ext i j
    by_cases hξt : ξ ∈ z.toOpenPartialHomeomorph.target
    · simp [Acoord, Set.indicator_of_mem hξt, hq0]
    · simp [Acoord, Set.indicator_of_notMem hξt]
  have hA_psd : ∀ ξ, (Acoord ξ).PosSemidef := by
    intro ξ
    by_cases hξ : ξ ∈ z.toOpenPartialHomeomorph.target
    · have hqnonneg : 0 ≤ qfun ξ := (hq_range ξ).1
      have hAeq : Acoord ξ = qfun ξ •
          Matrix.of (fun i j ↦ AS i j (z.toOpenPartialHomeomorph.symm ξ)) := by
        ext i j
        simp [Acoord, Matrix.smul_apply, Set.indicator_of_mem hξ]
      rw [hAeq]
      exact Matrix.PosSemidef.smul (hAS_psd (z.toOpenPartialHomeomorph.symm ξ)) hqnonneg
    · have hAeq : Acoord ξ = 0 := by
        ext i j
        simp [Acoord, Set.indicator_of_notMem hξ]
      rw [hAeq]
      exact Matrix.PosSemidef.zero
  refine ⟨d, z, U, V, Acoord, bcoord, hxV, hVopen, hVU, hUopen, hUcomp, hUz,
    hA_entry, hA_comp, hA_psd, hb_smooth, hb_comp, ?_⟩
  intro y hyU f g hg hfg
  have hFzy (k : Fin d) : (F k : S → ℝ) y = z y k := by
    have hev : ∀ᶠ w in 𝓝 y, (F k : S → ℝ) w = z w k :=
      (nhds_le_nhdsSet hyU) (hF k)
    exact hev.self_of_nhds
  have hFgerm : ∀ᶠ w in 𝓝 y, (fun i ↦ (F i : S → ℝ) w) = z w := by
    filter_upwards [Filter.eventually_all.mpr fun i ↦ (nhds_le_nhdsSet hyU) (hF i)] with w hw
    exact funext hw
  have hfgF : (f : S → ℝ) =ᶠ[𝓝 y] (smoothComp g hg F : S → ℝ) := by
    filter_upwards [hfg, hFgerm] with w hfw hFw
    rw [hfw]
    change g (z w) = g (fun i ↦ (F i : S → ℝ) w)
    rw [hFw]
  have hloc := (CompactOperator.calculus D a c hc f).2.2 (smoothComp g hg F) y hfgF
  have hhop := op_smoothComp_eq D a c F y (z y) g hg hFzy
  have hzy_target : z y ∈ z.toOpenPartialHomeomorph.target :=
    z.toOpenPartialHomeomorph.map_source (hUz hyU)
  have hsymm_y : z.toOpenPartialHomeomorph.symm (z y) = y :=
    z.toOpenPartialHomeomorph.left_inv (hUz hyU)
  have hqzy : qfun (z y) = 1 := by
    have hmem : z y ∈ Kz := Set.mem_image_of_mem z.toOpenPartialHomeomorph hyU
    have hev : ∀ᶠ ξ in 𝓝 (z y), qfun ξ = 1 :=
      (nhds_le_nhdsSet hmem) hq_one
    exact hev.self_of_nhds
  have hbzy (i : Fin d) : bcoord (z y) i = bS i y := by
    simp [bcoord, Set.indicator_of_mem hzy_target, hqzy, hsymm_y]
  have hAzy (i j : Fin d) : Acoord (z y) i j = AS i j y := by
    simp [Acoord, Set.indicator_of_mem hzy_target, hqzy, hsymm_y]
  rw [hloc, hhop, secondOrderOperator]
  simp only [hbzy, hAzy]
  have h1 : (∑ i, partialDeriv i g (z y) *
        ((1 / 2 : ℝ) * c y (D.hessian (F i) y) + mvfderiv I (F i) y (a y))) =
      ∑ i, bS i y * partialDeriv i g (z y) := by
    apply Finset.sum_congr rfl
    intro i _
    change partialDeriv i g (z y) * bS i y = bS i y * partialDeriv i g (z y)
    ring
  have h2 : (∑ i, ∑ j, partialDeriv i (partialDeriv j g) (z y) * AS i j y) =
      ∑ i, ∑ j, AS i j y * partialDeriv i (partialDeriv j g) (z y) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [h1, h2]
  exact add_comm _ _

end Kallenberg.Internal.StochasticGeometry.ChartCoefficients
