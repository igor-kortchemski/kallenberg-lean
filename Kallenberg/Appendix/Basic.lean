/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.ClusterPt
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Convex.StoneSeparation
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.LinearPMap

/-! # Functional analysis and standard Borel spaces

[kallenberg2021], A1.1, A3.1, A3.6, A4.1, A4.10.

Auxiliary results from the appendices of the book, mostly derived from Mathlib. -/

public section

open Filter Set Function Topology
open scoped Topology NNReal ENNReal

namespace Kallenberg

/-- [kallenberg2021], Theorem A1.1. Borel spaces are `StandardBorelSpace`s; Kuratowski's inverse
theorem follows by turning the measurable injection into a measurable embedding. -/
theorem measurable_inverse_of_bijective_standardBorel {S T : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] [MeasurableSpace T] [StandardBorelSpace T]
    (f : S → T) (hfm : Measurable f) (hf : Bijective f) :
    Measurable (Equiv.ofBijective f hf).symm := by
  have hfe : MeasurableEmbedding f := hfm.measurableEmbedding hf.injective
  intro s hs
  have h := hfe.measurableSet_image.mpr hs
  convert h using 1
  ext x
  constructor
  · intro hx
    exact ⟨(Equiv.ofBijective f hf).symm x, hx, (Equiv.ofBijective f hf).apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    simpa using hy

/-- [kallenberg2021], Lemma A3.1.  The book's convex functional is a sublinear
map and a functional on a subspace is represented by a `LinearPMap` with that domain. -/
theorem hahn_banach_sublinear {X : Type*} [AddCommGroup X] [Module ℝ X]
    (Y : Submodule ℝ X) (p : X → ℝ) (f : Y →ₗ[ℝ] ℝ)
    (hp_pos : ∀ c : ℝ, 0 < c → ∀ x, p (c • x) = c * p x)
    (hp_add : ∀ x y, p (x + y) ≤ p x + p y) (hf : ∀ y, f y ≤ p y) :
    ∃ g : X →ₗ[ℝ] ℝ, (∀ y : Y, g (y : X) = f y) ∧ ∀ x, g x ≤ p x := by
  let fp : X →ₗ.[ℝ] ℝ := ⟨Y, f⟩
  obtain ⟨g, hg, hgp⟩ := exists_extension_of_le_sublinear fp p hp_pos hp_add (by simpa [fp] using hf)
  exact ⟨g, by simpa [fp] using hg, hgp⟩

/-- [kallenberg2021], Lemma A3.6, real case. Part (i) is an equivalence between
continuity and linearity of a functional and its inner-product representation; part (ii) gives
uniqueness of the representing vector and identifies its norm with the operator norm. -/
theorem riesz_representation_real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H → ℝ) :
    (∃ F : StrongDual ℝ H, (F : H → ℝ) = f) ↔
      ∃! y : H, (∀ x, f x = inner ℝ y x) ∧
        ∀ F : StrongDual ℝ H, (F : H → ℝ) = f → ‖F‖ = ‖y‖ := by
  constructor
  · rintro ⟨F, rfl⟩
    let y := (InnerProductSpace.toDual ℝ H).symm F
    have hF : ∀ x, F x = inner ℝ y x := by
      intro x
      exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (x := x) (y := F)).symm
    refine ⟨y, ⟨hF, ?_⟩, ?_⟩
    · intro G hG
      have hGF : G = F := ContinuousLinearMap.ext (congrFun hG)
      subst G
      exact ((InnerProductSpace.toDual ℝ H).symm.norm_map F).symm
    · intro z hz
      apply (InnerProductSpace.toDualMap ℝ H).injective
      apply ContinuousLinearMap.ext
      intro x
      change inner ℝ z x = inner ℝ y x
      exact (hz.1 x).symm.trans (hF x)
  · rintro ⟨y, ⟨hy, _⟩, _⟩
    refine ⟨InnerProductSpace.toDualMap ℝ H y, ?_⟩
    funext x
    change inner ℝ y x = f x
    exact (hy x).symm

/-- [kallenberg2021], Theorem A4.1, bound form.  Finite suprema are expressed
by uniform bounds, avoiding the accidental `sSup ∅ = 0` convention for real-valued suprema. -/
theorem banach_steinhaus_bound_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : Set (X →L[ℝ] Y)) :
    (∀ x, ∃ C, ∀ A ∈ T, ‖A x‖ ≤ C) ↔ ∃ C, ∀ A ∈ T, ‖A‖ ≤ C := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := banach_steinhaus (g := fun A : T => (A : X →L[ℝ] Y))
      (fun x => by
        obtain ⟨C, hC⟩ := h x
        exact ⟨C, fun A => hC A A.property⟩)
    exact ⟨C, fun A hA => hC ⟨A, hA⟩⟩
  · rintro ⟨C, hC⟩ x
    exact ⟨C * ‖x‖, fun A hA => (A.le_of_opNorm_le (hC A hA) x)⟩

/-- [kallenberg2021], Theorem A4.10, for the Koopman operator on real `L²`.
For a bi-measurable measure-preserving bijection, composition is a unitary operator, packaged
here by `Unitary.linearIsometryEquiv`; its Birkhoff averages converge to the orthogonal
projection onto the fixed-point subspace. -/
theorem koopman_unitary_and_mean_ergodic {α : Type*} [MeasurableSpace α]
    (μ : MeasureTheory.Measure α) (T : α ≃ᵐ α)
    (hT : MeasureTheory.MeasurePreserving T μ μ)
    (hTinv : MeasureTheory.MeasurePreserving T.symm μ μ) :
    ∃ u : unitary (MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ),
      (∀ f, (u : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ) f =
        MeasureTheory.Lp.compMeasurePreserving T hT f) ∧
      ∀ f, Tendsto (birkhoffAverage ℝ
        (u : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ) id · f) atTop
        (𝓝 (((u : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ).eqLocus
          (1 : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ)).orthogonalProjectionOnto f)) := by
  let U : MeasureTheory.Lp ℝ 2 μ →ₗᵢ[ℝ] MeasureTheory.Lp ℝ 2 μ :=
    MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ T hT
  have hsurj : Function.Surjective U := by
    intro f
    refine ⟨MeasureTheory.Lp.compMeasurePreserving T.symm hTinv f, ?_⟩
    change MeasureTheory.Lp.compMeasurePreserving T hT
      (MeasureTheory.Lp.compMeasurePreserving T.symm hTinv f) = f
    have heq := MeasureTheory.Lp.compMeasurePreserving_comp_apply
      (E := ℝ) f hTinv hT
    have hid : (T.symm : α → α) ∘ T = id := by
      funext x
      exact T.symm_apply_apply x
    simpa only [hid, MeasureTheory.Lp.compMeasurePreserving_id_apply] using heq.symm
  let e : MeasureTheory.Lp ℝ 2 μ ≃ₗᵢ[ℝ] MeasureTheory.Lp ℝ 2 μ :=
    LinearIsometryEquiv.ofSurjective U hsurj
  let u : unitary (MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ) :=
    Unitary.linearIsometryEquiv.symm e
  have hu : ∀ f, (u : MeasureTheory.Lp ℝ 2 μ →L[ℝ] MeasureTheory.Lp ℝ 2 μ) f =
      MeasureTheory.Lp.compMeasurePreserving T hT f := fun _ => rfl
  refine ⟨u, hu, fun f => ?_⟩
  apply ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [Unitary.norm_map, one_mul]

end Kallenberg
