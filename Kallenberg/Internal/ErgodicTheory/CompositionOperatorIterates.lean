/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsOperators

/-! # Auxiliary results: composition with a measure-preserving map

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.Compositions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S} {θ : S → S}

/-- The operator given by composition with a measure-preserving map is a positive contraction on
`L¹`. -/
theorem isPositiveLpContraction_compMeasurePreserving_one (hθ : MeasurePreserving θ μ μ) :
    IsPositiveLpContraction (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 1) ℝ θ hθ).toContinuousLinearMap where
  nonneg f hf := by
    rw [← Lp.coeFn_nonneg] at hf ⊢
    filter_upwards [Lp.coeFn_compMeasurePreserving f hθ,
      hθ.quasiMeasurePreserving.ae hf] with s hs hfs
    exact hfs.trans_eq hs.symm
  norm_le f :=
    (Lp.norm_compMeasurePreserving (E := ℝ) (p := 1) f hθ).le

/-- Iterating the composition operator with a measure-preserving map evaluates at the corresponding
iterate of the map, almost everywhere for all iterates together. -/
theorem ae_iterate_compMeasurePreserving_eq (hθ : MeasurePreserving θ μ μ) {f : S → ℝ}
    (hf : Integrable f μ) :
    ∀ᵐ s ∂μ, ∀ k : ℕ,
      (((Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 1) ℝ θ hθ).toContinuousLinearMap)^[k]
        (hf.toL1 f) : Lp ℝ 1 μ) s = f (θ^[k] s) := by
  rw [ae_all_iff]
  intro k
  have hiter : ∀ g : Lp ℝ 1 μ,
      ((Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 1) ℝ θ hθ).toContinuousLinearMap)^[k] g
        = (Lp.compMeasurePreserving (E := ℝ) (p := 1) θ hθ)^[k] g := by
    induction k with
    | zero => intro g; rfl
    | succ k ih =>
      intro g
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rw [ih]
      rfl
  filter_upwards [Lp.coeFn_compMeasurePreserving (E := ℝ) (p := 1) (hf.toL1 f) (hθ.iterate k),
    (hθ.iterate k).quasiMeasurePreserving.ae_eq_comp (δ := ℝ) hf.coeFn_toL1] with s hs hfs
  rw [hiter, Lp.compMeasurePreserving_iterate (E := ℝ) (p := 1) hθ k]
  exact hs.trans hfs

/-- For the composition with a map `θ` that preserves `μ`, the sums `S_n f` are almost everywhere
the usual sums of the iterates of `θ`. -/
theorem ae_birkhoffSum_compMeasurePreserving_eq (hθ : MeasurePreserving θ μ μ) {f : S → ℝ}
    (hf : Integrable f μ) :
    ∀ᵐ s ∂μ, ∀ n : ℕ,
      (birkhoffSum (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 1) ℝ θ hθ).toContinuousLinearMap id n
        (hf.toL1 f) : Lp ℝ 1 μ) s = birkhoffSum θ f n s := by
  rw [ae_all_iff]
  intro n
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n)
      (fun k => (((Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 1) ℝ θ hθ).toContinuousLinearMap)^[k]
        (hf.toL1 f) : Lp ℝ 1 μ)),
    ae_iterate_compMeasurePreserving_eq hθ hf] with s hsum hiter
  rw [birkhoffSum, birkhoffSum]
  simp only [id_eq]
  rw [hsum]
  exact Finset.sum_congr rfl fun k _ => hiter k

end Kallenberg.Internal.ErgodicTheory
