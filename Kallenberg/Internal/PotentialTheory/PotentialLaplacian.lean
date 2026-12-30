/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

/-! # Continuity of the Laplacian

The Laplacian of a function of class `C²` is continuous, on an open set and on the whole space, and
it vanishes at the points of a set near which the function is harmonic. Mathlib has neither
statement. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- The Laplacian of a `C²` function on an open set is continuous there. -/
lemma continuousOn_laplacian_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {D : Set E} (hD : IsOpen D) {u : E → ℝ}
    (hu : ContDiffOn ℝ 2 u D) :
    ContinuousOn (Laplacian.laplacian u) D := by
  let v := stdOrthonormalBasis ℝ E
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u v]
  refine continuousOn_finsetSum Finset.univ (fun i _ ↦ ?_)
  have hiter : ContinuousOn (iteratedFDeriv ℝ 2 u) D :=
    ContinuousOn.continuousOn_iteratedFDeriv hu hD (by norm_num)
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ ![v i, v i]
  exact ev.continuous.comp_continuousOn hiter

/-- The Laplacian of a function of class `C²` on the whole space is continuous. -/
lemma continuous_laplacian_of_contDiff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {u : E → ℝ} (hu : ContDiff ℝ 2 u) :
    Continuous (Laplacian.laplacian u) :=
  continuousOn_univ.1 (continuousOn_laplacian_of_contDiffOn isOpen_univ hu.contDiffOn)

/-- The Laplacian of a function harmonic near each point of `D` vanishes on `D`. -/
lemma laplacian_eq_zero_of_harmonicOnNhd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Set E} {u : E → ℝ} (hu : InnerProductSpace.HarmonicOnNhd u D) :
    ∀ x ∈ D, Laplacian.laplacian u x = 0 :=
  fun x hx ↦ (hu x hx).2.eq_of_nhds

end Kallenberg.Internal.PotentialTheory
