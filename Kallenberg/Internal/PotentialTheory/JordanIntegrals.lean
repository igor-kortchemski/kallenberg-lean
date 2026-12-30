/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium

import Kallenberg.Internal.PotentialTheory.GreenOccupationDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Auxiliary results: Finite Jordan integrals

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.Condenser`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-- For finite extended nonnegative reals `a` and `b`, `a = 1 + b` is equivalent to
`a.toReal - b.toReal = 1`. -/
private lemma ennreal_eq_one_add_iff_toReal_sub_eq_one {a b : ℝ≥0∞}
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    a = 1 + b ↔ a.toReal - b.toReal = 1 := by
  have hb' : (1 + b) ≠ ⊤ := by simp [hb]
  have h1 : (1 : ℝ≥0∞) ≠ ⊤ := by simp
  constructor
  · intro h
    rw [h, ENNReal.toReal_add h1 hb]
    simp
  · intro h
    apply (ENNReal.toReal_eq_toReal_iff' ha hb').mp
    rw [ENNReal.toReal_add h1 hb, ENNReal.toReal_one]
    linarith

/-- If the Green potential of the total variation of a signed measure is finite at `x`, then
the Green potentials of both Jordan parts are finite at `x`. -/
private lemma greenPotential_jordan_parts_lt_top {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {ν : SignedMeasure (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)}
    (h : greenPotential Q D ν.totalVariation x < ⊤) :
    greenPotential Q D ν.toJordanDecomposition.posPart x < ⊤ ∧
      greenPotential Q D ν.toJordanDecomposition.negPart x < ⊤ := by
  have hsum : greenPotential Q D ν.totalVariation x =
      greenPotential Q D ν.toJordanDecomposition.posPart x +
        greenPotential Q D ν.toJordanDecomposition.negPart x := by
    simp [greenPotential, SignedMeasure.totalVariation]
  rw [hsum] at h
  exact ENNReal.add_lt_top.mp h

/-- For fixed `x` where the Green potentials of two measures are finite, equality of the two
potentials is equivalent to vanishing of the difference of the real integrals against the Green
function, and equality to `1` plus the second potential is equivalent to that difference being
`1`. -/
private lemma greenPotential_eq_iff_integrals {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D)
    {μp μn : Measure (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)}
    (hp : greenPotential Q D μp x < ⊤) (hn : greenPotential Q D μn x < ⊤) :
    (greenPotential Q D μp x = greenPotential Q D μn x ↔
      ∫ y, (greenFunction Q D x y).toReal ∂μp -
        ∫ y, (greenFunction Q D x y).toReal ∂μn = 0) ∧
    (greenPotential Q D μp x = 1 + greenPotential Q D μn x ↔
      ∫ y, (greenFunction Q D x y).toReal ∂μp -
        ∫ y, (greenFunction Q D x y).toReal ∂μn = 1) := by
  have hgy : Measurable fun y : EuclideanSpace ℝ (Fin d) => greenFunction Q D x y :=
    (measurable_greenFunction hQ hD).comp (measurable_const.prodMk measurable_id)
  have hintp : ∫ y, (greenFunction Q D x y).toReal ∂μp = (greenPotential Q D μp x).toReal :=
    integral_toReal hgy.aemeasurable (ae_lt_top hgy hp.ne)
  have hintn : ∫ y, (greenFunction Q D x y).toReal ∂μn = (greenPotential Q D μn x).toReal :=
    integral_toReal hgy.aemeasurable (ae_lt_top hgy hn.ne)
  constructor
  · rw [hintp, hintn, sub_eq_zero]
    exact (ENNReal.toReal_eq_toReal_iff' hp.ne hn.ne).symm
  · rw [hintp, hintn]
    exact ennreal_eq_one_add_iff_toReal_sub_eq_one hp.ne hn.ne

/-- Check of `IsCondenserMeasure`: the two equations say that the Green potential of `ν`, a
difference of two finite integrals, is `0` on `B` and `1` on `K`. -/
theorem isCondenserMeasure_iff_integral {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    (hQ : IsBrownianFamily Q) (hD : IsOpen D) {B K : Set (EuclideanSpace ℝ (Fin d))}
    {ν : SignedMeasure (EuclideanSpace ℝ (Fin d))} :
    IsCondenserMeasure Q D B K ν ↔
      ν.totalVariation (B ∪ K)ᶜ = 0 ∧ (∀ x ∈ B ∪ K, greenPotential Q D ν.totalVariation x < ⊤) ∧
        (∀ x ∈ B, ∫ y, (greenFunction Q D x y).toReal ∂ν.toJordanDecomposition.posPart -
          ∫ y, (greenFunction Q D x y).toReal ∂ν.toJordanDecomposition.negPart = 0) ∧
        ∀ x ∈ K, ∫ y, (greenFunction Q D x y).toReal ∂ν.toJordanDecomposition.posPart -
          ∫ y, (greenFunction Q D x y).toReal ∂ν.toJordanDecomposition.negPart = 1 := by
  constructor
  · intro h
    refine ⟨h.totalVariation_compl, h.greenPotential_lt_top, ?_, ?_⟩
    · intro x hx
      have hparts := greenPotential_jordan_parts_lt_top
        (h.greenPotential_lt_top x (Or.inl hx))
      exact ((greenPotential_eq_iff_integrals hQ hD hparts.1 hparts.2).1).mp (h.eq_zero x hx)
    · intro x hx
      have hparts := greenPotential_jordan_parts_lt_top
        (h.greenPotential_lt_top x (Or.inr hx))
      exact ((greenPotential_eq_iff_integrals hQ hD hparts.1 hparts.2).2).mp (h.eq_one x hx)
  · rintro ⟨hcompl, hfin, hzero, hone⟩
    refine ⟨hcompl, hfin, ?_, ?_⟩
    · intro x hx
      have hparts := greenPotential_jordan_parts_lt_top (hfin x (Or.inl hx))
      exact ((greenPotential_eq_iff_integrals hQ hD hparts.1 hparts.2).1).mpr (hzero x hx)
    · intro x hx
      have hparts := greenPotential_jordan_parts_lt_top (hfin x (Or.inr hx))
      exact ((greenPotential_eq_iff_integrals hQ hD hparts.1 hparts.2).2).mpr (hone x hx)

end Kallenberg.Internal.PotentialTheory
