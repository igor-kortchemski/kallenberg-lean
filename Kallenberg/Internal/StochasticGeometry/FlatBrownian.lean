/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.FlatIsotropy
import Kallenberg.Internal.BrownianCalculus.BrownianPaths
import Kallenberg.Internal.BrownianCalculus.Covariation
import Kallenberg.BrownianCalculus.TimeChange

/-! # Auxiliary results: Centering and Lévy characterization

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ProjectionChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

namespace Kallenberg.Internal.StochasticGeometry

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Subtracting the initial value from an isotropic continuous local martingale in `ℝ^d` preserves
isotropy and the rate process. -/
theorem FlatBrownian.isIsotropicWithRate_sub_initial (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {C : ℝ≥0 → Ω → ℝ} (hM : IsIsotropicWithRate 𝓕 P M C) :
    IsIsotropicWithRate 𝓕 P (fun t ω ↦ M t ω - M 0 ω) C := by
  have hc := (Kallenberg.isContinuousLocalMartingale_euclidean_iff h𝓕).1 hM.isContinuousLocalMartingale
  refine ⟨(Kallenberg.isContinuousLocalMartingale_euclidean_iff h𝓕).2 fun i ↦ IsContinuousLocalMartingale.sub_initial (hc i), fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · exact (isCovariation_sub_initial_iff h𝓕 (hc i) (hc i)).2.1 (hM.isCovariation_self i)
  · exact (isCovariation_sub_initial_iff h𝓕 (hc i) (hc j)).2.1 (hM.isCovariation_of_ne i j hij)

/-- Adding a random vector measurable for `𝓕 0` to an isotropic continuous local martingale in `ℝ^d`
preserves isotropy and the rate process. The vector need not be integrable. -/
theorem FlatBrownian.isIsotropicWithRate_add_initial (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {C : ℝ≥0 → Ω → ℝ} (hM : IsIsotropicWithRate 𝓕 P M C) {ξ : Ω → EuclideanSpace ℝ (Fin d)} (hξ : Measurable[𝓕 0] ξ) :
    IsIsotropicWithRate 𝓕 P (fun t ω ↦ M t ω + ξ ω) C := by
  have hc := (Kallenberg.isContinuousLocalMartingale_euclidean_iff h𝓕).1 hM.isContinuousLocalMartingale
  have hξi (i : Fin d) : Measurable[𝓕 0] fun ω ↦ ξ ω i :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.measurable.comp hξ
  refine ⟨(Kallenberg.isContinuousLocalMartingale_euclidean_iff h𝓕).2 fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · exact IsContinuousLocalMartingale.add h𝓕 (hc i) (isCovariation_const (P := P) (𝓕 := 𝓕) (hξi i)).1
  · exact Kallenberg.Internal.BrownianCalculus.isCovariation_add_initial h𝓕 (hc i) (hc i) (hM.isCovariation_self i) (hξi i) (hξi i)
  · exact Kallenberg.Internal.BrownianCalculus.isCovariation_add_initial h𝓕 (hc i) (hc j) (hM.isCovariation_of_ne i j hij) (hξi i) (hξi j)

/-- A Brownian motion in the flat manifold `ℝ^d` is an isotropic continuous local martingale with
rate `t`. -/
theorem FlatBrownian.isIsotropicWithRate_of_isManifoldBrownianMotion (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsManifoldBrownianMotion (euclideanMetric (EuclideanSpace ℝ (Fin d))) (flatConnection (EuclideanSpace ℝ (Fin d))) 𝓕 P B) :
    IsIsotropicWithRate 𝓕 P B fun t _ ↦ (t : ℝ) := by
  obtain ⟨C, hC⟩ := (isIsotropicMartingale_euclideanMetric_iff h𝓕).1 hB.isIsotropicMartingale
  have hind := (((exists_isManifoldCovariation_and_unique h𝓕 hB.isManifoldCovariation.isManifoldSemimartingale
    (euclideanMetric (EuclideanSpace ℝ (Fin d))).toSmoothBilinearForm).2 _ _ hB.isManifoldCovariation).1
      (FlatIsotropy.isManifoldCovariation_euclideanMetric h𝓕 hC)).2
  refine ⟨hC.isContinuousLocalMartingale, fun i ↦ ?_, hC.isCovariation_of_ne⟩
  refine IsCovariation.congr h𝓕 (hC.isCovariation_self i) (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl) ?_
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fin.pos i).ne'
  filter_upwards [hind] with ω hω t
  have h := hω t
  rw [finrank_euclideanSpace_fin] at h
  exact mul_left_cancel₀ hd h

/-- An isotropic continuous local martingale in `ℝ^d` with rate `t` is a Brownian motion in the flat
manifold `ℝ^d`. -/
theorem FlatBrownian.isManifoldBrownianMotion_of_isIsotropicWithRate (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsIsotropicWithRate 𝓕 P B fun t _ ↦ (t : ℝ)) :
    IsManifoldBrownianMotion (euclideanMetric (EuclideanSpace ℝ (Fin d))) (flatConnection (EuclideanSpace ℝ (Fin d))) 𝓕 P B := by
  refine ⟨(isIsotropicMartingale_euclideanMetric_iff h𝓕).2 ⟨_, hB⟩, ?_⟩
  rw [finrank_euclideanSpace_fin]
  exact FlatIsotropy.isManifoldCovariation_euclideanMetric h𝓕 hB

/-- An isotropic continuous local martingale in `ℝ^d` with rate `t` that starts at `0` is an
`𝓕`-Brownian motion. -/
theorem FlatBrownian.isFiltrationBrownianVec_of_isIsotropicWithRate (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsIsotropicWithRate 𝓕 P B fun t _ ↦ (t : ℝ)) (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    IsFiltrationBrownianVec 𝓕 P B := by
  refine (Kallenberg.isFiltrationBrownianVec_iff_isCovariation h𝓕 hB.isContinuousLocalMartingale.continuous h0).2
    ⟨hB.isContinuousLocalMartingale.toIsLocalMartingale, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij
    simpa using hB.isCovariation_self i
  · simpa [hij] using hB.isCovariation_of_ne i j hij

/-- Check of `IsManifoldBrownianMotion` in the flat case: in `ℝ^d` these are the Brownian motions of
Chapter 19, with any initial value measurable for `𝓕 0`. -/
theorem isManifoldBrownianMotion_euclideanMetric_iff (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsManifoldBrownianMotion (euclideanMetric (EuclideanSpace ℝ (Fin d))) (flatConnection (EuclideanSpace ℝ (Fin d))) 𝓕 P B ↔
      Measurable[𝓕 0] (B 0) ∧ IsFiltrationBrownianVec 𝓕 P fun t ω ↦ B t ω - B 0 ω := by
  constructor
  · intro h
    have hB := FlatBrownian.isIsotropicWithRate_of_isManifoldBrownianMotion h𝓕 h
    exact ⟨(hB.isContinuousLocalMartingale.stronglyAdapted 0).measurable,
      FlatBrownian.isFiltrationBrownianVec_of_isIsotropicWithRate h𝓕 (FlatBrownian.isIsotropicWithRate_sub_initial h𝓕 hB)
        (.of_forall fun ω ↦ sub_self (B 0 ω))⟩
  · rintro ⟨h0, hB⟩
    have h := FlatBrownian.isIsotropicWithRate_add_initial h𝓕 ((Kallenberg.isIsotropicWithRate_brownian h𝓕).1 d _ hB) h0
    simp only [sub_add_cancel] at h
    exact FlatBrownian.isManifoldBrownianMotion_of_isIsotropicWithRate h𝓕 h

end Kallenberg.Internal.StochasticGeometry
