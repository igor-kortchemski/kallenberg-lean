/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.CoordinateMartingales
public import Kallenberg.Internal.StochasticGeometry.ChartBracket
public import Kallenberg.Internal.StochasticGeometry.CoordinateFrame
public import Kallenberg.Internal.StochasticGeometry.EuclideanTests
public import Kallenberg.Internal.StochasticGeometry.FormRules
public import Kallenberg.Internal.StochasticGeometry.FrameComponents

/-! # Auxiliary results: Flat bracket and integral formulas

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ProcessChecks`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Helpers

/-- The component of a smooth one-form along the coordinate frame of the Cartesian chart is smooth.
-/
private lemma one_component_cartesian {d : ℕ} (α : SmoothOneForm 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ)) (i : Fin d) :
    ContMDiff 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : Fin d → ℝ ↦ α x (Pi.single i (1 : ℝ))) := by
  have h1 : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, ℝ) ∞
      (fun x : Fin d → ℝ ↦ α x ((LocalCoordinates.cartesian d).coordVector i x)) Set.univ := by
    simpa only [LocalCoordinates.source_cartesian] using
      FrameComponents.one_component (LocalCoordinates.cartesian d) α i
  rw [contMDiffOn_univ] at h1
  have h2 : (fun x : Fin d → ℝ ↦ α x ((LocalCoordinates.cartesian d).coordVector i x)) =
      (fun x : Fin d → ℝ ↦ α x (Pi.single i (1 : ℝ))) := by
    funext x
    rw [(cartesian_coordVector_and_coordDeriv i x).2.1]
  rwa [h2] at h1

end Helpers

section Covariation

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Check of `IsManifoldCovariation` in the flat case: in `ℝ^d`,
`b[X] = ∑_{i, j} b_{ij}(X) · [X^i, X^j]`, with the covariations of Chapter 18. -/
theorem isManifoldCovariation_iff_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : IsVectorContinuousSemimartingale 𝓕 P X) {C : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (C i j))
    (b : SmoothBilinearForm 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ)) (V : ℝ≥0 → Ω → ℝ) :
    IsManifoldCovariation 𝓘(ℝ, Fin d → ℝ) 𝓕 P X b V ↔ Adapted 𝓕 V ∧ Indistinguishable P V fun t ω ↦
      ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ b (X s ω) (Pi.single i (1 : ℝ) : Fin d → ℝ) (Pi.single j (1 : ℝ) : Fin d → ℝ)) (C i j) t ω := by
  have hXm : IsManifoldSemimartingale 𝓘(ℝ, Fin d → ℝ) 𝓕 P X :=
    (isManifoldSemimartingale_iff_isVectorContinuousSemimartingale h𝓕).mpr hX
  have hXz : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ (LocalCoordinates.cartesian d).source :=
    ae_of_all P fun ω t ↦ by simp
  have hC' : ∀ i j, IsSemimartingaleCovariation 𝓕 P
      (fun t ω ↦ (LocalCoordinates.cartesian d) (X t ω) i)
      (fun t ω ↦ (LocalCoordinates.cartesian d) (X t ω) j) (C i j) := by
    intro i j
    exact hC i j
  have hsum : (fun t ω ↦ ∑ i, ∑ j, finiteVariationIntegral
        (fun s ω ↦ b (X s ω) ((LocalCoordinates.cartesian d).coordVector i (X s ω))
          ((LocalCoordinates.cartesian d).coordVector j (X s ω))) (C i j) t ω) =
      (fun t ω ↦ ∑ i, ∑ j, finiteVariationIntegral
        (fun s ω ↦ b (X s ω) (Pi.single i (1 : ℝ) : Fin d → ℝ) (Pi.single j (1 : ℝ) : Fin d → ℝ)) (C i j) t ω) := by
    funext t ω
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hf : (fun s ω ↦ b (X s ω) ((LocalCoordinates.cartesian d).coordVector i (X s ω))
          ((LocalCoordinates.cartesian d).coordVector j (X s ω))) =
        (fun s ω ↦ b (X s ω) (Pi.single i (1 : ℝ) : Fin d → ℝ) (Pi.single j (1 : ℝ) : Fin d → ℝ)) := by
      funext s ω
      rw [(cartesian_coordVector_and_coordDeriv i (X s ω)).2.1,
        (cartesian_coordVector_and_coordDeriv j (X s ω)).2.1]
    rw [hf]
  obtain ⟨-, hiff⟩ := isManifoldCovariation_iff_of_mem_source h𝓕 (LocalCoordinates.cartesian d) hXm hXz
  rw [hiff C hC' b V, hsum]

end Covariation

section FormIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Check of `IsManifoldStratonovichIntegral` in the flat case: in `ℝ^d`,
`⟨α, X⟩ = ∑_i ∫ α_i(X) ∘ dX^i`. -/
theorem isManifoldStratonovichIntegral_iff_indistinguishable (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : IsVectorContinuousSemimartingale 𝓕 P X) (α : SmoothOneForm 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ)) {J : Fin d → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ i, IsStratonovichIntegral 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ α (X t ω) (Pi.single i (1 : ℝ) : Fin d → ℝ)) (J i))
    (Z : ℝ≥0 → Ω → ℝ) :
    IsManifoldStratonovichIntegral 𝓘(ℝ, Fin d → ℝ) 𝓕 P X α Z ↔ Adapted 𝓕 Z ∧ Indistinguishable P Z fun t ω ↦ ∑ i, J i t ω := by
  have hXm : IsManifoldSemimartingale 𝓘(ℝ, Fin d → ℝ) 𝓕 P X :=
    (isManifoldSemimartingale_iff_isVectorContinuousSemimartingale h𝓕).mpr hX
  let a : Fin d → C^∞⟮𝓘(ℝ, Fin d → ℝ), Fin d → ℝ; ℝ⟯ := fun i ↦
    ⟨fun x ↦ α x (Pi.single i (1 : ℝ)), one_component_cartesian α i⟩
  let h : Fin d → C^∞⟮𝓘(ℝ, Fin d → ℝ), Fin d → ℝ; ℝ⟯ := fun i ↦
    ⟨fun y ↦ y i, (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) i).contMDiff⟩
  have hα : ∀ (x : Fin d → ℝ) (u : TangentSpace 𝓘(ℝ, Fin d → ℝ) x),
      α x u = ∑ i, a i x * mvfderiv 𝓘(ℝ, Fin d → ℝ) (h i) x u := by
    intro x u
    have hx : x ∈ (LocalCoordinates.cartesian d).source := by simp
    have hexp := CoordinateFrame.expand (LocalCoordinates.cartesian d) hx u
    have hu_exp : u = (∑ i, mvfderiv 𝓘(ℝ, Fin d → ℝ) (h i) x u •
        (Pi.single i (1 : ℝ) : Fin d → ℝ) : Fin d → ℝ) := by
      conv_lhs => rw [hexp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoordfun : (fun y : Fin d → ℝ ↦ (LocalCoordinates.cartesian d) y i) =
          (fun y : Fin d → ℝ ↦ y i) := by
        funext y
        rfl
      rw [hcoordfun]
      rw [(cartesian_coordVector_and_coordDeriv i x).2.1]
      rfl
    let L : (Fin d → ℝ) →L[ℝ] ℝ := α x
    change L u = ∑ i, L (Pi.single i (1 : ℝ)) * mvfderiv 𝓘(ℝ, Fin d → ℝ) (h i) x u
    calc
      L u = L (∑ i, mvfderiv 𝓘(ℝ, Fin d → ℝ) (h i) x u •
            (Pi.single i (1 : ℝ) : Fin d → ℝ)) := congrArg L hu_exp
      _ = ∑ i, mvfderiv 𝓘(ℝ, Fin d → ℝ) (h i) x u * L (Pi.single i (1 : ℝ)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul]
      _ = ∑ i, L (Pi.single i (1 : ℝ)) * mvfderiv 𝓘(ℝ, Fin d → ℝ) (h i) x u := by
        refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hJ' : ∀ i, IsStratonovichIntegral 𝓕 P (fun t ω ↦ h i (X t ω)) (fun t ω ↦ a i (X t ω)) (J i) := by
    intro i
    exact hJ i
  exact isManifoldStratonovichIntegral_iff_of_eq_sum h𝓕 hXm hα hJ' Z

end FormIntegral

end Kallenberg.Internal.StochasticGeometry
