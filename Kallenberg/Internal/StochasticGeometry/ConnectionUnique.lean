/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ProcessChecks
public import Kallenberg.Internal.StochasticGeometry.GeodesicFlow
public import Kallenberg.Internal.StochasticGeometry.AffineTests

/-! # Auxiliary results: Determination of a connection

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.GeodesicsAndConvexity`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

universe w

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section ConnectionUnique

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S]

omit [SecondCountableTopology S] in
/-- [kallenberg2021], Corollary 35.11 (i): a connection is determined by its geodesics. It is even
enough that every geodesic of `D₁`, on any open interval, is a geodesic of `D₂`. The geodesics are
parametrized curves, not only their images. -/
theorem HessianConnection_eq_iff_forall_isGeodesicOn (D₁ D₂ : HessianConnection I S) :
    D₁ = D₂ ↔ ∀ (γ : ℝ → S) (J : Set ℝ), IsGeodesicOn D₁ γ J → IsGeodesicOn D₂ γ J := by
  constructor
  · rintro rfl γ J hγ
    exact hγ
  · intro h
    apply HessianConnection.ext
    apply LinearMap.ext
    intro f
    apply ContMDiffSection.ext
    intro x
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have hdiag : ∀ w : TangentSpace I x, D₁.hessian f x w w = D₂.hessian f x w w := fun w ↦ by
      obtain ⟨ε, hε, γ, hγ₁, _hγ₀, _hvel, hb, -, -⟩ := GeodesicFlow.exists_velocity D₁ x w
      have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
      have hγ₂ : IsGeodesicOn D₂ γ (Set.Ioo (-ε) ε) := h γ _ hγ₁
      have h1 := ((GeodesicFlow.openAffine D₁ isOpen_Ioo Set.ordConnected_Ioo).1 hγ₁).2 0 h0 f
      have h2 := ((GeodesicFlow.openAffine D₂ isOpen_Ioo Set.ordConnected_Ioo).1 hγ₂).2 0 h0 f
      have h12 : D₁.hessian f (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) =
          D₂.hessian f (γ 0) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) :=
        h1.symm.trans h2
      have hb1 := hb (fun p ↦ D₁.hessian f p)
      have hb2 := hb (fun p ↦ D₂.hessian f p)
      exact hb1.symm.trans (h12.trans hb2)
    have hsym₁ := D₁.symm f x u v
    have hsym₂ := D₂.symm f x u v
    have h1 := hdiag (u + v)
    simp only [map_add, add_apply] at h1
    linarith [hdiag u, hdiag v]

/-- [kallenberg2021], Corollary 35.11 (ii): a connection is determined by its martingales, on all
filtered probability spaces that satisfy the usual conditions. It is even enough that every
martingale for `D₁` is a martingale for `D₂`. The universe `w` of the sample spaces is arbitrary. -/
theorem HessianConnection_eq_iff_forall_isConnectionMartingale (D₁ D₂ : HessianConnection I S) :
    D₁ = D₂ ↔ ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous],
      𝓕.IsCompleteFor P → ∀ M : ℝ≥0 → Ω → S, IsConnectionMartingale D₁ 𝓕 P M → IsConnectionMartingale D₂ 𝓕 P M := by
  constructor
  · rintro rfl Ω m P _ 𝓕 _ _ M hM
    exact hM
  · intro h
    let φ : C^∞⟮I, S; I, S⟯ := ContMDiffMap.id
    have hφ : ∀ (Ω : Type w) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 m) [𝓕.IsRightContinuous],
        𝓕.IsCompleteFor P → ∀ M : ℝ≥0 → Ω → S, IsConnectionMartingale D₁ 𝓕 P M → IsConnectionMartingale D₂ 𝓕 P fun t ω ↦ φ (M t ω) := by
      intro Ω m P hP 𝓕 hrc h𝓕 M hM
      exact h Ω m P 𝓕 h𝓕 M hM
    have hAff : IsAffineMap D₁ D₂ φ := AffineTests.isAffineMap_of_isConnectionMartingale hφ
    apply HessianConnection.ext
    apply LinearMap.ext
    intro f
    apply ContMDiffSection.ext
    intro x
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have hcomp : f.comp φ = f := by
      ext y
      rfl
    have hf := hAff f x
    rw [hcomp] at hf
    have hpb : pullbackBilinearForm I I φ (fun y ↦ D₂.hessian f y) x = D₂.hessian f x := by
      ext u v
      have hmf : ∀ w : TangentSpace I x, mfderiv I I (⇑φ) x w = w := by
        intro w
        change mfderiv I I (id : S → S) x w = w
        rw [mfderiv_id]
        rfl
      simp only [pullbackBilinearForm, ContinuousLinearMap.precomp_apply,
        ContinuousLinearMap.comp_apply]
      rw [hmf u, hmf v]
      rfl
    rw [hpb] at hf
    exact congrArg (fun B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ ↦ B u v) hf

end ConnectionUnique

end Kallenberg.Internal.StochasticGeometry
