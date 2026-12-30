/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Kallenberg.Internal.StochasticGeometry.FormPullback
public import Kallenberg.StochasticGeometry.SubmanifoldRateData

/-! # Auxiliary results: Metric on a split immersion

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.InducedMetrics`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology Manifold
open Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']
  [IsManifold I' ∞ S']

private lemma contMDiffRiemannianMetric_ext {ρ₁ ρ₂ : SmoothRiemannianMetric I' S'}
    (h : ∀ x, ρ₁.inner x = ρ₂.inner x) : ρ₁ = ρ₂ := by
  have hinner : ρ₁.inner = ρ₂.inner := funext h
  cases ρ₁
  cases ρ₂
  subst hinner
  congr

variable {φ : S' → S}

/-- [kallenberg2021], Lemma 35.20 (i): the metric `ρ` of `S` induces a Riemannian metric `φ^{*2} ρ`
on the submanifold `S'`. It is enough that `φ` be an immersion. -/
theorem existsUnique_isInducedMetric (hφ : IsImmersion I' I ∞ φ) (ρ : SmoothRiemannianMetric I S) :
    ∃! ρ' : SmoothRiemannianMetric I' S', IsInducedMetric ρ' ρ φ := by
  let φ₀ : C^∞⟮I', S'; I, S⟯ := ⟨φ, hφ.contMDiff⟩
  obtain ⟨b', hb'⟩ :=
    FormPullback.exists_smoothBilinearForm_eq_pullback φ₀ ρ.toSmoothBilinearForm
  have hb_value : ∀ (x : S') (u v : TangentSpace I' x),
      b' x u v = ρ.inner (φ x) (mfderiv I' I φ x u) (mfderiv I' I φ x v) :=
    fun x u v ↦ (hb' x).2 u v
  have hb_form : ∀ x : S', b' x = pullbackBilinearForm I' I φ ρ.inner x :=
    fun x ↦ (hb' x).1
  let ρ' : SmoothRiemannianMetric I' S' :=
    { inner := fun x ↦ b' x
      symm := fun x u v ↦ by
        rw [hb_value x u v, hb_value x v u]
        exact ρ.symm (φ x) (mfderiv I' I φ x u) (mfderiv I' I φ x v)
      pos := fun x u hu ↦ by
        rw [hb_value x u u]
        refine ρ.pos (φ x) (mfderiv I' I φ x u) ?_
        intro hzero
        exact hu (hφ.mfderiv_injective (by simp) x (by simpa using hzero))
      isVonNBounded := fun x ↦ by
        have hleft : (mfderiv I' I φ x).HasLeftInverse :=
          isDiffImmersionAt_iff.mp (hφ.isDiffImmersionAt (by simp) x)
        let R : TangentSpace I (φ x) →L[ℝ] TangentSpace I' x := hleft.leftInverse
        have hR : ∀ u : TangentSpace I' x, R (mfderiv I' I φ x u) = u :=
          fun u ↦ hleft.leftInverse_leftInverse u
        have hsub : {u : TangentSpace I' x | b' x u u < 1} ⊆
            R '' {w : TangentSpace I (φ x) | ρ.inner (φ x) w w < 1} := by
          rintro u hu
          refine ⟨mfderiv I' I φ x u, ?_, hR u⟩
          change ρ.inner (φ x) (mfderiv I' I φ x u) (mfderiv I' I φ x u) < 1
          rw [← hb_value x u u]
          exact hu
        exact Bornology.IsVonNBounded.subset hsub ((ρ.isVonNBounded (φ x)).image R)
      contMDiff := b'.contMDiff }
  have hρ' : IsInducedMetric ρ' ρ φ := fun x ↦ hb_form x
  refine ⟨ρ', hρ', ?_⟩
  intro ρ'' hρ''
  exact contMDiffRiemannianMetric_ext fun x ↦ (hρ'' x).trans (hb_form x).symm

end Kallenberg.Internal.StochasticGeometry
