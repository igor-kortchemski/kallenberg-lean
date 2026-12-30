/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ConnectionChecks
public import Kallenberg.Internal.StochasticGeometry.BracketVersions
public import Kallenberg.Internal.StochasticGeometry.FormPullback

/-! # Auxiliary results: Naturality of covariation

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldIntegrals`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Forward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The composition of a manifold semimartingale with a smooth map is a manifold semimartingale. -/
private theorem isManifoldSemimartingale_comp {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) (φ : C^∞⟮I, S; I', S'⟯) :
    IsManifoldSemimartingale I' 𝓕 P (fun t ω ↦ φ (X t ω)) := by
  refine ⟨?_, fun f ↦ ?_⟩
  · filter_upwards [hX.continuous] with ω hω
    exact φ.contMDiff.continuous.comp hω
  · simpa only [ContMDiffMap.comp_apply] using hX.isContinuousSemimartingale (f.comp φ)

/-- Forward direction of the pullback identity for a raw bilinear family on the target: if `V` is a
version of `(φ^{*2} b)[X]` for a smooth map `φ` and a raw family `b`, then `V` is a version of
`b[φ(X)]`. -/
theorem BracketPullback.isManifoldCovariation_comp_of_pullback {φ : C^∞⟮I, S; I', S'⟯} {X : ℝ≥0 → Ω → S}
    {b : ∀ y : S', TangentSpace I' y →L[ℝ] TangentSpace I' y →L[ℝ] ℝ} {V : ℝ≥0 → Ω → ℝ}
    (hV : IsManifoldCovariation I 𝓕 P X (pullbackBilinearForm I I' φ b) V) :
    IsManifoldCovariation I' 𝓕 P (fun t ω ↦ φ (X t ω)) b V := by
  refine ⟨isManifoldSemimartingale_comp hV.isManifoldSemimartingale φ,
    hV.adapted, hV.continuous, hV.zero, hV.hasLocallyFiniteVariation, ?_⟩
  intro N k a f g C hk hC
  let k' : C^∞⟮I, S; ℝ⟯ := k.comp φ
  let a' : Fin N → C^∞⟮I, S; ℝ⟯ := fun i ↦ (a i).comp φ
  let f' : Fin N → C^∞⟮I, S; ℝ⟯ := fun i ↦ (f i).comp φ
  let g' : Fin N → C^∞⟮I, S; ℝ⟯ := fun i ↦ (g i).comp φ
  have hk' : ∀ (x : S) (u v : TangentSpace I x),
      k' x * pullbackBilinearForm I I' φ b x u v =
        ∑ i, a' i x * (mvfderiv I (f' i) x u * mvfderiv I (g' i) x v) := by
    intro x u v
    have hφx : MDifferentiableAt I I' φ x :=
      (φ.contMDiff x).mdifferentiableAt (by simp)
    have hfx : ∀ i, MDifferentiableAt I' 𝓘(ℝ, ℝ) (f i) (φ x) :=
      fun i ↦ ((f i).contMDiff (φ x)).mdifferentiableAt (by simp)
    have hgx : ∀ i, MDifferentiableAt I' 𝓘(ℝ, ℝ) (g i) (φ x) :=
      fun i ↦ ((g i).contMDiff (φ x)).mdifferentiableAt (by simp)
    have hpull : pullbackBilinearForm I I' φ b x u v =
        b (φ x) (mfderiv I I' φ x u) (mfderiv I I' φ x v) := by
      simp [pullbackBilinearForm, ContinuousLinearMap.precomp_apply,
        ContinuousLinearMap.comp_apply]
    simp only [k', ContMDiffMap.comp_apply]
    rw [hpull, hk (φ x) (mfderiv I I' φ x u) (mfderiv I I' φ x v)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hf' : mvfderiv I (f' i) x u =
        mvfderiv I' (f i) (φ x) (mfderiv I I' φ x u) := by
      have h := mvfderiv_comp_apply (f := φ) (g := (f i : S' → ℝ)) x (hfx i) hφx u
      exact h
    have hg' : mvfderiv I (g' i) x v =
        mvfderiv I' (g i) (φ x) (mfderiv I I' φ x v) := by
      have h := mvfderiv_comp_apply (f := φ) (g := (g i : S' → ℝ)) x (hgx i) hφx v
      exact h
    simp only [a', ContMDiffMap.comp_apply, hf', hg']
  have hC' : ∀ i, IsSemimartingaleCovariation 𝓕 P
      (fun t ω ↦ f' i (X t ω)) (fun t ω ↦ g' i (X t ω)) (C i) := fun i ↦ by
    simpa only [f', g', ContMDiffMap.comp_apply] using hC i
  have h := hV.integral_eq N k' a' f' g' C hk' hC'
  simpa only [k', a', ContMDiffMap.comp_apply] using h

end Forward

section Covariation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 35.1 (iii): for a smooth map `φ : S → S'` and a bilinear form `b` on
`S'`, the process `φ(X)` is a semimartingale in `S'` and `(φ^{*2} b)[X] = b[φ(X)]`: the two sides
have the same versions. -/
theorem isManifoldCovariation_pullback_iff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
    [BoundarylessManifold I' S'] [T2Space S'] [SecondCountableTopology S'] (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) (φ : C^∞⟮I, S; I', S'⟯) :
    IsManifoldSemimartingale I' 𝓕 P (fun t ω ↦ φ (X t ω)) ∧ ∀ (b : SmoothBilinearForm I' S') (V : ℝ≥0 → Ω → ℝ),
      IsManifoldCovariation I 𝓕 P X (pullbackBilinearForm I I' φ b) V ↔ IsManifoldCovariation I' 𝓕 P (fun t ω ↦ φ (X t ω)) b V := by
  have hφX : IsManifoldSemimartingale I' 𝓕 P (fun t ω ↦ φ (X t ω)) :=
    isManifoldSemimartingale_comp hX φ
  refine ⟨hφX, fun b V ↦ ⟨?_, ?_⟩⟩
  · exact BracketPullback.isManifoldCovariation_comp_of_pullback
  · intro hV'
    obtain ⟨b', hb'⟩ := FormPullback.exists_smoothBilinearForm_eq_pullback φ b
    obtain ⟨W, hW₀⟩ := (exists_isManifoldCovariation_and_unique h𝓕 hX b').1
    have hW : IsManifoldCovariation I 𝓕 P X (pullbackBilinearForm I I' φ b) W := by
      have hfun : b' = pullbackBilinearForm I I' φ b := funext fun x ↦ (hb' x).1
      rw [hfun] at hW₀
      exact hW₀
    have hW' : IsManifoldCovariation I' 𝓕 P (fun t ω ↦ φ (X t ω)) b W :=
      BracketPullback.isManifoldCovariation_comp_of_pullback hW
    have hVW : Indistinguishable P V W := by
      obtain ⟨-, huniq⟩ := exists_isManifoldCovariation_and_unique h𝓕 hφX b
      exact (((huniq V W hV').1 hW').2).symm
    obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
    have : Nonempty S := ⟨X 0 ω₀⟩
    obtain ⟨q, hq1, hq⟩ := BracketVersions.exists_plateaus b'
    have hq' : ∀ n, ∃ (N : ℕ) (a f g : Fin N → C^∞⟮I, S; ℝ⟯), ∀ (x : S) (u v : TangentSpace I x),
        q n x * pullbackBilinearForm I I' φ b x u v =
          ∑ i, a i x * (mvfderiv I (f i) x u * mvfderiv I (g i) x v) := by
      intro n
      obtain ⟨N, a, f, g, hrep⟩ := hq n
      exact ⟨N, a, f, g, fun x u v ↦ by
        rw [← (hb' x).1]
        exact hrep x u v⟩
    exact (BracketVersions.version_iff h𝓕 hq1 hq' hW).2 ⟨hV'.adapted, hVW⟩

end Covariation

end Kallenberg.Internal.StochasticGeometry
