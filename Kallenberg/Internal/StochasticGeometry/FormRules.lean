/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.StochasticGeometry.ConnectionChecks
public import Kallenberg.Internal.StochasticGeometry.FiniteFisk
public import Kallenberg.Internal.StochasticGeometry.FiskAlgebra
public import Kallenberg.Internal.StochasticGeometry.FormBundles
public import Kallenberg.Internal.StochasticGeometry.FormVersions

/-! # Auxiliary results: Finite sums, differentials and multiplication

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldIntegrals`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Scalar

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Version criterion for the Fisk–Stratonovich integral: a process is a version iff it is adapted
and indistinguishable from a given version. -/
theorem FormRules.scalar_version_iff (h𝓕 : 𝓕.IsCompleteFor P) {Y V T : ℝ≥0 → Ω → ℝ} (hT : IsStratonovichIntegral 𝓕 P Y V T)
    (W : ℝ≥0 → Ω → ℝ) : IsStratonovichIntegral 𝓕 P Y V W ↔ Adapted 𝓕 W ∧ Indistinguishable P W T :=
  ⟨fun hW ↦ ⟨IsContinuousSemimartingale.adapted (FiniteFisk.semimartingales h𝓕 hW).2.2, FiniteFisk.unique h𝓕 hW hT⟩,
    fun hW ↦ FiskAlgebra.congr h𝓕 hT (Indistinguishable.refl P _) (Indistinguishable.refl P _) hW.2.symm⟩

end Scalar

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- If `α = ∑ i, a i dh i` is a finite sum over any finite index type, every version of `⟨α, X⟩` is
indistinguishable from `∑ i, ∫ a i(X) ∘ d(h i(X))`. The linear forms `α x` need not depend smoothly
on `x`. -/
theorem FormRules.indistinguishable_sum (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {α : ∀ x : S, TangentSpace I x →L[ℝ] ℝ}
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsManifoldStratonovichIntegral I 𝓕 P X α Z) {κ : Type*} [Fintype κ] {a h : κ → C^∞⟮I, S; ℝ⟯}
    (hα : ∀ (x : S) (u : TangentSpace I x), α x u = ∑ i, a i x * mvfderiv I (h i) x u) {J : κ → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ i, IsStratonovichIntegral 𝓕 P (fun t ω ↦ h i (X t ω)) (fun t ω ↦ a i (X t ω)) (J i)) :
    Indistinguishable P Z fun t ω ↦ ∑ i, J i t ω := by
  have h1 : IsStratonovichIntegral 𝓕 P Z (fun _ _ ↦ 1) fun t ω ↦ ∑ i, J i t ω :=
    FormVersions.integral_eq hZ (k := 1) (fun x u ↦ (one_mul (α x u)).trans (hα x u)) hJ
  filter_upwards [FiniteFisk.unique h𝓕 (FiskAlgebra.one h𝓕 hZ.isContinuousSemimartingale) h1, hZ.zero] with ω h2 h3 t
  rw [← h2 t, h3, sub_zero]

/-- Associativity against a finite sum: if `k α = ∑ i, a i dh i` and `Z` is a version of `⟨α, X⟩`,
then `∫ k(X) ∘ d(∫ f(X) ∘ dZ)` is the sum of the integrals `∫ f(X) a i(X) ∘ d(h i(X))`. -/
theorem FormRules.integral_smul (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {α : ∀ x : S, TangentSpace I x →L[ℝ] ℝ}
    {Z T : ℝ≥0 → Ω → ℝ} (hZ : IsManifoldStratonovichIntegral I 𝓕 P X α Z) (f : C^∞⟮I, S; ℝ⟯)
    (hT : IsStratonovichIntegral 𝓕 P Z (fun t ω ↦ f (X t ω)) T) {κ : Type*} [Fintype κ] {k : C^∞⟮I, S; ℝ⟯} {a h : κ → C^∞⟮I, S; ℝ⟯}
    (hk : ∀ (x : S) (u : TangentSpace I x), k x * α x u = ∑ i, a i x * mvfderiv I (h i) x u) {K : κ → ℝ≥0 → Ω → ℝ}
    (hK : ∀ i, IsStratonovichIntegral 𝓕 P (fun t ω ↦ h i (X t ω)) (fun t ω ↦ (f * a i) (X t ω)) (K i)) :
    IsStratonovichIntegral 𝓕 P T (fun t ω ↦ k (X t ω)) fun t ω ↦ ∑ i, K i t ω := by
  have sm := hZ.isManifoldSemimartingale.isContinuousSemimartingale
  choose J hJ using fun i ↦ (Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕 (sm (a i)) (sm (h i))).1
  have h1 := FiskAlgebra.sumLeft h𝓕 (sm f) fun i ↦
    (Kallenberg.isStratonovichIntegral_assoc h𝓕 (sm f) (sm (a i)) (sm (h i)) (hJ i) (K i)).2 (hK i)
  have h2 := (Kallenberg.isStratonovichIntegral_assoc h𝓕 (sm f) (sm k) hZ.isContinuousSemimartingale
    (FormVersions.integral_eq hZ hk hJ) _).1 h1
  refine (Kallenberg.isStratonovichIntegral_assoc h𝓕 (sm k) (sm f) hZ.isContinuousSemimartingale hT _).2 ?_
  simpa only [mul_comm] using h2

end Forms

section FormIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], formula (3) of Chapter 35: if `α = ∑_i a_i dh_i`, then
`⟨α, X⟩ = ∑_i ∫ a_i(X) ∘ d(h_i(X))`, whatever the representation. -/
theorem isManifoldStratonovichIntegral_iff_of_eq_sum (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    {α : SmoothOneForm I S} {N : ℕ} {a h : Fin N → C^∞⟮I, S; ℝ⟯} (hα : ∀ (x : S) (u : TangentSpace I x), α x u = ∑ i, a i x * mvfderiv I (h i) x u)
    {J : Fin N → ℝ≥0 → Ω → ℝ} (hJ : ∀ i, IsStratonovichIntegral 𝓕 P (fun t ω ↦ h i (X t ω)) (fun t ω ↦ a i (X t ω)) (J i)) (Z : ℝ≥0 → Ω → ℝ) :
    IsManifoldStratonovichIntegral I 𝓕 P X α Z ↔ Adapted 𝓕 Z ∧ Indistinguishable P Z fun t ω ↦ ∑ i, J i t ω := by
  obtain ⟨⟨Z₀, hZ₀⟩, huniq⟩ := exists_isManifoldStratonovichIntegral_and_unique h𝓕 hX α
  have h0 := FormRules.indistinguishable_sum h𝓕 hZ₀ hα hJ
  rw [huniq Z₀ Z hZ₀]
  exact and_congr_right fun _ ↦ ⟨fun h1 ↦ h1.trans h0, fun h1 ↦ h1.trans h0.symm⟩

/-- [kallenberg2021], Theorem 35.2 (ii): `⟨df, X⟩_t = f(X_t) - f(X_0)`. -/
theorem isManifoldStratonovichIntegral_mvfderiv (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (f : C^∞⟮I, S; ℝ⟯) : IsManifoldStratonovichIntegral I 𝓕 P X (fun x ↦ mvfderiv I f x) fun t ω ↦ f (X t ω) - f (X 0 ω) := by
  obtain ⟨α, hα⟩ := exists_smoothOneForm_eq_mvfderiv (I := I) f
  have hα' : (fun x ↦ mvfderiv I f x) = fun x ↦ α x := funext fun x ↦ (hα x).symm
  have h1 := FiskAlgebra.one h𝓕 (hX.isContinuousSemimartingale f)
  rw [hα']
  refine (isManifoldStratonovichIntegral_iff_of_eq_sum h𝓕 hX (N := 1) (a := fun _ ↦ 1) (h := fun _ ↦ f) (fun x u ↦ ?_)
    (J := fun _ t ω ↦ f (X t ω) - f (X 0 ω)) (fun _ ↦ h1) _).2
    ⟨IsContinuousSemimartingale.adapted (FiniteFisk.semimartingales h𝓕 h1).2.2, .of_forall fun ω t ↦ by simp⟩
  rw [hα x, Fin.sum_univ_one]
  exact (one_mul _).symm

/-- [kallenberg2021], Theorem 35.2 (iii): `⟨f α, X⟩ = ∫ f(X) ∘ d⟨α, X⟩`: the two sides have the same
versions. Here `Z = ⟨α, X⟩`. -/
theorem isManifoldStratonovichIntegral_smul_iff (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {α : SmoothOneForm I S} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsManifoldStratonovichIntegral I 𝓕 P X α Z) (f : C^∞⟮I, S; ℝ⟯) (W : ℝ≥0 → Ω → ℝ) :
    IsManifoldStratonovichIntegral I 𝓕 P X (fun x ↦ f x • α x) W ↔ IsStratonovichIntegral 𝓕 P Z (fun t ω ↦ f (X t ω)) W := by
  have hX := hZ.isManifoldSemimartingale
  have sm := hX.isContinuousSemimartingale
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have : Nonempty S := ⟨X 0 ω₀⟩
  obtain ⟨q, hq1, hq⟩ := FormVersions.exists_plateaus α
  obtain ⟨⟨W₀, hW₀⟩, huniq⟩ := exists_isManifoldStratonovichIntegral_and_unique h𝓕 hX (FormBundles.mulOne f α)
  obtain ⟨T, hT⟩ := (Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕 (sm f) hZ.isContinuousSemimartingale).1
  have hWT : Indistinguishable P W₀ T := by
    refine FormVersions.erase h𝓕 hX hq1 hW₀.zero (FiniteFisk.zero_time hT) fun n ↦ ?_
    obtain ⟨N, a, h, hrep⟩ := hq n
    choose K hK using fun i ↦ (Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕 (sm (f * a i)) (sm (h i))).1
    refine ⟨_, hW₀.integral_eq N (q n) (fun i ↦ f * a i) h K (fun x u ↦ ?_) hK, FormRules.integral_smul h𝓕 hZ f hT hrep hK⟩
    have h1 : ∑ i, (f * a i) x * mvfderiv I (h i) x u = f x * (q n x * α x u) := by
      rw [hrep x u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    rw [h1]
    exact mul_left_comm (q n x) (f x) (α x u)
  rw [FormRules.scalar_version_iff h𝓕 hT W]
  refine (huniq W₀ W hW₀).trans (and_congr_right fun _ ↦ ⟨fun h1 ↦ h1.trans hWT, fun h1 ↦ h1.trans hWT.symm⟩)

end FormIntegral

end Kallenberg.Internal.StochasticGeometry
