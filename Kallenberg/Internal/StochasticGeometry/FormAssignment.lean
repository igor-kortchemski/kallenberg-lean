/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.StochasticGeometry.ConnectionChecks
public import Kallenberg.Internal.StochasticGeometry.AtlasSeries
public import Kallenberg.Internal.StochasticGeometry.BracketVersions
public import Kallenberg.Internal.StochasticGeometry.FiniteFisk
public import Kallenberg.Internal.StochasticGeometry.FiskAlgebra
public import Kallenberg.Internal.StochasticGeometry.FormBundles
public import Kallenberg.Internal.StochasticGeometry.FormRules
public import Kallenberg.Internal.StochasticGeometry.FormVersions

/-! # Auxiliary results: Characterization by assignments

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldIntegrals`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Finite sums of forms, and finite additivity of an assignment -/

section Assignment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Pointwise formula for a finite sum of smooth one-forms. -/
theorem FormAssignment.sum_apply {κ : Type*} (s : Finset κ) (β : κ → SmoothOneForm I S) (x : S) (u : TangentSpace I x) :
    (∑ i ∈ s, β i) x u = ∑ i ∈ s, β i x u := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

/-- An assignment gives the zero form a process that is almost surely `0` at all times. -/
theorem FormAssignment.zero {X : ℝ≥0 → Ω → S} {L : SmoothOneForm I S → ℝ≥0 → Ω → ℝ} (hL : IsFormIntegralAssignment I 𝓕 P X L) :
    Indistinguishable P (L 0) fun _ _ ↦ 0 := by
  have h := hL.add 0 0
  rw [add_zero] at h
  filter_upwards [h] with ω hω t
  exact left_eq_add.1 (hω t)

/-- An assignment is additive over finite sums of forms, almost surely at all times together. -/
theorem FormAssignment.finset_sum {X : ℝ≥0 → Ω → S} {L : SmoothOneForm I S → ℝ≥0 → Ω → ℝ} (hL : IsFormIntegralAssignment I 𝓕 P X L)
    {κ : Type*} (s : Finset κ) (β : κ → SmoothOneForm I S) :
    Indistinguishable P (L (∑ i ∈ s, β i)) fun t ω ↦ ∑ i ∈ s, L (β i) t ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using FormAssignment.zero hL
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [hL.add (β i) (∑ j ∈ s, β j), ih] with ω h1 h2 t
    rw [h1 t, h2 t, Finset.sum_insert hi]

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- For an assignment `L` and a form `α = a dh`, the process `L α` is a version of
`∫ a(X) ∘ d(h(X))`. -/
theorem FormAssignment.elementary (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    {L : SmoothOneForm I S → ℝ≥0 → Ω → ℝ} (hL : IsFormIntegralAssignment I 𝓕 P X L) (a h : C^∞⟮I, S; ℝ⟯) {δ : SmoothOneForm I S}
    (hδ : ∀ x, δ x = mvfderiv I h x) :
    IsStratonovichIntegral 𝓕 P (fun t ω ↦ h (X t ω)) (fun t ω ↦ a (X t ω)) (L (FormBundles.mulOne a δ)) :=
  (FiniteFisk.centered_iff h𝓕 (hX.isContinuousSemimartingale h) (hX.isContinuousSemimartingale a) _).1
    (FiskAlgebra.congr h𝓕 (hL.smul a δ (FormBundles.mulOne a δ) fun _ ↦ rfl) (hL.differential h δ hδ) (Indistinguishable.refl P _)
      (Indistinguishable.refl P _))

/-- An additive map from forms to processes that satisfies the rules for differentials and for
multiples gives every form `α` a version of `⟨α, X⟩`. -/
theorem FormAssignment.isManifoldStratonovichIntegral (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    {L : SmoothOneForm I S → ℝ≥0 → Ω → ℝ} (hL : IsFormIntegralAssignment I 𝓕 P X L) (α : SmoothOneForm I S) :
    IsManifoldStratonovichIntegral I 𝓕 P X α (L α) := by
  have h1 := hL.smul 1 α α fun x ↦ (one_smul ℝ (α x)).symm
  refine ⟨hX, (FiniteFisk.semimartingales h𝓕 h1).1, FiniteFisk.zero_time h1, fun N k a h J hk hJ ↦ ?_⟩
  choose δ hδ using fun i ↦ exists_smoothOneForm_eq_mvfderiv (I := I) (h i)
  have hsum : FormBundles.mulOne k α = ∑ i, FormBundles.mulOne (a i) (δ i) := by
    ext x u
    rw [FormAssignment.sum_apply]
    refine (hk x u).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [← hδ i x]
    rfl
  refine FiskAlgebra.congr h𝓕 (hL.smul k α (FormBundles.mulOne k α) fun _ ↦ rfl) (Indistinguishable.refl P _)
    (Indistinguishable.refl P _) ?_
  rw [hsum]
  filter_upwards [FormAssignment.finset_sum hL Finset.univ fun i ↦ FormBundles.mulOne (a i) (δ i),
    ae_all_iff.2 fun i ↦ FiniteFisk.unique h𝓕 (FormAssignment.elementary h𝓕 hX hL (a i) (h i) (hδ i)) (hJ i)] with ω h2 h3 t
  rw [h2 t]
  exact Finset.sum_congr rfl fun i _ ↦ h3 i t

end Assignment

/-! ### Additivity of the versions, and the characterization -/

section FormIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- Additivity for arbitrary versions: if `Z` is a version of `⟨α, X⟩` and `Z'` is a version of
`⟨α', X⟩`, then `Z + Z'` is a version of `⟨α + α', X⟩`. -/
theorem FormAssignment.add (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {α α' : SmoothOneForm I S} {Z Z' : ℝ≥0 → Ω → ℝ}
    (hZ : IsManifoldStratonovichIntegral I 𝓕 P X α Z) (hZ' : IsManifoldStratonovichIntegral I 𝓕 P X α' Z') :
    IsManifoldStratonovichIntegral I 𝓕 P X (α + α') fun t ω ↦ Z t ω + Z' t ω := by
  have hX := hZ.isManifoldSemimartingale
  have sm := hX.isContinuousSemimartingale
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have : Nonempty S := ⟨X 0 ω₀⟩
  obtain ⟨p, z, F, -, hp, hF, hsum⟩ := AtlasSeries.atlas (I := I) (S := S)
  obtain ⟨W, hW⟩ := (exists_isManifoldStratonovichIntegral_and_unique h𝓕 hX (α + α')).1
  have hZZ' : ∀ᵐ ω ∂P, Z 0 ω + Z' 0 ω = 0 := by
    filter_upwards [hZ.zero, hZ'.zero] with ω h1 h2
    rw [h1, h2, add_zero]
  refine FormVersions.congr h𝓕 hW (FormVersions.erase h𝓕 hX (q := fun n ↦ ∑ r ∈ Finset.range n, p r) (fun K hK ↦ ?_) hW.zero hZZ' fun n ↦ ?_)
  · obtain ⟨M, hM⟩ := hsum K hK
    exact ⟨M, fun n hn x hx ↦ (BracketVersions.prefix_apply p n x).trans (hM n hn x hx)⟩
  · obtain ⟨N, a, h, hrep⟩ := FormVersions.prefixRep (fun r ↦ (hp r).2) hF α n
    obtain ⟨N', a', h', hrep'⟩ := FormVersions.prefixRep (fun r ↦ (hp r).2) hF α' n
    choose J hJ using fun i ↦ (Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕 (sm (a i)) (sm (h i))).1
    choose J' hJ' using fun i ↦ (Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕 (sm (a' i)) (sm (h' i))).1
    refine ⟨fun t ω ↦ ∑ i, J i t ω + ∑ i, J' i t ω, ?_,
      FiniteFisk.add_integrator h𝓕 (FormVersions.integral_eq hZ hrep hJ) (FormVersions.integral_eq hZ' hrep' hJ')⟩
    have h1 := FormVersions.integral_eq hW (κ := Fin N ⊕ Fin N') (k := ∑ r ∈ Finset.range n, p r) (a := Sum.elim a a') (h := Sum.elim h h')
      (J := Sum.elim J J') (fun x u ↦ ?_) (by rintro (i | i); exacts [hJ i, hJ' i])
    · simpa only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using h1
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      rw [← hrep x u, ← hrep' x u, ← mul_add]
      rfl

/-- Additivity up to indistinguishability: three arbitrary versions `Z`, `Z'` and `W` of `⟨α, X⟩`,
`⟨α', X⟩` and `⟨α + α', X⟩` satisfy `W = Z + Z'` almost surely, at all times together. -/
theorem FormAssignment.indistinguishable_add (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {α α' : SmoothOneForm I S} {Z Z' W : ℝ≥0 → Ω → ℝ}
    (hZ : IsManifoldStratonovichIntegral I 𝓕 P X α Z) (hZ' : IsManifoldStratonovichIntegral I 𝓕 P X α' Z')
    (hW : IsManifoldStratonovichIntegral I 𝓕 P X (α + α') W) : Indistinguishable P W fun t ω ↦ Z t ω + Z' t ω :=
  (((exists_isManifoldStratonovichIntegral_and_unique h𝓕 hZ.isManifoldSemimartingale (α + α')).2 _ W
    (FormAssignment.add h𝓕 hZ hZ')).1 hW).2

/-- Uniqueness for [kallenberg2021], Theorem 35.2: a map `L` from forms to processes is additive and
satisfies (ii) and (iii) iff `L(α)` is a version of `⟨α, X⟩` for every `α`. So two such maps agree
almost surely, at all times together, for each `α`. In particular `⟨α, X⟩` depends linearly on `α`.
-/
theorem isFormIntegralAssignment_iff (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (L : SmoothOneForm I S → ℝ≥0 → Ω → ℝ) :
    IsFormIntegralAssignment I 𝓕 P X L ↔ ∀ α : SmoothOneForm I S, IsManifoldStratonovichIntegral I 𝓕 P X α (L α) := by
  refine ⟨fun hL α ↦ FormAssignment.isManifoldStratonovichIntegral h𝓕 hX hL α, fun hL ↦ ⟨fun α α' ↦ ?_, fun f α hα ↦ ?_, fun f α α' hα ↦ ?_⟩⟩
  · exact FormAssignment.indistinguishable_add h𝓕 (hL α) (hL α') (hL (α + α'))
  · have h1 := isManifoldStratonovichIntegral_mvfderiv h𝓕 hX f
    rw [← funext hα] at h1
    exact (((exists_isManifoldStratonovichIntegral_and_unique h𝓕 hX α).2 _ _ h1).1 (hL α)).2
  · have h1 := hL α'
    rw [funext hα] at h1
    exact (isManifoldStratonovichIntegral_smul_iff h𝓕 (hL α) f _).1 h1

end FormIntegral

end Kallenberg.Internal.StochasticGeometry
