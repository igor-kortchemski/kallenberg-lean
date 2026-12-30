/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.Internal.StochasticCalculus.ItoCanonicalDecomposition
-- opened for the private lemma `isSemimartingaleCovariation_finset_sum_right`
import all Kallenberg.Internal.StochasticCalculus.ItoCanonicalDecomposition
public import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.StratonovichIntegral
public import Kallenberg.Internal.StochasticEquations.SolutionSemimartingaleIntegrals
public import Kallenberg.StochasticGeometry.ConnectionChecks
public import Kallenberg.Internal.StochasticGeometry.BracketVersions
-- opened for the private lemma `pathIntegral_of_eq_one`
import all Kallenberg.Internal.StochasticGeometry.BracketVersions
public import Kallenberg.Internal.StochasticGeometry.FiniteBracket
public import Kallenberg.Internal.StochasticGeometry.FiniteFisk
public import Kallenberg.Internal.StochasticGeometry.FormBundles
public import Kallenberg.Internal.StochasticGeometry.FormVersions

/-! # Auxiliary results: Bracket of two form integrals

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldIntegrals`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Covariations of real Fisk–Stratonovich integrals -/

section Scalar

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Covariation with a Fisk–Stratonovich integral: `[X, ∫ A ∘ dY] = A · [X, Y]`, for arbitrary
versions `J` of the integral and `C` of `[X, Y]`. -/
theorem FormBracket.covariation_stratonovich (h𝓕 : 𝓕.IsCompleteFor P) {X Y A J C : ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X) (hJ : IsStratonovichIntegral 𝓕 P Y A J) (hC : IsSemimartingaleCovariation 𝓕 P X Y C) :
    IsSemimartingaleCovariation 𝓕 P X J (finiteVariationIntegral A C) := by
  obtain ⟨hY, hA, -⟩ := FiniteFisk.semimartingales h𝓕 hJ
  obtain ⟨K, D, hK, hD, hind⟩ := hJ
  have h1 := isSemimartingaleCovariation_integral h𝓕 hX hY (IsContinuousSemimartingale.adapted hA) (IsContinuousSemimartingale.continuous hA) hK hC
  -- the half bracket has finite variation, so it does not contribute
  have h2 := isSemimartingaleCovariation_of_finiteVariation h𝓕 hX (isContinuousSemimartingaleDecomposition_of_covariation hD)
    (.of_forall fun _ _ ↦ rfl)
  have h3 := isSemimartingaleCovariation_linear h𝓕 (isSemimartingaleCovariation_comm.1 h1) (isSemimartingaleCovariation_comm.1 h2) 1 (1 / 2)
  refine isSemimartingaleCovariation_congr h𝓕 (isSemimartingaleCovariation_comm.1 h3) (Indistinguishable.refl P _) ?_
    (.of_forall fun ω t ↦ by ring)
  filter_upwards [hind] with ω hω t
  rw [hω t]
  ring

/-- Covariation of two Fisk–Stratonovich integrals: `[∫ A ∘ dY, ∫ A' ∘ dY'] = (A A') · [Y, Y']`, for
arbitrary versions `J` and `J'` of the integrals and `C` of `[Y, Y']`. -/
theorem FormBracket.covariation_stratonovich_two (h𝓕 : 𝓕.IsCompleteFor P) {Y Y' A A' J J' C : ℝ≥0 → Ω → ℝ}
    (hJ : IsStratonovichIntegral 𝓕 P Y A J) (hJ' : IsStratonovichIntegral 𝓕 P Y' A' J') (hC : IsSemimartingaleCovariation 𝓕 P Y Y' C) :
    IsSemimartingaleCovariation 𝓕 P J J' (finiteVariationIntegral (fun t ω ↦ A t ω * A' t ω) C) := by
  obtain ⟨hY, hA, -⟩ := FiniteFisk.semimartingales h𝓕 hJ
  obtain ⟨-, hA', hJ's⟩ := FiniteFisk.semimartingales h𝓕 hJ'
  have h1 := FormBracket.covariation_stratonovich h𝓕 hY hJ' hC
  have h2 := FormBracket.covariation_stratonovich h𝓕 hJ's hJ (isSemimartingaleCovariation_comm.1 h1)
  exact isSemimartingaleCovariation_congr h𝓕 (isSemimartingaleCovariation_comm.1 h2) (Indistinguishable.refl P _) (Indistinguishable.refl P _)
    (FiniteBracket.association (StochasticEquations.IsSemimartingaleCovariation.continuous hC)
      (StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation hC) (IsContinuousSemimartingale.continuous hA')
      (IsContinuousSemimartingale.continuous hA))

/-- Covariation of two finite sums of Fisk–Stratonovich integrals:
`[∑ i, ∫ A i ∘ dY i, ∑ j, ∫ A' j ∘ dY' j] = ∑ i j, (A i A' j) · [Y i, Y' j]`, for arbitrary versions
of the integrals and covariations on the right. The index types may be empty. -/
theorem FormBracket.covariation_stratonovich_sum (h𝓕 : 𝓕.IsCompleteFor P) {κ κ' : Type*} [Fintype κ] [Fintype κ']
    {Y A J : κ → ℝ≥0 → Ω → ℝ} {Y' A' J' : κ' → ℝ≥0 → Ω → ℝ} {C : κ × κ' → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ i, IsStratonovichIntegral 𝓕 P (Y i) (A i) (J i)) (hJ' : ∀ j, IsStratonovichIntegral 𝓕 P (Y' j) (A' j) (J' j))
    (hC : ∀ q, IsSemimartingaleCovariation 𝓕 P (Y q.1) (Y' q.2) (C q))
    (hs : IsContinuousSemimartingale 𝓕 P fun t ω ↦ ∑ j, J' j t ω) :
    IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ ∑ i, J i t ω) (fun t ω ↦ ∑ j, J' j t ω) fun t ω ↦
      ∑ q, finiteVariationIntegral (fun s ω ↦ A q.1 s ω * A' q.2 s ω) (C q) t ω := by
  have h1 : ∀ i, IsSemimartingaleCovariation 𝓕 P (J i) (fun t ω ↦ ∑ j, J' j t ω) fun t ω ↦
      ∑ j, finiteVariationIntegral (fun s ω ↦ A i s ω * A' j s ω) (C (i, j)) t ω := fun i ↦
    isSemimartingaleCovariation_finset_sum_right h𝓕 Finset.univ (FiniteFisk.semimartingales h𝓕 (hJ i)).2.2 fun j _ ↦
      FormBracket.covariation_stratonovich_two h𝓕 (hJ i) (hJ' j) (hC (i, j))
  have h2 := isSemimartingaleCovariation_comm.1 (isSemimartingaleCovariation_finset_sum_right h𝓕 Finset.univ hs fun i _ ↦
    isSemimartingaleCovariation_comm.1 (h1 i))
  refine isSemimartingaleCovariation_congr h𝓕 h2 (Indistinguishable.refl P _) (Indistinguishable.refl P _) (.of_forall fun ω t ↦ ?_)
  exact (Fintype.sum_prod_type fun q : κ × κ' ↦ finiteVariationIntegral (fun s ω ↦ A q.1 s ω * A' q.2 s ω) (C q) t ω).symm

end Scalar

/-! ### The covariation of two form integrals -/

section FormIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] in
/-- Localized comparison: if `k α` and `k' β` are finite sums `∑ i, a i dh i` and `∑ j, a' j dh' j`,
then `(k k')(X) · [⟨α, X⟩, ⟨β, X⟩] = (k k')(X) · (α ⊗ β)[X]`, at all times together outside one null
set, for arbitrary versions. The forms need not be smooth. -/
theorem FormBracket.localized (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {α β : ∀ x : S, TangentSpace I x →L[ℝ] ℝ}
    {Z W C V : ℝ≥0 → Ω → ℝ} (hZ : IsManifoldStratonovichIntegral I 𝓕 P X α Z) (hW : IsManifoldStratonovichIntegral I 𝓕 P X β W)
    (hC : IsSemimartingaleCovariation 𝓕 P Z W C) (hV : IsManifoldCovariation I 𝓕 P X (tensorForm I α β) V)
    {κ κ' : Type*} [Fintype κ] [Fintype κ'] {k k' : C^∞⟮I, S; ℝ⟯} {a h : κ → C^∞⟮I, S; ℝ⟯} {a' h' : κ' → C^∞⟮I, S; ℝ⟯}
    (hk : ∀ (x : S) (u : TangentSpace I x), k x * α x u = ∑ i, a i x * mvfderiv I (h i) x u)
    (hk' : ∀ (x : S) (u : TangentSpace I x), k' x * β x u = ∑ j, a' j x * mvfderiv I (h' j) x u) :
    Indistinguishable P (finiteVariationIntegral (fun t ω ↦ k (X t ω) * k' (X t ω)) C)
      (finiteVariationIntegral (fun t ω ↦ k (X t ω) * k' (X t ω)) V) := by
  have sm := hZ.isManifoldSemimartingale.isContinuousSemimartingale
  choose J hJ using fun i ↦ (Kallenberg.Internal.StochasticCalculus.exists_isStratonovichIntegral_and_unique h𝓕 (sm (a i)) (sm (h i))).1
  choose J' hJ' using fun j ↦ (Kallenberg.Internal.StochasticCalculus.exists_isStratonovichIntegral_and_unique h𝓕 (sm (a' j)) (sm (h' j))).1
  choose G hG using fun q : κ × κ' ↦ (exists_isSemimartingaleCovariation_and_unique h𝓕 (sm (h q.1)) (sm (h' q.2))).1
  have hT := FormVersions.integral_eq hZ hk hJ
  have hT' := FormVersions.integral_eq hW hk' hJ'
  have hs := (FiniteFisk.semimartingales h𝓕 hT).2.2
  have hs' := (FiniteFisk.semimartingales h𝓕 hT').2.2
  -- the bracket of the two localized integrals, computed in two ways
  have h1 := FormBracket.covariation_stratonovich_two h𝓕 hT hT' hC
  have h2 := FormBracket.covariation_stratonovich_sum h𝓕 hJ hJ' hG hs'
  have h3 := BracketVersions.integral_eq hV (k := k * k') (a := fun q : κ × κ' ↦ a q.1 * a' q.2) (f := fun q ↦ h q.1) (g := fun q ↦ h' q.2)
    (fun x u v ↦ by
      have e1 : (k * k') x * tensorForm I α β x u v = (k x * α x u) * (k' x * β x v) := by
        change (k x * k' x) * (α x u * β x v) = _
        ring
      rw [e1, hk x u, hk' x v, Fintype.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change _ = (a i x * a' j x) * _
      ring) hG
  exact ((exists_isSemimartingaleCovariation_and_unique h𝓕 hs hs').2 _ _ h1 h2).trans h3.symm

/-- A version of `[⟨α, X⟩, ⟨β, X⟩]` and a version of `(α ⊗ β)[X]` are equal almost surely, at all
times together. -/
theorem FormBracket.indistinguishable (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {α β : SmoothOneForm I S}
    {Z W C V : ℝ≥0 → Ω → ℝ} (hZ : IsManifoldStratonovichIntegral I 𝓕 P X α Z) (hW : IsManifoldStratonovichIntegral I 𝓕 P X β W)
    (hC : IsSemimartingaleCovariation 𝓕 P Z W C) (hV : IsManifoldCovariation I 𝓕 P X (tensorForm I α β) V) :
    Indistinguishable P C V := by
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have : Nonempty S := ⟨X 0 ω₀⟩
  obtain ⟨q, hq1, hq⟩ := FormVersions.exists_plateaus α
  obtain ⟨r, hr1, hr⟩ := FormVersions.exists_plateaus β
  have h : ∀ n, Indistinguishable P (finiteVariationIntegral (fun t ω ↦ q n (X t ω) * r n (X t ω)) C)
      (finiteVariationIntegral (fun t ω ↦ q n (X t ω) * r n (X t ω)) V) := by
    intro n
    obtain ⟨N, a, f, hrep⟩ := hq n
    obtain ⟨N', a', f', hrep'⟩ := hr n
    exact FormBracket.localized h𝓕 hZ hW hC hV hrep hrep'
  filter_upwards [hV.isManifoldSemimartingale.continuous, StochasticEquations.IsSemimartingaleCovariation.continuous hC,
    StochasticEquations.IsSemimartingaleCovariation.zero_time hC, StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation hC,
    hV.continuous, hV.zero, hV.hasLocallyFiniteVariation, ae_all_iff.2 h] with ω cX c1 z1 v1 c2 z2 v2 hω t
  have hK := isCompact_Icc.image cX (s := Set.Icc 0 t)
  obtain ⟨M, hM⟩ := hq1 _ hK
  obtain ⟨M', hM'⟩ := hr1 _ hK
  have h1 : ∀ s ≤ t, q (max M M') (X s ω) * r (max M M') (X s ω) = 1 := fun s hs ↦ by
    rw [hM _ (le_max_left _ _) _ ⟨s, ⟨zero_le, hs⟩, rfl⟩, hM' _ (le_max_right _ _) _ ⟨s, ⟨zero_le, hs⟩, rfl⟩, one_mul]
  exact (pathIntegral_of_eq_one v1 c1 z1 h1).symm.trans ((hω _ t).trans (pathIntegral_of_eq_one v2 c2 z2 h1))

/-- [kallenberg2021], Theorem 35.2 (iv): `[⟨α, X⟩, ⟨β, X⟩] = (α ⊗ β)[X]`: the two sides have the
same versions. Here `Z = ⟨α, X⟩` and `W = ⟨β, X⟩`. -/
theorem isSemimartingaleCovariation_iff_isManifoldCovariation_tensorForm (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {α β : SmoothOneForm I S}
    {Z W : ℝ≥0 → Ω → ℝ} (hZ : IsManifoldStratonovichIntegral I 𝓕 P X α Z) (hW : IsManifoldStratonovichIntegral I 𝓕 P X β W) (V : ℝ≥0 → Ω → ℝ) :
    IsSemimartingaleCovariation 𝓕 P Z W V ↔ IsManifoldCovariation I 𝓕 P X (tensorForm I α β) V := by
  constructor
  · intro hV
    obtain ⟨b, hb⟩ := exists_smoothBilinearForm_eq_tensorForm α β
    obtain ⟨V₀, hV₀⟩ := (exists_isManifoldCovariation_and_unique h𝓕 hZ.isManifoldSemimartingale b).1
    rw [show ⇑b = tensorForm I α β from funext fun x ↦ (hb x).1] at hV₀
    exact FiniteBracket.congr hV₀ (StochasticEquations.IsSemimartingaleCovariation.adapted hV) (FormBracket.indistinguishable h𝓕 hZ hW hV hV₀)
  · intro hV
    obtain ⟨C, hC⟩ := (exists_isSemimartingaleCovariation_and_unique h𝓕 hZ.isContinuousSemimartingale hW.isContinuousSemimartingale).1
    exact isSemimartingaleCovariation_congr h𝓕 hC (Indistinguishable.refl P _) (Indistinguishable.refl P _)
      (FormBracket.indistinguishable h𝓕 hZ hW hC hV)

end FormIntegral

end Kallenberg.Internal.StochasticGeometry
