/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeStopping
-- opened for the private lemma `isContinuousSemimartingale_stoppedProcess`
import all Kallenberg.Internal.StochasticCalculus.SemimartingalesBeforeStopping
public import Kallenberg.Internal.StochasticCalculus.StratonovichIntegral
-- opened for the private lemma `IsContinuousSemimartingale.congr`
import all Kallenberg.Internal.StochasticCalculus.StratonovichIntegral
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.TimeChangeFlatness
public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.StochasticGeometry.ConnectionChecks
public import Kallenberg.Internal.StochasticGeometry.AdaptedTests
public import Kallenberg.Internal.StochasticGeometry.AtlasSeries
public import Kallenberg.Internal.StochasticGeometry.BracketVersions
public import Kallenberg.Internal.StochasticGeometry.CompactStops
public import Kallenberg.Internal.StochasticGeometry.FiniteFisk
public import Kallenberg.Internal.StochasticGeometry.FiskAlgebra
public import Kallenberg.Internal.StochasticGeometry.FiskStopping
public import Mathlib.Data.Fintype.EquivFin

/-! # Auxiliary results: Gluing integrals of one-forms

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldIntegrals`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Finite representations of the prefixes of an atlas series -/

section Prefix

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- Representation of `(∑ r < m, p r) α` as a finite sum over the pairs `(r, i)`, with the explicit
coefficients `p r α(∂_i)` in the coordinates `z r` and the differentials of the global functions
`F r i`. -/
theorem FormVersions.prefixRep_pairs {n : ℕ} {p : ℕ → C^∞⟮I, S; ℝ⟯} {z : ℕ → LocalCoordinates I S n}
    {F : ℕ → Fin n → C^∞⟮I, S; ℝ⟯} (hp : ∀ r, tsupport (p r) ⊆ (z r).source)
    (hF : ∀ r i, ∀ᶠ y in 𝓝ˢ (tsupport (p r)), F r i y = z r y i) (α : SmoothOneForm I S) (m : ℕ) :
    ∃ a : Fin m × Fin n → C^∞⟮I, S; ℝ⟯, (∀ q x, a q x = p q.1 x * α x ((z q.1).coordVector q.2 x)) ∧
      ∀ (x : S) (u : TangentSpace I x), (∑ r ∈ Finset.range m, p r) x * α x u = ∑ q, a q x * mvfderiv I (F q.1 q.2) x u := by
  choose a ha hsum using fun r ↦ AtlasSeries.oneForm_representation (z r) (F r) (p r) (hp r) (hF r) α
  refine ⟨fun q ↦ a q.1 q.2, fun q x ↦ ha _ _ x, fun x u ↦ ?_⟩
  rw [BracketVersions.prefix_apply, Finset.sum_mul, Finset.sum_range, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun r _ ↦ hsum r x u

/-- For every prefix `q = ∑ r < m, p r` of an atlas series, the form `q α` is a finite sum
`∑ i, a i dh i` on the whole manifold, in the form in which `IsManifoldStratonovichIntegral` uses
it. -/
theorem FormVersions.prefixRep {n : ℕ} {p : ℕ → C^∞⟮I, S; ℝ⟯} {z : ℕ → LocalCoordinates I S n}
    {F : ℕ → Fin n → C^∞⟮I, S; ℝ⟯} (hp : ∀ r, tsupport (p r) ⊆ (z r).source)
    (hF : ∀ r i, ∀ᶠ y in 𝓝ˢ (tsupport (p r)), F r i y = z r y i) (α : SmoothOneForm I S) (m : ℕ) :
    ∃ (N : ℕ) (a h : Fin N → C^∞⟮I, S; ℝ⟯), ∀ (x : S) (u : TangentSpace I x),
      (∑ r ∈ Finset.range m, p r) x * α x u = ∑ i, a i x * mvfderiv I (h i) x u := by
  obtain ⟨a, -, hsum⟩ := FormVersions.prefixRep_pairs hp hF α m
  let e := Fintype.equivFin (Fin m × Fin n)
  refine ⟨_, fun i ↦ a (e.symm i), fun i ↦ F (e.symm i).1 (e.symm i).2, fun x u ↦ ?_⟩
  rw [hsum x u]
  exact (e.symm.sum_comp fun q ↦ a q x * mvfderiv I (F q.1 q.2) x u).symm

variable [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- For every smooth form `α` there are smooth functions `q n`, eventually `1` on every compact set,
for which every form `q n α` is a finite sum `∑ i, a i dh i` on the whole manifold. -/
theorem FormVersions.exists_plateaus [Nonempty S] (α : SmoothOneForm I S) :
    ∃ q : ℕ → C^∞⟮I, S; ℝ⟯, (∀ K : Set S, IsCompact K → ∃ M : ℕ, ∀ n ≥ M, ∀ x ∈ K, q n x = 1) ∧
      ∀ n, ∃ (N : ℕ) (a h : Fin N → C^∞⟮I, S; ℝ⟯), ∀ (x : S) (u : TangentSpace I x),
        q n x * α x u = ∑ i, a i x * mvfderiv I (h i) x u := by
  obtain ⟨p, z, F, -, hp, hF, hsum⟩ := AtlasSeries.atlas (I := I) (S := S)
  refine ⟨fun m ↦ ∑ r ∈ Finset.range m, p r, fun K hK ↦ ?_, FormVersions.prefixRep (fun r ↦ (hp r).2) hF α⟩
  obtain ⟨M, hM⟩ := hsum K hK
  exact ⟨M, fun n hn x hx ↦ (BracketVersions.prefix_apply p n x).trans (hM n hn x hx)⟩

end Prefix

/-! ### Versions for forms with plateau representations -/

section Versions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The defining formula of a version of `⟨α, X⟩`, for a finite sum over any finite index type,
possibly empty. -/
theorem FormVersions.integral_eq {X : ℝ≥0 → Ω → S} {α : ∀ x : S, TangentSpace I x →L[ℝ] ℝ} {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsManifoldStratonovichIntegral I 𝓕 P X α Z) {κ : Type*} [Fintype κ] {k : C^∞⟮I, S; ℝ⟯} {a h : κ → C^∞⟮I, S; ℝ⟯}
    {J : κ → ℝ≥0 → Ω → ℝ} (hk : ∀ (x : S) (u : TangentSpace I x), k x * α x u = ∑ i, a i x * mvfderiv I (h i) x u)
    (hJ : ∀ i, IsStratonovichIntegral 𝓕 P (fun t ω ↦ h i (X t ω)) (fun t ω ↦ a i (X t ω)) (J i)) :
    IsStratonovichIntegral 𝓕 P Z (fun t ω ↦ k (X t ω)) fun t ω ↦ ∑ i, J i t ω := by
  let e := Fintype.equivFin κ
  have h1 := hZ.integral_eq _ k (fun i ↦ a (e.symm i)) (fun i ↦ h (e.symm i)) (fun i ↦ J (e.symm i))
    (fun x u ↦ (hk x u).trans (e.symm.sum_comp fun i ↦ a i x * mvfderiv I (h i) x u).symm) fun i ↦ hJ _
  have h2 : (fun t ω ↦ ∑ i, J (e.symm i) t ω) = fun t ω ↦ ∑ i, J i t ω :=
    funext fun t ↦ funext fun ω ↦ e.symm.sum_comp fun i ↦ J i t ω
  exact h2 ▸ h1

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A version of `⟨α, X⟩` stays a version if it is replaced by an indistinguishable process. -/
theorem FormVersions.congr (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {α : ∀ x : S, TangentSpace I x →L[ℝ] ℝ} {Z Z' : ℝ≥0 → Ω → ℝ}
    (hZ : IsManifoldStratonovichIntegral I 𝓕 P X α Z) (hZZ' : Indistinguishable P Z Z') : IsManifoldStratonovichIntegral I 𝓕 P X α Z' where
  isManifoldSemimartingale := hZ.isManifoldSemimartingale
  isContinuousSemimartingale := IsContinuousSemimartingale.congr h𝓕 hZ.isContinuousSemimartingale hZZ'
  zero := by
    filter_upwards [hZ.zero, hZZ'] with ω h0 hω
    rw [← hω 0, h0]
  integral_eq N k a h J hk hJ :=
    FiskAlgebra.congr h𝓕 (hZ.integral_eq N k a h J hk hJ) hZZ' (Indistinguishable.refl P _) (Indistinguishable.refl P _)

/-- On a plateau of the weight, a stopped Fisk–Stratonovich integral is the stopped integrator, if
the integrator is `0` at time `0`. -/
private lemma plateau_zero (h𝓕 : 𝓕.IsCompleteFor P) {Y V T : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (h : IsStratonovichIntegral 𝓕 P Y V T) (hY : ∀ᵐ ω ∂P, Y 0 ω = 0) (hV : ∀ᵐ ω ∂P, τ ω ≠ 0 → ∀ t, stoppedProcess V τ t ω = 1) :
    Indistinguishable P (stoppedProcess T τ) (stoppedProcess Y τ) := by
  filter_upwards [FiskStopping.plateau h𝓕 hτ h hV, hY] with ω h1 h2 t
  rw [h1 t, h2, sub_zero]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] [SecondCountableTopology S]

/-- Localization by plateaus: if the smooth functions `q n` are eventually `1` on every compact set,
there are a localizing sequence `τ n` and indices `φ n`, nondecreasing in `n`, such that `q k(X)`
stopped at `τ n` is constantly `1` where `τ n ≠ 0`, for every `k ≥ φ n`. -/
theorem FormVersions.exists_stops {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) {q : ℕ → C^∞⟮I, S; ℝ⟯}
    (hq1 : ∀ K : Set S, IsCompact K → ∃ M : ℕ, ∀ n ≥ M, ∀ x ∈ K, q n x = 1) :
    ∃ (τ : ℕ → Ω → WithTop ℝ≥0) (φ : ℕ → ℕ), IsLocalizingSequence 𝓕 τ P ∧ Monotone φ ∧
      ∀ n, ∀ k ≥ φ n, ∀ᵐ ω ∂P, τ n ω ≠ 0 → ∀ t, stoppedProcess (fun t ω ↦ q k (X t ω)) (τ n) t ω = 1 := by
  let : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K, τ, -, hK, hτ, hKτ⟩ := CompactStops.exhaust (IsManifoldSemimartingale_adapted hX) hX.continuous isOpen_univ
    (.of_forall fun _ _ ↦ Set.mem_univ _)
  choose M hM using fun n ↦ hq1 (K n) (hK n).1
  refine ⟨τ, fun n ↦ (Finset.range (n + 1)).sup M, hτ, fun i j hij ↦ Finset.sup_mono (Finset.range_mono (by omega)), fun n k hk ↦ ?_⟩
  filter_upwards [hKτ] with ω hω h0 t
  exact hM n k ((Finset.le_sup (Finset.self_mem_range_succ n)).trans hk) _ (hω n h0 t)

/-- Two processes `Y` and `Y'` that are almost surely `0` at time `0` are indistinguishable if, for
all functions `q n` of a sequence that is eventually `1` on every compact set, `∫ q n(X) ∘ dY` and
`∫ q n(X) ∘ dY'` have a common version. -/
theorem FormVersions.erase (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) {q : ℕ → C^∞⟮I, S; ℝ⟯}
    (hq1 : ∀ K : Set S, IsCompact K → ∃ M : ℕ, ∀ n ≥ M, ∀ x ∈ K, q n x = 1) {Y Y' : ℝ≥0 → Ω → ℝ} (hY : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (hY' : ∀ᵐ ω ∂P, Y' 0 ω = 0) (h : ∀ n, ∃ T, IsStratonovichIntegral 𝓕 P Y (fun t ω ↦ q n (X t ω)) T ∧
      IsStratonovichIntegral 𝓕 P Y' (fun t ω ↦ q n (X t ω)) T) : Indistinguishable P Y Y' := by
  obtain ⟨τ, φ, hτ, -, hφ⟩ := FormVersions.exists_stops hX hq1
  refine CompactStops.glue hτ fun n ↦ ?_
  obtain ⟨T, hT, hT'⟩ := h (φ n)
  exact (plateau_zero h𝓕 (hτ.isStoppingTime n) hT hY (hφ n _ le_rfl)).symm.trans
    (plateau_zero h𝓕 (hτ.isStoppingTime n) hT' hY' (hφ n _ le_rfl))

/-- Uniqueness of the versions of `⟨α, X⟩` for a family `α` of linear forms that need not be smooth:
it is enough that there are smooth functions `q n`, eventually `1` on every compact set, for which
every `q n α` is a finite sum `∑ i, a i dh i`. -/
theorem FormVersions.uniqueness (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {α : ∀ x : S, TangentSpace I x →L[ℝ] ℝ} {q : ℕ → C^∞⟮I, S; ℝ⟯}
    (hq1 : ∀ K : Set S, IsCompact K → ∃ M : ℕ, ∀ n ≥ M, ∀ x ∈ K, q n x = 1)
    (hq : ∀ n, ∃ (N : ℕ) (a h : Fin N → C^∞⟮I, S; ℝ⟯), ∀ (x : S) (u : TangentSpace I x), q n x * α x u = ∑ i, a i x * mvfderiv I (h i) x u)
    {Z Z' : ℝ≥0 → Ω → ℝ} (hZ : IsManifoldStratonovichIntegral I 𝓕 P X α Z) (hZ' : IsManifoldStratonovichIntegral I 𝓕 P X α Z') :
    Indistinguishable P Z Z' := by
  have hX := hZ.isManifoldSemimartingale
  refine FormVersions.erase h𝓕 hX hq1 hZ.zero hZ'.zero fun n ↦ ?_
  obtain ⟨N, a, h, hrep⟩ := hq n
  choose J hJ using fun i ↦ (Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕 (hX.isContinuousSemimartingale (a i))
    (hX.isContinuousSemimartingale (h i))).1
  exact ⟨_, hZ.integral_eq N _ a h J hrep hJ, hZ'.integral_eq N _ a h J hrep hJ⟩

/-- Version criterion for a family `α` of linear forms with plateau representations, as in
`FormVersions.uniqueness`: a process is a version of `⟨α, X⟩` iff it is adapted and
indistinguishable from a given version. -/
theorem FormVersions.version_iff (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} {α : ∀ x : S, TangentSpace I x →L[ℝ] ℝ} {q : ℕ → C^∞⟮I, S; ℝ⟯}
    (hq1 : ∀ K : Set S, IsCompact K → ∃ M : ℕ, ∀ n ≥ M, ∀ x ∈ K, q n x = 1)
    (hq : ∀ n, ∃ (N : ℕ) (a h : Fin N → C^∞⟮I, S; ℝ⟯), ∀ (x : S) (u : TangentSpace I x), q n x * α x u = ∑ i, a i x * mvfderiv I (h i) x u)
    {Z Z' : ℝ≥0 → Ω → ℝ} (hZ : IsManifoldStratonovichIntegral I 𝓕 P X α Z) :
    IsManifoldStratonovichIntegral I 𝓕 P X α Z' ↔ Adapted 𝓕 Z' ∧ Indistinguishable P Z' Z :=
  ⟨fun hZ' ↦ ⟨IsContinuousSemimartingale.adapted hZ'.isContinuousSemimartingale,FormVersions.uniqueness h𝓕 hq1 hq hZ' hZ⟩,
    fun h ↦ FormVersions.congr h𝓕 hZ h.2.symm⟩

variable [BoundarylessManifold I S]

/-- Comparison of two localizations of one family `α` of linear forms: if `k α = ∑ i, a i dh i` and
`k' α = ∑ j, a' j dh' j` are finite sums with integrals `W = ∑ i, ∫ a i(X) ∘ d(h i(X))` and
`W' = ∑ j, ∫ a' j(X) ∘ d(h' j(X))`, then `∫ k'(X) ∘ dW` and `∫ k(X) ∘ dW'` have a common version. -/
theorem FormVersions.cross (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    {α : ∀ x : S, TangentSpace I x →L[ℝ] ℝ} {κ κ' : Type*} [Fintype κ] [Fintype κ'] {k k' : C^∞⟮I, S; ℝ⟯} {a h : κ → C^∞⟮I, S; ℝ⟯}
    {a' h' : κ' → C^∞⟮I, S; ℝ⟯} {J : κ → ℝ≥0 → Ω → ℝ} {J' : κ' → ℝ≥0 → Ω → ℝ}
    (hk : ∀ (x : S) (u : TangentSpace I x), k x * α x u = ∑ i, a i x * mvfderiv I (h i) x u)
    (hk' : ∀ (x : S) (u : TangentSpace I x), k' x * α x u = ∑ j, a' j x * mvfderiv I (h' j) x u)
    (hJ : ∀ i, IsStratonovichIntegral 𝓕 P (fun t ω ↦ h i (X t ω)) (fun t ω ↦ a i (X t ω)) (J i))
    (hJ' : ∀ j, IsStratonovichIntegral 𝓕 P (fun t ω ↦ h' j (X t ω)) (fun t ω ↦ a' j (X t ω)) (J' j)) :
    ∃ T, IsStratonovichIntegral 𝓕 P (fun t ω ↦ ∑ i, J i t ω) (fun t ω ↦ k' (X t ω)) T ∧
      IsStratonovichIntegral 𝓕 P (fun t ω ↦ ∑ j, J' j t ω) (fun t ω ↦ k (X t ω)) T := by
  have sm := hX.isContinuousSemimartingale
  choose T hT using fun i ↦ (Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕 (sm (k' * a i)) (sm (h i))).1
  choose T' hT' using fun j ↦ (Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕 (sm (k * a' j)) (sm (h' j))).1
  have h1 := FiskAlgebra.sumLeft h𝓕 (sm k') fun i ↦
    (Kallenberg.isStratonovichIntegral_assoc h𝓕 (sm k') (sm (a i)) (sm (h i)) (hJ i) (T i)).2 (hT i)
  have h2 := FiskAlgebra.sumLeft h𝓕 (sm k) fun j ↦
    (Kallenberg.isStratonovichIntegral_assoc h𝓕 (sm k) (sm (a' j)) (sm (h' j)) (hJ' j) (T' j)).2 (hT' j)
  have h3 : Indistinguishable P (fun t ω ↦ ∑ i, T i t ω) fun t ω ↦ ∑ j, T' j t ω := by
    refine FiniteFisk.comparison h𝓕 hX (fun x u ↦ ?_) hT hT'
    have e1 : ∑ i, (k' * a i) x * mvfderiv I (h i) x u = k' x * (k x * α x u) := by
      rw [hk x u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
    have e2 : ∑ j, (k * a' j) x * mvfderiv I (h' j) x u = k x * (k' x * α x u) := by
      rw [hk' x u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
    rw [e1, e2, mul_left_comm]
  exact ⟨_, h1, FiskAlgebra.congr h𝓕 h2 (Indistinguishable.refl P _) (Indistinguishable.refl P _) h3.symm⟩

/-- Existence of a version of `⟨α, X⟩` for a family `α` of linear forms with plateau
representations, as in `FormVersions.uniqueness`. The integrals for the forms `q n α` agree with
each other up to stopping times that tend to infinity, and they are glued into one process. -/
theorem FormVersions.existence (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    {α : ∀ x : S, TangentSpace I x →L[ℝ] ℝ} {q : ℕ → C^∞⟮I, S; ℝ⟯}
    (hq1 : ∀ K : Set S, IsCompact K → ∃ M : ℕ, ∀ n ≥ M, ∀ x ∈ K, q n x = 1)
    (hq : ∀ n, ∃ (N : ℕ) (a h : Fin N → C^∞⟮I, S; ℝ⟯), ∀ (x : S) (u : TangentSpace I x), q n x * α x u = ∑ i, a i x * mvfderiv I (h i) x u) :
    ∃ Z : ℝ≥0 → Ω → ℝ, IsManifoldStratonovichIntegral I 𝓕 P X α Z := by
  have sm := hX.isContinuousSemimartingale
  obtain ⟨τ, φ, hτ, hφm, hφ⟩ := FormVersions.exists_stops hX hq1
  choose N a h hrep using hq
  choose J hJ using fun n i ↦ (Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕 (sm (a n i)) (sm (h n i))).1
  have hsum0 : ∀ {M : ℕ} {a h : Fin M → C^∞⟮I, S; ℝ⟯} {J : Fin M → ℝ≥0 → Ω → ℝ},
      (∀ i, IsStratonovichIntegral 𝓕 P (fun t ω ↦ h i (X t ω)) (fun t ω ↦ a i (X t ω)) (J i)) → ∀ᵐ ω ∂P, ∑ i, J i 0 ω = 0 := by
    intro M a h J hJ
    filter_upwards [ae_all_iff.2 fun i ↦ FiniteFisk.zero_time (hJ i)] with ω hω
    exact Finset.sum_eq_zero fun i _ ↦ hω i
  -- the integral of the localized form `q (φ n) α`
  let W : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ ∑ i, J (φ n) i t ω
  have hW0 : ∀ n, ∀ᵐ ω ∂P, W n 0 ω = 0 := fun n ↦ hsum0 (hJ (φ n))
  have hWs : ∀ n, IsContinuousSemimartingale 𝓕 P (W n) := fun n ↦ by
    obtain ⟨T, hT, -⟩ := FormVersions.cross h𝓕 hX (hrep (φ n)) (hrep (φ n)) (hJ (φ n)) (hJ (φ n))
    exact (FiniteFisk.semimartingales h𝓕 hT).1
  have hcons : ∀ n, Indistinguishable P (stoppedProcess (W n) (τ n)) (stoppedProcess (W (n + 1)) (τ n)) := fun n ↦ by
    obtain ⟨T, hT, hT'⟩ := FormVersions.cross h𝓕 hX (hrep (φ n)) (hrep (φ (n + 1))) (hJ (φ n)) (hJ (φ (n + 1)))
    exact (plateau_zero h𝓕 (hτ.isStoppingTime n) hT (hW0 n) (hφ n _ (hφm n.le_succ))).symm.trans
      (plateau_zero h𝓕 (hτ.isStoppingTime n) hT' (hW0 (n + 1)) (hφ n _ le_rfl))
  obtain ⟨Z, hZ, -⟩ := exists_glue h𝓕 hτ hcons
  have hZs : IsContinuousSemimartingale 𝓕 P Z := isContinuousSemimartingale_of_forall_stoppedProcess h𝓕 hτ fun n ↦
    IsContinuousSemimartingale.congr h𝓕 (isContinuousSemimartingale_stoppedProcess h𝓕 (hWs n) (hτ.isStoppingTime n)) (hZ n).symm
  refine ⟨Z, hX, hZs, ?_, fun N' k a' h' J' hk hJ' ↦ ?_⟩
  · filter_upwards [hZ 0, hW0 0] with ω h1 h2
    have h3 := h1 0
    rwa [stoppedProcess_zero_time, stoppedProcess_zero_time, h2] at h3
  · obtain ⟨R, hR⟩ := (Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕 (sm k) hZs).1
    refine FiskAlgebra.congr h𝓕 hR (Indistinguishable.refl P _) (Indistinguishable.refl P _) (CompactStops.glue hτ fun n ↦ ?_)
    obtain ⟨T, hT, hT'⟩ := FormVersions.cross h𝓕 hX (hrep (φ n)) hk (hJ (φ n)) hJ'
    have h1 : Indistinguishable P (stoppedProcess R (τ n)) (stoppedProcess T (τ n)) :=
      FiniteFisk.unique h𝓕 (FiskAlgebra.congr h𝓕 (FiskStopping.stop h𝓕 (hτ.isStoppingTime n) hR) (hZ n) (Indistinguishable.refl P _)
        (Indistinguishable.refl P _)) (FiskStopping.stop h𝓕 (hτ.isStoppingTime n) hT)
    exact h1.trans (plateau_zero h𝓕 (hτ.isStoppingTime n) hT' (hsum0 hJ') (hφ n _ le_rfl))

end Versions

/-! ### The integral of a smooth form -/

section FormIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], formula (3) of Chapter 35: for a semimartingale `X` in `S` and any smooth form
`α`, the integral `⟨α, X⟩` exists, and two versions of it are equal almost surely, at all times
together. A process is a version iff it is adapted and equal to a version almost surely, at all
times together. -/
theorem exists_isManifoldStratonovichIntegral_and_unique (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (α : SmoothOneForm I S) :
    (∃ Z : ℝ≥0 → Ω → ℝ, IsManifoldStratonovichIntegral I 𝓕 P X α Z) ∧
      ∀ Z Z' : ℝ≥0 → Ω → ℝ, IsManifoldStratonovichIntegral I 𝓕 P X α Z →
        (IsManifoldStratonovichIntegral I 𝓕 P X α Z' ↔ Adapted 𝓕 Z' ∧ Indistinguishable P Z' Z) := by
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have : Nonempty S := ⟨X 0 ω₀⟩
  obtain ⟨q, hq1, hq⟩ := FormVersions.exists_plateaus α
  exact ⟨FormVersions.existence h𝓕 hX hq1 hq, fun _ _ hZ ↦ FormVersions.version_iff h𝓕 hq1 hq hZ⟩

end FormIntegral

end Kallenberg.Internal.StochasticGeometry
