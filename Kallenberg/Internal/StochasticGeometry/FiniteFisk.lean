/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.Internal.StochasticCalculus.ItoCanonicalDecomposition
public import Kallenberg.StochasticCalculus.Ito
public import Kallenberg.Internal.StochasticEquations.SolutionSemimartingaleIntegrals
public import Kallenberg.StochasticGeometry.ConnectionChecks
public import Kallenberg.Internal.StochasticGeometry.AdaptedTests
public import Kallenberg.Internal.StochasticGeometry.AtlasSeries
public import Kallenberg.Internal.StochasticGeometry.CompactStops
public import Kallenberg.Internal.StochasticGeometry.CoordinateFrame
public import Kallenberg.Internal.StochasticGeometry.FiniteBracket
public import Kallenberg.Internal.StochasticGeometry.FiskAlgebra
public import Kallenberg.Internal.StochasticGeometry.FiskStopping
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff

/-! # Auxiliary results: Independence for one-forms

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.ManifoldIntegrals`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

namespace FiniteFisk

/-! ### Fisk–Stratonovich integrals of real processes -/

section Scalar

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The product of two continuous semimartingales is a continuous semimartingale. -/
theorem mul (h𝓕 : 𝓕.IsCompleteFor P) {V W : ℝ≥0 → Ω → ℝ} (hV : IsContinuousSemimartingale 𝓕 P V)
    (hW : IsContinuousSemimartingale 𝓕 P W) : IsContinuousSemimartingale 𝓕 P fun t ω ↦ V t ω * W t ω := by
  have hX : IsVectorContinuousSemimartingale 𝓕 P fun t ω ↦ ![V t ω, W t ω] := by
    intro i
    fin_cases i
    · simpa using hV
    · simpa using hW
  have hf : ContDiff ℝ 2 fun x : Fin 2 → ℝ ↦ x 0 * x 1 := by fun_prop
  simpa using Kallenberg.Internal.StochasticCalculus.isContinuousSemimartingale_comp h𝓕 hX hf

/-- The integrator, the integrand and the value of a Fisk–Stratonovich integral are continuous
semimartingales. -/
theorem semimartingales (h𝓕 : 𝓕.IsCompleteFor P) {Y V Z : ℝ≥0 → Ω → ℝ} (h : IsStratonovichIntegral 𝓕 P Y V Z) :
    IsContinuousSemimartingale 𝓕 P Y ∧ IsContinuousSemimartingale 𝓕 P V ∧ IsContinuousSemimartingale 𝓕 P Z := by
  obtain ⟨I, C, hI, hC, -⟩ := id h
  have hY := (Kallenberg.Internal.StochasticCalculus.IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 hI).1
  obtain ⟨M, A, N, B, hV, -, -⟩ := hC
  have hV' : IsContinuousSemimartingale 𝓕 P V := ⟨M, A, hV⟩
  exact ⟨hY, hV', ((Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕 hV' hY).2 Z Z h h).2⟩

/-- Two versions of a Fisk–Stratonovich integral are indistinguishable. -/
theorem unique (h𝓕 : 𝓕.IsCompleteFor P) {Y V Z Z' : ℝ≥0 → Ω → ℝ} (h : IsStratonovichIntegral 𝓕 P Y V Z)
    (h' : IsStratonovichIntegral 𝓕 P Y V Z') : Indistinguishable P Z Z' :=
  have hs := semimartingales h𝓕 h
  ((Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕 hs.2.1 hs.1).2 Z Z' h h').1

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A Fisk–Stratonovich integral is almost surely `0` at time `0`. -/
theorem zero_time {Y V Z : ℝ≥0 → Ω → ℝ} (h : IsStratonovichIntegral 𝓕 P Y V Z) : ∀ᵐ ω ∂P, Z 0 ω = 0 := by
  obtain ⟨I, C, hI, hC, hZ⟩ := h
  filter_upwards [Kallenberg.Internal.StochasticEquations.IsSemimartingaleIntegral.zero_time hI,
    Kallenberg.Internal.StochasticEquations.IsSemimartingaleCovariation.zero_time hC, hZ] with ω h1 h2 h3
  rw [h3 0, h1, h2]
  simp

/-- Fisk–Stratonovich integration is additive in the integrator, for two integrators. -/
theorem add_integrator (h𝓕 : 𝓕.IsCompleteFor P) {Y Y' V Z Z' : ℝ≥0 → Ω → ℝ} (h : IsStratonovichIntegral 𝓕 P Y V Z)
    (h' : IsStratonovichIntegral 𝓕 P Y' V Z') :
    IsStratonovichIntegral 𝓕 P (fun t ω ↦ Y t ω + Y' t ω) V fun t ω ↦ Z t ω + Z' t ω := by
  have h1 := FiskAlgebra.sumLeft h𝓕 (Y := ![Y, Y']) (Z := ![Z, Z']) (semimartingales h𝓕 h).2.1 (by
    intro i
    fin_cases i
    · simpa using h
    · simpa using h')
  simpa [Fin.sum_univ_two] using h1

/-- The Fisk–Stratonovich integral against the zero process is `0`. -/
theorem zero_integrator (h𝓕 : 𝓕.IsCompleteFor P) {V : ℝ≥0 → Ω → ℝ} (hV : IsContinuousSemimartingale 𝓕 P V) :
    IsStratonovichIntegral 𝓕 P (fun _ _ ↦ 0) V fun _ _ ↦ 0 := by
  simpa using FiskAlgebra.sumLeft h𝓕 (ι := Fin 0) (Y := fun _ _ _ ↦ 0) (Z := fun _ _ _ ↦ 0) hV fun i ↦ i.elim0

/-- The Fisk–Stratonovich integral of the zero process is `0`. -/
theorem zero_integrand (h𝓕 : 𝓕.IsCompleteFor P) {Y : ℝ≥0 → Ω → ℝ} (hY : IsContinuousSemimartingale 𝓕 P Y) :
    IsStratonovichIntegral 𝓕 P Y (fun _ _ ↦ 0) fun _ _ ↦ 0 := by
  simpa using FiskAlgebra.sumRight h𝓕 (ι := Fin 0) (V := fun _ _ _ ↦ 0) (Z := fun _ _ _ ↦ 0) hY fun i ↦ i.elim0

/-- Subtracting the initial value of the integrator does not change a Fisk–Stratonovich integral. -/
theorem centered_iff (h𝓕 : 𝓕.IsCompleteFor P) {Y V : ℝ≥0 → Ω → ℝ} (hY : IsContinuousSemimartingale 𝓕 P Y)
    (hV : IsContinuousSemimartingale 𝓕 P V) (Z : ℝ≥0 → Ω → ℝ) :
    IsStratonovichIntegral 𝓕 P (fun t ω ↦ Y t ω - Y 0 ω) V Z ↔ IsStratonovichIntegral 𝓕 P Y V Z := by
  have h1 := FiskAlgebra.one h𝓕 hY
  simpa using Kallenberg.isStratonovichIntegral_assoc h𝓕 hV (semimartingales h𝓕 h1).2.1 hY h1 Z

/-- Weighted chain reduction: for a continuous semimartingale `Y` in `ℝ^d`, a smooth function `φ` on
`ℝ^d` and a real continuous semimartingale `A`, `∫ A ∘ d(φ(Y)) = ∑ i, ∫ (A ∂ᵢφ(Y)) ∘ dYᵢ`. The
integrals `G i` on the right are given, and their sum is a version of the integral on the left. -/
theorem chain (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {Y : ℝ≥0 → Ω → Fin d → ℝ} (hY : IsVectorContinuousSemimartingale 𝓕 P Y)
    {φ : (Fin d → ℝ) → ℝ} (hφ : ContDiff ℝ ∞ φ) {A : ℝ≥0 → Ω → ℝ} (hA : IsContinuousSemimartingale 𝓕 P A)
    {G : Fin d → ℝ≥0 → Ω → ℝ}
    (hG : ∀ i, IsStratonovichIntegral 𝓕 P (fun t ω ↦ Y t ω i) (fun t ω ↦ A t ω * partialDeriv i φ (Y t ω)) (G i)) :
    IsStratonovichIntegral 𝓕 P (fun t ω ↦ φ (Y t ω)) A fun t ω ↦ ∑ i, G i t ω := by
  obtain ⟨h1, h2⟩ := Kallenberg.stratonovich_formula h𝓕 hY (hφ.of_le (by simp))
  choose J hJ using fun i ↦ (Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕 (h1 i) (hY i)).1
  have h3 := FiskAlgebra.sumLeft h𝓕 hA fun i ↦
    (Kallenberg.isStratonovichIntegral_assoc h𝓕 hA (h1 i) (hY i) (hJ i) (G i)).2 (hG i)
  refine (centered_iff h𝓕 (Kallenberg.Internal.StochasticCalculus.isContinuousSemimartingale_comp h𝓕 hY (hφ.of_le (by simp))) hA _).1
    (FiskAlgebra.congr h𝓕 h3 ?_ (Indistinguishable.refl P _) (Indistinguishable.refl P _))
  filter_upwards [h2 J hJ] with ω hω t
  rw [hω t]
  ring

end Scalar

/-! ### Integrals of smooth functions along a semimartingale in a manifold -/

section Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Locality in the integrator: if the smooth functions `f` and `g` agree near the compact support
of `p`, then `∫ p(X) A ∘ d(f(X))` and `∫ p(X) A ∘ d(g(X))` have the same versions, for every real
continuous semimartingale `A`. -/
theorem locality (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) {p f g : C^∞⟮I, S; ℝ⟯}
    (hp : HasCompactSupport p) (hfg : ∀ᶠ y in 𝓝ˢ (tsupport p), f y = g y) {A Z : ℝ≥0 → Ω → ℝ}
    (hA : IsContinuousSemimartingale 𝓕 P A)
    (h : IsStratonovichIntegral 𝓕 P (fun t ω ↦ f (X t ω)) (fun t ω ↦ p (X t ω) * A t ω) Z) :
    IsStratonovichIntegral 𝓕 P (fun t ω ↦ g (X t ω)) (fun t ω ↦ p (X t ω) * A t ω) Z := by
  obtain ⟨U, hU, hpU, hUe⟩ := mem_nhdsSet_iff_exists.1 hfg
  obtain ⟨r, -, hrU, -, hr1⟩ := SmoothCutoff.cutoff I hp.isCompact hU hpU
  let k : C^∞⟮I, S; ℝ⟯ := g - f
  have hk : ∀ y, k y = g y - f y := fun _ ↦ rfl
  have hrk : ∀ y, r y * k y = 0 := by
    intro y
    by_cases hy : y ∈ tsupport r
    · rw [hk, show f y = g y from hUe (hrU hy), sub_self, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hpk : ∀ y, p y * k y = 0 := by
    intro y
    by_cases hy : y ∈ tsupport p
    · rw [hk, show f y = g y from hUe (hpU hy), sub_self, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hpr : ∀ y, p y * r y = p y := by
    intro y
    by_cases hy : y ∈ tsupport p
    · rw [show r y = 1 from hr1.self_of_nhdsSet y hy, mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have sk := hX.isContinuousSemimartingale k
  have sr := hX.isContinuousSemimartingale r
  have sW := mul h𝓕 (hX.isContinuousSemimartingale p) hA
  obtain ⟨U1, hU1⟩ := (Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕 sr sk).1
  obtain ⟨U2, hU2⟩ := (Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕 sk sr).1
  obtain ⟨T1, hT1⟩ := (Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕 sW (semimartingales h𝓕 hU1).2.2).1
  obtain ⟨T2, hT2⟩ := (Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕 sW (semimartingales h𝓕 hU2).2.2).1
  -- the two reverse integrals of `r(X)` and `k(X)` add up to zero
  have h0 : Indistinguishable P (fun t ω ↦ U1 t ω + U2 t ω) fun _ _ ↦ 0 := by
    filter_upwards [FiskStopping.product h𝓕 hU1 hU2] with ω hω t
    rw [hω t, hrk, hrk, sub_zero]
  have h1 : Indistinguishable P (fun t ω ↦ T1 t ω + T2 t ω) fun _ _ ↦ 0 :=
    unique h𝓕 (FiskAlgebra.congr h𝓕 (add_integrator h𝓕 hT1 hT2) h0 (Indistinguishable.refl P _) (Indistinguishable.refl P _))
      (zero_integrator h𝓕 sW)
  have h2 : Indistinguishable P T2 fun _ _ ↦ 0 := by
    refine unique h𝓕 (FiskAlgebra.congr h𝓕 ((Kallenberg.isStratonovichIntegral_assoc h𝓕 sW sk sr hU2 T2).1 hT2)
      (Indistinguishable.refl P _) (.of_forall fun ω t ↦ ?_) (Indistinguishable.refl P _)) (zero_integrand h𝓕 sr)
    change p (X t ω) * A t ω * k (X t ω) = 0
    rw [mul_right_comm, hpk, zero_mul]
  have h3 : IsStratonovichIntegral 𝓕 P (fun t ω ↦ k (X t ω)) (fun t ω ↦ p (X t ω) * A t ω) T1 := by
    refine FiskAlgebra.congr h𝓕 ((Kallenberg.isStratonovichIntegral_assoc h𝓕 sW sr sk hU1 T1).1 hT1)
      (Indistinguishable.refl P _) (.of_forall fun ω t ↦ ?_) (Indistinguishable.refl P _)
    change p (X t ω) * A t ω * r (X t ω) = p (X t ω) * A t ω
    rw [mul_right_comm, hpr]
  refine FiskAlgebra.congr h𝓕 (add_integrator h𝓕 h h3) (.of_forall fun ω t ↦ ?_) (Indistinguishable.refl P _) ?_
  · change f (X t ω) + k (X t ω) = g (X t ω)
    rw [hk]
    ring
  · filter_upwards [h1, h2] with ω e1 e2 t
    have := e1 t
    rw [e2 t, add_zero] at this
    rw [this, add_zero]

/-- Reduction of a finite list to the coordinate integrals of one patch: for `α = ∑ k, a k dh k`,
the integral of `p(X)` against `∑ k, ∫ a k(X) ∘ d(h k(X))` is `∑ i, ∫ (p α(∂ᵢ))(X) ∘ d(F i(X))`, if
`p` has compact support in the domain of the coordinates and the smooth functions `F i` agree with
the coordinates near this support. The index type of the list may be empty. -/
theorem patch (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) {n : ℕ} (z : LocalCoordinates I S n)
    {F : Fin n → C^∞⟮I, S; ℝ⟯} {p : C^∞⟮I, S; ℝ⟯} (hp : HasCompactSupport p) (hpz : tsupport p ⊆ z.source)
    (hF : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport p), F i y = z y i) {κ : Type*} [Fintype κ] {a h : κ → C^∞⟮I, S; ℝ⟯} {J : κ → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ k, IsStratonovichIntegral 𝓕 P (fun t ω ↦ h k (X t ω)) (fun t ω ↦ a k (X t ω)) (J k)) :
    ∃ G : Fin n → ℝ≥0 → Ω → ℝ,
      (∀ i, IsStratonovichIntegral 𝓕 P (fun t ω ↦ F i (X t ω))
        (fun t ω ↦ p (X t ω) * ∑ k, a k (X t ω) * mvfderiv I (h k) (X t ω) (z.coordVector i (X t ω))) (G i)) ∧
      IsStratonovichIntegral 𝓕 P (fun t ω ↦ ∑ k, J k t ω) (fun t ω ↦ p (X t ω)) fun t ω ↦ ∑ i, G i t ω := by
  choose φ hφ hhφ hdφ using fun k ↦ FiniteBracket.exists_extension z hp.isCompact hpz hF (h k)
  have sp := hX.isContinuousSemimartingale p
  have sF : IsVectorContinuousSemimartingale 𝓕 P fun t ω i ↦ F i (X t ω) := fun i ↦ hX.isContinuousSemimartingale (F i)
  have sW : ∀ k, IsContinuousSemimartingale 𝓕 P fun t ω ↦ p (X t ω) * a k (X t ω) := fun k ↦
    mul h𝓕 sp (hX.isContinuousSemimartingale (a k))
  choose Q hQ using fun k i ↦ (Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕
    (mul h𝓕 (sW k) ((Kallenberg.stratonovich_formula h𝓕 sF ((hφ k).of_le (by simp))).1 i)) (sF i)).1
  refine ⟨fun i t ω ↦ ∑ k, Q k i t ω, fun i ↦ ?_, ?_⟩
  · refine FiskAlgebra.congr h𝓕 (FiskAlgebra.sumRight h𝓕 (sF i) fun k ↦ hQ k i) (Indistinguishable.refl P _)
      (.of_forall fun ω t ↦ ?_) (Indistinguishable.refl P _)
    change ∑ k, p (X t ω) * a k (X t ω) * partialDeriv i (φ k) (fun l ↦ F l (X t ω)) =
      p (X t ω) * ∑ k, a k (X t ω) * mvfderiv I (h k) (X t ω) (z.coordVector i (X t ω))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hx : X t ω ∈ tsupport p
    · rw [hdφ k _ hx i, mul_assoc]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · have h1 : ∀ k, IsStratonovichIntegral 𝓕 P (J k) (fun t ω ↦ p (X t ω)) fun t ω ↦ ∑ i, Q k i t ω := by
      intro k
      refine (Kallenberg.isStratonovichIntegral_assoc h𝓕 sp (hX.isContinuousSemimartingale (a k))
        (hX.isContinuousSemimartingale (h k)) (hJ k) _).2 ?_
      exact locality h𝓕 hX (f := smoothComp (φ k) (hφ k) F) hp ((hhφ k).mono fun y hy ↦ hy.symm)
        (hX.isContinuousSemimartingale (a k)) (chain h𝓕 sF (hφ k) (sW k) (hQ k))
    refine FiskAlgebra.congr h𝓕 (FiskAlgebra.sumLeft h𝓕 sp h1) (Indistinguishable.refl P _) (Indistinguishable.refl P _)
      (.of_forall fun ω t ↦ Finset.sum_comm)

variable [BoundarylessManifold I S] [SecondCountableTopology S]

omit [BoundarylessManifold I S] in
/-- Two processes `Y` and `Y'` that are almost surely `0` at time `0` are indistinguishable if, for
all functions `p r` of a sequence whose partial sums are eventually `1` on every compact set,
`∫ p r(X) ∘ dY` and `∫ p r(X) ∘ dY'` have a common version. -/
theorem erase (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) {p : ℕ → C^∞⟮I, S; ℝ⟯}
    (hsum : ∀ K : Set S, IsCompact K → ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ K, (∑ r ∈ Finset.range m, p r x) = 1)
    {Y Y' : ℝ≥0 → Ω → ℝ} (hY : ∀ᵐ ω ∂P, Y 0 ω = 0) (hY' : ∀ᵐ ω ∂P, Y' 0 ω = 0)
    (h : ∀ r, ∃ T, IsStratonovichIntegral 𝓕 P Y (fun t ω ↦ p r (X t ω)) T ∧
      IsStratonovichIntegral 𝓕 P Y' (fun t ω ↦ p r (X t ω)) T) : Indistinguishable P Y Y' := by
  let : MeasurableSpace S := borel S
  have : BorelSpace S := ⟨rfl⟩
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K, τ, -, hK, hτ, hKτ⟩ := CompactStops.exhaust (IsManifoldSemimartingale_adapted hX) hX.continuous isOpen_univ
    (.of_forall fun _ _ ↦ Set.mem_univ _)
  choose T hT hT' using h
  refine CompactStops.glue hτ fun n ↦ ?_
  obtain ⟨N, hN⟩ := hsum (K n) (hK n).1
  have hp : ∀ᵐ ω ∂P, τ n ω ≠ 0 → ∀ t, stoppedProcess (fun t ω ↦ ∑ r : Fin N, p r (X t ω)) (τ n) t ω = 1 := by
    filter_upwards [hKτ] with ω hω h0 t
    have h1 := hN N le_rfl _ (hω n h0 t)
    rw [Finset.sum_range] at h1
    exact h1
  have h1 := FiskStopping.plateau h𝓕 (hτ.isStoppingTime n)
    (FiskAlgebra.sumRight h𝓕 (semimartingales h𝓕 (hT 0)).1 fun r : Fin N ↦ hT r) hp
  have h2 := FiskStopping.plateau h𝓕 (hτ.isStoppingTime n)
    (FiskAlgebra.sumRight h𝓕 (semimartingales h𝓕 (hT' 0)).1 fun r : Fin N ↦ hT' r) hp
  filter_upwards [h1, h2, hY, hY'] with ω e1 e2 e3 e4 t
  have e5 := (e1 t).symm.trans (e2 t)
  rwa [e3, e4, sub_zero, sub_zero] at e5

/-- Comparison of two finite lists: if `∑ k, a k dh k = ∑ l, a' l dh' l` on `S`, then
`∑ k, ∫ a k(X) ∘ d(h k(X))` and `∑ l, ∫ a' l(X) ∘ d(h' l(X))` are equal almost surely, at all times
together, whatever the versions of the integrals. The index types may be empty. -/
theorem comparison (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) {κ κ' : Type*} [Fintype κ]
    [Fintype κ'] {a h : κ → C^∞⟮I, S; ℝ⟯} {a' h' : κ' → C^∞⟮I, S; ℝ⟯} {J : κ → ℝ≥0 → Ω → ℝ} {J' : κ' → ℝ≥0 → Ω → ℝ}
    (hah : ∀ (x : S) (u : TangentSpace I x), ∑ k, a k x * mvfderiv I (h k) x u = ∑ l, a' l x * mvfderiv I (h' l) x u)
    (hJ : ∀ k, IsStratonovichIntegral 𝓕 P (fun t ω ↦ h k (X t ω)) (fun t ω ↦ a k (X t ω)) (J k))
    (hJ' : ∀ l, IsStratonovichIntegral 𝓕 P (fun t ω ↦ h' l (X t ω)) (fun t ω ↦ a' l (X t ω)) (J' l)) :
    Indistinguishable P (fun t ω ↦ ∑ k, J k t ω) fun t ω ↦ ∑ l, J' l t ω := by
  obtain ⟨ω₀⟩ : Nonempty Ω := P.nonempty_of_neZero
  have : Nonempty S := ⟨X 0 ω₀⟩
  obtain ⟨p, z, F, -, hp, hF, hsum⟩ := AtlasSeries.atlas (I := I) (S := S)
  refine erase h𝓕 hX hsum ?_ ?_ fun r ↦ ?_
  · filter_upwards [ae_all_iff.2 fun k ↦ zero_time (hJ k)] with ω hω
    exact Finset.sum_eq_zero fun k _ ↦ hω k
  · filter_upwards [ae_all_iff.2 fun k ↦ zero_time (hJ' k)] with ω hω
    exact Finset.sum_eq_zero fun k _ ↦ hω k
  · obtain ⟨G, hG, h1⟩ := patch h𝓕 hX (z r) (hp r).1 (hp r).2 (hF r) hJ
    obtain ⟨G', hG', h2⟩ := patch h𝓕 hX (z r) (hp r).1 (hp r).2 (hF r) hJ'
    simp only [hah] at hG
    refine ⟨_, h1, FiskAlgebra.congr h𝓕 h2 (Indistinguishable.refl P _) (Indistinguishable.refl P _) ?_⟩
    filter_upwards [ae_all_iff.2 fun i ↦ unique h𝓕 (hG' i) (hG i)] with ω hω t
    exact Finset.sum_congr rfl fun i _ ↦ hω i t

end Local

end FiniteFisk

section FormIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 35.2 (i): if `∑_i a_i dh_i = ∑_j a'_j dh'_j`, then
`∑_i ∫ a_i(X) ∘ d(h_i(X)) = ∑_j ∫ a'_j(X) ∘ d(h'_j(X))` almost surely, at all times together. The
Fisk–Stratonovich integrals of both sides exist, by the first part. This does not use
`IsManifoldStratonovichIntegral`. -/
theorem indistinguishable_sum_stratonovichIntegral_of_sum_eq (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) :
    (∀ a h : C^∞⟮I, S; ℝ⟯, ∃ J, IsStratonovichIntegral 𝓕 P (fun t ω ↦ h (X t ω)) (fun t ω ↦ a (X t ω)) J) ∧
      ∀ (N N' : ℕ) (a h : Fin N → C^∞⟮I, S; ℝ⟯) (a' h' : Fin N' → C^∞⟮I, S; ℝ⟯),
        (∀ (x : S) (u : TangentSpace I x), ∑ i, a i x * mvfderiv I (h i) x u = ∑ j, a' j x * mvfderiv I (h' j) x u) →
        ∀ (J : Fin N → ℝ≥0 → Ω → ℝ) (J' : Fin N' → ℝ≥0 → Ω → ℝ),
          (∀ i, IsStratonovichIntegral 𝓕 P (fun t ω ↦ h i (X t ω)) (fun t ω ↦ a i (X t ω)) (J i)) →
          (∀ j, IsStratonovichIntegral 𝓕 P (fun t ω ↦ h' j (X t ω)) (fun t ω ↦ a' j (X t ω)) (J' j)) →
            Indistinguishable P (fun t ω ↦ ∑ i, J i t ω) fun t ω ↦ ∑ j, J' j t ω :=
  ⟨fun a h ↦ (Kallenberg.exists_isStratonovichIntegral_and_unique h𝓕 (hX.isContinuousSemimartingale a) (hX.isContinuousSemimartingale h)).1,
    fun _ _ _ _ _ _ hah _ _ hJ hJ' ↦ FiniteFisk.comparison h𝓕 hX hah hJ hJ'⟩

end FormIntegral

end Kallenberg.Internal.StochasticGeometry
