/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
-- opened for the private lemma `pathIntegral_congr_on_Icc`
import all Kallenberg.Internal.StochasticCalculus.CompactExhaustion
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.IntegralStopping
public import Kallenberg.Internal.StochasticEquations.SolutionSemimartingaleIntegrals
public import Kallenberg.Internal.StochasticGeometry.AdaptedTests
public import Kallenberg.Internal.StochasticGeometry.AtlasSeries
public import Kallenberg.Internal.StochasticGeometry.CompactStops
public import Kallenberg.Internal.StochasticGeometry.ChristoffelForm
-- opened for the private lemma `contMDiffOn_coord`
import all Kallenberg.Internal.StochasticGeometry.ChristoffelForm
public import Kallenberg.Internal.StochasticGeometry.CoordinateFrame
public import Kallenberg.Internal.StochasticGeometry.FiniteBracket
public import Kallenberg.Internal.StochasticGeometry.FrameComponents
public import Kallenberg.Internal.StochasticGeometry.OpenTests
public import Kallenberg.Internal.StochasticGeometry.SmoothCutoff
public import Kallenberg.StochasticGeometry.ManifoldIntegrals

/-! # Auxiliary results: Coordinate brackets including local forms

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CoordinateMartingales`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Covariations of processes with the same stopped increments -/

section Stopping

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Subtracting the initial values does not change a covariation of continuous semimartingales. -/
private lemma covariation_center (h𝓕 : 𝓕.IsCompleteFor P) {Y Z C : ℝ≥0 → Ω → ℝ} (hC : IsSemimartingaleCovariation 𝓕 P Y Z C) :
    IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ Y t ω - Y 0 ω) (fun t ω ↦ Z t ω - Z 0 ω) C := by
  obtain ⟨M, A, N, B, hY, hZ, hMN⟩ := hC
  exact ⟨_, A, _, B, StochasticEquations.IsContinuousSemimartingaleDecomposition.sub_initial hY,
    StochasticEquations.IsContinuousSemimartingaleDecomposition.sub_initial hZ,
    (isCovariation_sub_initial_iff h𝓕 hY.isContinuousLocalMartingale hZ.isContinuousLocalMartingale).2.1 hMN⟩

/-- If the increments from time `0` of `Y` and `Y'`, and those of `Z` and `Z'`, agree up to an
optional time `τ`, then the covariations `[Y, Z]` and `[Y', Z']` agree up to `τ`. The initial values
may differ, for instance where `τ = 0`. -/
theorem ChartBracket.stopped_covariation (h𝓕 : 𝓕.IsCompleteFor P) {Y Z Y' Z' C C' : ℝ≥0 → Ω → ℝ}
    (hC : IsSemimartingaleCovariation 𝓕 P Y Z C) (hC' : IsSemimartingaleCovariation 𝓕 P Y' Z' C')
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hY : Indistinguishable P (fun t ω ↦ stoppedProcess Y τ t ω - Y 0 ω) fun t ω ↦ stoppedProcess Y' τ t ω - Y' 0 ω)
    (hZ : Indistinguishable P (fun t ω ↦ stoppedProcess Z τ t ω - Z 0 ω) fun t ω ↦ stoppedProcess Z' τ t ω - Z' 0 ω) :
    Indistinguishable P (stoppedProcess C τ) (stoppedProcess C' τ) := by
  have h1 := covariation_center h𝓕 (IsSemimartingaleCovariation.stoppedProcess h𝓕 hC hτ)
  have h2 := covariation_center h𝓕 (IsSemimartingaleCovariation.stoppedProcess h𝓕 hC' hτ)
  simp only [stoppedProcess_zero_time] at h1 h2
  have h3 := isSemimartingaleCovariation_congr h𝓕 h1 hY hZ (Indistinguishable.refl P _)
  obtain ⟨M, A, N, B, hM, hN, -⟩ := id h2
  exact (exists_isSemimartingaleCovariation_and_unique h𝓕 ⟨M, A, hM⟩ ⟨N, B, hN⟩).2 _ _ h3 h2

end Stopping

section LocalForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Global representation of a localized bilinear form that is smooth on the domain of the
coordinates only: if `q` is supported in this domain, and the smooth functions `F i` agree with the
coordinates near the support of `q`, then `q b = ∑ i j, a i j (dF i ⊗ dF j)` on the whole manifold,
with the smooth coefficients `a i j = q b(∂_i, ∂_j)`. -/
theorem ChartBracket.representation {n : ℕ} (z : LocalCoordinates I S n) {F : Fin n → C^∞⟮I, S; ℝ⟯} {q : C^∞⟮I, S; ℝ⟯}
    (hq : tsupport q ⊆ z.source) (hF : ∀ i, ∀ᶠ y in 𝓝ˢ (tsupport q), F i y = z y i)
    {b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hb : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x ↦ b x (z.coordVector i x) (z.coordVector j x)) z.source) :
    ∃ a : Fin n × Fin n → C^∞⟮I, S; ℝ⟯, (∀ p x, a p x = q x * b x (z.coordVector p.1 x) (z.coordVector p.2 x)) ∧
      ∀ (x : S) (u v : TangentSpace I x),
        q x * b x u v = ∑ p, a p x * (mvfderiv I (F p.1) x u * mvfderiv I (F p.2) x v) := by
  refine ⟨fun p ↦ ⟨fun x ↦ q x * b x (z.coordVector p.1 x) (z.coordVector p.2 x),
    AtlasSeries.weight z.toOpenPartialHomeomorph.open_source hq (hb p.1 p.2)⟩, fun _ _ ↦ rfl, fun x u v ↦ ?_⟩
  change _ = ∑ p : Fin n × Fin n, q x * b x (z.coordVector p.1 x) (z.coordVector p.2 x) * _
  by_cases hx : x ∈ tsupport q
  · have hd : ∀ i, mvfderiv I (F i) x = mvfderiv I (fun y ↦ z y i) x := by
      intro i
      have h : (F i : S → ℝ) =ᶠ[𝓝 x] fun y ↦ z y i := (hF i).filter_mono (nhds_le_nhdsSet hx)
      rw [mvfderiv, mvfderiv, h.mfderiv_eq]
      ext v
      rfl
    rw [eq_sum_apply_coordVector z (hq hx) (b x) u v, ← Fintype.sum_prod_type', Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hd p.1, hd p.2, mul_assoc]
  · have h0 : q x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [h0]

end LocalForms

section CoordinateCriteria

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
  [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A function that is smooth on a set has almost surely continuous paths along a semimartingale
that stays there. -/
private lemma continuous_comp_of_mem {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) {W : Set S}
    (hXW : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ W) {f : S → ℝ} (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f W) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ f (X t ω) := by
  filter_upwards [hX.continuous, hXW] with ω h1 h2
  exact hf.continuousOn.comp_continuous h1 h2

omit [BoundarylessManifold I S] in
/-- Stopped comparison for a bilinear form `b` with smooth components on the domain of the
coordinates `z`, and a semimartingale `X` that stays there. There are a localizing sequence `τ`,
cutoff functions `q r` equal to `1` along `X` up to a time `τ r > 0`, and smooth functions `F r i`
and `a r p` on the manifold with `q r b = ∑ p, a r p (dF r p.1 ⊗ dF r p.2)`, such that up to `τ r`
the process `∑ i j, b_{ij}(X) · [X^i, X^j]` is the explicit version
`∑ p, a r p(X) · [F r p.1(X), F r p.2(X)]` of the covariation process of `q r b`. -/
theorem ChartBracket.stopped_comparison (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} (z : LocalCoordinates I S n) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) (hXz : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ z.source) {C : Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ z (X t ω) i) (fun t ω ↦ z (X t ω) j) (C i j))
    {b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hb : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x ↦ b x (z.coordVector i x) (z.coordVector j x)) z.source) :
    ∃ (τ : ℕ → Ω → WithTop ℝ≥0) (q : ℕ → C^∞⟮I, S; ℝ⟯) (F : ℕ → Fin n → C^∞⟮I, S; ℝ⟯) (a : ℕ → Fin n × Fin n → C^∞⟮I, S; ℝ⟯)
      (G : ℕ → Fin n × Fin n → ℝ≥0 → Ω → ℝ), IsLocalizingSequence 𝓕 τ P ∧
        (∀ᵐ ω ∂P, ∀ r, τ r ω ≠ 0 → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ r ω → q r (X t ω) = 1) ∧
        (∀ r (x : S) (u v : TangentSpace I x),
          q r x * b x u v = ∑ p, a r p x * (mvfderiv I (F r p.1) x u * mvfderiv I (F r p.2) x v)) ∧
        (∀ r p, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ F r p.1 (X t ω)) (fun t ω ↦ F r p.2 (X t ω)) (G r p)) ∧
        ∀ r, Indistinguishable P
          (stoppedProcess (fun t ω ↦ ∑ i, ∑ j, finiteVariationIntegral
            (fun s ω ↦ b (X s ω) (z.coordVector i (X s ω)) (z.coordVector j (X s ω))) (C i j) t ω) (τ r))
          (stoppedProcess (fun t ω ↦ ∑ p, finiteVariationIntegral (fun s ω ↦ a r p (X s ω)) (G r p) t ω) (τ r)) := by
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  let hmeas : MeasurableSpace S := borel S
  have hborel : BorelSpace S := ⟨rfl⟩
  have ho : IsOpen z.source := z.toOpenPartialHomeomorph.open_source
  obtain ⟨K, τ, -, hK, hτ, hin⟩ := CompactStops.exhaust (IsManifoldSemimartingale_adapted hX) hX.continuous ho hXz
  choose q hqc hqz _ hq1 using fun r ↦ SmoothCutoff.cutoff I (hK r).1 ho (hK r).2
  choose F hF using fun r i ↦ SmoothCutoff.extend I (hqc r) ho (hqz r) (contMDiffOn_coord z i)
  choose a ha hsum using fun r ↦ ChartBracket.representation z (hqz r) (hF r) hb
  choose G hG using fun r (p : Fin n × Fin n) ↦ (exists_isSemimartingaleCovariation_and_unique h𝓕
    (hX.isContinuousSemimartingale (F r p.1)) (hX.isContinuousSemimartingale (F r p.2))).1
  have hK1 : ∀ r, ∀ y ∈ K r, q r y = 1 := fun r y hy ↦ (hq1 r).self_of_nhdsSet y hy
  have hKF : ∀ r i, ∀ y ∈ K r, F r i y = z y i := fun r i y hy ↦
    (hF r i).self_of_nhdsSet y (subset_tsupport _ (by simp [hK1 r y hy]))
  have hin' : ∀ᵐ ω ∂P, ∀ r, τ r ω ≠ 0 → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ r ω → X t ω ∈ K r := by
    filter_upwards [hin] with ω hω r h0 t ht
    rw [← stoppedProcess_eq_of_le (u := X) ht]
    exact hω r h0 t
  -- the increments of the coordinates and of their extensions agree up to the stops
  have hinc : ∀ r i, Indistinguishable P
      (fun t ω ↦ stoppedProcess (fun t ω ↦ z (X t ω) i) (τ r) t ω - z (X 0 ω) i)
      (fun t ω ↦ stoppedProcess (fun t ω ↦ F r i (X t ω)) (τ r) t ω - F r i (X 0 ω)) := by
    intro r i
    filter_upwards [hin'] with ω hω t
    simp only [stoppedProcess]
    have hle : (((min (t : WithTop ℝ≥0) (τ r ω)).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ τ r ω := by
      rw [coe_untopA_min]
      exact min_le_right _ _
    by_cases h0 : τ r ω = 0
    · have h1 : (min (t : WithTop ℝ≥0) (τ r ω)).untopA = 0 := by
        rw [h0] at hle ⊢
        exact le_antisymm (WithTop.coe_le_coe.1 hle) zero_le
      rw [h1, sub_self, sub_self]
    · rw [hKF r i _ (hω r h0 _ hle), hKF r i _ (hω r h0 0 (by simp))]
  have hCG : ∀ r (p : Fin n × Fin n), Indistinguishable P (stoppedProcess (C p.1 p.2) (τ r)) (stoppedProcess (G r p) (τ r)) :=
    fun r p ↦ ChartBracket.stopped_covariation h𝓕 (hC p.1 p.2) (hG r p) (hτ.isStoppingTime r) (hinc r p.1) (hinc r p.2)
  refine ⟨τ, q, F, a, G, hτ, ?_, hsum, hG, fun r ↦ ?_⟩
  · filter_upwards [hin'] with ω hω r h0 t ht
    exact hK1 r _ (hω r h0 t ht)
  · filter_upwards [hin', ae_all_iff.2 (hCG r),
      ae_all_iff.2 fun p : Fin n × Fin n ↦ StochasticEquations.IsSemimartingaleCovariation.continuous (hC p.1 p.2),
      ae_all_iff.2 fun p : Fin n × Fin n ↦ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hC p.1 p.2),
      ae_all_iff.2 fun p ↦ StochasticEquations.IsSemimartingaleCovariation.continuous (hG r p),
      ae_all_iff.2 fun p ↦ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hG r p)]
      with ω hω hCGω cC vC cG vG t
    simp only [stoppedProcess]
    have hle : (((min (t : WithTop ℝ≥0) (τ r ω)).untopA : ℝ≥0) : WithTop ℝ≥0) ≤ τ r ω := by
      rw [coe_untopA_min]
      exact min_le_right _ _
    generalize (min (t : WithTop ℝ≥0) (τ r ω)).untopA = s at hle
    rw [← Fintype.sum_prod_type' (f := fun i j ↦ finiteVariationIntegral
      (fun s ω ↦ b (X s ω) (z.coordVector i (X s ω)) (z.coordVector j (X s ω))) (C i j) s ω)]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [finiteVariationIntegral]
    have h1 : ∀ u ≤ s, C p.1 p.2 u ω = G r p u ω := by
      intro u hu
      have hu' : (u : WithTop ℝ≥0) ≤ τ r ω := (WithTop.coe_le_coe.2 hu).trans hle
      have h := hCGω p u
      rwa [stoppedProcess_eq_of_le hu', stoppedProcess_eq_of_le hu'] at h
    rw [pathIntegral_congr_on_Icc (vC p) (cC p).isRightContinuous (vG p) (cG p).isRightContinuous h1]
    refine pathIntegral_congr _ fun u hu0 hus ↦ ?_
    have hu' : (u : WithTop ℝ≥0) ≤ τ r ω := (WithTop.coe_le_coe.2 hus).trans hle
    have h0 : τ r ω ≠ 0 := by
      intro h0
      rw [h0] at hu'
      exact absurd (WithTop.coe_le_coe.1 hu') (not_le.2 hu0)
    rw [ha r p, hK1 r _ (hω r h0 u hu'), one_mul]

/-- The process `∑ i j, b_{ij}(X) · [X^i, X^j]` is adapted, for a bilinear form `b` with smooth
components on the domain of the coordinates, and a semimartingale `X` that stays there. -/
theorem ChartBracket.adapted (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} (z : LocalCoordinates I S n) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) (hXz : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ z.source) {C : Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ z (X t ω) i) (fun t ω ↦ z (X t ω) j) (C i j))
    {b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hb : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x ↦ b x (z.coordVector i x) (z.coordVector j x)) z.source) :
    Adapted 𝓕 fun t ω ↦ ∑ i, ∑ j, finiteVariationIntegral
      (fun s ω ↦ b (X s ω) (z.coordVector i (X s ω)) (z.coordVector j (X s ω))) (C i j) t ω := by
  intro t
  refine Finset.measurable_fun_sum _ fun i _ ↦ Finset.measurable_fun_sum _ fun j _ ↦ ?_
  have h1 := OpenTests.localTest h𝓕 hX z.toOpenPartialHomeomorph.open_source hXz (hb i j)
  have h2 := Internal.StochasticEquations.isSemimartingaleIntegral_of_finiteVariation h𝓕
    (isContinuousSemimartingaleDecomposition_of_covariation (hC i j)) (IsContinuousSemimartingale.adapted h1)
    (IsContinuousSemimartingale.continuous h1)
  exact IsContinuousSemimartingale.adapted (IsSemimartingaleIntegral.isContinuousSemimartingale h𝓕 h2).2 t

/-- The process `∑ i j, b_{ij}(X) · [X^i, X^j]` is a version of the covariation process `b[X]`, for
a bilinear form `b` with smooth components on the domain of the coordinates, and a semimartingale
`X` that stays there. -/
theorem ChartBracket.isManifoldCovariation (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} (z : LocalCoordinates I S n) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) (hXz : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ z.source) {C : Fin n → Fin n → ℝ≥0 → Ω → ℝ}
    (hC : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ z (X t ω) i) (fun t ω ↦ z (X t ω) j) (C i j))
    {b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hb : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x ↦ b x (z.coordVector i x) (z.coordVector j x)) z.source) :
    IsManifoldCovariation I 𝓕 P X b fun t ω ↦ ∑ i, ∑ j, finiteVariationIntegral
      (fun s ω ↦ b (X s ω) (z.coordVector i (X s ω)) (z.coordVector j (X s ω))) (C i j) t ω := by
  obtain ⟨τ, q, F, a, G, hτ, hq, hsum, hG, hcomp⟩ := ChartBracket.stopped_comparison h𝓕 z hX hXz hC hb
  obtain ⟨r1, r2, r3⟩ := FiniteBracket.regularity
    (fun p : Fin n × Fin n ↦ StochasticEquations.IsSemimartingaleCovariation.continuous (hC p.1 p.2))
    (fun p ↦ StochasticEquations.IsSemimartingaleCovariation.hasLocallyFiniteVariation (hC p.1 p.2))
    (fun p ↦ continuous_comp_of_mem hX hXz (hb p.1 p.2))
  simp only [Fintype.sum_prod_type] at r1 r2 r3
  refine ⟨hX, ChartBracket.adapted h𝓕 z hX hXz hC hb, r1, r2, r3, fun N k a' f g D hk hD ↦ ?_⟩
  have hT : ∀ r, IsManifoldCovariation I 𝓕 P X (fun x ↦ q r x • b x)
      fun t ω ↦ ∑ p, finiteVariationIntegral (fun s ω ↦ a r p (X s ω)) (G r p) t ω := fun r ↦
    FiniteBracket.isManifoldCovariation_sum h𝓕 hX (fun x u v ↦ hsum r x u v) (hG r)
  have hrep := fun r ↦ (hT r).integral_eq N k (fun i ↦ q r * a' i) f g D (fun x u v ↦ by
    change k x * (q r x * b x u v) = ∑ i, q r x * a' i x * _
    rw [mul_left_comm, hk x u v, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm) hD
  filter_upwards [hτ.tendsto_top, hq, ae_all_iff.2 hcomp, ae_all_iff.2 hrep, r1, r3,
    ae_all_iff.2 fun r ↦ (hT r).continuous, ae_all_iff.2 fun r ↦ (hT r).hasLocallyFiniteVariation]
    with ω htop hqω hc hr c v cT vT t
  obtain ⟨r, hr0⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  have hlt : (t : WithTop ℝ≥0) < τ r ω := hr0
  have h0 : τ r ω ≠ 0 := (lt_of_le_of_lt bot_le hlt).ne'
  have hle : ∀ s ≤ t, (s : WithTop ℝ≥0) ≤ τ r ω := fun s hs ↦ (WithTop.coe_le_coe.2 hs).trans hlt.le
  have h1 := hr r t
  simp only [finiteVariationIntegral] at h1 ⊢
  refine (pathIntegral_congr_on_Icc v c.isRightContinuous (vT r) (cT r).isRightContinuous fun s hs ↦ ?_).trans (h1.trans ?_)
  · have h2 := hc r s
    rwa [stoppedProcess_eq_of_le (hle s hs), stoppedProcess_eq_of_le (hle s hs)] at h2
  · refine Finset.sum_congr rfl fun i _ ↦ pathIntegral_congr _ fun s _ hs ↦ ?_
    change q r (X s ω) * a' i (X s ω) = _
    rw [hqω r h0 s (hle s hs), one_mul]

/-- The covariation process in local coordinates, for a bilinear form that need only be smooth on
the domain of the coordinates: let `X` be a semimartingale in `S` that almost surely stays in the
domain of the coordinates `z`, and `X^i` its coordinates. They are real semimartingales. If the
components `b_{ij} = b(∂_i, ∂_j)` of the family `b` of bilinear forms are smooth on the domain, then
`b[X] = ∑_{i,j} b_{ij}(X) · [X^i, X^j]`, with `C i j = [X^i, X^j]`. -/
theorem ChartBracket.local_iff (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} (z : LocalCoordinates I S n) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) (hXz : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ z.source) :
    IsVectorContinuousSemimartingale 𝓕 P (fun t ω ↦ z (X t ω)) ∧ ∀ C : Fin n → Fin n → ℝ≥0 → Ω → ℝ,
      (∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ z (X t ω) i) (fun t ω ↦ z (X t ω) j) (C i j)) →
        ∀ b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ,
          (∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x ↦ b x (z.coordVector i x) (z.coordVector j x)) z.source) →
            ∀ V : ℝ≥0 → Ω → ℝ, IsManifoldCovariation I 𝓕 P X b V ↔ Adapted 𝓕 V ∧ Indistinguishable P V fun t ω ↦
              ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ b (X s ω) (z.coordVector i (X s ω)) (z.coordVector j (X s ω))) (C i j) t ω := by
  refine ⟨fun i ↦ OpenTests.localTest h𝓕 hX z.toOpenPartialHomeomorph.open_source hXz (contMDiffOn_coord z i),
    fun C hC b hb V ↦ ⟨fun hV ↦ ⟨hV.adapted, ?_⟩, fun hV ↦
      FiniteBracket.congr (ChartBracket.isManifoldCovariation h𝓕 z hX hXz hC hb) hV.1 hV.2⟩⟩
  obtain ⟨τ, q, F, a, G, hτ, hq, hsum, hG, hcomp⟩ := ChartBracket.stopped_comparison h𝓕 z hX hXz hC hb
  -- the prefix test: the defining formula of `V` for the representation of `q r b`
  have htest : ∀ r, Indistinguishable P (finiteVariationIntegral (fun t ω ↦ q r (X t ω)) V)
      fun t ω ↦ ∑ p, finiteVariationIntegral (fun s ω ↦ a r p (X s ω)) (G r p) t ω := by
    intro r
    let e := (finProdFinEquiv (m := n) (n := n)).symm
    have h := hV.integral_eq (n * n) (q r) (fun k ↦ a r (e k)) (fun k ↦ F r (e k).1) (fun k ↦ F r (e k).2) (fun k ↦ G r (e k))
      (fun x u v ↦ by
        rw [hsum r x u v]
        exact (Equiv.sum_comp e fun p ↦ a r p x * (mvfderiv I (F r p.1) x u * mvfderiv I (F r p.2) x v)).symm)
      fun k ↦ hG r (e k)
    filter_upwards [h] with ω hω t
    rw [hω t]
    exact Equiv.sum_comp e fun p ↦ finiteVariationIntegral (fun s ω ↦ a r p (X s ω)) (G r p) t ω
  filter_upwards [hτ.tendsto_top, hq, ae_all_iff.2 hcomp, ae_all_iff.2 htest, hV.continuous, hV.zero, hV.hasLocallyFiniteVariation]
    with ω htop hqω hc ht c v0 v t
  obtain ⟨r, hr0⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  have hlt : (t : WithTop ℝ≥0) < τ r ω := hr0
  have h0 : τ r ω ≠ 0 := (lt_of_le_of_lt bot_le hlt).ne'
  have h1 := hc r t
  rw [stoppedProcess_eq_of_le hlt.le, stoppedProcess_eq_of_le hlt.le] at h1
  have h2 := (pathIntegral_spec v c.isRightContinuous).2.1 t
  rw [v0, sub_zero] at h2
  rw [h1, ← ht r t, ← h2]
  exact pathIntegral_congr _ fun s _ hs ↦ (hqω r h0 s ((WithTop.coe_le_coe.2 hs).trans hlt.le)).symm

/-- [kallenberg2021], formula (2) of Chapter 35, last form: let `X` be a semimartingale in `S` that
almost surely stays in the domain of some local coordinates, and `X^i` its coordinates. They are
real semimartingales, and `b[X] = ∑_{i,j} b_{ij}(X) · [X^i, X^j]`, with `C i j = [X^i, X^j]` and
`b_{ij} = b(∂_i, ∂_j)`. -/
theorem isManifoldCovariation_iff_of_mem_source (h𝓕 : 𝓕.IsCompleteFor P) {n : ℕ} (z : LocalCoordinates I S n) {X : ℝ≥0 → Ω → S}
    (hX : IsManifoldSemimartingale I 𝓕 P X) (hXz : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ z.source) :
    IsVectorContinuousSemimartingale 𝓕 P (fun t ω ↦ z (X t ω)) ∧ ∀ C : Fin n → Fin n → ℝ≥0 → Ω → ℝ,
      (∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ z (X t ω) i) (fun t ω ↦ z (X t ω) j) (C i j)) →
        ∀ (b : SmoothBilinearForm I S) (V : ℝ≥0 → Ω → ℝ), IsManifoldCovariation I 𝓕 P X b V ↔ Adapted 𝓕 V ∧ Indistinguishable P V fun t ω ↦
          ∑ i, ∑ j, finiteVariationIntegral (fun s ω ↦ b (X s ω) (z.coordVector i (X s ω)) (z.coordVector j (X s ω))) (C i j) t ω := by
  obtain ⟨h1, h2⟩ := ChartBracket.local_iff h𝓕 z hX hXz
  exact ⟨h1, fun C hC b V ↦ h2 C hC (fun x ↦ b x) (FrameComponents.two_component z b) V⟩

end CoordinateCriteria

end Kallenberg.Internal.StochasticGeometry
