/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.PrimitiveTests
public import Kallenberg.Internal.StochasticGeometry.ProgressiveDensity
public import Kallenberg.Internal.StochasticGeometry.TestFrames
import Kallenberg.Internal.BrownianCalculus.IdentityPath
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation

/-! # Auxiliary results: Construction and uniqueness of diffusion rates

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.LocalCharacteristics`. The
local diffusion rates are glued along the path from the densities of the brackets of countably many
coordinate functions, by means of a smooth partition of unity. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section Pairing

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] [IsNormableSpace ℝ V]

/-- The contravariant tensor `∑ i ∈ s, w i (u i ⊗ v i)` of order two, as a continuous linear form on
the bilinear forms: its value at `b` is `∑ i ∈ s, w i * b (u i) (v i)`. -/
noncomputable def TensorRates.pairing {ι : Type*} (s : Finset ι) (w : ι → ℝ) (u v : ι → V) : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ∑ i ∈ s, w i • (ContinuousLinearMap.apply ℝ ℝ (v i)).comp (ContinuousLinearMap.apply ℝ (V →L[ℝ] ℝ) (u i))

/-- The value of `TensorRates.pairing` at a bilinear form. -/
theorem TensorRates.pairing_apply {ι : Type*} (s : Finset ι) (w : ι → ℝ) (u v : ι → V) (b : V →L[ℝ] V →L[ℝ] ℝ) :
    TensorRates.pairing s w u v b = ∑ i ∈ s, w i * b (u i) (v i) := by
  simp [TensorRates.pairing]

end Pairing

section Paths

/-- Comparison of densities: if the Stieltjes integral of `p` with respect to the primitive of `c`
is the sum of those of `a k` with respect to the primitives of `d k`, then `p c = ∑ k, a k d k` at
almost every time. -/
theorem TensorRates.ae_mul_eq_sum {κ : Type*} [Fintype κ] {p c : ℝ≥0 → ℝ} {a d : κ → ℝ≥0 → ℝ} (hp : Continuous p)
    (hc : ∀ t, IntegrableOn c (Set.Ioc 0 t) lebesgueNNReal) (ha : ∀ k, Continuous (a k))
    (hd : ∀ k t, IntegrableOn (d k) (Set.Ioc 0 t) lebesgueNNReal)
    (h : ∀ t, pathIntegral p (fun t ↦ ∫ s in Set.Ioc 0 t, c s ∂lebesgueNNReal) t =
      ∑ k, pathIntegral (a k) (fun t ↦ ∫ s in Set.Ioc 0 t, d k s ∂lebesgueNNReal) t) :
    ∀ᵐ s ∂lebesgueNNReal, p s * c s = ∑ k, a k s * d k s := by
  refine PrimitiveTests.unique (fun t ↦ (hc t).continuousOn_mul_of_subset (K := Set.Icc 0 t)
      hp.continuousOn isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self)
    (fun t ↦ integrable_finsetSum _ fun k _ ↦ (hd k t).continuousOn_mul_of_subset (K := Set.Icc 0 t)
      (ha k).continuousOn isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self) fun t ↦ ?_
  rw [← Internal.BrownianCalculus.pathIntegral_density hc ((hc t).continuousOn_mul_of_subset (K := Set.Icc 0 t)
      hp.continuousOn isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self), h t,
    integral_finsetSum _ fun k _ ↦ (hd k t).continuousOn_mul_of_subset (K := Set.Icc 0 t)
      (ha k).continuousOn isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self]
  exact Finset.sum_congr rfl fun k _ ↦ Internal.BrownianCalculus.pathIntegral_density (hd k)
    ((hd k t).continuousOn_mul_of_subset (K := Set.Icc 0 t) (ha k).continuousOn
      isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self)

end Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]
  [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- For a semimartingale `X` in a manifold and a complete filtration, the process equal to `f(X)`
where the path of `X` is continuous, and to `0` elsewhere, is progressive for every smooth function
`f`. -/
theorem TensorRates.isStronglyProgressive_indicator (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (f : C^∞⟮I, S; ℝ⟯) :
    IsStronglyProgressive 𝓕 fun t ↦ {ω | Continuous fun t ↦ X t ω}.indicator fun ω ↦ f (X t ω) := by
  classical
  refine isStronglyProgressive_of_isRightContinuous (fun t ↦ ?_) fun ω ↦ ?_
  · have hG : MeasurableSet[𝓕 t] {ω | Continuous fun t ↦ X t ω} := by
      have h0 : MeasurableSet[𝓕 t] {ω | Continuous fun t ↦ X t ω}ᶜ := h𝓕.measurableSet_of_null t _ (ae_iff.1 hX.continuous)
      simpa using h0.compl
    exact ((IsContinuousSemimartingale.adapted (hX.isContinuousSemimartingale f) t).indicator hG).stronglyMeasurable
  · refine Continuous.isRightContinuous ?_
    by_cases hω : Continuous fun t ↦ X t ω
    · simpa only [Set.indicator, Set.mem_ofPred_eq, hω, ite_true, Function.comp_def] using f.contMDiff.continuous.comp hω
    · simpa only [Set.indicator, Set.mem_ofPred_eq, hω, ite_false] using continuous_const

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- An absolutely continuous version of `b[X]` is the integral of a progressive density, integrable
on bounded time intervals. -/
theorem TensorRates.exists_density (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S}
    {b : ∀ x : S, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {V : ℝ≥0 → Ω → ℝ}
    (hV : IsManifoldCovariation I 𝓕 P X b V) (hVa : IsAbsolutelyContinuousProcess P V) :
    ∃ c : ℝ≥0 → Ω → ℝ, IsStronglyProgressive 𝓕 c ∧ (∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ c s ω) (Set.Ioc 0 t) lebesgueNNReal) ∧
      Indistinguishable P V fun t ω ↦ ∫ s in Set.Ioc 0 t, c s ω ∂lebesgueNNReal := by
  obtain ⟨c, hc, hci, hcV⟩ := (isAbsolutelyContinuousProcess_iff_exists_density h𝓕 hV.adapted hV.continuous hV.zero
    hV.hasLocallyFiniteVariation).1 hVa
  refine ⟨c, hc, ?_, hcV⟩
  filter_upwards [hci] with ω hω t
  exact integrableOn_of_lintegral_lt_top (measurable_section_of_isStronglyProgressive hc ω) (hω t)

/-- If every `b[X]` is absolutely continuous, then so is the bracket of `f(X)` and `g(X)`: it is the
integral of a progressive density. -/
theorem TensorRates.exists_bracket_density (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (hC : ∀ b : SmoothBilinearForm I S, ∃ V : ℝ≥0 → Ω → ℝ, IsManifoldCovariation I 𝓕 P X (fun x ↦ b x) V ∧ IsAbsolutelyContinuousProcess P V)
    (f g : C^∞⟮I, S; ℝ⟯) :
    ∃ V c : ℝ≥0 → Ω → ℝ, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f (X t ω)) (fun t ω ↦ g (X t ω)) V ∧
      IsStronglyProgressive 𝓕 c ∧ (∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ c s ω) (Set.Ioc 0 t) lebesgueNNReal) ∧
        Indistinguishable P V fun t ω ↦ ∫ s in Set.Ioc 0 t, c s ω ∂lebesgueNNReal := by
  obtain ⟨α, hα⟩ := exists_smoothOneForm_eq_mvfderiv (I := I) (S := S) f
  obtain ⟨β, hβ⟩ := exists_smoothOneForm_eq_mvfderiv (I := I) (S := S) g
  obtain ⟨b, hb⟩ := exists_smoothBilinearForm_eq_tensorForm (I := I) (S := S) α β
  obtain ⟨V, hV, hVa⟩ := hC b
  obtain ⟨c, hc⟩ := TensorRates.exists_density h𝓕 hV hVa
  refine ⟨V, c, (isManifoldCovariation_tensorForm_iff h𝓕 hX f g V).1 ?_, hc⟩
  have hbt : (fun x ↦ b x) = tensorForm I (fun x ↦ mvfderiv I f x) fun x ↦ mvfderiv I g x := by
    funext x
    rw [(hb x).1, tensorForm, tensorForm, hα x, hβ x]
  rwa [hbt] at hV

/-- [kallenberg2021], Theorem 35.15 (ii): if the processes `C_b = b[X]` of a semimartingale `X` in
`S` are absolutely continuous, then `X` has local diffusion rates, unique for almost every `ω` and
almost every time. No connection is needed. -/
theorem exists_isLocalDiffusionRate_and_ae_unique (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S}
    (hC : ∀ b : SmoothBilinearForm I S, ∃ V : ℝ≥0 → Ω → ℝ, IsManifoldCovariation I 𝓕 P X (fun x ↦ b x) V ∧ IsAbsolutelyContinuousProcess P V) :
    ∃ C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ, IsLocalDiffusionRate I 𝓕 P X C ∧
      ∀ C' : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ, IsLocalDiffusionRate I 𝓕 P X C' →
        ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, C' t ω = C t ω := by
  classical
  have hX : IsManifoldSemimartingale I 𝓕 P X := by
    obtain ⟨V, hV, -⟩ := hC 0
    exact hV.isManifoldSemimartingale
  have : Nonempty S := ⟨X 0 (MeasureTheory.nonempty_of_isProbabilityMeasure P).some⟩
  obtain ⟨p, z, F, -, hsupp, hF, hpu⟩ := AtlasSeries.atlas (I := I) (S := S)
  -- densities of the brackets of the coordinate functions, symmetric in the two indices
  choose V₀ c₀ hV₀ hc₀ hci₀ hcV₀ using fun (r : ℕ) (i j : Fin (Module.finrank ℝ E)) ↦
    TensorRates.exists_bracket_density h𝓕 hX hC (F r i) (F r j)
  let W : ℕ → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ≥0 → Ω → ℝ := fun r i j ↦ V₀ r (min i j) (max i j)
  let c : ℕ → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ≥0 → Ω → ℝ := fun r i j ↦ c₀ r (min i j) (max i j)
  have hcs : ∀ r i j, c r i j = c r j i := fun r i j ↦ by simp only [c, min_comm i j, max_comm i j]
  have hW : ∀ r i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ F r i (X t ω)) (fun t ω ↦ F r j (X t ω)) (W r i j) := by
    intro r i j
    rcases le_total i j with hij | hij
    · simpa only [W, min_eq_left hij, max_eq_right hij] using hV₀ r i j
    · simpa only [W, min_eq_right hij, max_eq_left hij] using isSemimartingaleCovariation_comm.1 (hV₀ r j i)
  -- the partial sums of the partition of unity are eventually `1`
  have hN : ∀ x : S, ∃ N : ℕ, ∀ k ≥ N, ∑ r ∈ Finset.range k, p r x = 1 := fun x ↦ by
    obtain ⟨N, hN⟩ := hpu {x} isCompact_singleton
    exact ⟨N, fun k hk ↦ hN k hk x rfl⟩
  choose N hN using hN
  have hp0 : ∀ x, ∀ r ≥ N x, p r x = 0 := fun x r hr ↦ by
    have h1 := hN x (r + 1) (hr.trans r.le_succ)
    rw [Finset.sum_range_succ, hN x r hr] at h1
    linarith
  -- the instance of Mathlib is not found by unification here
  have hnorm : ∀ x : S, IsNormableSpace ℝ (TangentSpace I x) := fun x ↦ instIsNormableSpaceTangentSpace I x
  let C : ∀ (t : ℝ≥0) (ω : Ω), (TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ) →L[ℝ] ℝ := fun t ω ↦
    if Continuous fun t ↦ X t ω then
      ∑ r ∈ Finset.range (N (X t ω)), TensorRates.pairing Finset.univ
        (fun q : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ↦ p r (X t ω) * c r q.1 q.2 t ω)
        (fun q ↦ (z r).coordVector q.1 (X t ω)) (fun q ↦ (z r).coordVector q.2 (X t ω))
    else 0
  have hCpos : ∀ t ω, (Continuous fun t ↦ X t ω) → ∀ b, C t ω b = ∑ r ∈ Finset.range (N (X t ω)),
      ∑ q : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), p r (X t ω) * c r q.1 q.2 t ω *
        b ((z r).coordVector q.1 (X t ω)) ((z r).coordVector q.2 (X t ω)) := by
    intro t ω hω b
    simp only [C, ite_eq_left hω, sum_apply, TensorRates.pairing_apply]
  have hCneg : ∀ t ω, (¬ Continuous fun t ↦ X t ω) → ∀ b, C t ω b = 0 := by
    intro t ω hω b
    simp only [C, ite_eq_right hω, zero_apply]
  have hsymm : ∀ t ω, ∀ b b' : TangentSpace I (X t ω) →L[ℝ] TangentSpace I (X t ω) →L[ℝ] ℝ,
      (∀ u v, b' u v = b v u) → C t ω b' = C t ω b := by
    intro t ω b b' hb
    by_cases hω : Continuous fun t ↦ X t ω
    · rw [hCpos t ω hω, hCpos t ω hω]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun q ↦ ?_
      rw [hb, hcs r q.1 q.2]
      rfl
    · rw [hCneg t ω hω, hCneg t ω hω]
  -- smooth coefficients of `p r b`
  choose a ha hab using fun (b : SmoothBilinearForm I S) (r : ℕ) ↦
    AtlasSeries.bilinearForm_representation_fin (z r) (F r) (p r) (hsupp r).2 (hF r) b
  have hCa : ∀ (b : SmoothBilinearForm I S) t ω, (Continuous fun t ↦ X t ω) → ∀ k ≥ N (X t ω),
      C t ω (b (X t ω)) = ∑ r ∈ Finset.range k, ∑ l, a b r l (X t ω) *
        c r (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2 t ω := by
    intro b t ω hω k hk
    rw [hCpos t ω hω]
    have h1 : ∀ r, ∑ l, a b r l (X t ω) * c r (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2 t ω =
        ∑ q : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E), p r (X t ω) * c r q.1 q.2 t ω *
          b (X t ω) ((z r).coordVector q.1 (X t ω)) ((z r).coordVector q.2 (X t ω)) := by
      intro r
      refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun l ↦ ?_
      rw [ha b r l]
      ring
    simp only [h1]
    refine Finset.sum_subset (Finset.range_mono hk) fun r _ hr ↦ ?_
    have h0 : p r (X t ω) = 0 := hp0 _ r (by simpa using hr)
    simp [h0]
  have hprog : ∀ b : SmoothBilinearForm I S, IsStronglyProgressive 𝓕 fun t ω ↦ C t ω (b (X t ω)) := by
    intro b
    refine isStronglyProgressive_of_tendsto (U := fun k t ω ↦ ∑ r ∈ Finset.range k, ∑ l,
      {ω | Continuous fun t ↦ X t ω}.indicator (fun ω ↦ a b r l (X t ω)) ω *
        c r (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2 t ω) (fun k ↦ ?_) ?_
    · exact IsStronglyProgressive.finsetSum fun r _ ↦ IsStronglyProgressive.finsetSum fun l _ ↦
        (TensorRates.isStronglyProgressive_indicator h𝓕 hX (a b r l)).mul (hc₀ r _ _)
    · refine tendsto_pi_nhds.2 fun t ↦ tendsto_pi_nhds.2 fun ω ↦ ?_
      by_cases hω : Continuous fun t ↦ X t ω
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (N (X t ω))] with k hk
        simp only [Set.indicator, Set.mem_ofPred_eq, hω, ite_true]
        exact hCa b t ω hω k hk
      · simp only [Set.indicator, Set.mem_ofPred_eq, hω, ite_false, zero_mul, Finset.sum_const_zero, hCneg t ω hω]
        exact tendsto_const_nhds
  -- comparison with a density of `b[X]`
  have hkey : ∀ b : SmoothBilinearForm I S, ∃ (V : ℝ≥0 → Ω → ℝ) (d : ℝ≥0 → Ω → ℝ), IsManifoldCovariation I 𝓕 P X (fun x ↦ b x) V ∧
      Indistinguishable P V (fun t ω ↦ ∫ s in Set.Ioc 0 t, d s ω ∂lebesgueNNReal) ∧
      (∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s ↦ d s ω) (Set.Ioc 0 t) lebesgueNNReal) ∧
      ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, d t ω = C t ω (b (X t ω)) := by
    intro b
    obtain ⟨V, hV, hVa⟩ := hC b
    obtain ⟨d, -, hdi, hdV⟩ := TensorRates.exists_density h𝓕 hV hVa
    refine ⟨V, d, hV, hdV, hdi, ?_⟩
    have hint := fun r ↦ hV.integral_eq _ (p r) (a b r) (fun l ↦ F r (finProdFinEquiv.symm l).1)
      (fun l ↦ F r (finProdFinEquiv.symm l).2) (fun l ↦ W r (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2)
      (hab b r) fun l ↦ hW r _ _
    filter_upwards [hX.continuous, hdi, hdV, ae_all_iff.2 hint, ae_all_iff.2 fun r ↦ ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hci₀ r i j,
      ae_all_iff.2 fun r ↦ ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hcV₀ r i j] with ω hω h1 h2 h3 h4 h5
    have h6 : ∀ r, ∀ᵐ s ∂lebesgueNNReal, p r (X s ω) * d s ω =
        ∑ l, a b r l (X s ω) * c r (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2 s ω := by
      intro r
      refine TensorRates.ae_mul_eq_sum (p := fun s ↦ p r (X s ω)) (c := fun s ↦ d s ω) (a := fun l s ↦ a b r l (X s ω))
        (d := fun l s ↦ c r (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2 s ω) ((p r).contMDiff.continuous.comp hω) h1
        (fun l ↦ (a b r l).contMDiff.continuous.comp hω) (fun l t ↦ h4 r _ _ t) fun t ↦ ?_
      have h7 := h3 r t
      simp only [finiteVariationIntegral, W] at h7
      rw [← funext h2, h7]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [funext (h5 r _ _)]
    filter_upwards [ae_all_iff.2 h6] with s hs
    rw [hCa b s ω hω _ le_rfl, ← Finset.sum_congr rfl fun r _ ↦ hs r, ← Finset.sum_mul, hN _ _ le_rfl, one_mul]
  have hfin : ∀ b : SmoothBilinearForm I S, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖C s ω (b (X s ω))‖ₑ ∂lebesgueNNReal < ⊤ := by
    intro b
    obtain ⟨V, d, -, -, hdi, hd⟩ := hkey b
    filter_upwards [hdi, hd] with ω h1 h2 t
    exact ((h1 t).congr (ae_restrict_of_ae h2)).2
  have hrate : IsLocalDiffusionRate I 𝓕 P X C := by
    refine ⟨hX, hsymm, hprog, hfin, fun b ↦ ?_⟩
    obtain ⟨V, d, hV, hdV, -, hd⟩ := hkey b
    refine FiniteBracket.congr hV
      (fun t ↦ (Internal.StochasticEquations.stronglyMeasurable_integral_Ioc_of_isStronglyProgressive (hprog b) t).measurable) ?_
    filter_upwards [hdV, hd] with ω h1 h2 t
    rw [h1 t]
    exact (integral_congr_ae (ae_restrict_of_ae h2)).symm
  exact ⟨C, hrate, fun C' hC' ↦ LocalRates.rate_unique h𝓕 hrate hC'⟩

end Kallenberg.Internal.StochasticGeometry
