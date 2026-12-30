/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
public import Kallenberg.Internal.StochasticGeometry.AtlasSeries
public import Kallenberg.Internal.StochasticGeometry.DriftCoframe
public import Kallenberg.Internal.StochasticGeometry.PrimitiveTests
public import Kallenberg.Internal.StochasticGeometry.ProgressiveDensity
public import Kallenberg.Internal.StochasticGeometry.TestFrames
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.BrownianCalculus.IdentityPath

/-! # Auxiliary results: Construction and uniqueness of drift rates

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.LocalCharacteristics`: the
local drift of a semimartingale in a manifold is glued from the densities of the drift processes of
countably many smooth functions, by means of the first function of a partition of unity which is not
`0` at the current position. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold
open Kallenberg.Internal.StochasticCalculus
open Kallenberg.Internal.BrownianCalculus

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-! ### Progressive processes selected by a first index -/

section Selection

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

open scoped Classical in
/-- Let `v n` and `q n` be progressive processes, and let `N t ω` be, on an event `G` known at time
`0`, the first index `n` with `q n t ω ≠ 0`. Then the process equal to `v (N t ω) t ω` on `G` and to
`0` outside `G` is progressive. -/
theorem VectorRates.isStronglyProgressive_first {G : Set Ω} (hG : ∀ t, MeasurableSet[𝓕 t] G) {q v : ℕ → ℝ≥0 → Ω → ℝ}
    (hq : ∀ n, IsStronglyProgressive 𝓕 (q n)) (hv : ∀ n, IsStronglyProgressive 𝓕 (v n)) {N : ℝ≥0 → Ω → ℕ}
    (hN : ∀ t, ∀ ω ∈ G, q (N t ω) t ω ≠ 0 ∧ ∀ k < N t ω, q k t ω = 0) :
    IsStronglyProgressive 𝓕 fun t ω ↦ if ω ∈ G then v (N t ω) t ω else 0 := by
  intro t
  let _ : MeasurableSpace Ω := 𝓕 t
  have hG' : MeasurableSet {y : Set.Iic t × Ω | y.2 ∈ G} := measurable_snd (hG t)
  have hex : ∀ y : Set.Iic t × Ω, ∃ n, y.2 ∉ G ∨ q n y.1 y.2 ≠ 0 := fun y ↦ by
    by_cases hy : y.2 ∈ G
    · exact ⟨N y.1 y.2, Or.inr (hN y.1 y.2 hy).1⟩
    · exact ⟨0, Or.inl hy⟩
  obtain ⟨K, hK, hKN⟩ : ∃ K : Set.Iic t × Ω → ℕ, Measurable K ∧ ∀ y, y.2 ∈ G → K y = N y.1 y.2 := by
    refine ⟨fun y ↦ Nat.find (hex y), measurable_find hex fun k ↦ ?_, fun y hy ↦ ?_⟩
    · exact hG'.compl.union ((hq k t).measurable (measurableSet_singleton (0 : ℝ)).compl)
    · rw [Nat.find_eq_iff]
      exact ⟨Or.inr (hN y.1 y.2 hy).1, fun k hk h ↦ h.elim (fun h ↦ h hy) fun h ↦ h ((hN y.1 y.2 hy).2 k hk)⟩
  have hall : Measurable fun y : ℕ × (Set.Iic t × Ω) ↦ v y.1 y.2.1 y.2.2 :=
    measurable_from_prod_countable_right fun n ↦ (hv n t).measurable
  have hcomp : Measurable fun y : Set.Iic t × Ω ↦ v (K y) y.1 y.2 := hall.comp (hK.prodMk measurable_id)
  have hite : Measurable fun y : Set.Iic t × Ω ↦ if y.2 ∈ G then v (K y) y.1 y.2 else 0 := Measurable.ite hG' hcomp measurable_const
  convert hite.stronglyMeasurable using 1
  funext y
  by_cases hy : y.2 ∈ G
  · simp only [hy, ite_true, hKN y hy]
  · simp only [hy, ite_false]

end Selection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S]
  [SecondCountableTopology S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] [IsProbabilityMeasure P]
  [𝓕.IsRightContinuous] in
/-- For a complete filtration, the event that a semimartingale in a manifold has a continuous path
is known at every time. -/
theorem VectorRates.measurableSet_continuous (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X) (t : ℝ≥0) :
    MeasurableSet[𝓕 t] {ω | Continuous fun s ↦ X s ω} := by
  have h := (h𝓕.measurableSet_of_null t _ (ae_iff.1 hX.continuous)).compl
  convert h using 1
  ext ω
  simp

omit [BoundarylessManifold I S] [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
open scoped Classical in
/-- For a complete filtration, a smooth function of a semimartingale in a manifold, replaced by `0`
on the paths which are not continuous, is progressive. -/
theorem VectorRates.isStronglyProgressive_smooth (h𝓕 : 𝓕.IsCompleteFor P) {X : ℝ≥0 → Ω → S} (hX : IsManifoldSemimartingale I 𝓕 P X)
    (f : C^∞⟮I, S; ℝ⟯) :
    IsStronglyProgressive 𝓕 fun t ω ↦ if ω ∈ {ω | Continuous fun s ↦ X s ω} then f (X t ω) else 0 := by
  borelize S
  refine isStronglyProgressive_of_isRightContinuous (fun t ↦ ?_) fun ω ↦ ?_
  · exact (Measurable.ite (VectorRates.measurableSet_continuous h𝓕 hX t)
      (f.contMDiff.continuous.measurable.comp (Kallenberg.IsManifoldSemimartingale.adapted hX t)) measurable_const).stronglyMeasurable
  · by_cases hω : Continuous fun s ↦ X s ω
    · simp only [Set.mem_ofPred_eq, hω, ite_true]
      exact (f.contMDiff.continuous.comp hω).isRightContinuous
    · simp only [Set.mem_ofPred_eq, hω, ite_false]
      exact continuous_const.isRightContinuous

omit [FiniteDimensional ℝ E] [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S] [IsManifold I ∞ S] in
/-- Given a partition of unity as in `AtlasSeries.atlas`, every point `x` has a first index `N x`
for which the function is not `0` at `x`. -/
theorem VectorRates.exists_first {p : ℕ → C^∞⟮I, S; ℝ⟯}
    (hp : ∀ K : Set S, IsCompact K → ∃ N : ℕ, ∀ m ≥ N, ∀ x ∈ K, (∑ r ∈ Finset.range m, p r x) = 1) :
    ∃ N : S → ℕ, ∀ x, p (N x) x ≠ 0 ∧ ∀ k < N x, p k x = 0 := by
  classical
  have hex : ∀ x, ∃ r, p r x ≠ 0 := by
    intro x
    by_contra! h
    obtain ⟨n, hn⟩ := hp {x} isCompact_singleton
    have h1 := hn n le_rfl x rfl
    rw [Finset.sum_eq_zero fun r _ ↦ h r] at h1
    exact zero_ne_one h1
  exact ⟨fun x ↦ Nat.find (hex x), fun x ↦ ⟨Nat.find_spec (hex x), fun k hk ↦ not_not.1 (Nat.find_min (hex x) hk)⟩⟩

/-- If `p df = ∑ i, c i dg i`, and if the drift processes of `f` and `g i` have the densities `a`
and `b i`, then `p(X) a = ∑ i, c i(X) b i` for almost every `ω` and almost every time. -/
theorem VectorRates.ae_weighted_density (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {X : ℝ≥0 → Ω → S} {n : ℕ} {p f : C^∞⟮I, S; ℝ⟯}
    {c g : Fin n → C^∞⟮I, S; ℝ⟯} {A a : ℝ≥0 → Ω → ℝ} {B b : Fin n → ℝ≥0 → Ω → ℝ} (hf : IsConnectionDriftProcess D 𝓕 P X f A)
    (hg : ∀ i, IsConnectionDriftProcess D 𝓕 P X (g i) (B i))
    (he : ∀ x u, p x * mvfderiv I f x u = ∑ i, c i x * mvfderiv I (g i) x u)
    (ha : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ a s ω) (Set.Ioc 0 t) lebesgueNNReal)
    (hAa : Indistinguishable P A fun t ω ↦ ∫ s in Set.Ioc 0 t, a s ω ∂lebesgueNNReal)
    (hb : ∀ i, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ b i s ω) (Set.Ioc 0 t) lebesgueNNReal)
    (hBb : ∀ i, Indistinguishable P (B i) fun t ω ↦ ∫ s in Set.Ioc 0 t, b i s ω ∂lebesgueNNReal) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, p (X t ω) * a t ω = ∑ i, c i (X t ω) * b i t ω := by
  filter_upwards [DriftCoframe.weighted h𝓕 hf hg he, hf.isManifoldSemimartingale.continuous, ha, hAa, ae_all_iff.2 hb, ae_all_iff.2 hBb]
    with ω hw hX ha hAa hb hBb
  have hint : ∀ (q : C^∞⟮I, S; ℝ⟯) (d : ℝ≥0 → ℝ), (∀ t : ℝ≥0, IntegrableOn d (Set.Ioc 0 t) lebesgueNNReal) →
      ∀ t : ℝ≥0, IntegrableOn (fun s ↦ q (X s ω) * d s) (Set.Ioc 0 t) lebesgueNNReal := fun q d hd t ↦
    (hd t).continuousOn_mul_of_subset (q.contMDiff.continuous.comp hX).continuousOn isCompact_Icc measurableSet_Ioc Set.Ioc_subset_Icc_self
  have hpath : ∀ (q : C^∞⟮I, S; ℝ⟯) (C d : ℝ≥0 → Ω → ℝ), (∀ t, C t ω = ∫ s in Set.Ioc 0 t, d s ω ∂lebesgueNNReal) →
      (∀ t : ℝ≥0, IntegrableOn (fun s ↦ d s ω) (Set.Ioc 0 t) lebesgueNNReal) → ∀ t : ℝ≥0,
        finiteVariationIntegral (fun s ω ↦ q (X s ω)) C t ω = ∫ s in Set.Ioc 0 t, q (X s ω) * d s ω ∂lebesgueNNReal := by
    intro q C d hC hd t
    rw [finiteVariationIntegral, funext hC]
    exact pathIntegral_density hd (hint q _ hd t)
  refine PrimitiveTests.unique (hint p _ ha) (fun t ↦ integrable_finsetSum _ fun i _ ↦ hint (c i) _ (hb i) t) fun t ↦ ?_
  rw [integral_finsetSum _ fun i _ ↦ hint (c i) _ (hb i) t, ← hpath p A a hAa ha t, hw t]
  exact Finset.sum_congr rfl fun i _ ↦ hpath (c i) (B i) (b i) (hBb i) (hb i) t

/-- [kallenberg2021], Theorem 35.15 (i): if the processes `A_f` of a semimartingale `X` in `S` are
absolutely continuous, then `X` has a local drift, unique for almost every `ω` and almost every
time. -/
theorem exists_isLocalDrift_and_ae_unique (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S} {X : ℝ≥0 → Ω → S}
    (hA : ∀ f : C^∞⟮I, S; ℝ⟯, ∃ A : ℝ≥0 → Ω → ℝ, IsConnectionDriftProcess D 𝓕 P X f A ∧ IsAbsolutelyContinuousProcess P A) :
    ∃ A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω), IsLocalDrift D 𝓕 P X A ∧
      ∀ A' : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω), IsLocalDrift D 𝓕 P X A' → ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, A' t ω = A t ω := by
  classical
  have : Nonempty S := ⟨X 0 (MeasureTheory.nonempty_of_isProbabilityMeasure P).some⟩
  choose B hB hBac using hA
  have hX := (hB 0).isManifoldSemimartingale
  choose a haprog hafin hBa using fun f ↦ (isAbsolutelyContinuousProcess_iff_exists_density h𝓕 (hB f).adapted (hB f).continuous (hB f).zero
    (hB f).hasLocallyFiniteVariation).1 (hBac f)
  have haint : ∀ f, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ a f s ω) (Set.Ioc 0 t) lebesgueNNReal := fun f ↦ by
    filter_upwards [hafin f] with ω hω t
    exact integrableOn_of_lintegral_lt_top (measurable_section_of_isStronglyProgressive (haprog f) ω) (hω t)
  obtain ⟨p, z, F, -, hsupp, hF, hpu⟩ := AtlasSeries.atlas (I := I) (S := S)
  obtain ⟨N, hN⟩ := VectorRates.exists_first hpu
  let G : Set Ω := {ω | Continuous fun s ↦ X s ω}
  let A : ∀ (t : ℝ≥0) (ω : Ω), TangentSpace I (X t ω) := fun t ω ↦
    if ω ∈ G then ∑ i, a (F (N (X t ω)) i) t ω • (z (N (X t ω))).coordVector i (X t ω) else 0
  -- the coefficients of `p r df`
  have hcoef : ∀ (f : C^∞⟮I, S; ℝ⟯) (r : ℕ), ∃ c : Fin (Module.finrank ℝ E) → C^∞⟮I, S; ℝ⟯,
      (∀ i x, c i x = p r x * mvfderiv I f x ((z r).coordVector i x)) ∧
        ∀ x u, p r x * mvfderiv I f x u = ∑ i, c i x * mvfderiv I (F r i) x u := by
    intro f r
    obtain ⟨α, hα⟩ := exists_smoothOneForm_eq_mvfderiv f
    simpa only [hα] using AtlasSeries.oneForm_representation (z r) (F r) (p r) (hsupp r).2 (hF r) α
  choose c hc hcsum using hcoef
  have hpair : ∀ (f : C^∞⟮I, S; ℝ⟯) (t : ℝ≥0), ∀ ω ∈ G, mvfderiv I f (X t ω) (A t ω) =
      ∑ i, a (F (N (X t ω)) i) t ω * (c f (N (X t ω)) i (X t ω) / p (N (X t ω)) (X t ω)) := by
    intro f t ω hω
    have hAt : A t ω = ∑ i, a (F (N (X t ω)) i) t ω • (z (N (X t ω))).coordVector i (X t ω) := ite_eq_left hω
    rw [hAt, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, hc, mul_div_cancel_left₀ _ (hN (X t ω)).1]
  -- the pairings with smooth functions are progressive
  have hprog : ∀ f : C^∞⟮I, S; ℝ⟯, IsStronglyProgressive 𝓕 fun t ω ↦ mvfderiv I f (X t ω) (A t ω) := by
    intro f
    let e : C^∞⟮I, S; ℝ⟯ → ℝ≥0 → Ω → ℝ := fun q t ω ↦ if ω ∈ G then q (X t ω) else 0
    have he : ∀ q, IsStronglyProgressive 𝓕 (e q) := VectorRates.isStronglyProgressive_smooth h𝓕 hX
    have hv : ∀ r, IsStronglyProgressive 𝓕 fun t ω ↦ ∑ i, a (F r i) t ω * (e (c f r i) t ω / e (p r) t ω) := fun r t ↦
      Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (haprog (F r i) t).mul
        (((he (c f r i) t).measurable.div (he (p r) t).measurable).stronglyMeasurable)
    have h := VectorRates.isStronglyProgressive_first (VectorRates.measurableSet_continuous h𝓕 hX) (fun r ↦ he (p r)) hv
      (N := fun t ω ↦ N (X t ω)) fun t ω hω ↦ by
        have hω' : ω ∈ G := hω
        simpa only [e, ite_eq_left hω'] using hN (X t ω)
    convert h using 3 with t ω
    by_cases hω : ω ∈ G
    · rw [hpair f t ω hω]
      simp only [e, ite_eq_left hω]
      exact (ite_eq_left hω).symm
    · have hAt : A t ω = 0 := ite_eq_right hω
      rw [hAt, map_zero]
      exact (ite_eq_right hω).symm
  -- the pairing with `f` is a version of the density of the drift process of `f`
  have hver : ∀ f : C^∞⟮I, S; ℝ⟯, ∀ᵐ ω ∂P, ∀ᵐ t ∂lebesgueNNReal, mvfderiv I f (X t ω) (A t ω) = a f t ω := by
    intro f
    have h := ae_all_iff.2 fun r ↦ VectorRates.ae_weighted_density h𝓕 (hB f) (fun i ↦ hB (F r i)) (hcsum f r) (haint f) (hBa f)
      (fun i ↦ haint (F r i)) fun i ↦ hBa (F r i)
    filter_upwards [h, hX.continuous] with ω hω hcont
    filter_upwards [ae_all_iff.2 hω] with t ht
    rw [hpair f t ω hcont, ← mul_right_inj' (hN (X t ω)).1, ht (N (X t ω)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h0 := (hN (X t ω)).1
    field_simp
  have hdrift : IsLocalDrift D 𝓕 P X A := by
    refine ⟨hX, hprog, fun f ↦ ?_, fun f ↦ ?_⟩
    · filter_upwards [hver f, hafin f] with ω hω hfin t
      rw [lintegral_congr_ae (ae_restrict_of_ae (hω.mono fun s hs ↦ by rw [hs]))]
      exact hfin t
    · obtain ⟨V, hV, hM⟩ := (hB f).exists_covariation
      refine ⟨V, hV, IsContinuousLocalMartingale.congr h𝓕 hM ?_⟩
      filter_upwards [hver f, hBa f] with ω hω hBω t
      rw [hBω t, integral_congr_ae (ae_restrict_of_ae hω)]
  exact ⟨A, hdrift, fun A' hA' ↦ LocalRates.drift_unique h𝓕 hdrift hA'⟩

end Kallenberg.Internal.StochasticGeometry
