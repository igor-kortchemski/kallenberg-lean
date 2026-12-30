/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.Internal.StochasticGeometry.LawReduction
import Kallenberg.Internal.BrownianCalculus.Completion
import Kallenberg.Internal.BrownianCalculus.InfiniteClockTimeChange
import Kallenberg.StochasticCalculus.IntegrationByParts
import Kallenberg.Internal.StochasticCalculus.CompactExhaustion
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.StochasticGeometry.ManifoldIntegrals
import Kallenberg.Internal.StochasticGeometry.FormBundles
import Kallenberg.Internal.StochasticGeometry.SmoothCutoff

/-! # Auxiliary results: Zero bracket solutions

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.RateProblemLaws`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold ZeroAtInfty

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

section ConstantRates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

private theorem constantRates_isRateProblemLaw [MeasurableSpace S] [BorelSpace S]
    (D : HessianConnection I S) (μ : Measure S) [IsProbabilityMeasure μ] :
    IsRateProblemLaw D (fun _ ↦ 0) (fun _ ↦ 0) (μ.map fun x (_ : ℝ≥0) ↦ x) := by
  classical
  let m : MeasurableSpace (NullMeasurableSpace S μ) := NullMeasurableSpace.instMeasurableSpace
  let P : Measure (NullMeasurableSpace S μ) := μ.completion
  let 𝓕 : Filtration ℝ≥0 m := Filtration.const ℝ≥0 m le_rfl
  let X : ℝ≥0 → NullMeasurableSpace S μ → S := fun _ x => (x : S)
  have hP : IsProbabilityMeasure P := ⟨by
    change μ Set.univ = 1
    exact measure_univ⟩
  have hrc : 𝓕.IsRightContinuous := ⟨fun t => by
    rw [Filtration.const_apply]
    exact Filtration.le _ t⟩
  have hcompl : 𝓕.IsCompleteFor P := by
    refine ⟨?_, ?_⟩
    · exact Measure.completion.isComplete μ
    · intro t A hA
      exact (Measure.completion.isComplete μ).out' A hA
  have hmeas_coe :
      @Measurable (NullMeasurableSpace S μ) S m (inferInstance : MeasurableSpace S)
        (fun x : NullMeasurableSpace S μ => (x : S)) := by
    intro s hs
    exact MeasurableSet.nullMeasurableSet hs
  have hξ : ∀ f : C^∞⟮I, S; ℝ⟯, Measurable[𝓕 0] fun ω : NullMeasurableSpace S μ ↦ f (ω : S) := by
    intro f
    change @Measurable (NullMeasurableSpace S μ) ℝ m _ (fun x : NullMeasurableSpace S μ => f (x : S))
    exact f.contMDiff.continuous.measurable.comp hmeas_coe
  have hloc := Kallenberg.isLocalDrift_and_isLocalDiffusionRate_const hcompl D hξ
  have hsol : IsRateMartingaleProblemSolution D 𝓕 P X (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
    (Kallenberg.isLocalDrift_and_isLocalDiffusionRate_iff hcompl).mp hloc
  have ha : IsMeasurableVectorField I (fun _ : S ↦ 0) := by
    intro f
    have hzero : (fun x : S ↦ mvfderiv I f x (0 : TangentSpace I x)) = fun _ : S ↦ (0 : ℝ) := by
      funext x
      exact map_zero (mvfderiv I f x)
    rw [hzero]
    exact measurable_const
  have hc : IsMeasurableTensorField I (fun _ : S ↦ 0) := by
    intro b
    have hzero : (fun x : S ↦ (0 : (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ) (b x)) =
        fun _ : S ↦ (0 : ℝ) := by
      funext x
      rfl
    rw [hzero]
    exact measurable_const
  have hlaw := IsRateMartingaleProblemSolution_isRateProblemLaw_map hcompl ha hc hsol
  have hdiag : Measurable (fun (x : S) (_ : ℝ≥0) ↦ x) := by
    rw [measurable_pi_iff]
    intro t
    exact measurable_id
  have hmap : P.map (fun (ω : NullMeasurableSpace S μ) (t : ℝ≥0) => X t ω) =
      μ.map (fun (x : S) (_ : ℝ≥0) => x) := by
    change @Measure.map (NullMeasurableSpace S μ) (ℝ≥0 → S) m _ (fun ω => fun t => (ω : S)) P =
      μ.map (fun (x : S) (_ : ℝ≥0) => x)
    exact Kallenberg.Internal.BrownianCalculus.map_completion_eq μ hdiag.aemeasurable
  rw [← hmap]
  exact hlaw

/-- If a process with both autonomous rates zero is a semimartingale on a complete right-continuous
filtered space, then `f (X)` is constant in time almost surely, for every smooth function `f`. -/
private theorem constantRates_smooth_flat {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (D : HessianConnection I S) {X : ℝ≥0 → Ω → S}
    (hsol : IsRateMartingaleProblemSolution D 𝓕 P X (fun _ _ ↦ 0) (fun _ _ ↦ 0))
    (f : C^∞⟮I, S; ℝ⟯) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, f (X t ω) = f (X 0 ω) := by
  have hX := hsol.isManifoldSemimartingale
  have hMf : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ f (X t ω)) := by
    have h0 := hsol.isContinuousLocalMartingale f
    refine Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕 h0 ?_
    filter_upwards with ω t
    simp
  have hdiff : IsLocalDiffusionRate I 𝓕 P X (fun _ _ ↦ 0) :=
    ((Kallenberg.isLocalDrift_and_isLocalDiffusionRate_iff h𝓕).mpr hsol).2
  obtain ⟨α, hα⟩ := exists_smoothOneForm_eq_mvfderiv f
  obtain ⟨β, hβ⟩ := exists_smoothOneForm_eq_mvfderiv f
  obtain ⟨b, hb⟩ := exists_smoothBilinearForm_eq_tensorForm α β
  have hb_eq : ∀ x : S, b x = tensorForm I (fun y ↦ mvfderiv I f y) (fun y ↦ mvfderiv I f y) x := by
    intro x
    rw [(hb x).1]
    simp only [tensorForm]
    rw [hα x, hβ x]
  have hcov_b := hdiff.isManifoldCovariation b
  have hfun : (fun x : S ↦ b x) =
      tensorForm I (fun y ↦ mvfderiv I f y) (fun y ↦ mvfderiv I f y) := by
    funext x
    exact hb_eq x
  rw [hfun] at hcov_b
  have hcov_b' : IsManifoldCovariation I 𝓕 P X
      (tensorForm I (fun y ↦ mvfderiv I f y) (fun y ↦ mvfderiv I f y)) (fun _ _ ↦ (0 : ℝ)) := by
    convert hcov_b using 1
    ext t ω
    simp
  have hcovSemi : IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f (X t ω))
      (fun t ω ↦ f (X t ω)) (fun _ _ ↦ (0 : ℝ)) :=
    (isManifoldCovariation_tensorForm_iff h𝓕 hX f f (fun _ _ ↦ (0 : ℝ))).mp hcov_b'
  have hdec : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ f (X t ω))
      (fun t ω ↦ f (X t ω)) (fun _ _ ↦ (0 : ℝ)) :=
    { adapted := Kallenberg.Internal.StochasticCalculus.IsContinuousSemimartingale.adapted
        (hX.isContinuousSemimartingale f)
      isContinuousLocalMartingale := hMf
      adapted_variation := adapted_const 𝓕 (0 : ℝ)
      continuous_variation := .of_forall fun _ ↦ continuous_const
      zero_variation := .of_forall fun _ ↦ rfl
      hasLocallyFiniteVariation := Kallenberg.Internal.StochasticCalculus.hasLocallyFiniteVariation_zero
      indistinguishable := .of_forall fun _ _ ↦ by simp }
  have hcovM : IsCovariation 𝓕 P (fun t ω ↦ f (X t ω)) (fun t ω ↦ f (X t ω))
      (fun _ _ ↦ (0 : ℝ)) :=
    (Kallenberg.isSemimartingaleCovariation_iff h𝓕 hdec hdec (fun _ _ ↦ (0 : ℝ))).1 hcovSemi
  have hflat := Kallenberg.Internal.BrownianCalculus.ae_flat_of_covariation_flat h𝓕 hMf hcovM
  filter_upwards [hflat] with ω hω t
  exact (hω 0 t (zero_le) rfl).symm

omit [BoundarylessManifold I S] [SecondCountableTopology S] in
/-- For every pair `(n, t)` of an index of a countable topological basis and a finite set of
indices, there is a smooth function that is `1` on the closure of the `n`-th basis set and vanishes
outside the union of the basis sets indexed by `t`, whenever the former is compact and contained in
the latter. -/
private lemma constantRates_basisFunction_exists (b : ℕ → Set S)
    (hb : TopologicalSpace.IsTopologicalBasis (Set.range b)) (p : ℕ × Finset ℕ) :
    ∃ q : C^∞⟮I, S; ℝ⟯,
      (IsCompact (closure (b p.1)) ∧ closure (b p.1) ⊆ ⋃ m ∈ p.2, b m →
        (∀ x ∈ closure (b p.1), q x = 1) ∧
        (∀ x, x ∉ ⋃ m ∈ p.2, b m → q x = 0)) := by
  by_cases h : IsCompact (closure (b p.1)) ∧ closure (b p.1) ⊆ ⋃ m ∈ p.2, b m
  · have hO : IsOpen (⋃ m ∈ p.2, b m) :=
      isOpen_biUnion fun m _ => hb.isOpen (Set.mem_range_self m)
    obtain ⟨q, -, hq_tsupp, -, hq_one⟩ := SmoothCutoff.cutoff I h.1 hO h.2
    refine ⟨q, fun _ => ⟨?_, ?_⟩⟩
    · intro x hx
      exact hq_one.self_of_nhdsSet x hx
    · intro x hxO
      exact image_eq_zero_of_notMem_tsupport (fun hmem => hxO (hq_tsupp hmem))
  · exact ⟨0, fun h' => (h h').elim⟩

omit [BoundarylessManifold I S] [SecondCountableTopology S] in
/-- A smooth function associated with a basis set and a finite union of basis sets, used to
separate points of `S`. -/
private noncomputable def constantRatesBasisFunction (b : ℕ → Set S)
    (hb : TopologicalSpace.IsTopologicalBasis (Set.range b)) (p : ℕ × Finset ℕ) :
    C^∞⟮I, S; ℝ⟯ :=
  Classical.choose (constantRates_basisFunction_exists (I := I) b hb p)

omit [BoundarylessManifold I S] in
/-- A countable family of smooth functions separates points: for `x ≠ y` there is a pair
`(n, t)` of a basis index and a finite set of indices whose associated function takes different
values at `x` and at `y`. -/
private theorem constantRates_basis_separates (b : ℕ → Set S)
    (hb : TopologicalSpace.IsTopologicalBasis (Set.range b)) {x y : S} (hxy : x ≠ y) :
    ∃ p : ℕ × Finset ℕ, constantRatesBasisFunction (I := I) b hb p x ≠
      constantRatesBasisFunction (I := I) b hb p y := by
  classical
  have : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨u, v, hu_nhds, hv_nhds, hu_compact, -, huv⟩ := t2_separation_compact_nhds hxy
  obtain ⟨B, hBmem, hxB, hclBu⟩ := hb.exists_closure_subset hu_nhds
  rcases hBmem with ⟨n, rfl⟩
  have hKcompact : IsCompact (closure (b n)) :=
    hu_compact.of_isClosed_subset isClosed_closure hclBu
  have hyu : y ∉ u := by
    intro hyu
    exact Set.disjoint_left.mp huv hyu (mem_of_mem_nhds hv_nhds)
  have hyK : y ∉ closure (b n) := fun hyK => hyu (hclBu hyK)
  obtain ⟨O₁, O₂, hO₁, hO₂, hKO₁, hyO₂, hdisj⟩ :=
    hKcompact.separation_of_notMem hyK
  have hyO₁ : y ∉ O₁ := by
    intro hyO₁
    exact Set.disjoint_left.mp hdisj hyO₁ hyO₂
  have hchoose : ∀ z : closure (b n), ∃ m : ℕ, (z : S) ∈ b m ∧ b m ⊆ O₁ := by
    intro z
    obtain ⟨C, hCmem, hzC, hCO⟩ := hb.isOpen_iff.mp hO₁ (z : S) (hKO₁ z.2)
    rcases hCmem with ⟨m, rfl⟩
    exact ⟨m, hzC, hCO⟩
  let m : closure (b n) → ℕ := fun z => Classical.choose (hchoose z)
  have hm : ∀ z : closure (b n), (z : S) ∈ b (m z) ∧ b (m z) ⊆ O₁ :=
    fun z => Classical.choose_spec (hchoose z)
  have hcover : closure (b n) ⊆ ⋃ z : closure (b n), b (m z) := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, (hm ⟨z, hz⟩).1⟩
  have hUopen : ∀ z : closure (b n), IsOpen (b (m z)) := fun z =>
    hb.isOpen (Set.mem_range_self (m z))
  obtain ⟨t₀, ht₀⟩ := hKcompact.elim_finite_subcover (fun z : closure (b n) => b (m z)) hUopen hcover
  let t : Finset ℕ := t₀.image m
  have hKsub : closure (b n) ⊆ ⋃ r ∈ t, b r := by
    intro z hz
    rcases Set.mem_iUnion₂.mp (ht₀ hz) with ⟨w, hw, hzw⟩
    exact Set.mem_iUnion₂.mpr ⟨m w, Finset.mem_image_of_mem m hw, hzw⟩
  have hOsub : (⋃ r ∈ t, b r) ⊆ O₁ := by
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨r, hr, hzr⟩
    rcases Finset.mem_image.mp hr with ⟨w, _, rfl⟩
    exact (hm w).2 hzr
  have hyO : y ∉ ⋃ r ∈ t, b r := fun hy => hyO₁ (hOsub hy)
  have hspec := Classical.choose_spec (constantRates_basisFunction_exists (I := I) b hb (n, t))
    ⟨hKcompact, hKsub⟩
  refine ⟨(n, t), ?_⟩
  have hxK : x ∈ closure (b n) := subset_closure hxB
  have hxone : constantRatesBasisFunction (I := I) b hb (n, t) x = 1 := hspec.1 x hxK
  have hyzero : constantRatesBasisFunction (I := I) b hb (n, t) y = 0 := hspec.2 y hyO
  rw [hxone, hyzero]
  norm_num

/-- Every path of a solution of the rate problem with rates `0` is almost surely constant. -/
private theorem constantRates_paths_const {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (D : HessianConnection I S) {X : ℝ≥0 → Ω → S}
    (hsol : IsRateMartingaleProblemSolution D 𝓕 P X (fun _ _ ↦ 0) (fun _ _ ↦ 0)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = X 0 ω := by
  obtain ⟨b, hb⟩ := TopologicalSpace.exists_seq_basis S
  have hall : ∀ᵐ ω ∂P, ∀ p : ℕ × Finset ℕ, ∀ t : ℝ≥0,
      constantRatesBasisFunction (I := I) b hb p (X t ω) =
        constantRatesBasisFunction (I := I) b hb p (X 0 ω) := by
    rw [ae_all_iff]
    intro p
    exact constantRates_smooth_flat h𝓕 D hsol (constantRatesBasisFunction (I := I) b hb p)
  filter_upwards [hall] with ω hω t
  by_contra hne
  obtain ⟨p, hp⟩ := constantRates_basis_separates (I := I) b hb hne
  exact hp (hω p t)

/-- A rate problem law with zero rates and a given initial law is the pushforward of the initial
law by the constant-path map. -/
private theorem constantRates_law_unique [MeasurableSpace S] [BorelSpace S]
    (D : HessianConnection I S) (μ : Measure S) [IsProbabilityMeasure μ]
    {Q : Measure (ℝ≥0 → S)} (hQ : IsRateProblemLaw D (fun _ ↦ 0) (fun _ ↦ 0) Q)
    (hQ0 : Q.map (fun y : ℝ≥0 → S ↦ y 0) = μ) :
    Q = μ.map (fun (x : S) (_ : ℝ≥0) ↦ x) := by
  obtain ⟨Ω, m, P, 𝓕, X, hP, hrc, hcompl, hsol, hmeas, hmap⟩ := hQ
  have : IsProbabilityMeasure P := hP
  have : 𝓕.IsRightContinuous := hrc
  have hconst := constantRates_paths_const (I := I) hcompl D hsol
  have hpath_ae : (fun ω : Ω ↦ (fun t : ℝ≥0 ↦ X t ω)) =ᵐ[P]
      (fun ω : Ω ↦ fun _ : ℝ≥0 ↦ X 0 ω) := by
    filter_upwards [hconst] with ω hω
    funext t
    exact hω t
  have hX0meas : Measurable fun ω : Ω ↦ X 0 ω :=
    (measurable_pi_apply (0 : ℝ≥0)).comp hmeas
  have hdiag : Measurable (fun (x : S) (_ : ℝ≥0) ↦ x) := by
    rw [measurable_pi_iff]
    intro t
    exact measurable_id
  have hmap_const : P.map (fun ω : Ω ↦ fun _ : ℝ≥0 ↦ X 0 ω) =
      (P.map fun ω : Ω ↦ X 0 ω).map (fun (x : S) (_ : ℝ≥0) ↦ x) := by
    rw [Measure.map_map hdiag hX0meas]
    rfl
  have hinit : P.map (fun ω : Ω ↦ X 0 ω) = Q.map (fun y : ℝ≥0 → S ↦ y 0) := by
    rw [← hmap, Measure.map_map (measurable_pi_apply (0 : ℝ≥0)) hmeas]
    rfl
  calc Q = P.map (fun ω (t : ℝ≥0) ↦ X t ω) := hmap.symm
    _ = P.map (fun ω : Ω ↦ fun _ : ℝ≥0 ↦ X 0 ω) := Measure.map_congr hpath_ae
    _ = (P.map fun ω : Ω ↦ X 0 ω).map (fun (x : S) (_ : ℝ≥0) ↦ x) := hmap_const
    _ = (Q.map fun y : ℝ≥0 → S ↦ y 0).map (fun (x : S) (_ : ℝ≥0) ↦ x) := by rw [hinit]
    _ = μ.map (fun (x : S) (_ : ℝ≥0) ↦ x) := by rw [hQ0]

/-- Check of `IsRateProblemWellPosed`: with the rates `0` the solutions are the constant processes,
so the problem is well-posed for every initial law. -/
theorem isRateProblemWellPosed_zero [MeasurableSpace S] [BorelSpace S] (D : HessianConnection I S) (μ : Measure S) [IsProbabilityMeasure μ] :
    IsRateProblemWellPosed D (fun _ ↦ 0) (fun _ ↦ 0) μ ∧ IsRateProblemLaw D (fun _ ↦ 0) (fun _ ↦ 0) (μ.map fun x (_ : ℝ≥0) ↦ x) := by
  have hlaw := constantRates_isRateProblemLaw (I := I) D μ
  refine ⟨?_, hlaw⟩
  refine ⟨μ.map (fun x (_ : ℝ≥0) ↦ x), ⟨hlaw, ?_⟩, ?_⟩
  · have hdiag : Measurable (fun (x : S) (_ : ℝ≥0) ↦ x) := by
      rw [measurable_pi_iff]
      intro t
      exact measurable_id
    rw [Measure.map_map (measurable_pi_apply (0 : ℝ≥0)) hdiag]
    have hcomp : (fun y : ℝ≥0 → S ↦ y 0) ∘ (fun (x : S) (_ : ℝ≥0) ↦ x) = id := by
      funext x
      rfl
    rw [hcomp, Measure.map_id]
  · intro Q hQ
    exact constantRates_law_unique (I := I) D μ hQ.1 hQ.2

end ConstantRates

end Kallenberg.Internal.StochasticGeometry
