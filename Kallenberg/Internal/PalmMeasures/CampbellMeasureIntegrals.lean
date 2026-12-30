/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.VagueConvergence.MeasureVersion

/-! # Integrals and σ-finiteness of the Campbell measure

Proofs of the statements on `campbellMeasure` in `Kallenberg.PalmMeasures.CampbellMeasures`. A
random measure is not a kernel, since it is only almost surely boundedly finite. The kernel
`evalKernelVersion` replaces it: it is s-finite, and it is the identity on the boundedly finite
measures. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

variable {Ω S T : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  [MeasurableSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T]
  {ξ : Ω → Measure S} {η : Ω → T}

/-! ### The s-finite evaluation kernel through the boundedly finite version -/

/-- The evaluation kernel on all measures of a localized space, pulled back along the version in
`𝓜_S`. It is s-finite and agrees with a boundedly finite measure. -/
noncomputable def evalKernelVersion : Kernel (Measure S) S :=
  (BoundedlyFiniteMeasure.evalKernel (S := S)).comap
    (Measure.boundedlyFiniteVersion (S := S))
    Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion

/-- The kernel `evalKernelVersion` is s-finite. -/
theorem isSFiniteKernel_evalKernelVersion : IsSFiniteKernel (evalKernelVersion (S := S)) := by
  have hEval : IsSFiniteKernel (BoundedlyFiniteMeasure.evalKernel (S := S)) :=
    BoundedlyFiniteMeasure.isSFiniteKernel_evalKernel
  exact Kernel.IsSFiniteKernel.comap (κ := BoundedlyFiniteMeasure.evalKernel (S := S))
    (g := Measure.boundedlyFiniteVersion (S := S))
    Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion

/-- On boundedly finite measures, `evalKernelVersion` is the measure itself. -/
theorem evalKernelVersion_apply_of_isBoundedlyFinite {μ : Measure S} (hμ : μ.IsBoundedlyFinite) :
    evalKernelVersion (S := S) μ = μ :=
  Kallenberg.Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hμ

/-- The evaluation kernel pulled back along a measurable random measure `ξ : Ω → Measure S`. -/
noncomputable def evalKernelComap (ξ : Ω → Measure S) (hξ : Measurable ξ) : Kernel Ω S :=
  (evalKernelVersion (S := S)).comap ξ hξ

/-- `evalKernelComap ξ hξ` is s-finite. -/
theorem isSFiniteKernel_evalKernelComap {ξ : Ω → Measure S} (hξ : Measurable ξ) :
    IsSFiniteKernel (evalKernelComap ξ hξ) := by
  have hEval : IsSFiniteKernel (evalKernelVersion (S := S)) :=
    isSFiniteKernel_evalKernelVersion
  exact Kernel.IsSFiniteKernel.comap (κ := evalKernelVersion (S := S)) (g := ξ) hξ

/-- For a random measure, `evalKernelComap` agrees with the random measure itself almost surely. -/
theorem evalKernelComap_ae_eq {ξ : Ω → Measure S} {P : Measure Ω} (hξ : IsRandomMeasure ξ P) :
    ∀ᵐ ω ∂P, evalKernelComap ξ hξ.measurable ω = ξ ω := by
  filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
  exact evalKernelVersion_apply_of_isBoundedlyFinite hω

/-- For measurable `F` on `Ω × S`, the integral against `evalKernelComap ξ hξ` is measurable. -/
theorem measurable_lintegral_evalKernelComap {ξ : Ω → Measure S} (hξ : Measurable ξ)
    {F : Ω × S → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun ω ↦ ∫⁻ s, F (ω, s) ∂(evalKernelComap ξ hξ ω) := by
  have hFin : IsSFiniteKernel (evalKernelComap ξ hξ) := isSFiniteKernel_evalKernelComap hξ
  exact hF.lintegral_kernel_prod_right' (κ := evalKernelComap ξ hξ)

/-- For a random measure `ξ` and measurable `F` on `Ω × S`, the integral against `ξ ω` is almost
everywhere measurable, for any measure `P`. -/
theorem aemeasurable_lintegral {ξ : Ω → Measure S} {P : Measure Ω} (hξ : IsRandomMeasure ξ P)
    {F : Ω × S → ℝ≥0∞} (hF : Measurable F) :
    AEMeasurable (fun ω ↦ ∫⁻ s, F (ω, s) ∂(ξ ω)) P := by
  have hMeas := measurable_lintegral_evalKernelComap hξ.measurable hF
  refine (aemeasurable_congr ?_).2 hMeas.aemeasurable
  filter_upwards [evalKernelComap_ae_eq hξ] with ω hω
  rw [hω]

/-- For measurable `ξ` and `η`, the map `ω ↦ (K ω).map (fun s ↦ (s, η ω))` is measurable, where
`K = evalKernelComap ξ hξ`. -/
theorem measurable_map_prod_evalKernelComap {ξ : Ω → Measure S} (hξ : Measurable ξ)
    {η : Ω → T} (hη : Measurable η) :
    Measurable fun ω ↦ (evalKernelComap ξ hξ ω).map fun s ↦ (s, η ω) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  let F : Ω × S → ℝ≥0∞ := fun p ↦ (A.indicator (1 : S × T → ℝ≥0∞)) (p.2, η p.1)
  have hF : Measurable F :=
    ((measurable_const : Measurable fun _ : S × T ↦ (1 : ℝ≥0∞)).indicator hA).comp
      (measurable_snd.prodMk (hη.comp measurable_fst))
  have hInt : Measurable fun ω ↦ ∫⁻ s, F (ω, s) ∂(evalKernelComap ξ hξ ω) :=
    measurable_lintegral_evalKernelComap hξ hF
  have hEq : (fun ω ↦ ((evalKernelComap ξ hξ ω).map (fun s ↦ (s, η ω))) A) =
      fun ω ↦ ∫⁻ s, F (ω, s) ∂(evalKernelComap ξ hξ ω) := by
    funext ω
    have hf : Measurable (fun s : S ↦ (s, η ω)) := measurable_id.prodMk measurable_const
    rw [Measure.map_apply (f := fun s : S ↦ (s, η ω)) hf hA]
    have hfun : (fun s : S ↦ (A.indicator (1 : S × T → ℝ≥0∞)) (s, η ω)) =
        ((fun s : S ↦ (s, η ω)) ⁻¹' A).indicator 1 := by
      funext s
      by_cases hs : (s, η ω) ∈ A <;> simp [Set.indicator, hs]
    rw [hfun, lintegral_indicator_one (hA.preimage hf)]
  rw [hEq]
  exact hInt

/-- For a random measure `ξ` and measurable `η`, the map `ω ↦ (ξ ω).map (fun s ↦ (s, η ω))` is
almost everywhere measurable. -/
theorem aemeasurable_map_prod {ξ : Ω → Measure S} {P : Measure Ω} (hξ : IsRandomMeasure ξ P)
    {η : Ω → T} (hη : Measurable η) :
    AEMeasurable (fun ω ↦ (ξ ω).map fun s ↦ (s, η ω)) P := by
  have hMeas := measurable_map_prod_evalKernelComap hξ.measurable hη
  refine (aemeasurable_congr ?_).2 hMeas.aemeasurable
  filter_upwards [evalKernelComap_ae_eq hξ] with ω hω
  rw [hω]

/-! ### Integrals and basic identities for the Campbell measure -/

/-- Check of `campbellMeasure`, [kallenberg2021], before Theorem 31.1:
`C_{ξ,η} f = E ∫ ξ(ds) f(s, η)`. -/
theorem lintegral_campbellMeasure (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂(campbellMeasure ξ η P) = ∫⁻ ω, ∫⁻ s, f (s, η ω) ∂(ξ ω) ∂P := by
  rw [campbellMeasure, Measure.lintegral_bind (aemeasurable_map_prod hξ hη) hf.aemeasurable]
  refine lintegral_congr fun ω ↦ ?_
  exact lintegral_map hf (measurable_id.prodMk measurable_const)

/-- The first marginal of the Campbell measure is the intensity `P.bind ξ`. -/
theorem fst_campbellMeasure (hξ : IsRandomMeasure ξ P) (hη : Measurable η) :
    (campbellMeasure ξ η P).fst = P.bind ξ := by
  rw [Measure.fst, campbellMeasure,
    Measure.map_bind (f := fun ω ↦ (ξ ω).map fun s ↦ (s, η ω)) (g := Prod.fst)
      (aemeasurable_map_prod hξ hη) measurable_fst.aemeasurable]
  congr 1
  funext ω
  have hf : Measurable (fun s : S ↦ (s, η ω)) := measurable_id.prodMk measurable_const
  rw [Measure.map_map (g := Prod.fst) (f := fun s : S ↦ (s, η ω)) measurable_fst hf]
  have hcomp : (Prod.fst ∘ fun s : S ↦ (s, η ω)) = id := by funext s; rfl
  rw [hcomp, Measure.map_id]

/-- The image of the Campbell measure under `(s, t) ↦ (s, g t)` is the Campbell measure of
`g ∘ η`. -/
theorem map_campbellMeasure_prodMk (hξ : IsRandomMeasure ξ P) (hη : Measurable η)
    {U : Type*} [MeasurableSpace U] {g : T → U} (hg : Measurable g) :
    (campbellMeasure ξ η P).map (fun z : S × T ↦ (z.1, g z.2)) =
      campbellMeasure ξ (g ∘ η) P := by
  have hg_meas : Measurable (fun z : S × T ↦ (z.1, g z.2)) :=
    measurable_fst.prodMk (hg.comp measurable_snd)
  rw [campbellMeasure, campbellMeasure,
    Measure.map_bind (f := fun ω ↦ (ξ ω).map fun s ↦ (s, η ω))
      (g := fun z : S × T ↦ (z.1, g z.2))
      (aemeasurable_map_prod hξ hη) hg_meas.aemeasurable]
  congr 1
  funext ω
  have hf : Measurable (fun s : S ↦ (s, η ω)) := measurable_id.prodMk measurable_const
  rw [Measure.map_map (g := fun z : S × T ↦ (z.1, g z.2))
    (f := fun s : S ↦ (s, η ω)) hg_meas hf]
  rfl

/-- For a measure `ρ` on `Measure S × T` whose first marginal is almost surely boundedly finite,
the function `p ↦ ∫⁻ s, f (s, p.2) ∂(p.1)` is almost everywhere measurable. -/
theorem aemeasurable_lintegral_fst_snd {ρ : Measure (Measure S × T)}
    (hρ : ∀ᵐ p ∂ρ, (p.1).IsBoundedlyFinite) {f : S × T → ℝ≥0∞} (hf : Measurable f) :
    AEMeasurable (fun p : Measure S × T ↦ ∫⁻ s, f (s, p.2) ∂(p.1)) ρ := by
  let K : Kernel (Measure S × T) S :=
    (evalKernelVersion (S := S)).comap Prod.fst measurable_fst
  have hFin : IsSFiniteKernel K := by
    have hEval : IsSFiniteKernel (evalKernelVersion (S := S)) :=
      isSFiniteKernel_evalKernelVersion
    exact Kernel.IsSFiniteKernel.comap (κ := evalKernelVersion (S := S)) (g := Prod.fst) measurable_fst
  have hF : Measurable (fun q : (Measure S × T) × S ↦ f (q.2, q.1.2)) :=
    hf.comp (measurable_snd.prodMk measurable_fst.snd)
  have hMeas : Measurable fun p : Measure S × T ↦ ∫⁻ s, f (s, p.2) ∂(K p) :=
    hF.lintegral_kernel_prod_right' (κ := K)
  refine (aemeasurable_congr ?_).2 hMeas.aemeasurable
  filter_upwards [hρ] with p hp
  change ∫⁻ s, f (s, p.2) ∂(p.1) = ∫⁻ s, f (s, p.2) ∂(evalKernelVersion (S := S) p.1)
  rw [evalKernelVersion_apply_of_isBoundedlyFinite hp]

/-- The Campbell measure of `ξ` and `η` is the Campbell measure of `(Prod.fst, Prod.snd)` under the
law of the pair `(ξ, η)`. -/
theorem campbellMeasure_eq_map_pair (hξ : IsRandomMeasure ξ P) (hη : Measurable η) :
    campbellMeasure ξ η P =
      campbellMeasure Prod.fst Prod.snd (P.map fun ω ↦ (ξ ω, η ω)) := by
  refine (Measure.ext_iff_lintegral _).2 fun f hf ↦ ?_
  rw [lintegral_campbellMeasure hξ hη hf]
  let g : Ω → Measure S × T := fun ω ↦ (ξ ω, η ω)
  have hg_meas : Measurable g := hξ.measurable.prodMk hη
  have hpair_rand : IsRandomMeasure (Prod.fst : Measure S × T → Measure S) (P.map g) := by
    refine ⟨measurable_fst, ?_⟩
    have hbf : MeasurableSet {p : Measure S × T | (p.1).IsBoundedlyFinite} :=
      BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.preimage measurable_fst
    rw [ae_map_iff hg_meas.aemeasurable hbf]
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    exact hω
  rw [lintegral_campbellMeasure hpair_rand measurable_snd hf]
  symm
  have hF_ae : AEMeasurable (fun p : Measure S × T ↦ ∫⁻ s, f (s, Prod.snd p) ∂(Prod.fst p))
      (P.map g) :=
    aemeasurable_lintegral_fst_snd hpair_rand.ae_isBoundedlyFinite hf
  rw [lintegral_map' hF_ae hg_meas.aemeasurable]

/-- Equal laws of the pair `(ξ, η)` give equal Campbell measures. -/
theorem campbellMeasure_congr_of_map_pair_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {ξ' : Ω' → Measure S} {η' : Ω' → T}
    (hξ : IsRandomMeasure ξ P) (hη : Measurable η) (hξ' : IsRandomMeasure ξ' P')
    (hη' : Measurable η') (hlaw : P.map (fun ω ↦ (ξ ω, η ω)) = P'.map fun ω ↦ (ξ' ω, η' ω)) :
    campbellMeasure ξ η P = campbellMeasure ξ' η' P' := by
  rw [campbellMeasure_eq_map_pair hξ hη, campbellMeasure_eq_map_pair hξ' hη', hlaw]

/-! ### σ-finiteness of the Campbell measure of a finite-measure random measure and a mark -/

/-- The cover sets `{(s, (μ, t)) : s ∈ K_k, μ K_k ≤ m}` are measurable for the exhaustion `K_k`. -/
private theorem measurableSet_campbellPairCover (k m : ℕ) :
    MeasurableSet {z : S × (Measure S × T) |
      z.1 ∈ LocalizedSpace.seq S k ∧ z.2.1 (LocalizedSpace.seq S k) ≤ (m : ℝ≥0∞)} := by
  have hK : MeasurableSet (LocalizedSpace.seq S k) := LocalizedSpace.measurableSet_seq k
  have h1 : MeasurableSet {z : S × (Measure S × T) | z.1 ∈ LocalizedSpace.seq S k} :=
    hK.preimage measurable_fst
  have h2 : Measurable fun z : S × (Measure S × T) ↦ z.2.1 (LocalizedSpace.seq S k) :=
    (Measure.measurable_coe hK).comp (measurable_fst.comp measurable_snd)
  have h3 : MeasurableSet {z : S × (Measure S × T) |
      z.2.1 (LocalizedSpace.seq S k) ≤ (m : ℝ≥0∞)} :=
    measurableSet_le h2 measurable_const
  exact h1.inter h3

/-- Each cover set of the pair Campbell measure has mass at most `m * P univ`. -/
private theorem campbellPairCover_measure_le [IsFiniteMeasure P] (hξ : IsRandomMeasure ξ P)
    (hη : Measurable η) (k m : ℕ) :
    campbellMeasure ξ (fun ω ↦ (ξ ω, η ω)) P
      {z : S × (Measure S × T) |
        z.1 ∈ LocalizedSpace.seq S k ∧ z.2.1 (LocalizedSpace.seq S k) ≤ (m : ℝ≥0∞)} ≤
      (m : ℝ≥0∞) * P univ := by
  let C := campbellMeasure ξ (fun ω ↦ (ξ ω, η ω)) P
  let A : Set (S × (Measure S × T)) :=
    {z | z.1 ∈ LocalizedSpace.seq S k ∧ z.2.1 (LocalizedSpace.seq S k) ≤ (m : ℝ≥0∞)}
  have hA : MeasurableSet A := measurableSet_campbellPairCover k m
  have hη' : Measurable (fun ω ↦ (ξ ω, η ω)) := hξ.measurable.prodMk hη
  have hf : Measurable (A.indicator (1 : S × (Measure S × T) → ℝ≥0∞)) :=
    (measurable_const : Measurable fun _ : S × (Measure S × T) ↦ (1 : ℝ≥0∞)).indicator hA
  have hK : MeasurableSet (LocalizedSpace.seq S k) := LocalizedSpace.measurableSet_seq k
  calc
    C A = ∫⁻ z, A.indicator (1 : S × (Measure S × T) → ℝ≥0∞) z ∂C :=
      (lintegral_indicator_one hA).symm
    _ = ∫⁻ ω, ∫⁻ s, A.indicator (1 : S × (Measure S × T) → ℝ≥0∞) (s, (ξ ω, η ω)) ∂(ξ ω) ∂P :=
      lintegral_campbellMeasure hξ hη' hf
    _ ≤ ∫⁻ ω, (m : ℝ≥0∞) ∂P := by
      apply lintegral_mono
      intro ω
      change ∫⁻ s, A.indicator (1 : S × (Measure S × T) → ℝ≥0∞) (s, (ξ ω, η ω)) ∂(ξ ω) ≤
        (m : ℝ≥0∞)
      by_cases h : (ξ ω) (LocalizedSpace.seq S k) ≤ (m : ℝ≥0∞)
      · have hfun : (fun s : S ↦
            A.indicator (1 : S × (Measure S × T) → ℝ≥0∞) (s, (ξ ω, η ω))) =
            (LocalizedSpace.seq S k).indicator 1 := by
          funext s
          by_cases hs : s ∈ LocalizedSpace.seq S k
          · have hmem : (s, (ξ ω, η ω)) ∈ A := ⟨hs, h⟩
            simp [Set.indicator, hmem, hs]
          · have hmem : (s, (ξ ω, η ω)) ∉ A := fun h' ↦ hs h'.1
            simp [Set.indicator, hmem, hs]
        rw [hfun, lintegral_indicator_one hK]
        exact h
      · have hfun : (fun s : S ↦
            A.indicator (1 : S × (Measure S × T) → ℝ≥0∞) (s, (ξ ω, η ω))) = 0 := by
          funext s
          by_cases hs : s ∈ LocalizedSpace.seq S k
          · have hmem : (s, (ξ ω, η ω)) ∉ A := fun h' ↦ h h'.2
            simp [Set.indicator, hmem]
          · have hmem : (s, (ξ ω, η ω)) ∉ A := fun h' ↦ hs h'.1
            simp [Set.indicator, hmem]
        rw [hfun]
        change (∫⁻ s, (0 : ℝ≥0∞) ∂(ξ ω)) ≤ (m : ℝ≥0∞)
        rw [lintegral_zero]
        exact zero_le
    _ = (m : ℝ≥0∞) * P univ := lintegral_const _

/-- The union of the cover sets has full pair Campbell measure. -/
private theorem campbellPairCover_compl_measure_zero (hξ : IsRandomMeasure ξ P)
    (hη : Measurable η) :
    campbellMeasure ξ (fun ω ↦ (ξ ω, η ω)) P
      (⋃ p : ℕ × ℕ, {z : S × (Measure S × T) |
        z.1 ∈ LocalizedSpace.seq S p.1 ∧
          z.2.1 (LocalizedSpace.seq S p.1) ≤ (p.2 : ℝ≥0∞)})ᶜ = 0 := by
  let C := campbellMeasure ξ (fun ω ↦ (ξ ω, η ω)) P
  let U : Set (S × (Measure S × T)) :=
    ⋃ p : ℕ × ℕ, {z | z.1 ∈ LocalizedSpace.seq S p.1 ∧
      z.2.1 (LocalizedSpace.seq S p.1) ≤ (p.2 : ℝ≥0∞)}
  have hU : MeasurableSet U :=
    MeasurableSet.iUnion fun p ↦ measurableSet_campbellPairCover p.1 p.2
  let B : Set (S × (Measure S × T)) := {z | ¬ z.2.1.IsBoundedlyFinite}
  have hB : MeasurableSet B :=
    (BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := S)).compl.preimage
      (measurable_fst.comp measurable_snd)
  have hUc_subset : Uᶜ ⊆ B := by
    intro z hz
    by_contra hnot
    have hbf : z.2.1.IsBoundedlyFinite := Classical.not_not.mp hnot
    have hmem_univ : z.1 ∈ (⋃ k, LocalizedSpace.seq S k) := by
      rw [LocalizedSpace.iUnion_seq]
      exact Set.mem_univ _
    rcases Set.mem_iUnion.mp hmem_univ with ⟨k, hk⟩
    have hfin : z.2.1 (LocalizedSpace.seq S k) ≠ ∞ :=
      (hbf.measure_lt_top_of_isBounded (LocalizedSpace.isBounded_seq k)).ne
    obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hfin
    have hzU : z ∈ U := by
      refine Set.mem_iUnion.2 ⟨(k, m), ?_⟩
      exact ⟨hk, hm.le⟩
    exact hz hzU
  have hB_zero : C B = 0 := by
    have hη' : Measurable (fun ω ↦ (ξ ω, η ω)) := hξ.measurable.prodMk hη
    have hf : Measurable (B.indicator (1 : S × (Measure S × T) → ℝ≥0∞)) :=
      (measurable_const : Measurable fun _ : S × (Measure S × T) ↦ (1 : ℝ≥0∞)).indicator hB
    rw [show C B = ∫⁻ z, B.indicator (1 : S × (Measure S × T) → ℝ≥0∞) z ∂C from
      (lintegral_indicator_one hB).symm]
    rw [lintegral_campbellMeasure hξ hη' hf]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    have hfun : (fun s : S ↦
        B.indicator (1 : S × (Measure S × T) → ℝ≥0∞) (s, (ξ ω, η ω))) = 0 := by
      funext s
      simp [B, hω]
    rw [hfun]
    exact lintegral_zero
  apply le_antisymm ?_ zero_le
  rw [← hB_zero]
  exact measure_mono hUc_subset

/-- [kallenberg2021], after Theorem 31.1: the Campbell measure of `ξ` and of the pair `(ξ, η)` is
always σ-finite, when `P` is a finite measure. -/
theorem sigmaFinite_campbellMeasure_pair [IsFiniteMeasure P] (hξ : IsRandomMeasure ξ P)
    (hη : Measurable η) :
    SigmaFinite (campbellMeasure ξ (fun ω ↦ (ξ ω, η ω)) P) := by
  let C := campbellMeasure ξ (fun ω ↦ (ξ ω, η ω)) P
  let A : ℕ × ℕ → Set (S × (Measure S × T)) := fun p ↦
    {z | z.1 ∈ LocalizedSpace.seq S p.1 ∧ z.2.1 (LocalizedSpace.seq S p.1) ≤ (p.2 : ℝ≥0∞)}
  let U : Set (S × (Measure S × T)) := ⋃ p, A p
  have hA_meas : ∀ p, MeasurableSet (A p) := fun p ↦ measurableSet_campbellPairCover p.1 p.2
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hA_meas
  have hUc_meas : MeasurableSet Uᶜ := hU_meas.compl
  have hUc_zero : C Uᶜ = 0 := campbellPairCover_compl_measure_zero hξ hη
  have hA_lt_top : ∀ p, C (A p) < ∞ := by
    intro p
    refine (campbellPairCover_measure_le hξ hη p.1 p.2).trans_lt ?_
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top p.2) (measure_lt_top P Set.univ)
  rcases ENNReal.exists_pos_tsum_mul_lt_of_countable one_ne_zero (fun p ↦ C (A p))
      (fun p ↦ (hA_lt_top p).ne) with ⟨δ, hδpos, hδsum⟩
  let ind : ℕ × ℕ → S × (Measure S × T) → ℝ≥0∞ := fun p ↦
    (A p).indicator (1 : S × (Measure S × T) → ℝ≥0∞)
  have hind_meas : ∀ p, Measurable (ind p) := fun p ↦
    (measurable_const : Measurable fun _ : S × (Measure S × T) ↦ (1 : ℝ≥0∞)).indicator (hA_meas p)
  let sumPart : S × (Measure S × T) → ℝ≥0∞ := fun z ↦
    ∑' p : ℕ × ℕ, (δ p : ℝ≥0∞) * ind p z
  have hsum_meas : Measurable sumPart := by
    refine Measurable.tsum fun p : ℕ × ℕ ↦ ?_
    exact (measurable_const : Measurable fun _ : S × (Measure S × T) ↦ (δ p : ℝ≥0∞)).mul
      (hind_meas p)
  let ucInd : S × (Measure S × T) → ℝ≥0∞ :=
    Uᶜ.indicator (1 : S × (Measure S × T) → ℝ≥0∞)
  have huc_meas : Measurable ucInd :=
    (measurable_const : Measurable fun _ : S × (Measure S × T) ↦ (1 : ℝ≥0∞)).indicator hUc_meas
  let g : S × (Measure S × T) → ℝ≥0∞ := fun z ↦ sumPart z + ucInd z
  have hg_meas : Measurable g := hsum_meas.add huc_meas
  have hg_pos : ∀ z, 0 < g z := by
    intro z
    by_cases hz : z ∈ U
    · have hmem : ∃ p, z ∈ A p := by
        simpa [U] using hz
      obtain ⟨p, hp⟩ := hmem
      have hsum_pos : 0 < sumPart z := by
        rw [pos_iff_ne_zero]
        intro hzero
        have hterm : (δ p : ℝ≥0∞) * ind p z = 0 := by
          simpa [sumPart] using (ENNReal.tsum_eq_zero.mp hzero) p
        have hind_val : ind p z = 1 := by
          simp [ind, hp]
        rw [hind_val, mul_one] at hterm
        have hpos : (0 : ℝ≥0∞) < (δ p : ℝ≥0∞) := ENNReal.coe_pos.mpr (hδpos p)
        exact (ne_of_gt hpos) hterm
      exact lt_of_lt_of_le hsum_pos (le_add_of_nonneg_right zero_le)
    · have h1 : ucInd z = 1 := by simp [ucInd, hz]
      have hpos : (0 : ℝ≥0∞) < ucInd z := by rw [h1]; exact zero_lt_one
      exact lt_of_lt_of_le hpos (le_add_of_nonneg_left zero_le)
  have hg_int : ∫⁻ z, g z ∂C < ∞ := by
    calc
      ∫⁻ z, g z ∂C = (∫⁻ z, sumPart z ∂C) + ∫⁻ z, ucInd z ∂C :=
        lintegral_add_left hsum_meas _
      _ = (∑' p : ℕ × ℕ, ∫⁻ z, (δ p : ℝ≥0∞) * ind p z ∂C) + C Uᶜ := by
        rw [lintegral_tsum (fun p ↦ by
          exact ((measurable_const : Measurable fun _ : S × (Measure S × T) ↦
            (δ p : ℝ≥0∞)).mul (hind_meas p)).aemeasurable)]
        rw [show ucInd = Uᶜ.indicator (1 : S × (Measure S × T) → ℝ≥0∞) from rfl]
        rw [lintegral_indicator_one hUc_meas]
      _ = (∑' p : ℕ × ℕ, (δ p : ℝ≥0∞) * C (A p)) + 0 := by
        rw [hUc_zero]
        congr 1
        apply tsum_congr
        intro p
        rw [lintegral_const_mul _ (hind_meas p)]
        rw [show ind p = (A p).indicator (1 : S × (Measure S × T) → ℝ≥0∞) from rfl]
        rw [lintegral_indicator_one (hA_meas p)]
      _ = ∑' p : ℕ × ℕ, C (A p) * (δ p : ℝ≥0∞) := by
        rw [add_zero]
        apply tsum_congr
        intro p
        exact mul_comm _ _
      _ < ∞ := hδsum.trans_le le_top
  exact sigmaFinite_of_exists_pos_lintegral_lt_top C g hg_meas hg_pos hg_int

/-- The Campbell measure of a random measure `ξ` and of its version in `𝓜_S` is σ-finite, when `P`
is a finite measure. -/
theorem sigmaFinite_campbellMeasure_boundedlyFiniteVersion [IsFiniteMeasure P] (hξ : IsRandomMeasure ξ P) :
    SigmaFinite (campbellMeasure ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P) := by
  have hv : Measurable fun ω ↦ (ξ ω).boundedlyFiniteVersion :=
    Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable
  have hu : Measurable (fun b : BoundedlyFiniteMeasure S ↦ ((b : Measure S), b)) :=
    BoundedlyFiniteMeasure.measurableEmbedding_val.measurable.prodMk measurable_id
  have hg : Measurable fun z : S × BoundedlyFiniteMeasure S ↦ (z.1, ((z.2 : Measure S), z.2)) :=
    measurable_fst.prodMk (hu.comp measurable_snd)
  have hmap : (campbellMeasure ξ (fun ω ↦ (ξ ω).boundedlyFiniteVersion) P).map (fun z ↦ (z.1, ((z.2 : Measure S), z.2))) =
      campbellMeasure ξ (fun ω ↦ (ξ ω, (ξ ω).boundedlyFiniteVersion)) P := by
    rw [map_campbellMeasure_prodMk hξ hv hu]
    unfold campbellMeasure
    refine Measure.bind_congr_right ?_
    filter_upwards [hξ.ae_isBoundedlyFinite] with ω hω
    refine congrArg (fun F : S → S × (Measure S × BoundedlyFiniteMeasure S) ↦ (ξ ω).map F) (funext fun s ↦ ?_)
    exact congrArg (fun μ : Measure S ↦ (s, (μ, (ξ ω).boundedlyFiniteVersion)))
      (Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hω)
  exact SigmaFinite.of_map _ hg.aemeasurable (hmap.symm ▸ sigmaFinite_campbellMeasure_pair hξ hv)

end Kallenberg.Internal.PalmMeasures
