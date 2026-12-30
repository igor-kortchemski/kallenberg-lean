/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.Laws
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.RandomMeasureDefinitions
public import Kallenberg.Internal.PointProcesses.TransformKernelConstruction
public import Kallenberg.Internal.PointProcesses.KernelTransformChecks
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! # Auxiliary results ([kallenberg2021], 15.5 (ii))

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.CoxAndThinning`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v w

namespace Kallenberg.Internal.PointProcesses

/-! ### Finiteness of `bind` and transforms -/

/-- A measure `μ.bind ν` is finite on bounded sets iff its integrals of `ν · B` over one
localizing sequence are finite. -/
private lemma isBoundedlyFinite_bind_iff {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [Bornology T] [LocalizedSpace T] (μ : Measure S) (ν : Kernel S T) :
    (μ.bind ν).IsBoundedlyFinite ↔
      ∀ n, ∫⁻ s, ν s (LocalizedSpace.seq T n) ∂μ < ∞ := by
  rw [Measure.isBoundedlyFinite_iff_seq]
  refine forall_congr' fun n => ?_
  rw [Measure.bind_apply (LocalizedSpace.measurableSet_seq n) (Kernel.measurable ν).aemeasurable]

/-- The set of measures `μ` such that `μ.bind ν` is finite on bounded sets is measurable. -/
private lemma measurableSet_isBoundedlyFinite_bind {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] [Bornology T] [LocalizedSpace T] (ν : Kernel S T) :
    MeasurableSet {μ : Measure S | (μ.bind ν).IsBoundedlyFinite} := by
  have hEq : {μ : Measure S | (μ.bind ν).IsBoundedlyFinite} =
      ⋂ n, {μ : Measure S | ∫⁻ s, ν s (LocalizedSpace.seq T n) ∂μ < ∞} := by
    ext μ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact isBoundedlyFinite_bind_iff μ ν
  rw [hEq]
  refine MeasurableSet.iInter fun n => ?_
  have hφ : Measurable fun μ : Measure S =>
      ∫⁻ s, ν s (LocalizedSpace.seq T n) ∂μ :=
    Measure.measurable_lintegral (ν.measurable_coe (LocalizedSpace.measurableSet_seq n))
  exact measurableSet_lt hφ (measurable_const : Measurable fun _ : Measure S => (∞ : ℝ≥0∞))

/-- The `transformLaw` is almost surely a point measure when the summed kernel masses are finite. -/
private lemma ae_isPointMeasure_transformLaw {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [StandardBorelSpace T] [Bornology T] [LocalizedSpace T] {ν : Kernel S T} [IsMarkovKernel ν]
    {ι : Type} [Countable ι] {s : ι → S}
    (hfin : ∀ n, ∑' i, ν (s i) (LocalizedSpace.seq T n) < ∞) :
    ∀ᵐ η ∂(transformLaw s ν), η.IsPointMeasure := by
  classical
  let π : Measure (ι → T) := Measure.infinitePi fun i => ν (s i)
  let Φ : (ι → T) → Measure T := fun t => Measure.sum fun i => Measure.dirac (t i)
  have hΦ : Measurable Φ := measurable_sum_dirac
  have hbf_map : ∀ᵐ η ∂(π.map Φ), η.IsBoundedlyFinite := by
    simpa [transformLaw, π, Φ] using ae_isBoundedlyFinite_transformLaw hfin
  have hbf_t : ∀ᵐ t ∂π, (Φ t).IsBoundedlyFinite :=
    (ae_map_iff hΦ.aemeasurable BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite).mp hbf_map
  have hpt_t : ∀ᵐ t ∂π, (Φ t).IsPointMeasure :=
    hbf_t.mono fun t ht => isPointMeasure_sum_dirac (fun i => t i) ht
  have hpt_map : ∀ᵐ η ∂(π.map Φ), η.IsPointMeasure :=
    (ae_map_iff hΦ.aemeasurable measurableSet_isPointMeasure).mpr hpt_t
  simpa [transformLaw, π, Φ] using hpt_map

/-- Under the transform kernel, a boundedly finite point measure with boundedly finite `bind ν`
gives almost surely a boundedly finite point measure. -/
private lemma transformKernel_ae_mem_of_bind_isBoundedlyFinite {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
    {ν : Kernel S T} [IsMarkovKernel ν] {μ : Measure S} (hbf : μ.IsBoundedlyFinite)
    (hpt : μ.IsPointMeasure) (hν : (μ.bind ν).IsBoundedlyFinite) :
    ∀ᵐ η ∂(transformKernel ν μ), η.IsBoundedlyFinite ∧ η.IsPointMeasure := by
  classical
  obtain ⟨ι, hι, s, hs⟩ := exists_sum_dirac_of_isPointMeasure hbf hpt
  have _ : Countable ι := hι
  have hfin : ∀ n, ∫⁻ t, ν t (LocalizedSpace.seq T n) ∂μ < ∞ :=
    (isBoundedlyFinite_bind_iff μ ν).mp hν
  have htk : transformKernel ν μ = transformLaw s ν := by
    have hbf_sum : (Measure.sum fun i => Measure.dirac (s i)).IsBoundedlyFinite := by
      rw [hs]; exact hbf
    rw [← hs]
    exact (isTransformKernel_transformKernel ν).1.apply_sum_dirac ι s hbf_sum
  have hfin' : ∀ n, ∑' i, ν (s i) (LocalizedSpace.seq T n) < ∞ := by
    intro n
    have hB : MeasurableSet (LocalizedSpace.seq T n) := LocalizedSpace.measurableSet_seq n
    have h := hfin n
    rw [← hs, lintegral_sum_measure] at h
    have hdirac : ∀ i, ∫⁻ x, ν x (LocalizedSpace.seq T n) ∂Measure.dirac (s i) =
        ν (s i) (LocalizedSpace.seq T n) := fun i =>
      lintegral_dirac' (s i) (ν.measurable_coe hB)
    simpa [hdirac] using h
  have hbf_ae := ae_isBoundedlyFinite_transformLaw hfin'
  have hpt_ae := ae_isPointMeasure_transformLaw hfin'
  rw [htk]
  exact hbf_ae.and hpt_ae

/-- A randomization of a boundedly finite measure is boundedly finite. -/
private lemma isBoundedlyFinite_bind_randomizationKernel {S T : Type*} [MeasurableSpace S]
    [Bornology S] [LocalizedSpace S] [MeasurableSpace T] [Bornology T] [LocalizedSpace T]
    (μ : Measure S) (hμ : μ.IsBoundedlyFinite) (ρ : Kernel S T) [IsMarkovKernel ρ] :
    (μ.bind (randomizationKernel ρ)).IsBoundedlyFinite := by
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro B hB hb
  rw [Measure.bind_apply hB (Kernel.measurable _).aemeasurable]
  obtain ⟨a, ha⟩ := LocalizedSpace.exists_subset_seq (S := S) hb.image_fst
  have hMa : MeasurableSet (LocalizedSpace.seq S a) := LocalizedSpace.measurableSet_seq a
  have hle : (fun s : S => randomizationKernel ρ s B) ≤
      (LocalizedSpace.seq S a).indicator (fun _ => (1 : ℝ≥0∞)) := by
    intro s
    by_cases hs : s ∈ LocalizedSpace.seq S a
    · rw [Set.indicator_of_mem hs]
      calc randomizationKernel ρ s B ≤ randomizationKernel ρ s Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := by
          rw [randomizationKernel_apply, ← Set.univ_prod_univ, Measure.prod_prod]
          simp
    · rw [Set.indicator_of_notMem hs]
      change (randomizationKernel ρ s) B ≤ 0
      have hs' : s ∉ Prod.fst '' B := fun hmem => hs (ha hmem)
      have hsec : Prod.mk s ⁻¹' B = ∅ := by
        ext t
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hmem
        exact hs' ⟨(s, t), hmem, rfl⟩
      rw [randomizationKernel_apply, Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hB,
        hsec]
      simp
  calc
    ∫⁻ s, randomizationKernel ρ s B ∂μ
        ≤ ∫⁻ s, (LocalizedSpace.seq S a).indicator (fun _ => (1 : ℝ≥0∞)) s ∂μ := lintegral_mono hle
    _ = μ (LocalizedSpace.seq S a) := by
      rw [lintegral_indicator_const hMa (1 : ℝ≥0∞), one_mul]
    _ < ∞ := hμ.measure_lt_top_of_isBounded (LocalizedSpace.isBounded_seq a)

/-! ### Necessity: conditional Laplace transforms force finiteness of `bind` -/

/-- [kallenberg2021], Theorem 15.5 (ii): if `ξ` has a `ν`-transform on the same probability space,
then `ξ ν` is almost surely finite on bounded sets. -/
theorem ae_isBoundedlyFinite_bind_of_isKernelTransform {Ω : Type u} {S : Type v} {T : Type w}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
    {ξ : Ω → Measure S} {ν : Kernel S T} [IsMarkovKernel ν] {ζ : Ω → Measure T}
    (hζ : IsKernelTransform ζ ξ ν P) :
    ∀ᵐ ω ∂P, ((ξ ω).bind ν).IsBoundedlyFinite := by
  classical
  have hseq : ∀ n : ℕ, ∀ᵐ μ ∂(P.map ξ), ∫⁻ s, ν s (LocalizedSpace.seq T n) ∂μ < ∞ :=
    ae_lintegral_kernel_seq_lt_top_of_condExp hζ.source
      ⟨hζ.target.measurable, hζ.target.ae_isBoundedlyFinite⟩
      fun _ hf _ ↦ condExp_expNeg_eq_of_isKernelTransform hζ hf
  have hset : MeasurableSet {μ : Measure S | ∀ n : ℕ,
      ∫⁻ s, ν s (LocalizedSpace.seq T n) ∂μ < ∞} := by
    have hEq : {μ : Measure S | ∀ n : ℕ, ∫⁻ s, ν s (LocalizedSpace.seq T n) ∂μ < ∞} =
        ⋂ n : ℕ, {μ : Measure S | ∫⁻ s, ν s (LocalizedSpace.seq T n) ∂μ < ∞} := by
      ext μ; simp
    rw [hEq]
    refine MeasurableSet.iInter fun n => ?_
    have hφ : Measurable fun μ : Measure S =>
        ∫⁻ s, ν s (LocalizedSpace.seq T n) ∂μ :=
      Measure.measurable_lintegral (ν.measurable_coe (LocalizedSpace.measurableSet_seq n))
    exact measurableSet_lt hφ (measurable_const : Measurable fun _ : Measure S => (∞ : ℝ≥0∞))
  have hae_map : ∀ᵐ μ ∂(P.map ξ), ∀ n : ℕ,
      ∫⁻ s, ν s (LocalizedSpace.seq T n) ∂μ < ∞ := ae_all_iff.2 hseq
  have hae_ω : ∀ᵐ ω ∂P, ∀ n : ℕ,
      ∫⁻ s, ν s (LocalizedSpace.seq T n) ∂ξ ω < ∞ :=
    (ae_map_iff hζ.source.measurable.aemeasurable hset).mp hae_map
  filter_upwards [hae_ω] with ω hω
  exact (isBoundedlyFinite_bind_iff (ξ ω) ν).mpr hω

/-! ### Sufficiency: adjoining an independent transform law -/

/-- Composing a point process with a measure-preserving map preserves the point process property. -/
private lemma isPointProcess_comp_measurePreserving {Ω Ω' S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace S] [Bornology S]
    {P : Measure Ω} {P' : Measure Ω'}
    {f : Ω' → Ω} (hf : MeasurePreserving f P' P) {ξ : Ω → Measure S}
    (hξ : IsPointProcess ξ P) :
    IsPointProcess (fun ω ↦ ξ (f ω)) P' :=
  { measurable := hξ.measurable.comp hf.measurable
    ae_isBoundedlyFinite := hf.quasiMeasurePreserving.ae hξ.ae_isBoundedlyFinite
    ae_isPointMeasure := hf.quasiMeasurePreserving.ae hξ.ae_isPointMeasure }

/-- A point process with almost surely boundedly finite `bind κ` has a `κ`-transform on an
extension of the probability space, with point values everywhere. -/
private theorem exists_extension_of_ae_bind_isBoundedlyFinite {Ω : Type u} {S : Type v} {T : Type w}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
    {ξ : Ω → Measure S} (hξ : IsPointProcess ξ P) (κ : Kernel S T) [IsMarkovKernel κ]
    (hκ : ∀ᵐ ω ∂P, ((ξ ω).bind κ).IsBoundedlyFinite) :
    ∃ (Ω' : Type (max u w)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
      (ζ : Ω' → Measure T),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        (∀ ω, (ζ ω).IsBoundedlyFinite ∧ (ζ ω).IsPointMeasure) ∧
        IsKernelTransform ζ (fun ω ↦ ξ (π ω)) κ P' := by
  classical
  have hmarkovTK : IsMarkovKernel (transformKernel κ) :=
    (isTransformKernel_transformKernel κ).1.isMarkovKernel
  have _ : IsMarkovKernel (transformKernel κ) := hmarkovTK
  let K : Kernel Ω (Measure T) := (transformKernel κ).comap ξ hξ.measurable
  let P' : Measure (Ω × Measure T) := P ⊗ₘ K
  let π : Ω × Measure T → Ω := Prod.fst
  let N : Set (Measure T) := {μ | μ.IsBoundedlyFinite ∧ μ.IsPointMeasure}
  have hN : MeasurableSet N := measurableSet_isBoundedlyFinite_and_isPointMeasure
  let ζ : Ω × Measure T → Measure T := fun z => if z.2 ∈ N then z.2 else 0
  have hζ_meas : Measurable ζ := by
    refine Measurable.ite (hN.preimage measurable_snd) measurable_snd measurable_const
  have hζ_mem : ∀ z : Ω × Measure T, (ζ z).IsBoundedlyFinite ∧ (ζ z).IsPointMeasure := by
    intro z
    by_cases hz : z.2 ∈ N
    · have hzg : z.2.IsBoundedlyFinite ∧ z.2.IsPointMeasure := hz
      simpa [ζ, hz] using hzg
    · simp only [ζ, hz, ↓reduceIte]
      exact ⟨inferInstance, fun B _ _ => ⟨0, by simp⟩⟩
  have hP' : IsProbabilityMeasure P' := inferInstance
  have hπ : MeasurePreserving π P' P :=
    ⟨measurable_fst, Measure.fst_compProd P K⟩
  have hsurj : Function.Surjective π := fun ω => ⟨(ω, 0), rfl⟩
  have hsource : IsPointProcess (fun z : Ω × Measure T => ξ (π z)) P' :=
    isPointProcess_comp_measurePreserving hπ hξ
  have hae_mem : ∀ᵐ z ∂P', z.2 ∈ N := by
    rw [Measure.ae_compProd_iff (p := fun z : Ω × Measure T => z.2 ∈ N)
      (hN.preimage measurable_snd)]
    filter_upwards [hξ.ae_isBoundedlyFinite, hξ.ae_isPointMeasure, hκ] with ω hbf hpt hκω
    exact transformKernel_ae_mem_of_bind_isBoundedlyFinite hbf hpt hκω
  have htarget : IsPointProcess ζ P' :=
    { measurable := hζ_meas
      ae_isBoundedlyFinite := Filter.Eventually.of_forall fun z => (hζ_mem z).1
      ae_isPointMeasure := Filter.Eventually.of_forall fun z => (hζ_mem z).2 }
  refine ⟨Ω × Measure T, inferInstance, P', π, ζ, hP', hπ, hsurj, hζ_mem, ?_⟩
  refine ⟨‹IsMarkovKernel κ›, hsource, htarget, ?_⟩
  unfold HasCondDistrib
  let f : Ω × Measure T → Measure S × Measure T := fun z => (ξ z.1, ζ z)
  have hf_meas : Measurable f :=
    (hξ.measurable.comp measurable_fst).prodMk hζ_meas
  refine ⟨hf_meas.aemeasurable, ?_⟩
  have hmix : P'.map (fun z : Ω × Measure T => ξ z.1) = P.map ξ := by
    have hcomp : (fun z : Ω × Measure T => ξ z.1) = ξ ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map hξ.measurable measurable_fst, hπ.map_eq]
  have hmap_id : P'.map (fun z : Ω × Measure T => (ξ z.1, z.2)) =
      (P.map ξ) ⊗ₘ transformKernel κ := by
    have h := map_compProd_comap (P := P) (κ := transformKernel κ) (f := ξ) hξ.measurable
    simpa [P', K, Prod.map_def] using h
  have hmap : P'.map f = P'.map (fun z : Ω × Measure T => (ξ z.1, z.2)) := by
    apply Measure.map_congr
    filter_upwards [hae_mem] with z hz
    simp [f, ζ, hz]
  change P'.map f = (P'.map (fun z : Ω × Measure T => ξ z.1)) ⊗ₘ transformKernel κ
  rw [hmap, hmap_id, hmix]

/-! ### Boundedly finite point measures on `ℕ` -/

/-- On `ℕ` with its metric bornology, bounded sets are finite. -/
private lemma nat_bounded_finite {B : Set ℕ} (hB : Bornology.IsBounded B) : B.Finite := by
  rw [Metric.isBounded_iff_subset_closedBall 0] at hB
  obtain ⟨r, hr⟩ := hB
  have hsub : B ⊆ Set.Iic (⌈r⌉₊) := by
    intro n hn
    have hdist : dist n 0 ≤ r := hr hn
    rw [← Nat.dist_cast_real n 0] at hdist
    have hdist' : dist (n : ℝ) 0 ≤ r := by simpa using hdist
    have hle : (n : ℝ) ≤ r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (Nat.cast_nonneg n)] at hdist'
      exact hdist'
    exact_mod_cast hle.trans (Nat.le_ceil r)
  exact (Set.finite_le_nat (⌈r⌉₊)).subset hsub

/-- Counting measure on `ℕ` is a point measure. -/
private lemma count_isPointMeasure : (Measure.count : Measure ℕ).IsPointMeasure := by
  intro B _ hB
  have hfin := nat_bounded_finite hB
  exact ⟨hfin.toFinset.card, by rw [Measure.count_apply_finite B hfin]⟩

/-- Counting measure on `ℕ` is finite on bounded sets. -/
private lemma count_isBoundedlyFinite : (Measure.count : Measure ℕ).IsBoundedlyFinite := by
  rw [Measure.isBoundedlyFinite_iff_measurable]
  intro B _ hB
  have hfin := nat_bounded_finite hB
  rw [Measure.count_apply_finite B hfin]
  exact ENNReal.coe_lt_top

/-! ### Existence of transforms, randomizations and thinnings -/

section Targets

variable {Ω : Type u} {S : Type v} {T : Type w} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T] [StandardBorelSpace T]
  [Bornology T] [LocalizedSpace T]

/-- [kallenberg2021], Theorem 15.5 (ii): a point process `ξ` has a `ν`-transform, on an extension of
the probability space, iff the measure `ξ ν` is almost surely finite on bounded sets. -/
theorem exists_extension_isKernelTransform_iff {ξ : Ω → Measure S} (hξ : IsPointProcess ξ P) (ν : Kernel S T)
    [IsMarkovKernel ν] :
    (∃ (Ω' : Type (max u w)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ζ : Ω' → Measure T),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        (∀ ω, (ζ ω).IsBoundedlyFinite ∧ (ζ ω).IsPointMeasure) ∧ IsKernelTransform ζ (fun ω ↦ ξ (π ω)) ν P') ↔
      ∀ᵐ ω ∂P, ((ξ ω).bind ν).IsBoundedlyFinite := by
  constructor
  · rintro ⟨Ω', m', P', π, ζ, hP', hmp, _, _, hkt⟩
    have hae' : ∀ᵐ z ∂P', ((ξ (π z)).bind ν).IsBoundedlyFinite :=
      ae_isBoundedlyFinite_bind_of_isKernelTransform hkt
    have hset : MeasurableSet {ω : Ω | ((ξ ω).bind ν).IsBoundedlyFinite} :=
      (measurableSet_isBoundedlyFinite_bind ν).preimage hξ.measurable
    rw [ae_iff] at hae' ⊢
    rw [← hmp.map_eq]
    change (P'.map π) {ω : Ω | ¬ ((ξ ω).bind ν).IsBoundedlyFinite} = 0
    rw [show {ω : Ω | ¬ ((ξ ω).bind ν).IsBoundedlyFinite} =
        {ω : Ω | ((ξ ω).bind ν).IsBoundedlyFinite}ᶜ from rfl,
      Measure.map_apply hmp.measurable hset.compl]
    have hEq : π ⁻¹' {ω : Ω | ((ξ ω).bind ν).IsBoundedlyFinite}ᶜ =
        {z : Ω' | ¬ ((ξ (π z)).bind ν).IsBoundedlyFinite} := rfl
    rw [hEq]
    exact hae'
  · intro hν
    exact exists_extension_of_ae_bind_isBoundedlyFinite hξ ν hν

/-- A form of Theorem 15.5 (ii) of [kallenberg2021], stated for laws; it is not in the book. For
every law `Q` of a point process such that `μ ν` is finite on bounded sets for `Q`-almost every `μ`,
the coordinates of the law `Q (dμ) transformKernel ν (μ, dζ)` are a point process with law `Q` and a
`ν`-transform of it. -/
theorem isKernelTransform_snd_fst (Q : Measure (Measure S)) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite ∧ μ.IsPointMeasure) (ν : Kernel S T) [IsMarkovKernel ν]
    (hν : ∀ᵐ μ ∂Q, (μ.bind ν).IsBoundedlyFinite) :
    HasLaw Prod.fst Q (Q ⊗ₘ transformKernel ν) ∧
      IsKernelTransform (Prod.snd : Measure S × Measure T → Measure T) Prod.fst ν (Q ⊗ₘ transformKernel ν) := by
  have hmarkov : IsMarkovKernel (transformKernel ν) :=
    (isTransformKernel_transformKernel ν).1.isMarkovKernel
  have _ : IsMarkovKernel (transformKernel ν) := hmarkov
  let P' : Measure (Measure S × Measure T) := Q ⊗ₘ transformKernel ν
  have _ : IsProbabilityMeasure P' := inferInstance
  have hfst : P'.map Prod.fst = Q := Measure.fst_compProd Q (transformKernel ν)
  have hlaw : HasLaw Prod.fst Q P' := ⟨measurable_fst.aemeasurable, hfst⟩
  have hsource_mem : ∀ᵐ z ∂P', z.1.IsBoundedlyFinite ∧ z.1.IsPointMeasure := by
    have h := Measure.ae_compProd_of_ae_fst (transformKernel ν)
      (p := fun μ : Measure S => μ.IsBoundedlyFinite ∧ μ.IsPointMeasure)
      measurableSet_isBoundedlyFinite_and_isPointMeasure hQ
    simpa [P'] using h
  have htarget_mem : ∀ᵐ z ∂P', z.2.IsBoundedlyFinite ∧ z.2.IsPointMeasure := by
    have hset : MeasurableSet {z : Measure S × Measure T | z.2.IsBoundedlyFinite ∧ z.2.IsPointMeasure} :=
      measurableSet_isBoundedlyFinite_and_isPointMeasure.preimage measurable_snd
    rw [show P' = Q ⊗ₘ transformKernel ν from rfl, Measure.ae_compProd_iff hset]
    filter_upwards [hQ, hν] with μ hμ hνμ
    exact transformKernel_ae_mem_of_bind_isBoundedlyFinite hμ.1 hμ.2 hνμ
  refine ⟨hlaw, ‹IsMarkovKernel ν›, ?_, ?_, ?_⟩
  · exact { measurable := measurable_fst
            ae_isBoundedlyFinite := hsource_mem.mono fun z hz => hz.1
            ae_isPointMeasure := hsource_mem.mono fun z hz => hz.2 }
  · exact { measurable := measurable_snd
            ae_isBoundedlyFinite := htarget_mem.mono fun z hz => hz.1
            ae_isPointMeasure := htarget_mem.mono fun z hz => hz.2 }
  · unfold HasCondDistrib
    refine ⟨(measurable_fst.prodMk measurable_snd).aemeasurable, ?_⟩
    change P'.map (fun z : Measure S × Measure T => (z.1, z.2)) =
      (P'.map Prod.fst) ⊗ₘ transformKernel ν
    rw [hfst]
    have hid : (fun z : Measure S × Measure T => (z.1, z.2)) = id := rfl
    rw [hid, Measure.map_id]

/-- A counterexample, not in the book, to the reading of Theorem 15.5 (ii) of [kallenberg2021]
without a condition on `ξ ν`. The points `0, 1, 2, …` of `ℕ`, where the bounded sets are the finite
sets, are all sent to the point `0`. No transform exists, on any probability space. -/
theorem not_exists_isKernelTransform_count :
    IsPointProcess (fun _ : Unit ↦ (Measure.count : Measure ℕ)) (Measure.dirac ()) ∧
      ∀ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (ζ : Ω' → Measure ℕ), IsProbabilityMeasure P' →
        ¬ IsKernelTransform ζ (fun _ ↦ Measure.count) (Kernel.const ℕ (Measure.dirac 0)) P' := by
  constructor
  · exact { measurable := measurable_const
            ae_isBoundedlyFinite := Filter.Eventually.of_forall fun _ => count_isBoundedlyFinite
            ae_isPointMeasure := Filter.Eventually.of_forall fun _ => count_isPointMeasure }
  · intro Ω' m' P' ζ hP' hkt
    have hae := ae_isBoundedlyFinite_bind_of_isKernelTransform hkt
    have hbound : ((Measure.count : Measure ℕ).bind
        (Kernel.const ℕ (Measure.dirac 0))).IsBoundedlyFinite := by
      by_contra hnot
      have hzero : P' Set.univ = 0 := by
        have h := ae_iff.mp hae
        have hset : {ω : Ω' | ¬ (((Measure.count : Measure ℕ).bind
            (Kernel.const ℕ (Measure.dirac 0))).IsBoundedlyFinite)} = Set.univ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          exact hnot
        rw [hset] at h
        exact h
      have hone : P' Set.univ = 1 := measure_univ
      rw [hone] at hzero
      exact one_ne_zero hzero
    have hfin : ((Measure.count : Measure ℕ).bind
        (Kernel.const ℕ (Measure.dirac 0))) {0} < ∞ :=
      hbound.measure_lt_top_of_isBounded (Bornology.isBounded_singleton (x := (0 : ℕ)))
    have hval : ((Measure.count : Measure ℕ).bind
        (Kernel.const ℕ (Measure.dirac 0))) {0} = ∞ := by
      rw [Measure.bind_apply (measurableSet_singleton 0) (Kernel.measurable _).aemeasurable]
      calc
        ∫⁻ s : ℕ, (Kernel.const ℕ (Measure.dirac 0)) s {0} ∂Measure.count
            = ∫⁻ _s : ℕ, (1 : ℝ≥0∞) ∂Measure.count := by simp [Kernel.const_apply]
        _ = Measure.count Set.univ := by rw [lintegral_one]
        _ = ∞ := by simp
    exact (ne_of_lt hfin) hval

/-! ### Markov property of randomizations and measurable thinnings -/

/-- The randomization kernel `s ↦ δ_s ⊗ ρ_s` is a Markov kernel when `ρ` is. -/
private lemma randomizationKernel_isMarkovKernel {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (ρ : Kernel S T) [IsMarkovKernel ρ] : IsMarkovKernel (randomizationKernel ρ) := by
  change IsMarkovKernel (Kernel.id ×ₖ ρ)
  infer_instance

/-- [kallenberg2021], before Theorem 15.5: every point process has a `ρ`-randomization, on an
extension of the probability space. No condition is needed, since a bounded set of `S × T` has a
bounded projection on `S`. -/
theorem exists_extension_isRandomization {ξ : Ω → Measure S} (hξ : IsPointProcess ξ P) (ρ : Kernel S T) [IsMarkovKernel ρ] :
    ∃ (Ω' : Type (max u v w)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ζ : Ω' → Measure (S × T)),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        IsRandomization ζ (fun ω ↦ ξ (π ω)) ρ P' := by
  have hmarkov : IsMarkovKernel (randomizationKernel ρ) := randomizationKernel_isMarkovKernel ρ
  have _ : IsMarkovKernel (randomizationKernel ρ) := hmarkov
  have hκ : ∀ᵐ ω ∂P, ((ξ ω).bind (randomizationKernel ρ)).IsBoundedlyFinite :=
    hξ.ae_isBoundedlyFinite.mono fun ω hω =>
      isBoundedlyFinite_bind_randomizationKernel (ξ ω) hω ρ
  obtain ⟨Ω', m', P', π, ζ, hP', hmp, hsurj, _, hkt⟩ :=
    exists_extension_of_ae_bind_isBoundedlyFinite (S := S) (T := S × T) hξ
      (randomizationKernel ρ) hκ
  exact ⟨Ω', m', P', π, ζ, hP', hmp, hsurj, hkt⟩

/-- [kallenberg2021], after Theorem 15.5: every point process has a `p`-thinning, on an extension of
the probability space. -/
theorem exists_extension_isThinning {ξ : Ω → Measure S} (hξ : IsPointProcess ξ P) {p : S → I} (hp : Measurable p) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ζ : Ω' → Measure S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        IsThinning ζ (fun ω ↦ ξ (π ω)) p P' := by
  classical
  let ρ : Kernel S I := Kernel.const S (volume : Measure I)
  have hρ : IsMarkovKernel ρ := inferInstance
  obtain ⟨Ω', m', P', π, ζ', hP', hmp, hsurj, hrand⟩ :=
    exists_extension_isRandomization (T := I) hξ ρ
  let ζ : Ω' → Measure S := fun ω => thinningMap p (ζ' ω)
  have hζ_meas : Measurable ζ := (measurable_thinningMap hp).comp hrand.target.measurable
  refine ⟨Ω', m', P', π, ζ, hP', hmp, hsurj, ?_⟩
  have hRρ : IsMarkovKernel (randomizationKernel ρ) := randomizationKernel_isMarkovKernel ρ
  have _ : IsMarkovKernel (randomizationKernel ρ) := hRρ
  have hTK : IsMarkovKernel (transformKernel (randomizationKernel ρ)) :=
    (isTransformKernel_transformKernel (randomizationKernel ρ)).1.isMarkovKernel
  have _ : IsMarkovKernel (transformKernel (randomizationKernel ρ)) := hTK
  have hcond := hrand.hasCondDistrib.comp_left (measurable_thinningMap hp)
  exact { source := hrand.source
          measurable_retention := hp
          measurable := hζ_meas
          hasCondDistrib := hcond }

end Targets

end Kallenberg.Internal.PointProcesses
