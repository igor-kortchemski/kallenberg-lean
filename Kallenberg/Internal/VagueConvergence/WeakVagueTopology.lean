/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.VagueTopologyCharacterization
public import Kallenberg.Internal.VagueConvergence.MeasureVersion

/-! # Auxiliary results

The weak topology against the vague one; the condition of tightness of the book.

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.VagueConvergenceInLaw`.

The weak topology of the finite measures is the topology induced by the vague topology and the total
mass (`isEmbedding_boundedlyFiniteOfFinite_mass`). It is therefore metrizable, with a countable
base, and its Borel σ-field is the existing one. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Kallenberg.Internal.VagueConvergence

/-- The total mass of a finite measure depends measurably on the measure. -/
theorem measurable_finiteMeasure_mass {S : Type*} [MeasurableSpace S] : Measurable (FiniteMeasure.mass (Ω := S)) :=
  ((Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe).ennreal_toNNReal

/-! ### The weak topology is induced by the vague topology and the total mass -/

section Embedding

/-- If two families have a convergent sum, and each one is asymptotically bounded below by its
limit, then the first one converges. -/
private lemma tendsto_of_add_eq_of_eventually_lt {ι : Type*} {l : Filter ι} {A B T : ι → ℝ≥0∞} {a b t : ℝ≥0∞} (hT : Tendsto T l (𝓝 t))
    (ht : t ≠ ∞) (h : ∀ i, A i + B i = T i) (h₀ : a + b = t) (hA : ∀ c < a, ∀ᶠ i in l, c < A i)
    (hB : ∀ c < b, ∀ᶠ i in l, c < B i) : Tendsto A l (𝓝 a) := by
  have hb : b ≠ ∞ := ne_top_of_le_ne_top ht (h₀ ▸ le_add_self)
  have hmin : ∀ {D : ι → ℝ≥0∞} {d : ℝ≥0∞}, (∀ c < d, ∀ᶠ i in l, c < D i) → Tendsto (fun i ↦ min (D i) d) l (𝓝 d) := by
    intro D d hD
    refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ Eventually.of_forall fun i ↦ (min_le_right _ _).trans_lt hc⟩
    filter_upwards [hD c hc] with i hi using lt_min hi hc
  have hupper : Tendsto (fun i ↦ T i - min (B i) b) l (𝓝 a) := by
    have h' := ENNReal.Tendsto.sub hT (hmin hB) (Or.inl ht)
    rwa [← h₀, ENNReal.add_sub_cancel_right hb] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hmin hA) hupper (fun i ↦ min_le_left _ _) fun i ↦ ?_
  refine ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top hb (min_le_right _ _)) ?_
  rw [← h i]
  gcongr
  exact min_le_left _ _

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]

/-- Lower semicontinuity: under convergence for the vague topology, the integral of a bounded
continuous function `f ≥ 0`, whose support need not be bounded, is asymptotically at least its
integral for the limit. -/
theorem eventually_lt_lintegral_of_tendsto_boundedlyFiniteMeasure {ι : Type*} {l : Filter ι} {μ : ι → BoundedlyFiniteMeasure S}
    {ν : BoundedlyFiniteMeasure S} (h : Tendsto μ l (𝓝 ν)) {f : S → ℝ≥0} (hf : Continuous f) {C : ℝ≥0} (hC : ∀ s, f s ≤ C)
    {a : ℝ≥0∞} (ha : a < ∫⁻ s, f s ∂(ν : Measure S)) : ∀ᶠ i in l, a < ∫⁻ s, f s ∂(μ i : Measure S) := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
  · simp at ha
  have htest : ∀ N, IsVagueTestFunction fun s ↦ f s * radialCutoff x₀ N s := fun N ↦
    { continuous := hf.mul (continuous_radialCutoff x₀ N)
      exists_le := ⟨C * 1, fun s ↦ mul_le_mul' (hC s) (radialCutoff_le_one x₀ N s)⟩
      isBounded_support := (isVagueTestFunction_radialCutoff x₀ N).isBounded_support.subset
        (Function.support_mul_subset_right _ _) }
  have hle : ∀ N s, f s * radialCutoff x₀ N s ≤ f s := fun N s ↦ mul_le_of_le_one_right zero_le (radialCutoff_le_one x₀ N s)
  have hsup : ∀ s, ⨆ N, ((f s * radialCutoff x₀ N s : ℝ≥0) : ℝ≥0∞) = f s := by
    intro s
    refine le_antisymm (iSup_le fun N ↦ ENNReal.coe_le_coe.2 (hle N s)) ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (dist s x₀)
    refine le_iSup_of_le N ?_
    rw [radialCutoff_eq_one (Metric.mem_closedBall.2 hN), mul_one]
  have hint : ∫⁻ s, f s ∂(ν : Measure S) = ⨆ N, ∫⁻ s, (f s * radialCutoff x₀ N s : ℝ≥0) ∂(ν : Measure S) := by
    rw [← lintegral_iSup (fun N ↦ (htest N).continuous.measurable.coe_nnreal_ennreal)
      (fun M N hMN s ↦ ENNReal.coe_le_coe.2 (mul_le_mul_right (monotone_radialCutoff x₀ hMN s) _))]
    simp_rw [hsup]
  rw [hint] at ha
  obtain ⟨N, hN⟩ := lt_iSup_iff.1 ha
  filter_upwards [(tendsto_boundedlyFiniteMeasure_iff.1 h _ (htest N)).eventually (lt_mem_nhds hN)] with i hi
  exact hi.trans_le (lintegral_mono fun s ↦ ENNReal.coe_le_coe.2 (hle N s))

/-- Finite measures converge for the weak topology if and only if they converge for the vague
topology and their total masses converge. The space need not be separable. -/
theorem tendsto_finiteMeasure_iff_tendsto_boundedlyFiniteOfFinite_and_mass {ι : Type*} {l : Filter ι} {μ : ι → FiniteMeasure S}
    {ν : FiniteMeasure S} :
    Tendsto μ l (𝓝 ν) ↔
      Tendsto (fun i ↦ boundedlyFiniteOfFinite (μ i)) l (𝓝 (boundedlyFiniteOfFinite ν)) ∧
        Tendsto (fun i ↦ (μ i).mass) l (𝓝 ν.mass) := by
  refine ⟨fun h ↦ ⟨(continuous_boundedlyFiniteOfFinite.tendsto ν).comp h, h.mass⟩, fun ⟨h, hm⟩ ↦ ?_⟩
  refine FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.2 fun f ↦ ?_
  have hC : ∀ s, f s ≤ nndist f 0 := BoundedContinuousFunction.NNReal.upper_bound f
  have hadd : ∀ ρ : FiniteMeasure S, ∫⁻ s, f s ∂(ρ : Measure S) + ∫⁻ s, (nndist f 0 - f s : ℝ≥0) ∂(ρ : Measure S) =
      nndist f 0 * (ρ.mass : ℝ≥0∞) := by
    intro ρ
    rw [← lintegral_add_left f.continuous.measurable.coe_nnreal_ennreal, FiniteMeasure.ennreal_mass, ← lintegral_const]
    refine lintegral_congr fun s ↦ ?_
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le (hC s)]
  refine tendsto_of_add_eq_of_eventually_lt (T := fun i ↦ nndist f 0 * ((μ i).mass : ℝ≥0∞))
    (ENNReal.Tendsto.const_mul (ENNReal.tendsto_coe.2 hm) (Or.inr ENNReal.coe_ne_top))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) (fun i ↦ hadd (μ i)) (hadd ν) (fun c hc ↦ ?_) fun c hc ↦ ?_
  · exact eventually_lt_lintegral_of_tendsto_boundedlyFiniteMeasure h f.continuous hC hc
  · exact eventually_lt_lintegral_of_tendsto_boundedlyFiniteMeasure h (continuous_const.sub f.continuous)
      (fun s ↦ tsub_le_self) hc

/-- The weak topology of the finite measures is induced by the vague topology and the total mass:
the map `μ ↦ (μ, μ S)` is an embedding in `𝓜_S × [0, ∞)`. The space need not be separable. -/
theorem isEmbedding_boundedlyFiniteOfFinite_mass :
    Topology.IsEmbedding fun μ : FiniteMeasure S ↦ (boundedlyFiniteOfFinite μ, μ.mass) := by
  refine ⟨Topology.isInducing_iff_nhds.2 fun ν ↦ le_antisymm ?_ ?_, fun μ ν h ↦ injective_boundedlyFiniteOfFinite (congrArg Prod.fst h)⟩
  · exact ((continuous_boundedlyFiniteOfFinite.prodMk FiniteMeasure.continuous_mass).tendsto ν).le_comap
  · refine tendsto_id'.1 (tendsto_finiteMeasure_iff_tendsto_boundedlyFiniteOfFinite_and_mass.2 ⟨?_, ?_⟩)
    · exact (continuous_fst.tendsto (boundedlyFiniteOfFinite ν, ν.mass)).comp tendsto_comap
    · exact (continuous_snd.tendsto (boundedlyFiniteOfFinite ν, ν.mass)).comp tendsto_comap

end Embedding

/-! ### Countability, metrizability and Borel sets of the weak topology -/

section Structure

variable {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

/-- The weak topology of the finite measures on a separable metric space has a countable base. The
space need not be complete. -/
theorem secondCountableTopology_finiteMeasure : SecondCountableTopology (FiniteMeasure S) := by
  have := secondCountableTopology_boundedlyFiniteMeasure (S := S)
  exact isEmbedding_boundedlyFiniteOfFinite_mass.isInducing.secondCountableTopology

/-- The weak topology of the finite measures on a separable metric space is metrizable. The space
need not be complete. -/
theorem metrizableSpace_finiteMeasure : TopologicalSpace.MetrizableSpace (FiniteMeasure S) := by
  have := metrizableSpace_boundedlyFiniteMeasure (S := S)
  exact isEmbedding_boundedlyFiniteOfFinite_mass.metrizableSpace

/-- The Borel σ-field of the weak topology of the finite measures on a separable metric space is the
existing σ-field, which is generated by the maps `μ ↦ μ B`. The space need not be complete. -/
theorem borelSpace_finiteMeasure : BorelSpace (FiniteMeasure S) := by
  have := secondCountableTopology_boundedlyFiniteMeasure (S := S)
  have := borelSpace_boundedlyFiniteMeasure (S := S)
  refine ⟨le_antisymm ?_ ?_⟩
  · have h : @Measurable _ _ (borel (FiniteMeasure S)) _ (boundedlyFiniteOfFinite (S := S)) := by
      have h' := (continuous_boundedlyFiniteOfFinite (S := S)).borel_measurable
      rwa [← BorelSpace.measurable_eq (α := BoundedlyFiniteMeasure S)] at h'
    exact (measurable_subtype_coe.comp h).comap_le
  · rw [isEmbedding_boundedlyFiniteOfFinite_mass.eq_induced, borel_comap,
      ← BorelSpace.measurable_eq (α := BoundedlyFiniteMeasure S × ℝ≥0)]
    exact (measurable_boundedlyFiniteOfFinite.prodMk measurable_finiteMeasure_mass).comap_le

end Structure

/-! ### The condition of tightness, and the comparison of the two convergences in distribution -/

section Convergence

/-- Check of `IsVaguelyTight`: it is the condition of [kallenberg2021], Theorem 23.15,
`inf_K sup_i P {ξ_i ∉ K} = 0`, where `K` runs through the vaguely compact subsets of `𝓜_S`. -/
theorem isVaguelyTight_iff {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {ξ : ∀ i, Ω i → Measure S} (hξ : ∀ i, IsRandomMeasure (ξ i) (P i)) :
    IsVaguelyTight ξ P ↔
      ⨅ (K : Set (BoundedlyFiniteMeasure S)) (_ : IsCompact K), ⨆ i, P i {ω | (ξ i ω).boundedlyFiniteVersion ∉ K} = 0 := by
  have := borelSpace_boundedlyFiniteMeasure (S := S)
  have := t2Space_boundedlyFiniteMeasure (S := S)
  have hmap : ∀ K : Set (BoundedlyFiniteMeasure S), IsCompact K → ∀ i,
      (P i).map (fun ω ↦ (ξ i ω).boundedlyFiniteVersion) Kᶜ = P i {ω | (ξ i ω).boundedlyFiniteVersion ∉ K} := fun K hK i ↦
    Measure.map_apply (measurable_boundedlyFiniteVersion.comp (hξ i).measurable) hK.isClosed.measurableSet.compl
  rw [IsVaguelyTight, isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  simp only [Set.forall_mem_range]
  constructor
  · intro h
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε ↦ ?_) zero_le
    obtain ⟨K, hK, hKε⟩ := h ε hε
    exact iInf₂_le_of_le K hK (iSup_le fun i ↦ (hmap K hK i).symm.trans_le (hKε i))
  · intro h ε hε
    rw [← h] at hε
    obtain ⟨K, hK'⟩ := iInf_lt_iff.1 hε
    obtain ⟨hK, hKε⟩ := iInf_lt_iff.1 hK'
    exact ⟨K, hK, fun i ↦ (hmap K hK i).trans_le ((le_iSup _ i).trans hKε.le)⟩

/-- Check of `TendstoInLawWeak`: for almost surely bounded random measures, it implies the
convergence for the vague topology. -/
theorem tendstoInLawVague_of_tendstoInLawWeak {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)}
    {P : ∀ i, Measure (Ω i)} {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {l : Filter ι} {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] {ξ : ∀ i, Ω i → Measure S} {ζ : Ω' → Measure S}
    (hξb : ∀ i, ∀ᵐ ω ∂P i, IsFiniteMeasure (ξ i ω)) (hζb : ∀ᵐ ω ∂P', IsFiniteMeasure (ζ ω))
    (h : TendstoInLawWeak ξ l ζ P P') : TendstoInLawVague ξ l ζ P P' := by
  intro F
  have key := h (F.compContinuous ⟨boundedlyFiniteOfFinite, continuous_boundedlyFiniteOfFinite⟩)
  simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] at key
  rw [← integral_congr_ae (hζb.mono fun ω hω ↦ congrArg F (boundedlyFiniteOfFinite_finiteVersion hω))]
  exact key.congr fun i ↦ integral_congr_ae ((hξb i).mono fun ω hω ↦ congrArg F (boundedlyFiniteOfFinite_finiteVersion hω))

end Convergence

end Kallenberg.Internal.VagueConvergence
