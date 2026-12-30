/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.FiniteMeasureCompactness
public import Kallenberg.Internal.VagueConvergence.VagueTopologyCharacterization
public import Kallenberg.Internal.VagueConvergence.MeasureVersion

/-! # Auxiliary results: relatively compact sets for the vague topology

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.VagueCompactness`.

The space `𝓜_S` is embedded as a closed subset of a countable product of spaces of finite measures,
by the products of a measure with the radial cutoffs. The characterization of the vaguely relatively
compact sets then follows from that of the weakly relatively compact sets of finite measures. The
last section gives, for a dense sequence, test functions that control the mass outside of compact
sets. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Kallenberg.Internal.VagueConvergence

/-! ### Products with the radial cutoffs -/

section CutoffMeasure

variable {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S] [BorelSpace S]

/-- The product of a measure with the radial cutoff of radius `k` agrees with the measure on the
closed ball of radius `k`. -/
theorem restrict_withDensity_radialCutoff (x₀ : S) (k : ℕ) (ρ : Measure S) :
    (ρ.withDensity fun s ↦ (radialCutoff x₀ k s : ℝ≥0∞)).restrict (Metric.closedBall x₀ k) =
      ρ.restrict (Metric.closedBall x₀ k) := by
  have hB : MeasurableSet (Metric.closedBall x₀ (k : ℝ)) := Metric.isClosed_closedBall.measurableSet
  rw [restrict_withDensity hB]
  conv_rhs => rw [← withDensity_one (μ := ρ.restrict (Metric.closedBall x₀ k))]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hB] with s hs
  simp [radialCutoff_eq_one hs]

/-- The product of a measure with the radial cutoff of radius `k` depends only on the measure on the
closed ball of radius `k + 1`. -/
theorem withDensity_radialCutoff_restrict (x₀ : S) (k : ℕ) (ρ : Measure S) :
    (ρ.restrict (Metric.closedBall x₀ ((k + 1 : ℕ) : ℝ))).withDensity (fun s ↦ (radialCutoff x₀ k s : ℝ≥0∞)) =
      ρ.withDensity fun s ↦ (radialCutoff x₀ k s : ℝ≥0∞) := by
  rw [← withDensity_indicator Metric.isClosed_closedBall.measurableSet]
  congr 1
  funext s
  by_cases hs : s ∈ Metric.closedBall x₀ ((k + 1 : ℕ) : ℝ)
  · rw [indicator_of_mem hs]
  · have h : s ∉ Metric.ball x₀ ((k : ℝ) + 1) := fun h ↦ hs (by push_cast; exact Metric.ball_subset_closedBall h)
    rw [indicator_of_notMem hs, radialCutoff_eq_zero h, ENNReal.coe_zero]

/-- The product of a measure with the radial cutoff of radius `k` is at most its restriction to the
closed ball of radius `k + 1`. -/
theorem withDensity_radialCutoff_le_restrict (x₀ : S) (k : ℕ) (ρ : Measure S) :
    ρ.withDensity (fun s ↦ (radialCutoff x₀ k s : ℝ≥0∞)) ≤ ρ.restrict (Metric.closedBall x₀ ((k + 1 : ℕ) : ℝ)) := by
  rw [← withDensity_radialCutoff_restrict]
  conv_rhs => rw [← withDensity_one (μ := ρ.restrict (Metric.closedBall x₀ ((k + 1 : ℕ) : ℝ)))]
  refine withDensity_mono (Eventually.of_forall fun s ↦ ?_)
  exact ENNReal.coe_le_one_iff.2 (radialCutoff_le_one x₀ k s)

/-- The restriction of a measure to the closed ball of radius `k` is at most its product with the
radial cutoff of radius `k`. -/
theorem restrict_le_withDensity_radialCutoff (x₀ : S) (k : ℕ) (ρ : Measure S) :
    ρ.restrict (Metric.closedBall x₀ k) ≤ ρ.withDensity fun s ↦ (radialCutoff x₀ k s : ℝ≥0∞) := by
  rw [← restrict_withDensity_radialCutoff]
  exact Measure.restrict_le_self

/-- The product of a measure that is finite on bounded sets with the radial cutoff of radius `k`
about `x₀`, as a finite measure. -/
noncomputable def cutoffMeasure (x₀ : S) (k : ℕ) (μ : BoundedlyFiniteMeasure S) : FiniteMeasure S :=
  ⟨(μ : Measure S).withDensity fun s ↦ (radialCutoff x₀ k s : ℝ≥0∞),
    isFiniteMeasure_withDensity (lintegral_lt_top_of_isVagueTestFunction (isVagueTestFunction_radialCutoff x₀ k) μ.2).ne⟩

omit [BorelSpace S] in
/-- The measure under `cutoffMeasure`. -/
theorem toMeasure_cutoffMeasure (x₀ : S) (k : ℕ) (μ : BoundedlyFiniteMeasure S) :
    (cutoffMeasure x₀ k μ : Measure S) = (μ : Measure S).withDensity fun s ↦ (radialCutoff x₀ k s : ℝ≥0∞) := rfl

/-- The integral for the product of a measure with a radial cutoff. -/
theorem lintegral_cutoffMeasure (x₀ : S) (k : ℕ) (μ : BoundedlyFiniteMeasure S) {f : S → ℝ≥0} (hf : Measurable f) :
    ∫⁻ s, f s ∂(cutoffMeasure x₀ k μ : Measure S) = ∫⁻ s, (radialCutoff x₀ k s * f s : ℝ≥0) ∂(μ : Measure S) := by
  rw [toMeasure_cutoffMeasure, lintegral_withDensity_eq_lintegral_mul _
    (continuous_radialCutoff x₀ k).measurable.coe_nnreal_ennreal hf.coe_nnreal_ennreal]
  exact lintegral_congr fun s ↦ by simp

/-- The product with a radial cutoff is continuous, from the vague topology to the weak topology. -/
theorem continuous_cutoffMeasure (x₀ : S) (k : ℕ) : Continuous (cutoffMeasure x₀ k) := by
  refine FiniteMeasure.continuous_iff_forall_continuous_lintegral.2 fun g ↦ ?_
  simp_rw [lintegral_cutoffMeasure x₀ k _ g.continuous.measurable]
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ s, g s ≤ C := ⟨nndist 0 g, fun s ↦ g.apply_le_nndist_zero s⟩
  refine continuous_lintegral_of_isVagueTestFunction (f := fun s ↦ radialCutoff x₀ k s * g s)
    ⟨(continuous_radialCutoff x₀ k).mul g.continuous, ⟨C, fun s ↦ ?_⟩, ?_⟩
  · exact (mul_le_of_le_one_left zero_le (radialCutoff_le_one x₀ k s)).trans (hC s)
  · exact (isVagueTestFunction_radialCutoff x₀ k).isBounded_support.subset (Function.support_mul_subset_left _ _)

/-- For every test function `f` there is a radius from which on the products with the radial cutoffs
integrate `f` as the measure. -/
theorem exists_forall_lintegral_cutoffMeasure_eq (x₀ : S) {f : S → ℝ≥0} (hf : IsVagueTestFunction f) :
    ∃ N : ℕ, ∀ μ : BoundedlyFiniteMeasure S, ∫⁻ s, f s ∂(cutoffMeasure x₀ N μ : Measure S) = ∫⁻ s, f s ∂(μ : Measure S) := by
  obtain ⟨R, hR⟩ := hf.isBounded_support.subset_closedBall x₀
  obtain ⟨N, hN⟩ := exists_nat_ge R
  refine ⟨N, fun μ ↦ ?_⟩
  rw [lintegral_cutoffMeasure x₀ N μ hf.continuous.measurable]
  refine lintegral_congr fun s ↦ ?_
  by_cases hs : s ∈ Function.support f
  · rw [radialCutoff_eq_one (Metric.closedBall_subset_closedBall hN (hR hs)), one_mul]
  · rw [Function.notMem_support.1 hs, mul_zero]

/-- Finite measures `ν_k` with `ν_k = χ_k ν_{k+1}`, where `χ_k` is the radial cutoff, are the
products `χ_k μ` for a measure `μ` that is finite on bounded sets. -/
private lemma exists_forall_cutoffMeasure_eq (x₀ : S) {ν : ℕ → FiniteMeasure S}
    (hν : ∀ k, ν k = cutoffMeasure x₀ k (boundedlyFiniteOfFinite (ν (k + 1)))) :
    ∃ μ : BoundedlyFiniteMeasure S, ∀ k, cutoffMeasure x₀ k μ = ν k := by
  let B : ℕ → Set S := fun k ↦ Metric.closedBall x₀ (k : ℝ)
  have hBm : ∀ k, MeasurableSet (B k) := fun k ↦ Metric.isClosed_closedBall.measurableSet
  have hBmono : Monotone B := fun k l h ↦ Metric.closedBall_subset_closedBall (by exact_mod_cast h)
  have hν' : ∀ k, (ν k : Measure S) = (ν (k + 1) : Measure S).withDensity fun s ↦ (radialCutoff x₀ k s : ℝ≥0∞) := fun k ↦
    congrArg FiniteMeasure.toMeasure (hν k)
  have hstep : ∀ k, (ν k : Measure S).restrict (B k) = (ν (k + 1) : Measure S).restrict (B k) := fun k ↦ by
    rw [hν' k]
    exact restrict_withDensity_radialCutoff x₀ k _
  have hagree : ∀ k j, k ≤ j → (ν k : Measure S).restrict (B k) = (ν j : Measure S).restrict (B k) := by
    intro k j hkj
    induction j, hkj using Nat.le_induction with
    | base => rfl
    | succ j hkj ih =>
      have h := congrArg (fun ρ : Measure S ↦ ρ.restrict (B k)) (hstep j)
      simp only [Measure.restrict_restrict_of_subset (hBmono hkj)] at h
      exact ih.trans h
  have hDm : ∀ k, MeasurableSet (disjointed B k) := fun k ↦ MeasurableSet.disjointed hBm k
  let μ : Measure S := Measure.sum fun k ↦ (ν k : Measure S).restrict (disjointed B k)
  have hμ : ∀ j, μ.restrict (B j) = (ν j : Measure S).restrict (B j) := by
    intro j
    have hsum : (ν j : Measure S) = Measure.sum fun k ↦ (ν j : Measure S).restrict (disjointed B k) := by
      rw [← Measure.restrict_iUnion (disjoint_disjointed B) hDm, iUnion_disjointed,
        show ⋃ k, B k = univ from Metric.iUnion_closedBall_nat x₀, Measure.restrict_univ]
    rw [hsum, Measure.restrict_sum _ (hBm j), Measure.restrict_sum _ (hBm j)]
    congr 1
    funext k
    rcases le_or_gt k j with hkj | hkj
    · have h := congrArg (fun ρ : Measure S ↦ ρ.restrict (disjointed B k)) (hagree k j hkj)
      simp only [Measure.restrict_restrict_of_subset (disjointed_subset B k)] at h
      rw [h]
    · have hdisj : B j ∩ disjointed B k = ∅ := by
        refine disjoint_iff_inter_eq_empty.1 (disjoint_left.2 fun s hs hs' ↦ ?_)
        rw [disjointed_eq_inter_compl] at hs'
        exact mem_iInter₂.1 hs'.2 j hkj hs
      rw [Measure.restrict_restrict (hBm j), Measure.restrict_restrict (hBm j), hdisj, Measure.restrict_empty,
        Measure.restrict_empty]
  have hμb : μ.IsBoundedlyFinite := by
    refine ⟨fun A hA ↦ ?_⟩
    obtain ⟨R, hR⟩ := hA.subset_closedBall x₀
    obtain ⟨N, hN⟩ := exists_nat_ge R
    calc μ A ≤ μ (B N) := measure_mono (hR.trans (Metric.closedBall_subset_closedBall hN))
      _ = μ.restrict (B N) univ := by rw [Measure.restrict_apply_univ]
      _ < ∞ := by rw [hμ N]; exact measure_lt_top _ _
  refine ⟨⟨μ, hμb⟩, fun k ↦ FiniteMeasure.toMeasure_injective ?_⟩
  rw [hν' k, ← withDensity_radialCutoff_restrict x₀ k (ν (k + 1) : Measure S)]
  refine (withDensity_radialCutoff_restrict x₀ k μ).symm.trans ?_
  rw [show μ.restrict (Metric.closedBall x₀ ((k + 1 : ℕ) : ℝ)) = _ from hμ (k + 1)]

end CutoffMeasure

/-! ### The closed embedding and the relatively compact sets -/

section Embedding

variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]

/-- The products with the radial cutoffs embed `𝓜_S`, with the vague topology, as a closed subset of
the product of countably many copies of the space of the finite measures, with the weak topology.
The space need be neither separable nor complete. -/
theorem isClosedEmbedding_cutoffMeasure (x₀ : S) :
    Topology.IsClosedEmbedding fun (μ : BoundedlyFiniteMeasure S) (k : ℕ) ↦ cutoffMeasure x₀ k μ := by
  have hcont : Continuous fun (μ : BoundedlyFiniteMeasure S) (k : ℕ) ↦ cutoffMeasure x₀ k μ :=
    continuous_pi fun k ↦ continuous_cutoffMeasure x₀ k
  refine ⟨⟨Topology.isInducing_iff_nhds.2 fun ν ↦ le_antisymm (hcont.tendsto ν).le_comap ?_, fun μ ν h ↦ ?_⟩, ?_⟩
  · refine tendsto_id'.1 (tendsto_boundedlyFiniteMeasure_iff.2 fun f hf ↦ ?_)
    obtain ⟨N, hN⟩ := exists_forall_lintegral_cutoffMeasure_eq x₀ hf
    have h1 : Tendsto (fun μ : BoundedlyFiniteMeasure S ↦ boundedlyFiniteOfFinite (cutoffMeasure x₀ N μ))
        (comap (fun (μ : BoundedlyFiniteMeasure S) (k : ℕ) ↦ cutoffMeasure x₀ k μ) (𝓝 fun k ↦ cutoffMeasure x₀ k ν))
        (𝓝 (boundedlyFiniteOfFinite (cutoffMeasure x₀ N ν))) :=
      (continuous_boundedlyFiniteOfFinite.tendsto _).comp
        (((continuous_apply N).tendsto fun k ↦ cutoffMeasure x₀ k ν).comp tendsto_comap)
    have h2 := tendsto_boundedlyFiniteMeasure_iff.1 h1 f hf
    have h3 : ∀ μ : BoundedlyFiniteMeasure S,
        ∫⁻ s, f s ∂(boundedlyFiniteOfFinite (cutoffMeasure x₀ N μ) : Measure S) = ∫⁻ s, f s ∂(μ : Measure S) := hN
    simpa only [h3, id_eq] using h2
  · refine Subtype.ext (Measure.ext_of_iUnion_eq_univ (Metric.iUnion_closedBall_nat x₀) fun k ↦ ?_)
    have h' := congrArg FiniteMeasure.toMeasure (congrFun h k)
    simp only [toMeasure_cutoffMeasure] at h'
    have h1 := restrict_withDensity_radialCutoff x₀ k (μ : Measure S)
    rw [h', restrict_withDensity_radialCutoff] at h1
    exact h1.symm
  · have hrange : range (fun (μ : BoundedlyFiniteMeasure S) (k : ℕ) ↦ cutoffMeasure x₀ k μ) =
        ⋂ k, {ν : ℕ → FiniteMeasure S | ν k = cutoffMeasure x₀ k (boundedlyFiniteOfFinite (ν (k + 1)))} := by
      ext ν
      simp only [mem_range, mem_iInter, mem_ofPred_eq]
      constructor
      · rintro ⟨μ, rfl⟩ k
        refine FiniteMeasure.toMeasure_injective ?_
        change (μ : Measure S).withDensity _ = ((μ : Measure S).withDensity _).withDensity _
        rw [← withDensity_radialCutoff_restrict x₀ k ((μ : Measure S).withDensity _), restrict_withDensity_radialCutoff,
          withDensity_radialCutoff_restrict]
      · intro h
        obtain ⟨μ, hμ⟩ := exists_forall_cutoffMeasure_eq x₀ h
        exact ⟨μ, funext hμ⟩
    rw [hrange]
    exact isClosed_iInter fun k ↦ isClosed_eq (continuous_apply k)
      ((continuous_cutoffMeasure x₀ k).comp (continuous_boundedlyFiniteOfFinite.comp (continuous_apply (k + 1))))

end Embedding

section Compactness

variable {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

/-- [kallenberg2021], Theorem A5.6 (Prohorov), first part: on a separable, complete metric space, a
set `A` of measures that are finite on bounded sets is vaguely relatively compact, that is, its
closure in `𝓜_S` is compact, iff for every bounded measurable set `B` one has `sup_{μ ∈ A} μ B < ∞`
and `inf_K sup_{μ ∈ A} μ (B \ K) = 0`, where `K` runs through the compact sets. The set `A` is
arbitrary. -/
theorem isCompact_closure_boundedlyFiniteMeasure_iff {A : Set (BoundedlyFiniteMeasure S)} :
    IsCompact (closure A) ↔
      (∀ B, MeasurableSet B → Bornology.IsBounded B → (⨆ μ ∈ A, (μ : Measure S) B) < ∞) ∧
      ∀ B, MeasurableSet B → Bornology.IsBounded B →
        ⨅ (K : Set S) (_ : IsCompact K), ⨆ μ ∈ A, (μ : Measure S) (B \ K) = 0 := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
  · have : Subsingleton (BoundedlyFiniteMeasure S) := ⟨fun μ ν ↦ Subtype.ext (Subsingleton.elim _ _)⟩
    have h0 : ∀ (μ : BoundedlyFiniteMeasure S) (B : Set S), (μ : Measure S) B = 0 := fun μ B ↦ Measure.apply_eq_zero_of_isEmpty _ _
    refine iff_of_true (Set.toFinite _).isCompact ⟨fun B _ _ ↦ by simp [h0], fun B _ _ ↦ ?_⟩
    exact le_antisymm (iInf₂_le_of_le ∅ isCompact_empty (by simp [h0])) zero_le
  · have := t2Space_boundedlyFiniteMeasure (S := S)
    constructor
    · intro hA
      have hcpt : ∀ k, IsCompact (closure (cutoffMeasure x₀ k '' A)) := fun k ↦
        (hA.image (continuous_cutoffMeasure x₀ k)).closure_of_subset (image_mono subset_closure)
      have hle : ∀ {B : Set S} {k : ℕ}, B ⊆ Metric.closedBall x₀ (k : ℝ) → ∀ (μ : BoundedlyFiniteMeasure S) (T : Set S),
          (μ : Measure S) (B ∩ T) ≤ (cutoffMeasure x₀ k μ : Measure S) T := by
        intro B k hB μ T
        calc (μ : Measure S) (B ∩ T) ≤ (μ : Measure S) (T ∩ Metric.closedBall x₀ (k : ℝ)) :=
              measure_mono fun s hs ↦ ⟨hs.2, hB hs.1⟩
          _ = (μ : Measure S).restrict (Metric.closedBall x₀ (k : ℝ)) T :=
              (Measure.restrict_apply' Metric.isClosed_closedBall.measurableSet).symm
          _ ≤ (cutoffMeasure x₀ k μ : Measure S) T := restrict_le_withDensity_radialCutoff x₀ k (μ : Measure S) T
      have hrad : ∀ B : Set S, Bornology.IsBounded B → ∃ k : ℕ, B ⊆ Metric.closedBall x₀ (k : ℝ) := by
        intro B hB
        obtain ⟨R, hR⟩ := hB.subset_closedBall x₀
        obtain ⟨N, hN⟩ := exists_nat_ge R
        exact ⟨N, hR.trans (Metric.closedBall_subset_closedBall hN)⟩
      refine ⟨fun B _ hB ↦ ?_, fun B _ hB ↦ ?_⟩
      · obtain ⟨k, hk⟩ := hrad B hB
        have h := (isCompact_closure_finiteMeasure_iff.1 (hcpt k)).1
        rw [iSup_image] at h
        refine lt_of_le_of_lt (iSup₂_mono fun μ _ ↦ ?_) h
        simpa using hle hk μ univ
      · obtain ⟨k, hk⟩ := hrad B hB
        have h := (isCompact_closure_finiteMeasure_iff.1 (hcpt k)).2
        simp_rw [iSup_image] at h
        refine le_antisymm (le_trans (iInf₂_mono fun K _ ↦ iSup₂_mono fun μ _ ↦ ?_) h.le) zero_le
        exact hle hk μ Kᶜ
    · rintro ⟨h1, h2⟩
      have hle : ∀ (k : ℕ) (μ : BoundedlyFiniteMeasure S) (T : Set S),
          (cutoffMeasure x₀ k μ : Measure S) T ≤ (μ : Measure S) (Metric.closedBall x₀ ((k + 1 : ℕ) : ℝ) ∩ T) := by
        intro k μ T
        refine (withDensity_radialCutoff_le_restrict x₀ k (μ : Measure S) T).trans ?_
        rw [Measure.restrict_apply' Metric.isClosed_closedBall.measurableSet, inter_comm]
      have hcpt : ∀ k, IsCompact (closure (cutoffMeasure x₀ k '' A)) := by
        intro k
        have hBm : MeasurableSet (Metric.closedBall x₀ ((k + 1 : ℕ) : ℝ)) := Metric.isClosed_closedBall.measurableSet
        refine isCompact_closure_finiteMeasure_iff.2 ⟨?_, ?_⟩
        · rw [iSup_image]
          refine lt_of_le_of_lt (iSup₂_mono fun μ _ ↦ ?_) (h1 _ hBm Metric.isBounded_closedBall)
          simpa using hle k μ univ
        · simp_rw [iSup_image]
          refine le_antisymm (le_trans (iInf₂_mono fun K _ ↦ iSup₂_mono fun μ _ ↦ ?_)
            (h2 _ hBm Metric.isBounded_closedBall).le) zero_le
          exact hle k μ Kᶜ
      refine ((isClosedEmbedding_cutoffMeasure x₀).isCompact_preimage (isCompact_univ_pi hcpt)).closure_of_subset fun μ hμ k _ ↦ ?_
      exact subset_closure (mem_image_of_mem _ hμ)

end Compactness

/-! ### Test functions that control the mass outside of compact sets -/

section DenseCutoff

variable {S : Type*} [PseudoMetricSpace S]

/-- The function `χ_N · min(1, m · d(·, {x_0, …, x_k}))`, where `χ_N` is the radial cutoff about
`x₀`. If the sequence `x` is dense, these functions decrease to `0` as `k → ∞`, see
`tendsto_denseCutoff`. -/
noncomputable def denseCutoff (x₀ : S) (x : ℕ → S) (N m k : ℕ) (s : S) : ℝ≥0 :=
  radialCutoff x₀ N s * min 1 (m * Metric.infNndist s (x '' Iic k))

/-- The functions `denseCutoff` are at most `1`. -/
theorem denseCutoff_le_one (x₀ : S) (x : ℕ → S) (N m k : ℕ) (s : S) : denseCutoff x₀ x N m k s ≤ 1 :=
  mul_le_one' (radialCutoff_le_one x₀ N s) (min_le_left _ _)

/-- The functions `denseCutoff` are at most the radial cutoff. -/
theorem denseCutoff_le_radialCutoff (x₀ : S) (x : ℕ → S) (N m k : ℕ) (s : S) : denseCutoff x₀ x N m k s ≤ radialCutoff x₀ N s :=
  mul_le_of_le_one_right zero_le (min_le_left _ _)

/-- The functions `denseCutoff` are test functions. -/
theorem isVagueTestFunction_denseCutoff (x₀ : S) (x : ℕ → S) (N m k : ℕ) : IsVagueTestFunction (denseCutoff x₀ x N m k) where
  continuous := (continuous_radialCutoff x₀ N).mul
    (continuous_const.min (continuous_const.mul (Metric.continuous_infNndist_pt _)))
  exists_le := ⟨1, denseCutoff_le_one x₀ x N m k⟩
  isBounded_support := (isVagueTestFunction_radialCutoff x₀ N).isBounded_support.subset (Function.support_mul_subset_left _ _)

/-- The functions `denseCutoff` decrease in `k`. -/
theorem antitone_denseCutoff (x₀ : S) (x : ℕ → S) (N m : ℕ) : Antitone (denseCutoff x₀ x N m) := by
  intro k l hkl s
  have h : Metric.infNndist s (x '' Iic l) ≤ Metric.infNndist s (x '' Iic k) := by
    rw [← NNReal.coe_le_coe, Metric.coe_infNndist, Metric.coe_infNndist]
    exact Metric.infDist_le_infDist_of_subset (image_mono (Iic_subset_Iic.2 hkl)) ⟨x 0, mem_image_of_mem x (zero_le (a := k))⟩
  unfold denseCutoff
  gcongr

/-- If the sequence `x` is dense, the functions `denseCutoff` tend to `0` as `k → ∞`. -/
theorem tendsto_denseCutoff (x₀ : S) {x : ℕ → S} (hx : DenseRange x) (N m : ℕ) (s : S) :
    Tendsto (fun k ↦ denseCutoff x₀ x N m k s) atTop (𝓝 0) := by
  have h : Tendsto (fun k ↦ Metric.infNndist s (x '' Iic k)) atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    simp only [Metric.coe_infNndist, NNReal.coe_zero]
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨i, hi⟩ := hx.exists_dist_lt s hε
    refine ⟨i, fun k hk ↦ ?_⟩
    rw [Real.dist_0_eq_abs, abs_of_nonneg Metric.infDist_nonneg]
    exact (Metric.infDist_le_dist_of_mem (mem_image_of_mem x (mem_Iic.2 hk))).trans_lt hi
  have h' : Tendsto (fun k ↦ radialCutoff x₀ N s * min 1 ((m : ℝ≥0) * Metric.infNndist s (x '' Iic k))) atTop
      (𝓝 (radialCutoff x₀ N s * min 1 ((m : ℝ≥0) * 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.min (tendsto_const_nhds.mul h))
  simpa [denseCutoff] using h'

/-- If the sequence `x` is dense, the integrals of the functions `denseCutoff` tend to `0` as
`k → ∞`, for every measure that is finite on bounded sets. -/
theorem tendsto_lintegral_denseCutoff [MeasurableSpace S] [BorelSpace S] (x₀ : S) {x : ℕ → S} (hx : DenseRange x) (N m : ℕ)
    {μ : Measure S} (hμ : μ.IsBoundedlyFinite) : Tendsto (fun k ↦ ∫⁻ s, denseCutoff x₀ x N m k s ∂μ) atTop (𝓝 0) := by
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ) (F := fun k s ↦ (denseCutoff x₀ x N m k s : ℝ≥0∞))
    (f := fun _ ↦ 0) (fun s ↦ (radialCutoff x₀ N s : ℝ≥0∞))
    (fun k ↦ (isVagueTestFunction_denseCutoff x₀ x N m k).continuous.measurable.coe_nnreal_ennreal)
    (fun k ↦ Eventually.of_forall fun s ↦ ENNReal.coe_le_coe.2 (denseCutoff_le_radialCutoff x₀ x N m k s))
    (lintegral_lt_top_of_isVagueTestFunction (isVagueTestFunction_radialCutoff x₀ N) hμ).ne
    (Eventually.of_forall fun s ↦ ENNReal.tendsto_coe.2 (tendsto_denseCutoff x₀ hx N m s))
  simpa using h

/-- The set of the points `s` of the closed ball of radius `N` about `x₀` with
`d(s, {x_0, …, x_{k_m}}) ≤ 1 / (2 m)` for every `m ≥ 1`. In a complete space it is compact, see
`isCompact_denseCompact`. -/
def denseCompact (x₀ : S) (x : ℕ → S) (N : ℕ) (k : ℕ → ℕ) : Set S :=
  Metric.closedBall x₀ N ∩ ⋂ (m : ℕ) (_ : 1 ≤ m), {s | Metric.infDist s (x '' Iic (k m)) ≤ 1 / (2 * m)}

/-- The sets `denseCompact` are compact in a complete space. The sequence `x` need not be dense. -/
theorem isCompact_denseCompact [CompleteSpace S] (x₀ : S) (x : ℕ → S) (N : ℕ) (k : ℕ → ℕ) : IsCompact (denseCompact x₀ x N k) := by
  refine TotallyBounded.isCompact_of_isClosed (Metric.totallyBounded_iff.2 fun ε hε ↦ ?_) ?_
  · obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    refine ⟨x '' Iic (k (n + 1)), (finite_Iic _).image x, fun s hs ↦ ?_⟩
    have h : Metric.infDist s (x '' Iic (k (n + 1))) ≤ 1 / (2 * ((n + 1 : ℕ) : ℝ)) := mem_iInter₂.1 hs.2 (n + 1) (by lia)
    have h' : 1 / (2 * ((n + 1 : ℕ) : ℝ)) ≤ 1 / ((n : ℝ) + 1) := by
      push_cast
      exact one_div_le_one_div_of_le (by positivity) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    obtain ⟨y, hy, hsy⟩ := (Metric.infDist_lt_iff ⟨x 0, mem_image_of_mem x (zero_le (a := k (n + 1)))⟩).1
      ((h.trans h').trans_lt hn)
    exact mem_iUnion₂.2 ⟨y, hy, hsy⟩
  · exact Metric.isClosed_closedBall.inter
      (isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦ isClosed_le (Metric.continuous_infDist_pt _) continuous_const)

/-- The mass of the closed ball of radius `N` outside of `denseCompact` is at most twice the sum of
the integrals of the functions `denseCutoff`. The term `m = 0` of the sum is `0`. The measure is
arbitrary. -/
theorem measure_closedBall_diff_denseCompact_le [MeasurableSpace S] [BorelSpace S] (x₀ : S) (x : ℕ → S) (N : ℕ) (k : ℕ → ℕ)
    (μ : Measure S) :
    μ (Metric.closedBall x₀ N \ denseCompact x₀ x N k) ≤ 2 * ∑' m, ∫⁻ s, denseCutoff x₀ x N m (k m) s ∂μ := by
  have hsub : Metric.closedBall x₀ N \ denseCompact x₀ x N k ⊆
      ⋃ m, {s | (2⁻¹ : ℝ≥0∞) ≤ denseCutoff x₀ x N m (k m) s} := by
    rintro s ⟨hs, hs'⟩
    have h : ∃ m : ℕ, 1 ≤ m ∧ 1 / (2 * (m : ℝ)) < Metric.infDist s (x '' Iic (k m)) := by
      by_contra! hcon
      exact hs' ⟨hs, mem_iInter₂.2 hcon⟩
    obtain ⟨m, hm, hlt⟩ := h
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    refine mem_iUnion.2 ⟨m, ?_⟩
    have hreal : (2⁻¹ : ℝ≥0) ≤ m * Metric.infNndist s (x '' Iic (k m)) := by
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [Metric.coe_infNndist]
      rw [div_lt_iff₀ (by positivity)] at hlt
      linarith
    have hhalf : (2⁻¹ : ℝ≥0) ≤ 1 := by
      rw [← NNReal.coe_le_coe]
      norm_num
    have hle : (2⁻¹ : ℝ≥0) ≤ denseCutoff x₀ x N m (k m) s := by
      rw [denseCutoff, radialCutoff_eq_one hs, one_mul]
      exact le_min hhalf hreal
    have h2 : (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]
    rw [mem_ofPred_eq, h2]
    exact ENNReal.coe_le_coe.2 hle
  refine ((measure_mono hsub).trans (measure_iUnion_le _)).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun m ↦ ?_
  have h := mul_meas_ge_le_lintegral (μ := μ)
    (isVagueTestFunction_denseCutoff x₀ x N m (k m)).continuous.measurable.coe_nnreal_ennreal 2⁻¹
  calc μ {s | (2⁻¹ : ℝ≥0∞) ≤ denseCutoff x₀ x N m (k m) s}
      = 2 * (2⁻¹ * μ {s | (2⁻¹ : ℝ≥0∞) ≤ denseCutoff x₀ x N m (k m) s}) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    _ ≤ _ := by gcongr

end DenseCutoff

end Kallenberg.Internal.VagueConvergence
