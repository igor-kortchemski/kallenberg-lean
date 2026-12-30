/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
import Kallenberg.Internal.LimitTheorems.WeakConvergence
import Kallenberg.FunctionalConvergence.PathCompactness
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.UniformConvergence
import Kallenberg.Internal.LocalTime.SkorohodReflection

/-! # Auxiliary results: Recover laws through subspace embeddings

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.FellerProcessLimits`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ZeroAtInfty Uniformity

universe u

namespace Kallenberg.Internal.FunctionalConvergence.EmbeddingLimits

/-- If `e : A → B` is an inducing map between metric spaces and `B` is second countable, then
convergence of the push-forwards of probability measures by `e` along any filter implies convergence
of the measures. -/
theorem tendsto_of_tendsto_map_of_isInducing {A B : Type*} [MetricSpace A] [MetricSpace B] [SecondCountableTopology B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    {ι : Type*} {l : Filter ι} {μ : ι → ProbabilityMeasure A} {ν : ProbabilityMeasure A} {e : A → B}
    (he : Topology.IsInducing e) (h : Tendsto (fun i ↦ (μ i).map e) l (𝓝 (ν.map e))) :
    Tendsto μ l (𝓝 ν) := by
  let Φ : ProbabilityMeasure A → ProbabilityMeasure B := fun μ ↦ μ.map e
  have hΦ_inj : Function.Injective Φ := by
    intro μ₁ μ₂ hμ
    have h' : Tendsto (fun _ : ℕ ↦ μ₁) atTop (𝓝 μ₂) := by
      apply Kallenberg.Internal.LimitTheorems.tendsto_of_isInducing_map (fun _ : ℕ ↦ μ₁) μ₂ e he
      simp only [Φ] at hμ
      rw [hμ]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique tendsto_const_nhds h'
  let S : Set (ProbabilityMeasure B) := Set.range Φ
  let g : S → ProbabilityMeasure A := fun x ↦ Classical.choose x.2
  have hg_apply (μ : ProbabilityMeasure A) : g ⟨Φ μ, Set.mem_range_self μ⟩ = μ := by
    have hspec := Classical.choose_spec (Set.mem_range_self (f := Φ) μ)
    exact hΦ_inj hspec
  have hg_cont : Continuous g := by
    rw [continuous_iff_seqContinuous]
    intro u x hu
    have huval : Tendsto (fun n ↦ (u n : ProbabilityMeasure B)) atTop (𝓝 (x : ProbabilityMeasure B)) :=
      tendsto_subtype_rng.mp hu
    have hFeq (n : ℕ) : Φ (g (u n)) = (u n : ProbabilityMeasure B) :=
      Classical.choose_spec (u n).2
    have hFeq' : Φ (g x) = (x : ProbabilityMeasure B) := Classical.choose_spec x.2
    have hconv : Tendsto (fun n ↦ Φ (g (u n))) atTop (𝓝 (Φ (g x))) := by
      simpa only [hFeq, hFeq'] using huval
    exact Kallenberg.Internal.LimitTheorems.tendsto_of_isInducing_map (fun n ↦ g (u n)) (g x) e he hconv
  let lift : ι → S := fun i ↦ ⟨Φ (μ i), Set.mem_range_self (μ i)⟩
  have hlift : Tendsto lift l (𝓝 ⟨Φ ν, Set.mem_range_self ν⟩) := by
    apply tendsto_subtype_rng.mpr
    simpa [lift, Φ] using h
  have hcomp : Tendsto (fun i ↦ g ⟨Φ (μ i), Set.mem_range_self (μ i)⟩) l
      (𝓝 (g ⟨Φ ν, Set.mem_range_self ν⟩)) :=
    (hg_cont.tendsto ⟨Φ ν, Set.mem_range_self ν⟩).comp hlift
  simpa only [hg_apply] using hcomp

private lemma exists_subseq_limiting_values {A : Type*} [MetricSpace A] [PolishSpace A]
    {y : CadlagMap ℝ≥0 A} {u : ℝ≥0} {t : ℕ → ℝ≥0} (ht : ∀ k, t k ∈ Set.Iic u) :
    ∃ a ∈ closure (⋃ s ∈ Set.Iic u, (fun z : CadlagMap ℝ≥0 A ↦ z s) '' ({y} : Set (CadlagMap ℝ≥0 A))),
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun k ↦ y (t (σ k))) atTop (𝓝 a) := by
  let K : Set A := closure (⋃ s ∈ Set.Iic u, (fun z : CadlagMap ℝ≥0 A ↦ z s) '' ({y} : Set (CadlagMap ℝ≥0 A)))
  have hK : IsCompact K :=
    Kallenberg.isCompact_closure_biUnion_eval_of_isCompact_closure (B := {y})
      (by rw [closure_singleton]; exact isCompact_singleton) u
  have hyK : ∀ k, y (t k) ∈ K := by
    intro k
    apply subset_closure
    exact Set.mem_iUnion₂.mpr ⟨t k, ht k, ⟨y, rfl, rfl⟩⟩
  exact hK.tendsto_subseq hyK

private lemma exists_subseq_dist_ge_of_not_tendstoUniformlyOn {A B : Type*}
    [PseudoMetricSpace B]
    {F : ℕ → ℝ≥0 → A} {f : ℝ≥0 → A} {g : A → B} {u : ℝ≥0}
    (hnot : ¬ TendstoUniformlyOn (fun n t ↦ g (F n t)) (fun t ↦ g (f t)) atTop (Set.Iic u)) :
    ∃ ε > 0, ∃ (n : ℕ → ℕ) (t : ℕ → ℝ≥0), StrictMono n ∧ (∀ k, t k ∈ Set.Iic u) ∧
      ∀ k, ε ≤ dist (g (f (t k))) (g (F (n k) (t k))) := by
  rw [Metric.tendstoUniformlyOn_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨n, hn_mono, hn⟩ := Filter.extraction_of_frequently_atTop hfreq
  refine ⟨ε, hε, n, fun k ↦ (hn k).choose, hn_mono, fun k ↦ (hn k).choose_spec.1, fun k ↦ ?_⟩
  exact (hn k).choose_spec.2

private lemma tendstoUniformlyOn_subseq_dist_zero {E : Type*} [PseudoMetricSpace E]
    {G : ℕ → ℝ≥0 → E} {g : ℝ≥0 → E} {u : ℝ≥0} {n σ : ℕ → ℕ} {t : ℕ → ℝ≥0}
    (h : TendstoUniformlyOn G g atTop (Set.Iic u))
    (hmono : StrictMono (fun k ↦ n (σ k))) (ht : ∀ k, t (σ k) ∈ Set.Iic u) :
    Tendsto (fun k ↦ dist (g (t (σ k))) (G (n (σ k)) (t (σ k)))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h ε hε)
  have hge : Tendsto (fun k ↦ n (σ k)) atTop atTop := hmono.tendsto_atTop
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hge.eventually (eventually_ge_atTop N))
  refine ⟨K, fun k hk => ?_⟩
  have hdist := hN (n (σ k)) (hK k hk) (t (σ k)) (ht k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact hdist

/-- For an embedding `e : A → B` of Polish spaces, postcomposition with `e` is inducing from
`CadlagMap ℝ≥0 A` to `CadlagMap ℝ≥0 B`, both with the Skorohod topology. -/
theorem isInducing_cadlagMap_postcomp {A B : Type*} [MetricSpace A] [MetricSpace B] [PolishSpace A] [PolishSpace B] {e : A → B}
    (he : Topology.IsEmbedding e) :
    Topology.IsInducing (fun x : CadlagMap ℝ≥0 A ↦ (⟨e ∘ x, x.isCadlag.continuous_comp he.continuous⟩ : CadlagMap ℝ≥0 B)) := by
  let F : CadlagMap ℝ≥0 A → CadlagMap ℝ≥0 B :=
    fun x ↦ ⟨e ∘ x, x.isCadlag.continuous_comp he.continuous⟩
  have hF_apply (x : CadlagMap ℝ≥0 A) : ⇑(F x) = fun t ↦ e (x t) := rfl
  have hF_apply_t (x : CadlagMap ℝ≥0 A) (t : ℝ≥0) : F x t = e (x t) := rfl
  -- forward sequential convergence
  have hfwd : ∀ {x : ℕ → CadlagMap ℝ≥0 A} {y : CadlagMap ℝ≥0 A},
      Tendsto x atTop (𝓝 y) → Tendsto (fun n ↦ F (x n)) atTop (𝓝 (F y)) := by
    intro x y hx
    rw [Kallenberg.Internal.FunctionalConvergence.tendsto_cadlagMap_iff_exists_orderIso] at hx
    obtain ⟨φ, hφ, hxy⟩ := hx
    rw [Kallenberg.Internal.FunctionalConvergence.tendsto_cadlagMap_iff_exists_orderIso]
    refine ⟨φ, hφ, ?_⟩
    rw [tendstoLocallyUniformly_iff_forall_isCompact] at hxy ⊢
    intro K hK
    obtain ⟨u, hu⟩ := hK.bddAbove
    have hxy_u : TendstoUniformlyOn (fun n t ↦ x n (φ n t)) y atTop (Set.Iic u) :=
      hxy (Set.Iic u) (Kallenberg.Internal.LocalTime.isCompact_Iic_nnreal u)
    suffices h : TendstoUniformlyOn (fun n t ↦ e (x n (φ n t))) (fun t ↦ e (y t)) atTop (Set.Iic u) by
      have hFx : (fun n t ↦ F (x n) (φ n t)) = fun n t ↦ e (x n (φ n t)) := by
        funext n t; exact hF_apply_t (x n) (φ n t)
      rw [hFx, hF_apply y]
      exact h.mono hu
    by_contra hnot
    obtain ⟨ε, hε, nseq, t, hnseq_mono, ht_mem, ht_dist⟩ :=
      exists_subseq_dist_ge_of_not_tendstoUniformlyOn hnot
    obtain ⟨a, ha_mem, σ, hσ_mono, hσ_tendsto⟩ :=
      exists_subseq_limiting_values (y := y) (u := u) ht_mem
    have hclose : Tendsto (fun k ↦ dist (y (t (σ k))) (x (nseq (σ k)) (φ (nseq (σ k)) (t (σ k))))) atTop (𝓝 0) :=
      tendstoUniformlyOn_subseq_dist_zero (G := fun n t ↦ x n (φ n t)) (g := y)
        hxy_u (hnseq_mono.comp hσ_mono) (fun k ↦ ht_mem (σ k))
    have hy_dist : Tendsto (fun k ↦ dist (y (t (σ k))) a) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hσ_tendsto
    have hsum : Tendsto (fun k ↦ dist (y (t (σ k))) (x (nseq (σ k)) (φ (nseq (σ k)) (t (σ k)))) +
        dist (y (t (σ k))) a) atTop (𝓝 0) := by
      simpa using hclose.add hy_dist
    have hx_dist : Tendsto (fun k ↦ dist (x (nseq (σ k)) (φ (nseq (σ k)) (t (σ k)))) a) atTop (𝓝 0) := by
      apply squeeze_zero (fun k => dist_nonneg)
      · intro k
        calc dist (x (nseq (σ k)) (φ (nseq (σ k)) (t (σ k)))) a
            ≤ dist (x (nseq (σ k)) (φ (nseq (σ k)) (t (σ k)))) (y (t (σ k))) +
              dist (y (t (σ k))) a := dist_triangle _ _ _
          _ = dist (y (t (σ k))) (x (nseq (σ k)) (φ (nseq (σ k)) (t (σ k)))) +
              dist (y (t (σ k))) a := by rw [dist_comm]
      · exact hsum
    have hx_tendsto : Tendsto (fun k ↦ x (nseq (σ k)) (φ (nseq (σ k)) (t (σ k)))) atTop (𝓝 a) :=
      tendsto_iff_dist_tendsto_zero.mpr hx_dist
    have he_y : Tendsto (fun k ↦ e (y (t (σ k)))) atTop (𝓝 (e a)) :=
      (he.continuous.tendsto a).comp hσ_tendsto
    have he_x : Tendsto (fun k ↦ e (x (nseq (σ k)) (φ (nseq (σ k)) (t (σ k))))) atTop (𝓝 (e a)) :=
      (he.continuous.tendsto a).comp hx_tendsto
    have hdist_zero : Tendsto (fun k ↦ dist (e (y (t (σ k)))) (e (x (nseq (σ k)) (φ (nseq (σ k)) (t (σ k)))))) atTop (𝓝 0) := by
      simpa [dist_self] using he_y.dist he_x
    have hev := hdist_zero.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
    obtain ⟨k, hk⟩ := hev.exists
    have hlt : dist (e (y (t (σ k)))) (e (x (nseq (σ k)) (φ (nseq (σ k)) (t (σ k))))) < ε := by
      simpa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hk
    exact not_lt_of_ge (ht_dist (σ k)) hlt
  -- backward sequential convergence
  have hbwd : ∀ {x : ℕ → CadlagMap ℝ≥0 A} {y : CadlagMap ℝ≥0 A},
      Tendsto (fun n ↦ F (x n)) atTop (𝓝 (F y)) → Tendsto x atTop (𝓝 y) := by
    intro x y hF
    rw [Kallenberg.Internal.FunctionalConvergence.tendsto_cadlagMap_iff_exists_orderIso] at hF
    obtain ⟨φ, hφ, hFxy⟩ := hF
    rw [Kallenberg.Internal.FunctionalConvergence.tendsto_cadlagMap_iff_exists_orderIso]
    refine ⟨φ, hφ, ?_⟩
    rw [tendstoLocallyUniformly_iff_forall_isCompact] at hFxy ⊢
    intro K hK
    obtain ⟨u, hu⟩ := hK.bddAbove
    have hFxy_u : TendstoUniformlyOn (fun n t ↦ e (x n (φ n t))) (fun t ↦ e (y t)) atTop (Set.Iic u) := by
      have hFx : (fun n t ↦ F (x n) (φ n t)) = fun n t ↦ e (x n (φ n t)) := by
        funext n t; exact hF_apply_t (x n) (φ n t)
      rw [hFx, hF_apply y] at hFxy
      exact hFxy (Set.Iic u) (Kallenberg.Internal.LocalTime.isCompact_Iic_nnreal u)
    suffices h : TendstoUniformlyOn (fun n t ↦ x n (φ n t)) y atTop (Set.Iic u) by
      exact h.mono hu
    by_contra hnot
    obtain ⟨ε, hε, nseq, t, hnseq_mono, ht_mem, ht_dist⟩ :=
      exists_subseq_dist_ge_of_not_tendstoUniformlyOn (F := fun n t ↦ x n (φ n t)) (f := y) (g := id) (u := u) hnot
    obtain ⟨a, ha_mem, σ, hσ_mono, hσ_tendsto⟩ :=
      exists_subseq_limiting_values (y := y) (u := u) ht_mem
    have hclose : Tendsto (fun k ↦ dist (e (y (t (σ k)))) (e (x (nseq (σ k)) (φ (nseq (σ k)) (t (σ k)))))) atTop (𝓝 0) :=
      tendstoUniformlyOn_subseq_dist_zero (G := fun n t ↦ e (x n (φ n t))) (g := fun t ↦ e (y t))
        hFxy_u (hnseq_mono.comp hσ_mono) (fun k ↦ ht_mem (σ k))
    have he_y : Tendsto (fun k ↦ e (y (t (σ k)))) atTop (𝓝 (e a)) :=
      (he.continuous.tendsto a).comp hσ_tendsto
    have he_x : Tendsto (fun k ↦ e (x (nseq (σ k)) (φ (nseq (σ k)) (t (σ k))))) atTop (𝓝 (e a)) :=
      he_y.congr_dist hclose
    have hx_tendsto : Tendsto (fun k ↦ x (nseq (σ k)) (φ (nseq (σ k)) (t (σ k)))) atTop (𝓝 a) :=
      he.isInducing.tendsto_nhds_iff.mpr he_x
    have hdist_zero : Tendsto (fun k ↦ dist (y (t (σ k))) (x (nseq (σ k)) (φ (nseq (σ k)) (t (σ k))))) atTop (𝓝 0) := by
      simpa [dist_self] using hσ_tendsto.dist hx_tendsto
    have hev := hdist_zero.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
    obtain ⟨k, hk⟩ := hev.exists
    have hlt : dist (y (t (σ k))) (x (nseq (σ k)) (φ (nseq (σ k)) (t (σ k)))) < ε := by
      simpa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hk
    exact not_lt_of_ge (ht_dist (σ k)) hlt
  -- compare topologies
  have heq : (inferInstance : TopologicalSpace (CadlagMap ℝ≥0 A)) =
      TopologicalSpace.induced F (inferInstance : TopologicalSpace (CadlagMap ℝ≥0 B)) := by
    let t₁ : TopologicalSpace (CadlagMap ℝ≥0 A) := inferInstance
    let t₂ : TopologicalSpace (CadlagMap ℝ≥0 A) :=
      TopologicalSpace.induced F (inferInstance : TopologicalSpace (CadlagMap ℝ≥0 B))
    have ht₂_ind : @Topology.IsInducing (CadlagMap ℝ≥0 A) (CadlagMap ℝ≥0 B) t₂ _ F := ⟨rfl⟩
    have h12 : t₁ ≤ t₂ := by
      have hseq₁ : @SequentialSpace (CadlagMap ℝ≥0 A) t₁ := by
        let : TopologicalSpace (CadlagMap ℝ≥0 A) := t₁
        infer_instance
      have hcont : @Continuous (CadlagMap ℝ≥0 A) (CadlagMap ℝ≥0 A) t₁ t₂ id := by
        rw [@continuous_iff_seqContinuous (CadlagMap ℝ≥0 A) (CadlagMap ℝ≥0 A) t₁ t₂ hseq₁ id]
        intro x y hx
        have hFx : Tendsto (fun n ↦ F (x n)) atTop (𝓝 (F y)) := hfwd hx
        exact ht₂_ind.tendsto_nhds_iff.mpr hFx
      have hle := (continuous_iff_le_induced (t₁ := t₁) (t₂ := t₂) (f := id)).mp hcont
      simpa only [induced_id] using hle
    have h21 : t₂ ≤ t₁ := by
      have hseq₂ : @SequentialSpace (CadlagMap ℝ≥0 A) t₂ := by
        let : @FirstCountableTopology (CadlagMap ℝ≥0 A) t₂ :=
          TopologicalSpace.firstCountableTopology_induced (CadlagMap ℝ≥0 A) (CadlagMap ℝ≥0 B) F
        infer_instance
      have hcont : @Continuous (CadlagMap ℝ≥0 A) (CadlagMap ℝ≥0 A) t₂ t₁ id := by
        rw [@continuous_iff_seqContinuous (CadlagMap ℝ≥0 A) (CadlagMap ℝ≥0 A) t₂ t₁ hseq₂ id]
        intro x y hx
        have hFx : Tendsto (fun n ↦ F (x n)) atTop (𝓝 (F y)) := ht₂_ind.tendsto_nhds_iff.mp hx
        exact hbwd hFx
      have hle := (continuous_iff_le_induced (t₁ := t₂) (t₂ := t₁) (f := id)).mp hcont
      simpa only [induced_id] using hle
    exact le_antisymm h12 h21
  exact ⟨heq⟩

end Kallenberg.Internal.FunctionalConvergence.EmbeddingLimits

namespace Kallenberg.Internal.FunctionalConvergence

variable {S : Type u} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)]

/-- Check of the two definitions, for `A = S`: for random elements of `S`, convergence in
distribution in `S` and in `S ∪ {∞}` are the same. The limit is in `S`; otherwise only the
convergence in `S ∪ {∞}` makes sense. -/
theorem tendstoInDistribution_coe_onePoint_iff [MeasurableSpace S] [BorelSpace S] {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {Ω' : Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {m' : MeasurableSpace Ω'} {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ξ : ∀ i, Ω i → S} {η : Ω' → S} :
    TendstoInDistribution (fun i ω ↦ (ξ i ω : OnePoint S)) l (fun ω ↦ (η ω : OnePoint S)) P P' ↔ TendstoInDistribution ξ l η P P' := by
  have hmeas : MeasurableEmbedding ((↑) : S → OnePoint S) := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · exact hmeas.aemeasurable_comp_iff.mp (h.forall_aemeasurable i)
    · exact hmeas.aemeasurable_comp_iff.mp h.aemeasurable_limit
    · let : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
      let : MetricSpace (OnePoint S) := TopologicalSpace.metrizableSpaceMetric (OnePoint S)
      let μs : ι → ProbabilityMeasure S := fun i ↦ ⟨(P i).map (ξ i), inferInstance⟩
      let μ : ProbabilityMeasure S := ⟨P'.map η, inferInstance⟩
      have hlaw : Tendsto (fun i ↦ ProbabilityMeasure.map (μs i) ((↑) : S → OnePoint S))
          l (𝓝 (ProbabilityMeasure.map μ ((↑) : S → OnePoint S))) := by
        have hseq : ∀ i, ProbabilityMeasure.map (μs i) ((↑) : S → OnePoint S) =
            (⟨(P i).map (fun ω ↦ (ξ i ω : OnePoint S)), inferInstance⟩ : ProbabilityMeasure (OnePoint S)) := by
          intro i
          apply Subtype.ext
          change ((P i).map (ξ i)).map ((↑) : S → OnePoint S) =
            (P i).map (fun ω ↦ (ξ i ω : OnePoint S))
          rw [AEMeasurable.map_map_of_aemeasurable]
          · simp [Function.comp_def]
          · exact OnePoint.isOpenEmbedding_coe.continuous.measurable.aemeasurable
          · exact hmeas.aemeasurable_comp_iff.mp (h.forall_aemeasurable i)
        have hlim : ProbabilityMeasure.map μ ((↑) : S → OnePoint S) =
            (⟨P'.map (fun ω ↦ (η ω : OnePoint S)), inferInstance⟩ : ProbabilityMeasure (OnePoint S)) := by
          apply Subtype.ext
          change (P'.map η).map ((↑) : S → OnePoint S) =
            P'.map (fun ω ↦ (η ω : OnePoint S))
          rw [AEMeasurable.map_map_of_aemeasurable]
          · simp [Function.comp_def]
          · exact OnePoint.isOpenEmbedding_coe.continuous.measurable.aemeasurable
          · exact hmeas.aemeasurable_comp_iff.mp h.aemeasurable_limit
        rw [show (fun i ↦ ProbabilityMeasure.map (μs i) ((↑) : S → OnePoint S)) =
            (fun i ↦ (⟨(P i).map (fun ω ↦ (ξ i ω : OnePoint S)), inferInstance⟩ : ProbabilityMeasure (OnePoint S))) from funext hseq, hlim]
        exact h.tendsto
      exact EmbeddingLimits.tendsto_of_tendsto_map_of_isInducing OnePoint.isOpenEmbedding_coe.toIsEmbedding.toIsInducing hlaw
  · intro h
    simpa only [Function.comp_def] using h.continuous_comp OnePoint.isOpenEmbedding_coe.continuous

end Kallenberg.Internal.FunctionalConvergence
