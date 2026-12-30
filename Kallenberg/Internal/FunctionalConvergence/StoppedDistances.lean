/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsProcessLimits
public import Kallenberg.FunctionalConvergence.OptionalTimeCriteria
import Mathlib.Topology.Algebra.Module.Cardinality

/-! # Auxiliary results: Aldous bounds uniform in the starting law

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.FellerProcessLimits`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence.StoppedDistances

/-- In a compact metric space, if the conditional means of finitely many distances, to the centres
`y ∈ t` of a finite `η`-net, move by at most `η`, then the conditional mean of the distance between
the two variables is at most `3 η`. -/
private theorem condExp_dist_le {E Ω : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E]
    [BorelSpace E] {m m₀ : MeasurableSpace Ω} (hle : m ≤ m₀) {P : Measure Ω} [IsProbabilityMeasure P] {U V : Ω → E}
    (hU : Measurable[m] U) (hV : Measurable V) {η : ℝ} {t : Set E} (ht : t.Finite) (hcov : ∀ x : E, ∃ y ∈ t, dist x y < η)
    (h : ∀ y ∈ t, ∀ᵐ ω ∂P, |(P[fun w ↦ dist (V w) y | m]) ω - dist (U ω) y| ≤ η) :
    ∀ᵐ ω ∂P, (P[fun w ↦ dist (V w) (U w) | m]) ω ≤ 3 * η := by
  have hU' : Measurable U := hU.mono hle le_rfl
  have hint : ∀ {f : Ω → ℝ}, Measurable f → (∀ ω, 0 ≤ f ω) → (∀ ω, f ω ≤ Metric.diam (Set.univ : Set E)) → Integrable f P := by
    intro f hf h0 h1
    refine Integrable.of_bound hf.aestronglyMeasurable (Metric.diam (Set.univ : Set E)) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (h0 ω)]
    exact h1 ω
  have hdiam : ∀ x y : E, dist x y ≤ Metric.diam (Set.univ : Set E) := fun x y ↦
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ x) (Set.mem_univ y)
  have hVU : Integrable (fun w ↦ dist (V w) (U w)) P := hint (hV.dist hU') (fun _ ↦ dist_nonneg) fun _ ↦ hdiam _ _
  have key : ∀ y ∈ t, ∀ᵐ ω ∂P, (P[fun w ↦ dist (V w) (U w) | m]) ω ≤ 2 * dist (U ω) y + η := by
    intro y hy
    have hVy : Integrable (fun w ↦ dist (V w) y) P := hint (hV.dist measurable_const) (fun _ ↦ dist_nonneg) fun _ ↦ hdiam _ _
    have hUy : Integrable (fun w ↦ dist (U w) y) P := hint (hU'.dist measurable_const) (fun _ ↦ dist_nonneg) fun _ ↦ hdiam _ _
    have hUm : StronglyMeasurable[m] fun w ↦ dist (U w) y :=
      ((continuous_id.dist continuous_const).measurable.comp hU).stronglyMeasurable
    have h1 : P[fun w ↦ dist (V w) (U w) | m] ≤ᵐ[P] P[(fun w ↦ dist (V w) y) + fun w ↦ dist (U w) y | m] :=
      condExp_mono hVU (hVy.add hUy) (.of_forall fun w ↦ dist_triangle_right _ _ _)
    have h2 := condExp_add hVy hUy m
    have h3 : P[fun w ↦ dist (U w) y | m] = fun w ↦ dist (U w) y := condExp_of_stronglyMeasurable hle hUm hUy
    filter_upwards [h1, h2, h y hy] with ω h1 h2 h4
    rw [h2, Pi.add_apply, h3] at h1
    linarith [(abs_le.1 h4).2]
  filter_upwards [(ae_ball_iff ht.countable).2 key] with ω hω
  obtain ⟨y, hy, hd⟩ := hcov (U ω)
  linarith [hω y hy]

/-- A bound on the conditional mean distances at all fixed times gives the same bound on the mean
distance at a random time with finitely many values. The bound does not depend on the number of
values. The distance at the random time is integrable. -/
private theorem integral_dist_le {E Ω : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E]
    [BorelSpace E] {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → CadlagMap ℝ≥0 E}
    (hX : ∀ t, Measurable fun ω ↦ X ω t) {F : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0} (hτ : ∀ s, MeasurableSet[F s] {ω | τ ω = s})
    (hfin : (Set.range τ).Finite) {d : ℝ≥0} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s, ∀ᵐ ω ∂P, (P[fun w ↦ dist (X w (s + d)) (X w s) | F s]) ω ≤ c) :
    Integrable (fun ω ↦ dist (X ω (τ ω + d)) (X ω (τ ω))) P ∧ ∫ ω, dist (X ω (τ ω + d)) (X ω (τ ω)) ∂P ≤ c := by
  classical
  let D : ℝ≥0 → Ω → ℝ := fun s ω ↦ dist (X ω (s + d)) (X ω s)
  let A : ℝ≥0 → Set Ω := fun s ↦ {ω | τ ω = s}
  have hA : ∀ s, MeasurableSet (A s) := fun s ↦ F.le s _ (hτ s)
  have hD : ∀ s, Integrable (D s) P := by
    intro s
    refine Integrable.of_bound ((hX (s + d)).dist (hX s)).aestronglyMeasurable (Metric.diam (Set.univ : Set E))
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg dist_nonneg]
    exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  have hsum : (fun ω ↦ dist (X ω (τ ω + d)) (X ω (τ ω))) = fun ω ↦ ∑ s ∈ hfin.toFinset, (A s).indicator (D s) ω := by
    funext ω
    rw [Finset.sum_eq_single (τ ω)]
    · have hω : ω ∈ A (τ ω) := rfl
      exact (Set.indicator_of_mem hω (D (τ ω))).symm
    · intro s _ hs
      have hω : ω ∉ A s := fun hω : τ ω = s ↦ hs hω.symm
      exact Set.indicator_of_notMem hω (D s)
    · intro hn
      exact absurd (hfin.mem_toFinset.2 (Set.mem_range_self ω)) hn
  have hI : ∀ s ∈ hfin.toFinset, Integrable ((A s).indicator (D s)) P := fun s _ ↦ (hD s).indicator (hA s)
  rw [hsum]
  refine ⟨integrable_finsetSum _ hI, ?_⟩
  rw [integral_finsetSum _ hI]
  have hb : ∀ s ∈ hfin.toFinset, ∫ ω, (A s).indicator (D s) ω ∂P ≤ P.real (A s) * c := by
    intro s _
    rw [integral_indicator (hA s), ← setIntegral_condExp (F.le s) (hD s) (hτ s)]
    calc ∫ ω in A s, (P[D s | F s]) ω ∂P ≤ ∫ _ in A s, c ∂P :=
          setIntegral_mono_ae integrable_condExp.integrableOn (integrable_const c).integrableOn (h s)
      _ = P.real (A s) * c := by rw [setIntegral_const, smul_eq_mul]
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.sum_mul]
  have hone : ∑ s ∈ hfin.toFinset, P.real (A s) ≤ 1 := by
    have hdisj : Set.PairwiseDisjoint (↑hfin.toFinset : Set ℝ≥0) A := fun s _ s' _ hss ↦
      Set.disjoint_left.2 fun ω (h1 : τ ω = s) (h2 : τ ω = s') ↦ hss (h1.symm.trans h2)
    rw [← measureReal_biUnion_finset hdisj fun s _ ↦ hA s]
    exact measureReal_le_one
  exact mul_le_of_le_one_left hc hone

/-- Let `X n` be càdlàg processes in a compact metric space `E`, adapted to filtrations `F n`.
Suppose that for every continuous `g`, the conditional means of `g (X n (s + d n))` given `F n s`
are close to `g (X n s)`, uniformly in `s`, if `d n → 0`. Then the processes satisfy the condition
of Aldous, for the times with finitely many values which are optional for the induced filtrations.
No condition is put on the laws of the variables `X n 0`. -/
theorem aldous {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → CadlagMap ℝ≥0 E} {F : ∀ n, Filtration ℝ≥0 (m n)} (hm : ∀ n, Measurable (X n))
    (ha : ∀ n, Adapted (F n) fun t ω ↦ X n ω t)
    (h : ∀ g : C(E, ℝ), ∀ ε : ℝ, 0 < ε → ∀ d : ℕ → ℝ≥0, Tendsto d atTop (𝓝 0) → ∀ᶠ n in atTop, ∀ s, ∀ᵐ ω ∂P n,
      |(P n)[fun w ↦ g (X n w (s + d n)) | F n s] ω - g (X n ω s)| ≤ ε) :
    AldousCondition X P fun n ↦
      {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hm n)) (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite} := by
  intro τ hτ _ d _ hd ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · have hempty : ∀ n, {ω | ⊤ ≤ edist (X n ω (τ n ω)) (X n ω (τ n ω + d n))} = ∅ := fun n ↦
      Set.eq_empty_of_forall_notMem fun ω hω ↦ edist_ne_top _ _ (top_le_iff.1 hω)
    simp only [hempty, measure_empty]
    exact tendsto_const_nhds
  have hr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
  have hreal : Tendsto (fun n ↦ (P n).real {ω | ε ≤ edist (X n ω (τ n ω)) (X n ω (τ n ω + d n))}) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
    let η : ℝ := ε.toReal * δ / 6
    have hη : 0 < η := by positivity
    obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ : IsCompact (Set.univ : Set E)) hη
    have hcov' : ∀ x : E, ∃ y ∈ t, dist x y < η := fun x ↦ by
      simpa only [Set.mem_iUnion, Metric.mem_ball, exists_prop] using hcov (Set.mem_univ x)
    have hall := (eventually_all_finite ht).2 fun y _ ↦
      h ⟨fun x ↦ dist x y, continuous_id.dist continuous_const⟩ η hη d hd
    filter_upwards [hall] with n hn
    have hX : ∀ s, Measurable fun ω ↦ X n ω s := fun s ↦ (ha n s).mono ((F n).le s) le_rfl
    have hτs : ∀ s, MeasurableSet[F n s] {ω | τ n ω = s} := by
      intro s
      have h1 := (hτ n).1.measurableSet_eq s
      have h2 := (adapted_inducedFiltration_and_le (hm n)).2 (F n) (ha n) s _ h1
      simpa only [WithTop.coe_inj] using h2
    obtain ⟨hint, hle⟩ := integral_dist_le (P := P n) (d := d n) (c := 3 * η) hX hτs (hτ n).2 (by positivity) fun s ↦
      condExp_dist_le (U := fun ω ↦ X n ω s) (V := fun ω ↦ X n ω (s + d n)) ((F n).le s) (ha n s) (hX (s + d n)) ht hcov'
        fun y hy ↦ hn y hy s
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ dist_nonneg) hint ε.toReal
    have hset : {ω | ε ≤ edist (X n ω (τ n ω)) (X n ω (τ n ω + d n))} =
        {ω | ε.toReal ≤ dist (X n ω (τ n ω + d n)) (X n ω (τ n ω))} := by
      ext ω
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, edist_comm, edist_dist, ENNReal.le_ofReal_iff_toReal_le hεt dist_nonneg]
    rw [hset, Real.dist_0_eq_abs, abs_of_nonneg measureReal_nonneg]
    have h6 : ε.toReal * (P n).real {ω | ε.toReal ≤ dist (X n ω (τ n ω + d n)) (X n ω (τ n ω))} ≤ ε.toReal * (δ / 2) := by
      refine (hmarkov.trans hle).trans (le_of_eq ?_)
      simp only [η]
      ring
    linarith [le_of_mul_le_mul_left h6 hr]
  have h0 := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_zero] at h0
  exact h0.congr fun n ↦ ofReal_measureReal (measure_ne_top _ _)

/-- In `ℝ≥0`, the complement of a countable set is dense. -/
private theorem dense_compl_of_countable {C : Set ℝ≥0} (hC : C.Countable) : Dense Cᶜ := by
  refine dense_of_exists_between fun a b hab ↦ ?_
  obtain ⟨x, hx, hxC⟩ := ((hC.image ((↑) : ℝ≥0 → ℝ)).dense_compl ℝ).exists_mem_open isOpen_Ioo
    (Set.nonempty_Ioo.2 (NNReal.coe_lt_coe.2 hab))
  have hx0 : 0 ≤ x := a.2.trans hxC.1.le
  exact ⟨⟨x, hx0⟩, fun hc ↦ hx ⟨_, hc, rfl⟩, NNReal.coe_lt_coe.1 hxC.1, NNReal.coe_lt_coe.1 hxC.2⟩

/-- Let `X n` and `Z` be càdlàg processes in a compact metric space. If all the finite-dimensional
distributions of `X n` converge to those of `Z`, and if the `X n` satisfy the condition of Aldous
for the optional times with finitely many values, then `X n → Z` in distribution for the Skorohod
topology. -/
theorem tendstoInDistribution_of_aldousCondition {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : ∀ n, Ω n → CadlagMap ℝ≥0 E} {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → CadlagMap ℝ≥0 E} (hm : ∀ n, Measurable (X n)) (hz : Measurable Z)
    (hf : TendstoInFiniteDimDistribution (fun n t w ↦ X n w t) atTop (fun t w ↦ Z w t) Set.univ P P')
    (ha : AldousCondition X P fun n ↦
      {τ | IsStoppingTime (CadlagMap.inducedFiltration (X n) (hm n)) (fun ω ↦ (τ ω : WithTop ℝ≥0)) ∧ (Set.range τ).Finite}) :
    TendstoInDistribution X atTop Z P P' :=
  (tendstoInDistribution_cadlagMap_iff
    (dense_compl_of_countable (countable_setOf_not_ae_continuousAt (P := P') hz.aemeasurable))
    (fun _ ht ↦ not_not.1 ht) (fun n ↦ (hm n).aemeasurable) hz.aemeasurable).2
    ⟨fun k t _ ↦ hf k t fun _ ↦ Set.mem_univ _,
      fun _ ht ↦ tendsto_limsup_lintegral_modifiedModulus_of_aldousCondition hm ha ht⟩

end Kallenberg.Internal.FunctionalConvergence.StoppedDistances
