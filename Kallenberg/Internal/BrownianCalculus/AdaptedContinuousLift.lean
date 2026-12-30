/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Mathlib.Logic.Encodable.Pi
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Order.Disjointed
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.SeparatedMap

/-! # Auxiliary results: the continuous lift of an adapted process can be chosen adapted

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.PlanarMaps`. -/

namespace Kallenberg.Internal.BrownianCalculus

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology unitInterval

universe u

private noncomputable def localChart {R : Type*} [TopologicalSpace R] {π : R → ℂ}
    (hπ : IsLocalHomeomorph π) (r : R) : OpenPartialHomeomorph R ℂ :=
  (hπ r).choose

private lemma mem_localChart_source {R : Type*} [TopologicalSpace R] {π : R → ℂ}
    (hπ : IsLocalHomeomorph π) (r : R) : r ∈ (localChart hπ r).source :=
  (hπ r).choose_spec.1

private lemma localChart_apply {R : Type*} [TopologicalSpace R] {π : R → ℂ}
    (hπ : IsLocalHomeomorph π) (r x : R) : localChart hπ r x = π x := by
  exact congrFun (hπ r).choose_spec.2.symm x

private noncomputable def chartCenters {R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) : Set R :=
  (TopologicalSpace.countable_cover_nhds fun r ↦
    (localChart hπ r).open_source.mem_nhds (mem_localChart_source hπ r)).choose

private lemma chartCenters_countable {R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) : (chartCenters hπ).Countable :=
  (TopologicalSpace.countable_cover_nhds fun r ↦
    (localChart hπ r).open_source.mem_nhds (mem_localChart_source hπ r)).choose_spec.1

private lemma chartCenters_cover {R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) :
    ⋃ r ∈ chartCenters hπ, (localChart hπ r).source = Set.univ :=
  (TopologicalSpace.countable_cover_nhds fun r ↦
    (localChart hπ r).open_source.mem_nhds (mem_localChart_source hπ r)).choose_spec.2

private def ChartIndex {R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) :=
  chartCenters hπ

local instance countableChartIndex {R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) : Countable (ChartIndex hπ) :=
  (chartCenters_countable hπ).to_subtype

private structure BallIndex {R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) where
  chart : ChartIndex hπ
  center : ℕ
  radius : ℚ
  closedBall_subset : Metric.closedBall (TopologicalSpace.denseSeq ℂ center) (radius : ℝ) ⊆
    (localChart hπ chart.1).target

local instance countableBallIndex {R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) : Countable (BallIndex hπ) := by
  apply Function.Injective.countable (f := fun b : BallIndex hπ ↦ (b.chart, b.center, b.radius))
  rintro ⟨i, n, r, hi⟩ ⟨j, m, s, hj⟩ h
  cases h
  rfl

private noncomputable def chartSection {R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) (i : ChartIndex hπ) (r₀ : R) : ℂ → R := by
  classical
  exact (localChart hπ i.1).target.piecewise (localChart hπ i.1).symm (fun _ ↦ r₀)

private lemma chartSection_measurable {R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    [MeasurableSpace R] [BorelSpace R] {π : R → ℂ} (hπ : IsLocalHomeomorph π)
    (i : ChartIndex hπ) (r₀ : R) : Measurable (chartSection hπ i r₀) := by
  classical
  unfold chartSection
  exact (localChart hπ i.1).continuousOn_symm.measurable_piecewise continuousOn_const
    (localChart hπ i.1).open_target.measurableSet

private lemma chartSection_of_mem {R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) (i : ChartIndex hπ) (r₀ : R) {z : ℂ}
    (hz : z ∈ (localChart hπ i.1).target) : chartSection hπ i r₀ z = (localChart hπ i.1).symm z := by
  classical
  unfold chartSection
  exact Set.piecewise_eq_of_mem _ _ _ hz

private lemma chartSection_mem_source {R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) (i : ChartIndex hπ) (r₀ : R) {z : ℂ}
    (hz : z ∈ (localChart hπ i.1).target) : chartSection hπ i r₀ z ∈ (localChart hπ i.1).source := by
  rw [chartSection_of_mem hπ i r₀ hz]
  exact (localChart hπ i.1).map_target hz

private lemma chartSection_projection {R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) (i : ChartIndex hπ) (r₀ : R) {z : ℂ}
    (hz : z ∈ (localChart hπ i.1).target) : π (chartSection hπ i r₀ z) = z := by
  rw [chartSection_of_mem hπ i r₀ hz,
    ← localChart_apply hπ i.1 ((localChart hπ i.1).symm z)]
  exact (localChart hπ i.1).right_inv hz

private lemma chartSection_projection_eq {R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) (i : ChartIndex hπ) (r₀ : R) {x : R}
    (hx : x ∈ (localChart hπ i.1).source) : chartSection hπ i r₀ (π x) = x := by
  have htarget : π x ∈ (localChart hπ i.1).target := by
    rw [← localChart_apply hπ i.1 x]
    exact (localChart hπ i.1).map_source hx
  rw [chartSection_of_mem hπ i r₀ htarget, ← localChart_apply hπ i.1 x]
  exact (localChart hπ i.1).left_inv hx

private lemma real_Icc_subset_closure_rat {a b : ℝ} (hab : a < b) :
    Set.Icc a b ⊆ closure ((fun q : ℚ ↦ (q : ℝ)) '' (fun q : ℚ ↦ (q : ℝ)) ⁻¹' Set.Ioo a b) := by
  have hI : Set.Ioo a b ⊆ closure ((fun q : ℚ ↦ (q : ℝ)) ''
      (fun q : ℚ ↦ (q : ℝ)) ⁻¹' Set.Ioo a b) :=
    Rat.denseRange_cast.subset_closure_image_preimage_of_isOpen isOpen_Ioo
  rw [← closure_Ioo hab.ne]
  exact closure_minimal hI isClosed_closure

private lemma mapsTo_closed_of_rat {f : ℝ → ℂ} {K : Set ℂ} {a b : ℝ}
    (hf : Continuous f) (hK : IsClosed K) (hab : a < b)
    (h : ∀ q : ℚ, (q : ℝ) ∈ Set.Icc a b → f q ∈ K) : Set.MapsTo f (Set.Icc a b) K := by
  let S : Set ℝ := (fun q : ℚ ↦ (q : ℝ)) '' (fun q : ℚ ↦ (q : ℝ)) ⁻¹' Set.Ioo a b
  have hS : Set.MapsTo f S K := by
    rintro _ ⟨q, hq, rfl⟩
    exact h q (Set.Ioo_subset_Icc_self hq)
  exact fun _ hx ↦ hS.closure_left hf hK (real_Icc_subset_closure_rat hab hx)

private lemma exists_ballIndex {R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) (i : ChartIndex hπ) {z : ℂ}
    (hz : z ∈ (localChart hπ i.1).target) :
    ∃ b : BallIndex hπ, b.chart = i ∧ z ∈ Metric.ball (TopologicalSpace.denseSeq ℂ b.center)
      (b.radius : ℝ) := by
  rcases Metric.nhds_basis_closedBall.mem_iff.1 ((localChart hπ i.1).open_target.mem_nhds hz) with
    ⟨ε, hε, hεsub⟩
  rcases Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq ℂ) z (ε / 4) (by linarith) with
    ⟨n, hn⟩
  obtain ⟨q, hq, hqε⟩ := exists_rat_btwn (show dist z (TopologicalSpace.denseSeq ℂ n) <
    ε - dist z (TopologicalSpace.denseSeq ℂ n) by linarith)
  let b : BallIndex hπ :=
    { chart := i
      center := n
      radius := q
      closedBall_subset := by
        intro w hw
        apply hεsub
        rw [Metric.mem_closedBall] at hw ⊢
        calc
          dist w z ≤ dist w (TopologicalSpace.denseSeq ℂ n) + dist (TopologicalSpace.denseSeq ℂ n) z :=
            dist_triangle _ _ _
          _ ≤ (q : ℝ) + dist (TopologicalSpace.denseSeq ℂ n) z := add_le_add hw (le_refl _)
          _ = (q : ℝ) + dist z (TopologicalSpace.denseSeq ℂ n) := by
            rw [dist_comm (TopologicalSpace.denseSeq ℂ n) z]
          _ ≤ ε := by linarith }
  exact ⟨b, rfl, Metric.mem_ball.2 hq⟩

private def chainCell {R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) (b : BallIndex hπ) : Set R :=
  (localChart hπ b.chart.1).source ∩ π ⁻¹'
    Metric.ball (TopologicalSpace.denseSeq ℂ b.center) (b.radius : ℝ)

private lemma isOpen_chainCell {R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) (b : BallIndex hπ) : IsOpen (chainCell hπ b) :=
  (localChart hπ b.chart.1).open_source.inter (Metric.isOpen_ball.preimage hπ.continuous)

private lemma exists_mem_chainCell {R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) (r : R) : ∃ b : BallIndex hπ, r ∈ chainCell hπ b := by
  have hr : r ∈ ⋃ i ∈ chartCenters hπ, (localChart hπ i).source := by
    rw [chartCenters_cover hπ]
    exact Set.mem_univ r
  rcases Set.mem_iUnion₂.1 hr with ⟨i, hi, hri⟩
  let ci : ChartIndex hπ := ⟨i, hi⟩
  obtain ⟨b, hb, hz⟩ := exists_ballIndex hπ ci ((localChart hπ i).map_source hri)
  refine ⟨b, ?_, ?_⟩
  · simpa [hb, ci] using hri
  · change π r ∈ Metric.ball (TopologicalSpace.denseSeq ℂ b.center) (b.radius : ℝ)
    simpa only [hb, ci, localChart_apply] using hz

private def ChainWord {R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) :=
  Σ n : ℕ, Fin (n + 1) → BallIndex hπ

local instance countableChainWord {R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) : Countable (ChainWord hπ) := by
  let _ := Encodable.ofCountable (BallIndex hπ)
  change Countable (Σ n : ℕ, Fin (n + 1) → BallIndex hπ)
  infer_instance

private def scaledTime (t : ℝ≥0) (s : ℝ) : ℝ≥0 :=
  t * s.toNNReal

private lemma continuous_scaledTime (t : ℝ≥0) : Continuous (scaledTime t) := by
  exact continuous_const.mul continuous_real_toNNReal

private def chainEvent {Ω R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) (r₀ : R) (x₀ : Ω → R) (Z : ℝ≥0 → Ω → ℂ)
    (t : ℝ≥0) (w : ChainWord hπ) : Set Ω :=
  {ω | x₀ ω ∈ (localChart hπ (w.2 0).chart.1).source} ∩
    {ω | Z 0 ω = π (x₀ ω)} ∩
      (⋂ k : Fin (w.1 + 1), ⋂ q : ℚ, ⋂ (_ : (q : ℝ) ∈
        Set.Icc ((k : ℝ) / (w.1 + 1)) (((k : ℝ) + 1) / (w.1 + 1))),
        {ω | Z (scaledTime t q) ω ∈ Metric.closedBall (TopologicalSpace.denseSeq ℂ (w.2 k).center)
          ((w.2 k).radius : ℝ)}) ∩
      (⋂ k : Fin w.1, {ω | chartSection hπ (w.2 k.castSucc).chart r₀
        (Z (scaledTime t (((k : ℝ) + 1) / (w.1 + 1))) ω) ∈
          (localChart hπ (w.2 k.succ).chart.1).source})

private lemma exists_mem_chainEvent {Ω R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) (r₀ : R) {x₀ : Ω → R} {Z : ℝ≥0 → Ω → ℂ}
    {y : ℝ≥0 → R} (hy : Continuous y) {ω : Ω} (hy₀ : y 0 = x₀ ω)
    (hyZ : ∀ u, π (y u) = Z u ω) (t : ℝ≥0) :
    ∃ w : ChainWord hπ, ω ∈ chainEvent hπ r₀ x₀ Z t w := by
  classical
  let v : ℝ → R := fun s ↦ y (scaledTime t s)
  have hv : Continuous v := hy.comp (continuous_scaledTime t)
  let c : BallIndex hπ → Set ℝ := fun b ↦ v ⁻¹' chainCell hπ b
  have hc : ∀ b, IsOpen (c b) := fun b ↦ (isOpen_chainCell hπ b).preimage hv
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ ⋃ b, c b := by
    intro s hs
    obtain ⟨b, hb⟩ := exists_mem_chainCell hπ (v s)
    exact Set.mem_iUnion.2 ⟨b, hb⟩
  obtain ⟨δ, hδ, hδcover⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hc hcover
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hleft (k : Fin (n + 1)) : (k : ℝ) / (n + 1) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · apply (div_le_one (by positivity)).2
      exact_mod_cast Nat.le_of_lt k.isLt
  choose b hb using fun k : Fin (n + 1) ↦ hδcover ((k : ℝ) / (n + 1)) (hleft k)
  have hmem (k : Fin (n + 1)) {s : ℝ}
      (hs : s ∈ Set.Icc ((k : ℝ) / (n + 1)) (((k : ℝ) + 1) / (n + 1))) :
      v s ∈ chainCell hπ (b k) := by
    rw [add_div] at hs
    apply hb k
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2, hn]
  let w : ChainWord hπ := ⟨n, b⟩
  refine ⟨w, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · have h := (hmem (0 : Fin (n + 1)) (s := 0) ⟨by simp, by positivity⟩).1
    simpa [w, v, scaledTime, hy₀] using h
  · calc
      Z 0 ω = π (y 0) := (hyZ 0).symm
      _ = π (x₀ ω) := congrArg π hy₀
  · refine Set.mem_iInter.2 fun k ↦ Set.mem_iInter.2 fun q ↦ Set.mem_iInter.2 fun hq ↦ ?_
    have h := (hmem k hq).2
    change π (y (scaledTime t q)) ∈ Metric.ball _ _ at h
    rw [hyZ] at h
    exact Metric.ball_subset_closedBall h
  · refine Set.mem_iInter.2 fun k ↦ ?_
    let a : ℝ := ((k : ℝ) + 1) / (n + 1)
    have hna : 0 ≤ 1 / (n + 1 : ℝ) := by positivity
    have h₁ : v a ∈ chainCell hπ (b k.castSucc) := by
      apply hmem
      constructor
      · simp only [Fin.val_castSucc]
        dsimp [a]
        rw [add_div]
        linarith
      · simp [a, Fin.val_castSucc]
    have h₂ : v a ∈ chainCell hπ (b k.succ) := by
      apply hmem
      constructor
      · simp [a, Fin.val_succ]
      · simp only [Fin.val_succ]
        dsimp [a]
        norm_num only [Nat.cast_add, Nat.cast_one]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have hsection := chartSection_projection_eq hπ (b k.castSucc).chart r₀ h₁.1
    change chartSection hπ (b k.castSucc).chart r₀ (π (y (scaledTime t a))) = y (scaledTime t a)
      at hsection
    rw [hyZ] at hsection
    change chartSection hπ (w.2 k.castSucc).chart r₀ (Z (scaledTime t a) ω) ∈
      (localChart hπ (w.2 k.succ).chart.1).source
    rw [hsection]
    exact h₂.1

private noncomputable def chainValue {Ω R : Type*} [TopologicalSpace R] [SecondCountableTopology R]
    {π : R → ℂ} (hπ : IsLocalHomeomorph π) (r₀ : R) (Z : ℝ≥0 → Ω → ℂ)
    (t : ℝ≥0) (w : ChainWord hπ) (ω : Ω) : R :=
  chartSection hπ (w.2 (Fin.last w.1)).chart r₀ (Z t ω)

private lemma eq_chainValue_of_mem_chainEvent {Ω R : Type*} [TopologicalSpace R]
    [TopologicalSpace.MetrizableSpace R] [SecondCountableTopology R] {π : R → ℂ}
    (hπ : IsLocalHomeomorph π) (r₀ : R) {x₀ : Ω → R} {Z : ℝ≥0 → Ω → ℂ}
    {y : ℝ≥0 → R} (hy : Continuous y) {ω : Ω} (hy₀ : y 0 = x₀ ω)
    (hyZ : ∀ u, π (y u) = Z u ω) {t : ℝ≥0} {w : ChainWord hπ}
    (hω : ω ∈ chainEvent hπ r₀ x₀ Z t w) : y t = chainValue hπ r₀ Z t w ω := by
  classical
  have hZcNN : Continuous (fun u : ℝ≥0 ↦ Z u ω) := by
    apply Continuous.congr (hπ.continuous.comp hy)
    intro u
    exact hyZ u
  have hZc : Continuous (fun s : ℝ ↦ Z (scaledTime t s) ω) :=
    hZcNN.comp (continuous_scaledTime t)
  have hyc : Continuous (fun s : ℝ ↦ y (scaledTime t s)) := hy.comp (continuous_scaledTime t)
  have interval_eq (k : Fin (w.1 + 1))
      (hstart : y (scaledTime t ((k : ℝ) / (w.1 + 1))) =
        chartSection hπ (w.2 k).chart r₀ (Z (scaledTime t ((k : ℝ) / (w.1 + 1))) ω)) :
      Set.EqOn (fun s : ℝ ↦ y (scaledTime t s))
        (fun s : ℝ ↦ chartSection hπ (w.2 k).chart r₀ (Z (scaledTime t s) ω))
        (Set.Icc ((k : ℝ) / (w.1 + 1)) (((k : ℝ) + 1) / (w.1 + 1))) := by
    have hab : (k : ℝ) / (w.1 + 1) < ((k : ℝ) + 1) / (w.1 + 1) := by
      rw [add_div]
      have : 0 < (1 : ℝ) / (w.1 + 1) := by positivity
      linarith
    have hK : Set.MapsTo (fun s : ℝ ↦ Z (scaledTime t s) ω)
        (Set.Icc ((k : ℝ) / (w.1 + 1)) (((k : ℝ) + 1) / (w.1 + 1)))
        (Metric.closedBall (TopologicalSpace.denseSeq ℂ (w.2 k).center) ((w.2 k).radius : ℝ)) := by
      apply mapsTo_closed_of_rat hZc Metric.isClosed_closedBall hab
      intro q hq
      exact Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 hω.1.2 k) q) hq
    have hseccont : ContinuousOn
        (fun s : ℝ ↦ chartSection hπ (w.2 k).chart r₀ (Z (scaledTime t s) ω))
        (Set.Icc ((k : ℝ) / (w.1 + 1)) (((k : ℝ) + 1) / (w.1 + 1))) := by
      apply ContinuousOn.congr ((localChart hπ (w.2 k).chart.1).continuousOn_symm.comp
        hZc.continuousOn fun _ hs ↦ (w.2 k).closedBall_subset (hK hs))
      intro s hs
      exact chartSection_of_mem hπ (w.2 k).chart r₀ ((w.2 k).closedBall_subset (hK hs))
    have hproj : Set.EqOn
        (π ∘ fun s : ℝ ↦ y (scaledTime t s))
        (π ∘ fun s : ℝ ↦ chartSection hπ (w.2 k).chart r₀ (Z (scaledTime t s) ω))
        (Set.Icc ((k : ℝ) / (w.1 + 1)) (((k : ℝ) + 1) / (w.1 + 1))) := by
      intro s hs
      change π (y (scaledTime t s)) = π (chartSection hπ (w.2 k).chart r₀ (Z (scaledTime t s) ω))
      rw [hyZ, chartSection_projection hπ (w.2 k).chart r₀ ((w.2 k).closedBall_subset (hK hs))]
    exact (T2Space.isSeparatedMap π).eqOn_of_comp_eqOn hπ.isLocallyInjective isPreconnected_Icc
      hyc.continuousOn hseccont hproj (Set.left_mem_Icc.2 hab.le) hstart
  have hleft : ∀ k : Fin (w.1 + 1),
      y (scaledTime t ((k : ℝ) / (w.1 + 1))) =
        chartSection hπ (w.2 k).chart r₀ (Z (scaledTime t ((k : ℝ) / (w.1 + 1))) ω) := by
    intro k
    induction k using Fin.induction with
    | zero =>
        apply interval_eq 0
        · simp only [Fin.val_zero, Nat.cast_zero, zero_div, scaledTime, Real.toNNReal_zero, mul_zero]
          rw [hy₀, hω.1.1.2]
          exact (chartSection_projection_eq hπ (w.2 0).chart r₀ hω.1.1.1).symm
        · exact Set.left_mem_Icc.2 (by
            rw [add_div]
            have : 0 ≤ (1 : ℝ) / (w.1 + 1) := by positivity
            linarith)
    | succ k ih =>
        apply interval_eq k.succ
        · have ihstart : y (scaledTime t ((k : ℝ) / (w.1 + 1))) =
              chartSection hπ (w.2 k.castSucc).chart r₀
                (Z (scaledTime t ((k : ℝ) / (w.1 + 1))) ω) := by
            simpa only [Fin.val_castSucc] using ih
          have ih' := interval_eq k.castSucc ihstart (Set.right_mem_Icc.2 (by
            rw [add_div]
            have : 0 ≤ (1 : ℝ) / (w.1 + 1) := by positivity
            linarith))
          simp only [Fin.val_castSucc] at ih'
          have hsource : y (scaledTime t (((k : ℝ) + 1) / (w.1 + 1))) ∈
              (localChart hπ (w.2 k.succ).chart.1).source := by
            have hg := Set.mem_iInter.1 hω.2 k
            change chartSection hπ (w.2 k.castSucc).chart r₀
              (Z (scaledTime t (((k : ℝ) + 1) / (w.1 + 1))) ω) ∈
                (localChart hπ (w.2 k.succ).chart.1).source at hg
            rw [← ih'] at hg
            exact hg
          simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
          calc
            y (scaledTime t (((k : ℝ) + 1) / (w.1 + 1))) =
                chartSection hπ (w.2 k.succ).chart r₀
                  (π (y (scaledTime t (((k : ℝ) + 1) / (w.1 + 1))))) :=
              (chartSection_projection_eq hπ (w.2 k.succ).chart r₀ hsource).symm
            _ = chartSection hπ (w.2 k.succ).chart r₀
                (Z (scaledTime t (((k : ℝ) + 1) / (w.1 + 1))) ω) := by rw [hyZ]
        · exact Set.left_mem_Icc.2 (by
            rw [add_div]
            have : 0 ≤ (1 : ℝ) / (w.1 + 1) := by positivity
            linarith)
  have hfinal := interval_eq (Fin.last w.1) (hleft (Fin.last w.1))
  have hone : (1 : ℝ) ∈ Set.Icc ((Fin.last w.1 : ℝ) / (w.1 + 1))
      (((Fin.last w.1 : ℝ) + 1) / (w.1 + 1)) := by
    constructor
    · apply (div_le_one (by positivity)).2
      exact_mod_cast Nat.le_succ w.1
    · simp only [Fin.val_last]
      rw [div_self (by positivity)]
  simpa [chainValue, scaledTime] using hfinal hone

private lemma scaledTime_le_self_of_real {t : ℝ≥0} {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : scaledTime t s ≤ t := by
  have hs1' : s.toNNReal ≤ 1 := by
    apply NNReal.coe_le_coe.mp
    simpa [Real.coe_toNNReal _ hs0] using hs1
  calc
    scaledTime t s ≤ t * 1 := mul_le_mul_of_nonneg_left hs1' (show 0 ≤ t from zero_le)
    _ = t := mul_one t

private lemma scaledTime_le_self {t : ℝ≥0} {q : ℚ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hq : (q : ℝ) ∈ Set.Icc a b) : scaledTime t q ≤ t :=
  scaledTime_le_self_of_real (ha.trans hq.1) (hq.2.trans hb)

private lemma measurableSet_chainEvent {Ω R : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} [TopologicalSpace R] [SecondCountableTopology R]
    [MeasurableSpace R] [BorelSpace R] {π : R → ℂ} (hπ : IsLocalHomeomorph π)
    (r₀ : R) {x₀ : Ω → R} (hx₀ : Measurable[𝓕 0] x₀) {Z : ℝ≥0 → Ω → ℂ}
    (hZ : Adapted 𝓕 Z) (t : ℝ≥0) (w : ChainWord hπ) :
    MeasurableSet[𝓕 t] (chainEvent hπ r₀ x₀ Z t w) := by
  have hZt : ∀ s : ℝ≥0, s ≤ t → Measurable[𝓕 t] (Z s) :=
    fun s hs ↦ (hZ s).mono (𝓕.mono hs) (by rfl)
  have hx₀t : Measurable[𝓕 t] x₀ := hx₀.mono (𝓕.mono (zero_le : 0 ≤ t)) (by rfl)
  have hfrac (k : Fin w.1) : ((k : ℝ) + 1) / (w.1 + 1) ≤ 1 := by
    apply (div_le_one (by positivity)).2
    exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt k.isLt)
  apply MeasurableSet.inter
  · apply MeasurableSet.inter
    · apply MeasurableSet.inter
      · exact (localChart hπ (w.2 0).chart.1).open_source.measurableSet.preimage hx₀t
      · exact measurableSet_eq_fun (m := 𝓕 t) (hZt 0 (zero_le : 0 ≤ t))
          (show Measurable[𝓕 t] (fun ω ↦ π (x₀ ω)) from hπ.continuous.measurable.comp hx₀t)
    · refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun q ↦
        MeasurableSet.iInter fun hq ↦ ?_
      exact Metric.isClosed_closedBall.measurableSet.preimage
        (hZt _ (scaledTime_le_self (by positivity)
          ((div_le_one (by positivity)).2 (by
            exact_mod_cast Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt))) hq))
  · refine MeasurableSet.iInter fun k ↦ ?_
    exact (localChart hπ (w.2 k.succ).chart.1).open_source.measurableSet.preimage
      ((chartSection_measurable hπ (w.2 k.castSucc).chart r₀).comp
        (hZt _ (scaledTime_le_self_of_real (by positivity) (hfrac k))))

private lemma exists_measurable_chainValue {Ω R : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} [TopologicalSpace R] [TopologicalSpace.MetrizableSpace R]
    [SecondCountableTopology R] [MeasurableSpace R] [BorelSpace R] {π : R → ℂ}
    (hπ : IsLocalHomeomorph π) (r₀ : R) {x₀ : Ω → R} (hx₀ : Measurable[𝓕 0] x₀)
    {Z : ℝ≥0 → Ω → ℂ} (hZ : Adapted 𝓕 Z) (t : ℝ≥0) :
    ∃ A : Ω → R, Measurable[𝓕 t] A ∧ ∀ y : ℝ≥0 → R, Continuous y → ∀ ω : Ω,
      y 0 = x₀ ω → (∀ u, π (y u) = Z u ω) → A ω = y t := by
  classical
  let _ := Encodable.ofCountable (ChainWord hπ)
  let E : ℕ → Set Ω := fun n ↦ match Encodable.decode₂ (ChainWord hπ) n with
    | some w => chainEvent hπ r₀ x₀ Z t w
    | none => ∅
  let G : ℕ → Ω → R := fun n ↦ match Encodable.decode₂ (ChainWord hπ) n with
    | some w => chainValue hπ r₀ Z t w
    | none => x₀
  have hE : ∀ n, MeasurableSet[𝓕 t] (E n) := by
    intro n
    dsimp [E]
    split
    · exact measurableSet_chainEvent hπ r₀ hx₀ hZ t _
    · exact @MeasurableSet.empty Ω (𝓕 t)
  have hG : ∀ n, Measurable[𝓕 t] (G n) := by
    intro n
    dsimp [G]
    split
    · exact (chartSection_measurable hπ _ r₀).comp (hZ t)
    · exact hx₀.mono (𝓕.mono (zero_le : 0 ≤ t)) (by rfl)
  have hdisjoint : Pairwise fun i j ↦ Set.EqOn (G i) (G j) (disjointed E i ∩ disjointed E j) := by
    intro i j hij
    have hd := disjoint_disjointed E hij
    intro ω hω
    exact (Set.disjoint_left.1 hd hω.1 hω.2).elim
  obtain ⟨A, hA, hAD⟩ := exists_measurable_piecewise (disjointed E)
    (MeasurableSet.disjointed hE) G hG hdisjoint
  refine ⟨A, hA, ?_⟩
  intro y hy ω hy₀ hyZ
  obtain ⟨w, hw⟩ := exists_mem_chainEvent hπ r₀ hy hy₀ hyZ t
  have hωE : ω ∈ E (Encodable.encode w) := by
    simpa [E] using hw
  have hωD : ω ∈ ⋃ n, disjointed E n := by
    rw [iUnion_disjointed]
    exact Set.mem_iUnion.2 ⟨Encodable.encode w, hωE⟩
  rcases Set.mem_iUnion.1 hωD with ⟨n, hn⟩
  have hnE := disjointed_subset E n hn
  cases hdecode : Encodable.decode₂ (ChainWord hπ) n with
  | none => simp [E, hdecode] at hnE
  | some v =>
      have hωv : ω ∈ chainEvent hπ r₀ x₀ Z t v := by
        simpa [E, hdecode] using hnE
      calc
        A ω = G n ω := hAD n hn
        _ = chainValue hπ r₀ Z t v ω := by simp [G, hdecode]
        _ = y t := (eq_chainValue_of_mem_chainEvent hπ r₀ hy hy₀ hyZ hωv).symm

private lemma measurable_of_ae_eq_of_isCompleteFor {Ω R : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P) [MeasurableSpace R]
    {t : ℝ≥0} {f g : Ω → R} (hf : Measurable[𝓕 t] f) (hgf : g =ᵐ[P] f) :
    Measurable[𝓕 t] g := by
  intro s hs
  have hsets : g ⁻¹' s =ᵐ[P] f ⁻¹' s := by
    filter_upwards [hgf] with ω hω
    simp [hω]
  have hfg : MeasurableSet[𝓕 t] (f ⁻¹' s \ g ⁻¹' s) :=
    h𝓕.measurableSet_of_null t _ (ae_eq_set.1 hsets).2
  have hgf' : MeasurableSet[𝓕 t] (g ⁻¹' s \ f ⁻¹' s) :=
    h𝓕.measurableSet_of_null t _ (ae_eq_set.1 hsets).1
  apply MeasurableSet.congr (((hf hs).diff hfg).union hgf')
  ext ω
  by_cases hfs : ω ∈ f ⁻¹' s <;> by_cases hgs : ω ∈ g ⁻¹' s <;> simp_all

/-- [kallenberg2021], before Theorem 19.5: a continuous lift of an adapted process, started at an
initial random variable, has an adapted version with the same almost-sure path properties. -/
public theorem exists_adapted_lift {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} (h𝓕 : 𝓕.IsCompleteFor P) {Z : ℝ≥0 → Ω → ℂ} (hZ : Adapted 𝓕 Z)
    {R : Type*} [TopologicalSpace R] [TopologicalSpace.MetrizableSpace R] [SecondCountableTopology R]
    [MeasurableSpace R] [BorelSpace R] {π : R → ℂ} (hπ : IsLocalHomeomorph π) {x₀ : Ω → R}
    (hx₀ : Measurable[𝓕 0] x₀)
    (hlift : ∀ᵐ ω ∂P, ∃ y : ℝ≥0 → R, Continuous y ∧ y 0 = x₀ ω ∧ ∀ t, π (y t) = Z t ω) :
    ∃ Y : ℝ≥0 → Ω → R, Adapted 𝓕 Y ∧ (∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω) ∧ (∀ᵐ ω ∂P, Y 0 ω = x₀ ω) ∧
      ∀ᵐ ω ∂P, ∀ t, π (Y t ω) = Z t ω := by
  classical
  by_cases hΩ : Nonempty Ω
  · let r₀ : R := x₀ hΩ.some
    let Y : ℝ≥0 → Ω → R := fun t ω ↦
      if h : ∃ y : ℝ≥0 → R, Continuous y ∧ y 0 = x₀ ω ∧ ∀ u, π (y u) = Z u ω then
        Classical.choose h t
      else x₀ ω
    have hY_eq (ω : Ω)
        (hω : ∃ y : ℝ≥0 → R, Continuous y ∧ y 0 = x₀ ω ∧ ∀ u, π (y u) = Z u ω) :
        (fun t ↦ Y t ω) = Classical.choose hω := by
      funext t
      simp [Y, hω]
    have hY (ω : Ω)
        (hω : ∃ y : ℝ≥0 → R, Continuous y ∧ y 0 = x₀ ω ∧ ∀ u, π (y u) = Z u ω) :
        Continuous (fun t ↦ Y t ω) ∧ Y 0 ω = x₀ ω ∧ ∀ t, π (Y t ω) = Z t ω := by
      have hy := Classical.choose_spec hω
      refine ⟨?_, ?_, ?_⟩
      · rw [hY_eq ω hω]
        exact hy.1
      · change (fun t ↦ Y t ω) 0 = x₀ ω
        rw [hY_eq ω hω]
        exact hy.2.1
      · intro t
        change π ((fun t ↦ Y t ω) t) = Z t ω
        rw [hY_eq ω hω]
        exact hy.2.2 t
    refine ⟨Y, ?_, ?_, ?_, ?_⟩
    · intro t
      obtain ⟨A, hA, hAvalue⟩ := exists_measurable_chainValue hπ r₀ hx₀ hZ t
      apply measurable_of_ae_eq_of_isCompleteFor h𝓕 hA
      filter_upwards [hlift] with ω hω
      have hy := Classical.choose_spec hω
      have hYt := congrFun (hY_eq ω hω) t
      exact hYt.trans (hAvalue (Classical.choose hω) hy.1 ω hy.2.1 hy.2.2).symm
    · filter_upwards [hlift] with ω hω
      exact (hY ω hω).1
    · filter_upwards [hlift] with ω hω
      exact (hY ω hω).2.1
    · filter_upwards [hlift] with ω hω
      exact (hY ω hω).2.2
  · have hempty : (Set.univ : Set Ω) = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun ω _ ↦ hΩ ⟨ω⟩
    have hp := IsProbabilityMeasure.measure_univ (μ := P)
    rw [hempty, measure_empty] at hp
    exact (zero_ne_one hp).elim

end Kallenberg.Internal.BrownianCalculus
