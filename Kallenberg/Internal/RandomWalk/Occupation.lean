/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.BridgeDefinitions
public import Kallenberg.RandomWalk.Definitions
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-! # Auxiliary results ([kallenberg2021], 12.1 and 12.3)

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.Recurrence`.

The law of a random walk is the law of the partial sums `pathWalk n x = x 0 + ⋯ + x (n - 1)` under a
product measure on `ℕ → E`, and all the work is done there. Two estimates suffice, both consequences
of the independence of the first `k` steps and the later ones.

* First entrance: if the differences of points of `A` belong to `B`, the expected number of visits
  to `A` is at most the one for `B`. With a covering of a ball by smaller balls, this gives 12.3.
* Last exit: if the expected number of visits to the ball of radius `ε` is infinite, then almost
  surely the walk returns after every time to the ball of radius `2 ε`.

No zero-one law is used. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

-- These results keep all the binders of the main statements, also those that a proof does not use.
set_option linter.unusedSectionVars false

namespace Kallenberg.Internal.RandomWalk

/-! ### The occupation measure of any process -/

section Checks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E}

omit [IsProbabilityMeasure P] in
/-- Check of `occupationMeasure`: the measure of `B` is the number of times `n ≥ 0` with `X n ∈ B`.
-/
theorem occupationMeasure_apply (X : ℕ → Ω → E) (ω : Ω) {B : Set E} (hB : MeasurableSet B) :
    occupationMeasure X ω B = ({n : ℕ | X n ω ∈ B}.encard : ℝ≥0∞) := by
  rw [← Measure.count_apply (MeasurableSet.of_discrete), Measure.count,
    Measure.sum_apply _ MeasurableSet.of_discrete, occupationMeasure, Measure.sum_apply _ hB]
  refine tsum_congr fun n ↦ ?_
  rw [Measure.dirac_apply' _ hB, Measure.dirac_apply' _ MeasurableSet.of_discrete]
  rfl

omit [IsProbabilityMeasure P] in
private lemma occupationMeasure_lt_top_iff {ω : Ω} {B : Set E} (hB : MeasurableSet B) :
    occupationMeasure X ω B < ∞ ↔ {n : ℕ | X n ω ∈ B}.Finite := by
  rw [occupationMeasure_apply X ω hB, ENat.toENNReal_lt_top, Set.encard_lt_top_iff]

omit [IsProbabilityMeasure P] in
private lemma occupationMeasure_eq_top_iff {ω : Ω} {B : Set E} (hB : MeasurableSet B) :
    occupationMeasure X ω B = ∞ ↔ ∃ᶠ n in atTop, X n ω ∈ B := by
  rw [occupationMeasure_apply X ω hB, ENat.toENNReal_eq_top, Set.encard_eq_top_iff,
    Nat.frequently_atTop_iff_infinite]

/-- [kallenberg2021], before Theorem 12.1, as a check of `occupationIntensity`: the relation
`(E ξ) f = E (ξ f)`, and the formula `E ξ = ∑_{n ≥ 0} law (X n)`. -/
theorem lintegral_occupationIntensity (hX : ∀ n, AEMeasurable (X n) P) :
    (∀ f : E → ℝ≥0∞, Measurable f → ∫⁻ x, f x ∂occupationIntensity X P =
      ∫⁻ ω, ∫⁻ x, f x ∂occupationMeasure X ω ∂P) ∧
    occupationIntensity X P = Measure.sum fun n ↦ P.map (X n) := by
  have hm : AEMeasurable (occupationMeasure X) P := by
    refine ⟨occupationMeasure fun n ↦ (hX n).mk (X n), ?_, ?_⟩
    · refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
      simp_rw [occupationMeasure, Measure.sum_apply _ hB]
      exact Measurable.tsum fun n ↦
        (Measure.measurable_coe hB).comp (Measure.measurable_dirac.comp (hX n).measurable_mk)
    · filter_upwards [ae_all_iff.2 fun n ↦ (hX n).ae_eq_mk] with ω hω
      unfold occupationMeasure
      congr 1
      funext n
      rw [hω n]
  refine ⟨fun f hf ↦ Measure.lintegral_bind hm hf.aemeasurable, ?_⟩
  ext B hB
  rw [occupationIntensity, Measure.bind_apply hB hm, Measure.sum_apply _ hB]
  simp_rw [occupationMeasure, Measure.sum_apply _ hB]
  have hd n : AEMeasurable (fun ω ↦ Measure.dirac (X n ω) B) P :=
    ((Measure.measurable_coe hB).comp Measure.measurable_dirac).comp_aemeasurable (hX n)
  rw [lintegral_tsum hd]
  refine tsum_congr fun n ↦ ?_
  rw [Measure.map_apply_of_aemeasurable (hX n) hB,
    ← lintegral_indicator_one₀ ((hX n).nullMeasurableSet_preimage hB)]
  refine lintegral_congr fun ω ↦ ?_
  rw [Measure.dirac_apply' _ hB]
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma tendsto_norm_atTop_iff {x : ℕ → E} :
    Tendsto (fun n ↦ ‖x n‖) atTop atTop ↔ ∀ N : ℕ, ∀ᶠ n in atTop, x n ∉ Metric.closedBall 0 (N : ℝ) := by
  constructor
  · intro h N
    filter_upwards [h.eventually_gt_atTop (N : ℝ)] with n hn
    simpa using hn
  · intro h
    refine tendsto_atTop.2 fun R ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge R
    filter_upwards [h N] with n hn
    have : (N : ℝ) < ‖x n‖ := by simpa using hn
    linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma liminf_enorm_eq_zero_iff {x : ℕ → E} :
    liminf (fun n ↦ ‖x n‖ₑ) atTop = 0 ↔ ∀ ε > 0, ∃ᶠ n in atTop, x n ∈ Metric.ball 0 ε := by
  constructor
  · intro h ε hε
    lift ε to ℝ≥0 using hε.le
    have h' : liminf (fun n ↦ ‖x n‖ₑ) atTop < (ε : ℝ≥0∞) := by
      rw [h]; exact_mod_cast hε
    refine (frequently_lt_of_liminf_lt (by isBoundedDefault) h').mono fun n hn ↦ ?_
    rw [mem_ball_zero_iff]
    exact_mod_cast enorm_lt_coe.1 hn
  · intro h
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    rw [zero_add]
    refine liminf_le_of_frequently_le' ((h ε (by exact_mod_cast hε)).mono fun n hn ↦ ?_)
    rw [mem_ball_zero_iff] at hn
    exact enorm_le_coe.2 (by exact_mod_cast hn.le)

/-- [kallenberg2021], before Theorem 12.1: `X` is transient iff its occupation measure is almost
surely locally finite. This holds for any process. -/
theorem isTransientWalk_iff_ae_isBoundedlyFinite :
    IsTransientWalk X P ↔ ∀ᵐ ω ∂P, (occupationMeasure X ω).IsBoundedlyFinite := by
  refine eventually_congr (Eventually.of_forall fun ω ↦ ?_)
  rw [tendsto_norm_atTop_iff]
  constructor
  · intro h
    refine ⟨fun B hB ↦ ?_⟩
    obtain ⟨R, hR⟩ := hB.subset_closedBall 0
    obtain ⟨N, hN⟩ := exists_nat_ge R
    refine (measure_mono (hR.trans (Metric.closedBall_subset_closedBall hN))).trans_lt ?_
    rw [occupationMeasure_lt_top_iff Metric.isClosed_closedBall.measurableSet]
    have := h N
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at this
    simpa using this
  · intro h N
    have := (occupationMeasure_lt_top_iff Metric.isClosed_closedBall.measurableSet).1
      (h.measure_lt_top_of_isBounded (Metric.isBounded_closedBall (x := (0 : E)) (r := (N : ℝ))))
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
    simpa using this

omit [IsProbabilityMeasure P] in
private lemma mem_recurrenceSet_iff {x : E} :
    x ∈ recurrenceSet X P ↔ ∀ ε > 0, ∀ᵐ ω ∂P, ∃ᶠ n in atTop, X n ω ∈ Metric.ball x ε := by
  refine forall₂_congr fun ε _ ↦ eventually_congr (Eventually.of_forall fun ω ↦ ?_)
  exact occupationMeasure_eq_top_iff Metric.isOpen_ball.measurableSet

/-- [kallenberg2021], before Theorem 12.1: `X` is recurrent iff, for every `ε > 0`, the open ball of
radius `ε` around `0` has almost surely infinite occupation measure. This holds for any process. The
right side says that `0` belongs to the recurrence set. -/
theorem isRecurrentWalk_iff_ae_occupationMeasure_ball_eq_top :
    IsRecurrentWalk X P ↔ ∀ ε > 0, ∀ᵐ ω ∂P, occupationMeasure X ω (Metric.ball 0 ε) = ∞ := by
  refine Iff.trans ?_ (mem_recurrenceSet_iff (X := X) (P := P) (x := 0)).symm
  constructor
  · intro h ε hε
    filter_upwards [h] with ω hω
    exact liminf_enorm_eq_zero_iff.1 hω ε hε
  · intro h
    have h' : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ᶠ n in atTop, X n ω ∈ Metric.ball 0 (1 / ((k : ℝ) + 1)) :=
      ae_all_iff.2 fun k ↦ h _ Nat.one_div_pos_of_nat
    filter_upwards [h'] with ω hω
    refine liminf_enorm_eq_zero_iff.2 fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact (hω k).mono fun n hn ↦ Metric.ball_subset_ball hk.le hn

/-- Recurrence and transience only depend on the law of the process. -/
theorem isRecurrentWalk_and_isTransientWalk_congr {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : ℕ → Ω' → E}
    (h : IdentDistrib (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P P') :
    (IsRecurrentWalk X P ↔ IsRecurrentWalk Y P') ∧ (IsTransientWalk X P ↔ IsTransientWalk Y P') := by
  have h1 : MeasurableSet {x : ℕ → E | liminf (fun n ↦ ‖x n‖ₑ) atTop = 0} :=
    (Measurable.liminf fun n ↦ (measurable_pi_apply n).enorm) (measurableSet_singleton 0)
  have h2 : MeasurableSet {x : ℕ → E | Tendsto (fun n ↦ ‖x n‖) atTop atTop} :=
    measurableSet_tendsto _ fun n ↦ (measurable_pi_apply n).norm
  exact ⟨⟨h.ae_snd h1, h.symm.ae_snd h1⟩, ⟨h.ae_snd h2, h.symm.ae_snd h2⟩⟩

omit [IsProbabilityMeasure P] in
private lemma recurrenceSet_congr {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {Y : ℕ → Ω' → E}
    (h : IdentDistrib (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P P') :
    recurrenceSet X P = recurrenceSet Y P' := by
  ext y
  rw [mem_recurrenceSet_iff, mem_recurrenceSet_iff]
  refine forall₂_congr fun ε _ ↦ ?_
  have hm : MeasurableSet {x : ℕ → E | ∃ᶠ n in atTop, x n ∈ Metric.ball y ε} := by
    have hs : {x : ℕ → E | ∃ᶠ n in atTop, x n ∈ Metric.ball y ε} =
        ⋂ k : ℕ, ⋃ n ∈ Set.Ici k, (fun x : ℕ → E ↦ x n) ⁻¹' Metric.ball y ε := by
      ext x; simp [frequently_atTop]
    rw [hs]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.biUnion (Set.to_countable _) fun n _ ↦
      measurable_pi_apply n Metric.isOpen_ball.measurableSet
  exact ⟨h.ae_snd hm, h.symm.ae_snd hm⟩

private lemma occupationIntensity_congr {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : ℕ → Ω' → E}
    (h : IdentDistrib (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P P') :
    occupationIntensity X P = occupationIntensity Y P' := by
  have h' n : IdentDistrib (X n) (Y n) P P' := h.comp (measurable_pi_apply n)
  rw [(lintegral_occupationIntensity fun n ↦ (h' n).aemeasurable_fst).2,
    (lintegral_occupationIntensity fun n ↦ (h' n).aemeasurable_snd).2]
  congr 1
  funext n
  exact (h' n).map_eq

private lemma occupationIntensity_apply (hX : ∀ n, AEMeasurable (X n) P) {B : Set E} (hB : MeasurableSet B) :
    occupationIntensity X P B = ∑' n, P {ω | X n ω ∈ B} := by
  rw [(lintegral_occupationIntensity hX).2, Measure.sum_apply _ hB]
  exact tsum_congr fun n ↦ Measure.map_apply_of_aemeasurable (hX n) hB

/-- A process with a locally finite occupation intensity is transient, by the Borel-Cantelli lemma.
-/
private lemma isTransientWalk_of_isBoundedlyFinite (hX : ∀ n, AEMeasurable (X n) P)
    (h : (occupationIntensity X P).IsBoundedlyFinite) : IsTransientWalk X P := by
  have h' : ∀ᵐ ω ∂P, ∀ N : ℕ, ∀ᶠ n in atTop, X n ω ∉ Metric.closedBall 0 (N : ℝ) := by
    refine ae_all_iff.2 fun N ↦ ?_
    have := h.measure_lt_top_of_isBounded (Metric.isBounded_closedBall (x := (0 : E)) (r := (N : ℝ)))
    rw [occupationIntensity_apply hX Metric.isClosed_closedBall.measurableSet] at this
    exact ae_eventually_notMem this.ne
  filter_upwards [h'] with ω hω
  exact tendsto_norm_atTop_iff.2 hω

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma not_isRecurrentWalk_and_isTransientWalk (h1 : IsRecurrentWalk X P) (h2 : IsTransientWalk X P) :
    False := by
  obtain ⟨ω, hω1, hω2⟩ := (h1.and h2).exists
  have h3 := liminf_enorm_eq_zero_iff.1 hω1 1 one_pos
  refine h3 ((hω2.eventually_gt_atTop 1).mono fun n hn h ↦ ?_)
  have h4 : ‖X n ω‖ < 1 := mem_ball_zero_iff.1 h
  linarith

end Checks

/-! ### Coverings of balls -/

section Cover

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma card_le_of_isSeparated {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) {t : Finset E}
    (ht : (t : Set E) ⊆ Metric.closedBall 0 (r * ε))
    (hs : ∀ c ∈ t, ∀ d ∈ t, c ≠ d → ε / 2 < dist c d) :
    (t.card : ℝ≥0∞) ≤ 5 ^ Module.finrank ℝ E * ENNReal.ofReal (r ^ Module.finrank ℝ E) := by
  let ν : Measure E := Measure.addHaar
  have hε4 : 0 < ε / 4 := by positivity
  have hR : 0 < 5 * r * (ε / 4) := by positivity
  have D : (t : Set E).PairwiseDisjoint fun c ↦ Metric.ball c (ε / 4) := by
    intro c hc d hd hcd
    refine Metric.ball_disjoint_ball ?_
    linarith [hs c hc d hd hcd]
  have hsub : (⋃ c ∈ t, Metric.ball c (ε / 4)) ⊆ Metric.ball (0 : E) (5 * r * (ε / 4)) := by
    refine Set.iUnion₂_subset fun c hc ↦ Metric.ball_subset_ball' ?_
    have h1 : dist c 0 ≤ r * ε := ht hc
    nlinarith
  have I : (t.card : ℝ≥0∞) * ENNReal.ofReal ((ε / 4) ^ Module.finrank ℝ E) * ν (Metric.ball 0 1) ≤
      ENNReal.ofReal ((5 * r * (ε / 4)) ^ Module.finrank ℝ E) * ν (Metric.ball 0 1) := by
    calc _ = ν (⋃ c ∈ t, Metric.ball c (ε / 4)) := by
          rw [measure_biUnion_finset D fun c _ ↦ measurableSet_ball]
          simp only [ν.addHaar_ball_of_pos _ hε4, Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ν (Metric.ball (0 : E) (5 * r * (ε / 4))) := measure_mono hsub
      _ = _ := ν.addHaar_ball_of_pos _ hR
  have J := (ENNReal.mul_le_mul_iff_left (Metric.measure_ball_pos ν _ zero_lt_one).ne'
    measure_ball_lt_top.ne).1 I
  have hne : ENNReal.ofReal ((ε / 4) ^ Module.finrank ℝ E) ≠ 0 := by
    simpa using pow_pos hε4 _
  rw [mul_pow, ENNReal.ofReal_mul (by positivity)] at J
  have K := (ENNReal.mul_le_mul_iff_left hne ENNReal.ofReal_ne_top).1 J
  rwa [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat] at K

/-- The covering in the proof of [kallenberg2021], Lemma 12.3. -/
private lemma exists_finset_cover {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) :
    ∃ t : Finset E, (t.card : ℝ≥0∞) ≤ 5 ^ Module.finrank ℝ E * ENNReal.ofReal (r ^ Module.finrank ℝ E) ∧
      Metric.closedBall (0 : E) (r * ε) ⊆ ⋃ c ∈ t, Metric.closedBall c (ε / 2) := by
  let δ : ℝ≥0 := ⟨ε / 2, by positivity⟩
  let A : Set E := Metric.closedBall 0 (r * ε)
  have hsep {C : Set E} (hC : Metric.IsSeparated δ C) : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → ε / 2 < dist c d := by
    intro c hc d hd hcd
    have h : (δ : ℝ≥0∞) < edist c d := hC hc hd hcd
    rw [edist_nndist] at h
    have h' : δ < nndist c d := by exact_mod_cast h
    exact h'
  set M : ℝ≥0∞ := 5 ^ Module.finrank ℝ E * ENNReal.ofReal (r ^ Module.finrank ℝ E) with hM
  have hMtop : M ≠ ∞ := by
    rw [hM]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) ENNReal.ofReal_ne_top
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hMtop
  have hbound : Metric.packingNumber δ A ≤ N := by
    simp only [Metric.packingNumber, iSup_le_iff]
    intro C hCA hC
    by_contra! hlt
    obtain ⟨C', hC'C, hC'⟩ := Set.exists_subset_encard_eq hlt.le
    have hfin : C'.Finite := Set.finite_of_encard_eq_coe hC'
    have hcard : hfin.toFinset.card = N := by
      have := hfin.encard_eq_coe_toFinset_card
      rw [hC'] at this
      exact_mod_cast this.symm
    have := card_le_of_isSeparated E hr hε (t := hfin.toFinset) (by simpa using hC'C.trans hCA)
      (fun c hc d hd ↦ hsep hC c (hC'C (by simpa using hc)) d (hC'C (by simpa using hd)))
    rw [hcard] at this
    exact absurd this (not_le.2 hN)
  have htop : Metric.packingNumber δ A ≠ ⊤ := (hbound.trans_lt (ENat.natCast_lt_top N)).ne
  have hcov := Metric.isCover_maximalSeparatedSet htop
  have hsubs : Metric.maximalSeparatedSet δ A ⊆ A := Metric.maximalSeparatedSet_subset
  have hfin : (Metric.maximalSeparatedSet δ A).Finite := by
    rw [← Set.encard_ne_top_iff, Metric.encard_maximalSeparatedSet htop]
    exact htop
  refine ⟨hfin.toFinset, card_le_of_isSeparated E hr hε (by simpa using hsubs)
    (fun c hc d hd ↦ hsep Metric.isSeparated_maximalSeparatedSet c (by simpa using hc) d
      (by simpa using hd)), fun x hx ↦ ?_⟩
  obtain ⟨c, hc, hxc⟩ := hcov hx
  refine Set.mem_iUnion₂.2 ⟨c, by simpa using hc, ?_⟩
  have h : edist x c ≤ δ := hxc
  rw [edist_nndist] at h
  have h' : nndist x c ≤ δ := by exact_mod_cast h
  exact h'

end Cover

/-! ### The walk on the space of steps -/

section Path

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The walk with the steps `x 0, x 1, …`, started at `0`. -/
private def pathWalk (n : ℕ) (x : ℕ → E) : E := ∑ i ∈ Finset.range n, x i

/-- The `σ`-algebra generated by the first `k` steps. -/
@[instance_reducible]
private def pastSteps (E : Type*) [MeasurableSpace E] (k : ℕ) : MeasurableSpace (ℕ → E) :=
  ⨆ i ∈ Set.Iio k, MeasurableSpace.comap (fun x : ℕ → E ↦ x i) inferInstance

private lemma measurable_pathWalk (n : ℕ) : Measurable (pathWalk n : (ℕ → E) → E) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i

private lemma measurable_pathWalk_pastSteps {n k : ℕ} (h : n ≤ k) :
    Measurable[pastSteps E k] (pathWalk n : (ℕ → E) → E) := by
  refine Finset.measurable_sum _ fun i hi ↦ ?_
  refine Measurable.mono (comap_measurable _) ?_ le_rfl
  exact le_iSup₂ (f := fun i (_ : i ∈ Set.Iio k) ↦
    MeasurableSpace.comap (fun x : ℕ → E ↦ x i) inferInstance) i ((Finset.mem_range.1 hi).trans_le h)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma pathWalk_add (k n : ℕ) (x : ℕ → E) :
    pathWalk (k + n) x = pathWalk k x + pathWalk n fun i ↦ x (k + i) :=
  Finset.sum_range_add _ _ _

/-- The law of an i.i.d. sequence of steps. -/
private noncomputable abbrev stepLaw (μ : Measure E) : Measure (ℕ → E) := Measure.infinitePi fun _ : ℕ ↦ μ

variable (μ : Measure E) [IsProbabilityMeasure μ]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The Markov property at a fixed time: the steps after time `k` are independent of the first `k`
ones, with the same law as the whole sequence. -/
private lemma stepLaw_inter_shift (k : ℕ) {A B : Set (ℕ → E)} (hA : MeasurableSet[pastSteps E k] A)
    (hB : MeasurableSet B) :
    stepLaw μ (A ∩ {x | (fun i ↦ x (k + i)) ∈ B}) = stepLaw μ A * stepLaw μ B := by
  have hind : iIndepFun (fun (i : ℕ) (x : ℕ → E) ↦ x i) (stepLaw μ) :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hmp : (stepLaw μ).map (fun x i ↦ x (k + i)) = stepLaw μ := by
    rw [(iIndepFun_iff_map_fun_eq_infinitePi_map (fun i ↦ measurable_pi_apply (k + i))).1
      (hind.precomp (add_right_injective k))]
    congr 1
    funext i
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) (k + i)).map_eq
  have hsh : MeasurableSet[⨆ i ∈ Set.Ici k, MeasurableSpace.comap (fun x : ℕ → E ↦ x i) inferInstance]
      {x : ℕ → E | (fun i ↦ x (k + i)) ∈ B} := by
    refine (@Measurable.of_eval _ _ _ (_) _ _ fun i ↦ ?_) hB
    refine Measurable.mono (comap_measurable _) ?_ le_rfl
    exact le_iSup₂ (f := fun i (_ : i ∈ Set.Ici k) ↦
      MeasurableSpace.comap (fun x : ℕ → E ↦ x i) inferInstance) (k + i) (Nat.le_add_right k i)
  have hI := indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le) hind.iIndep
    (S := Set.Iio k) (T := Set.Ici k) (Set.Iio_disjoint_Ici le_rfl)
  rw [(Indep_iff _ _ _).1 hI _ _ hA hsh]
  congr 1
  conv_rhs => rw [← hmp]
  rw [Measure.map_apply (Measurable.of_eval fun i ↦ measurable_pi_apply (k + i)) hB]
  rfl

/-- The first entrance estimate: if the differences of points of `A` belong to `B`, the expected
number of visits to `A` is at most the one for `B`. -/
private lemma tsum_stepLaw_mem_le {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : ∀ x ∈ A, ∀ y ∈ A, y - x ∈ B) :
    ∑' n, stepLaw μ {x | pathWalk n x ∈ A} ≤ ∑' n, stepLaw μ {x | pathWalk n x ∈ B} := by
  let T : ℕ → Set (ℕ → E) := fun k ↦ {x | pathWalk k x ∈ A ∧ ∀ j < k, pathWalk j x ∉ A}
  have hT k : MeasurableSet[pastSteps E k] (T k) := by
    have : T k = pathWalk k ⁻¹' A ∩ ⋂ j ∈ Set.Iio k, (pathWalk j ⁻¹' A)ᶜ := by
      ext x; simp [T]
    rw [this]
    refine MeasurableSet.inter (measurable_pathWalk_pastSteps le_rfl hA) ?_
    exact MeasurableSet.biInter (Set.to_countable _) fun j hj ↦
      (measurable_pathWalk_pastSteps (le_of_lt hj) hA).compl
  have hle k : pastSteps E k ≤ MeasurableSpace.pi := iSup₂_le fun i _ ↦ (measurable_pi_apply i).comap_le
  have hT1 : ∑' k, stepLaw μ (T k) ≤ 1 := by
    refine (tsum_measure_le_measure_univ (fun k ↦ (hle k _ (hT k)).nullMeasurableSet) ?_).trans prob_le_one
    refine fun j k hjk ↦ Disjoint.aedisjoint (Set.disjoint_left.2 fun x hj hk ↦ ?_)
    rcases lt_or_gt_of_ne hjk with h | h
    · exact hk.2 j h hj.1
    · exact hj.2 k h hk.1
  have h1 n : stepLaw μ {x | pathWalk n x ∈ A} ≤ ∑' k, stepLaw μ (T k ∩ {x | pathWalk n x ∈ A}) := by
    refine (measure_mono fun x hx ↦ ?_).trans (measure_iUnion_le _)
    classical
    have hex : ∃ k, pathWalk k x ∈ A := ⟨n, hx⟩
    exact Set.mem_iUnion.2 ⟨Nat.find hex, ⟨Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩, hx⟩
  have h2 k : ∑' n, stepLaw μ (T k ∩ {x | pathWalk n x ∈ A}) ≤
      stepLaw μ (T k) * ∑' n, stepLaw μ {x | pathWalk n x ∈ B} := by
    rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := k), ← ENNReal.tsum_mul_left]
    have h0 : ∑ n ∈ Finset.range k, stepLaw μ (T k ∩ {x | pathWalk n x ∈ A}) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have : T k ∩ {x | pathWalk n x ∈ A} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ hx.1.2 n (Finset.mem_range.1 hn) hx.2
      rw [this, measure_empty]
    rw [h0, zero_add]
    refine ENNReal.tsum_le_tsum fun n ↦ ?_
    rw [← stepLaw_inter_shift μ k (B := {x | pathWalk n x ∈ B}) (hT k) (measurable_pathWalk n hB)]
    refine measure_mono fun x hx ↦ ⟨hx.1, ?_⟩
    have h3 : pathWalk (n + k) x ∈ A := hx.2
    have h4 := hAB _ hx.1.1 _ h3
    rw [add_comm n k, pathWalk_add, add_sub_cancel_left] at h4
    exact h4
  calc ∑' n, stepLaw μ {x | pathWalk n x ∈ A}
      ≤ ∑' n, ∑' k, stepLaw μ (T k ∩ {x | pathWalk n x ∈ A}) := ENNReal.tsum_le_tsum h1
    _ = ∑' k, ∑' n, stepLaw μ (T k ∩ {x | pathWalk n x ∈ A}) := ENNReal.tsum_comm
    _ ≤ ∑' k, stepLaw μ (T k) * ∑' n, stepLaw μ {x | pathWalk n x ∈ B} := ENNReal.tsum_le_tsum h2
    _ = (∑' k, stepLaw μ (T k)) * ∑' n, stepLaw μ {x | pathWalk n x ∈ B} := ENNReal.tsum_mul_right
    _ ≤ 1 * ∑' n, stepLaw μ {x | pathWalk n x ∈ B} := by gcongr
    _ = _ := one_mul _

private lemma measurableSet_avoid (k : ℕ) {B : Set E} (hB : MeasurableSet B) :
    MeasurableSet {x : ℕ → E | ∀ n ≥ k, pathWalk n x ∉ B} := by
  have : {x : ℕ → E | ∀ n ≥ k, pathWalk n x ∉ B} = ⋂ n ∈ Set.Ici k, (pathWalk n ⁻¹' B)ᶜ := by
    ext x; simp
  rw [this]
  exact MeasurableSet.biInter (Set.to_countable _) fun n _ ↦ (measurable_pathWalk n hB).compl

/-- The last exit estimate: if the expected number of visits to the ball of radius `ε` is infinite,
the walk almost surely visits the ball of radius `2 ε` after any given time. -/
private lemma stepLaw_avoid_eq_zero {ε : ℝ}
    (h : ∑' n, stepLaw μ {x | pathWalk n x ∈ Metric.ball 0 ε} = ∞) (k : ℕ) :
    stepLaw μ {x | ∀ n ≥ k, pathWalk n x ∉ Metric.ball 0 (2 * ε)} = 0 := by
  have hball (δ : ℝ) : MeasurableSet (Metric.ball (0 : E) δ) := Metric.isOpen_ball.measurableSet
  let F : ℕ → Set (ℕ → E) := fun j ↦
    {x | pathWalk j x ∈ Metric.ball 0 ε ∧ ∀ n ≥ j + k, pathWalk n x ∉ Metric.ball 0 ε}
  have hF j : MeasurableSet (F j) :=
    (measurable_pathWalk j (hball ε)).inter (measurableSet_avoid (j + k) (hball ε))
  have h1 j : stepLaw μ {x | pathWalk j x ∈ Metric.ball 0 ε} *
      stepLaw μ {x | ∀ n ≥ k, pathWalk n x ∉ Metric.ball 0 (2 * ε)} ≤ stepLaw μ (F j) := by
    rw [← stepLaw_inter_shift μ j (A := {x | pathWalk j x ∈ Metric.ball 0 ε})
      (measurable_pathWalk_pastSteps le_rfl (hball ε)) (measurableSet_avoid k (hball _))]
    refine measure_mono fun x hx ↦ ⟨hx.1, fun n hn hmem ↦ ?_⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ n by omega)
    refine hx.2 i (by omega) ?_
    have h3 : pathWalk j x ∈ Metric.ball 0 ε := hx.1
    rw [pathWalk_add] at hmem
    rw [mem_ball_zero_iff] at h3 hmem ⊢
    have := norm_sub_le (pathWalk j x + pathWalk i fun l ↦ x (j + l)) (pathWalk j x)
    rw [add_sub_cancel_left] at this
    linarith
  have h2 : ∑' j, stepLaw μ (F j) ≤ k := by
    have : ∀ x, ∑' j, (F j).indicator (1 : (ℕ → E) → ℝ≥0∞) x ≤ k := by
      intro x
      by_cases hx : ∃ j, x ∈ F j
      · classical
        have hsupp : ∀ j ∉ Finset.Ico (Nat.find hx) (Nat.find hx + k),
            (F j).indicator (1 : (ℕ → E) → ℝ≥0∞) x = 0 := by
          intro j hj
          refine Set.indicator_of_notMem (fun hjF ↦ hj ?_) _
          refine Finset.mem_Ico.2 ⟨Nat.find_min' hx hjF, ?_⟩
          by_contra! hle
          exact (Nat.find_spec hx).2 j hle hjF.1
        rw [tsum_eq_sum hsupp]
        refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ ↦ Set.indicator_le_self' (by simp) x).trans ?_
        simp
      · push Not at hx
        simp [Set.indicator_of_notMem (hx _)]
    calc ∑' j, stepLaw μ (F j) = ∑' j, ∫⁻ x, (F j).indicator (1 : (ℕ → E) → ℝ≥0∞) x ∂stepLaw μ :=
          tsum_congr fun j ↦ (lintegral_indicator_one (hF j)).symm
      _ = ∫⁻ x, ∑' j, (F j).indicator (1 : (ℕ → E) → ℝ≥0∞) x ∂stepLaw μ :=
          (lintegral_tsum fun j ↦ (measurable_one.indicator (hF j)).aemeasurable).symm
      _ ≤ ∫⁻ _, (k : ℝ≥0∞) ∂stepLaw μ := lintegral_mono this
      _ = k := by simp
  have h3 : ∞ * stepLaw μ {x | ∀ n ≥ k, pathWalk n x ∉ Metric.ball 0 (2 * ε)} ≤ k := by
    rw [← h, ← ENNReal.tsum_mul_right]
    exact (ENNReal.tsum_le_tsum h1).trans h2
  by_contra hne
  rw [ENNReal.top_mul hne] at h3
  exact ENNReal.natCast_ne_top k (top_le_iff.1 h3)

private lemma ae_frequently_of_avoid {B : Set E}
    (h : ∀ k, stepLaw μ {x | ∀ n ≥ k, pathWalk n x ∉ B} = 0) :
    ∀ᵐ x ∂stepLaw μ, ∃ᶠ n in atTop, pathWalk n x ∈ B := by
  have h' : ∀ᵐ x ∂stepLaw μ, ∀ k, ¬ ∀ n ≥ k, pathWalk n x ∉ B :=
    ae_all_iff.2 fun k ↦ measure_eq_zero_iff_ae_notMem.1 (h k)
  filter_upwards [h'] with x hx
  refine frequently_atTop.2 fun k ↦ ?_
  have := hx k
  push Not at this
  exact this

/-- [kallenberg2021], Lemma 12.3, for the walk on the space of steps. -/
private lemma tsum_stepLaw_closedBall_le {r ε : ℝ} (hr : 1 ≤ r) (hε : 0 < ε) :
    ∑' n, stepLaw μ {x | pathWalk n x ∈ Metric.closedBall 0 (r * ε)} ≤
      5 ^ Module.finrank ℝ E * ENNReal.ofReal (r ^ Module.finrank ℝ E) *
        ∑' n, stepLaw μ {x | pathWalk n x ∈ Metric.closedBall 0 ε} := by
  obtain ⟨t, htc, ht⟩ := exists_finset_cover E hr hε
  have hc (c : E) (δ : ℝ) : MeasurableSet (Metric.closedBall c δ) := Metric.isClosed_closedBall.measurableSet
  calc ∑' n, stepLaw μ {x | pathWalk n x ∈ Metric.closedBall 0 (r * ε)}
      ≤ ∑' n, ∑ c ∈ t, stepLaw μ {x | pathWalk n x ∈ Metric.closedBall c (ε / 2)} := by
        refine ENNReal.tsum_le_tsum fun n ↦ ?_
        refine (measure_mono fun x hx ↦ ?_).trans (measure_biUnion_finset_le _ _)
        obtain ⟨c, hct, hxc⟩ := Set.mem_iUnion₂.1 (ht hx)
        exact Set.mem_iUnion₂.2 ⟨c, hct, hxc⟩
    _ = ∑ c ∈ t, ∑' n, stepLaw μ {x | pathWalk n x ∈ Metric.closedBall c (ε / 2)} :=
        Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable
    _ ≤ ∑ c ∈ t, ∑' n, stepLaw μ {x | pathWalk n x ∈ Metric.closedBall 0 ε} := by
        refine Finset.sum_le_sum fun c _ ↦ tsum_stepLaw_mem_le μ (hc _ _) (hc _ _) fun x hx y hy ↦ ?_
        rw [mem_closedBall_zero_iff, ← dist_eq_norm]
        have h1 : dist x c ≤ ε / 2 := hx
        have h2 : dist y c ≤ ε / 2 := hy
        linarith [dist_triangle_right y x c]
    _ = t.card * ∑' n, stepLaw μ {x | pathWalk n x ∈ Metric.closedBall 0 ε} := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

private lemma aemeasurable_pathWalk (n : ℕ) : AEMeasurable (pathWalk n) (stepLaw μ) :=
  (measurable_pathWalk n).aemeasurable

private lemma isBoundedlyFinite_of_tsum_ne_top {ε : ℝ} (hε : 0 < ε)
    (h : ∑' n, stepLaw μ {x | pathWalk n x ∈ Metric.ball 0 ε} ≠ ∞) :
    (occupationIntensity pathWalk (stepLaw μ)).IsBoundedlyFinite := by
  refine ⟨fun B hB ↦ ?_⟩
  obtain ⟨R, hR⟩ := hB.subset_closedBall 0
  have hε2 : 0 < ε / 2 := by positivity
  have hsub : B ⊆ Metric.closedBall 0 (max 1 (R / (ε / 2)) * (ε / 2)) := by
    refine hR.trans (Metric.closedBall_subset_closedBall ?_)
    rw [← div_le_iff₀ hε2]
    exact le_max_right _ _
  refine (measure_mono hsub).trans_lt ?_
  rw [occupationIntensity_apply (aemeasurable_pathWalk μ) Metric.isClosed_closedBall.measurableSet]
  refine (tsum_stepLaw_closedBall_le μ (le_max_left _ _) hε2).trans_lt ?_
  refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by simp)) ENNReal.ofReal_lt_top) ?_
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n ↦ measure_mono fun x hx ↦ ?_) h.lt_top
  exact Metric.closedBall_subset_ball (by linarith) hx

/-- If `y` is recurrent and `x` belongs to the support of the intensity, then `y - x` is recurrent.
-/
private lemma sub_mem_recurrenceSet {x y : E} (hy : y ∈ recurrenceSet pathWalk (stepLaw μ))
    (hx : x ∈ (occupationIntensity pathWalk (stepLaw μ)).support) :
    y - x ∈ recurrenceSet pathWalk (stepLaw μ) := by
  rw [mem_recurrenceSet_iff] at hy ⊢
  intro ε hε
  have hball (c : E) (δ : ℝ) : MeasurableSet (Metric.ball c δ) := Metric.isOpen_ball.measurableSet
  have hε2 : 0 < ε / 2 := by positivity
  have hpos := (Measure.mem_support_iff_forall x).1 hx _ (Metric.ball_mem_nhds x hε2)
  rw [occupationIntensity_apply (aemeasurable_pathWalk μ) (hball _ _)] at hpos
  obtain ⟨k, hk⟩ : ∃ k, stepLaw μ {z | pathWalk k z ∈ Metric.ball x (ε / 2)} ≠ 0 := by
    by_contra! h0
    simp only [h0, tsum_zero, lt_irrefl] at hpos
  refine ae_frequently_of_avoid μ fun j ↦ ?_
  have hprod : stepLaw μ {z | pathWalk k z ∈ Metric.ball x (ε / 2)} *
      stepLaw μ {z | ∀ n ≥ j, pathWalk n z ∉ Metric.ball (y - x) ε} = 0 := by
    rw [← stepLaw_inter_shift μ k (A := {z | pathWalk k z ∈ Metric.ball x (ε / 2)})
      (measurable_pathWalk_pastSteps le_rfl (hball _ _)) (measurableSet_avoid j (hball _ _))]
    refine measure_mono_null (fun z hz ↦ ?_) (hy (ε / 2) hε2)
    intro hfreq
    obtain ⟨n, hn, hmem⟩ := frequently_atTop.1 hfreq (k + j)
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
    refine hz.2 i (by omega) ?_
    have h3 : pathWalk k z ∈ Metric.ball x (ε / 2) := hz.1
    rw [pathWalk_add] at hmem
    rw [mem_ball_iff_norm] at h3 hmem ⊢
    have := norm_sub_le ((pathWalk k z + pathWalk i fun l ↦ z (k + l)) - y) (pathWalk k z - x)
    have h4 : (pathWalk i fun l ↦ z (k + l)) - (y - x) =
        ((pathWalk k z + pathWalk i fun l ↦ z (k + l)) - y) - (pathWalk k z - x) := by abel
    rw [h4]
    linarith
  exact (mul_eq_zero.1 hprod).resolve_left hk

private lemma recurrenceSet_subset_support :
    recurrenceSet pathWalk (stepLaw μ) ⊆ (occupationIntensity pathWalk (stepLaw μ)).support := by
  intro x hx
  rw [mem_recurrenceSet_iff] at hx
  refine Metric.nhds_basis_ball.mem_measureSupport.2 fun ε hε ↦ pos_iff_ne_zero.2 fun h0 ↦ ?_
  rw [occupationIntensity_apply (aemeasurable_pathWalk μ) Metric.isOpen_ball.measurableSet,
    ENNReal.tsum_eq_zero] at h0
  have h1 : ∀ᵐ z ∂stepLaw μ, ∀ n, pathWalk n z ∉ Metric.ball x ε :=
    ae_all_iff.2 fun n ↦ measure_eq_zero_iff_ae_notMem.1 (h0 n)
  obtain ⟨z, hz1, hz2⟩ := (h1.and (hx ε hε)).exists
  obtain ⟨n, hn⟩ := hz2.exists
  exact hz1 n hn

/-- [kallenberg2021], Theorem 12.1, for the walk on the space of steps, without the exclusion of the
two cases. -/
private lemma pathWalk_dichotomy :
    (IsRecurrentWalk pathWalk (stepLaw μ) ∧
        recurrenceSet pathWalk (stepLaw μ) = (occupationIntensity pathWalk (stepLaw μ)).support ∧
        ∃ G : AddSubgroup E, (G : Set E) = recurrenceSet pathWalk (stepLaw μ) ∧ IsClosed (G : Set E)) ∨
      (IsTransientWalk pathWalk (stepLaw μ) ∧
        (occupationIntensity pathWalk (stepLaw μ)).IsBoundedlyFinite) := by
  by_cases h : ∃ ε > 0, ∑' n, stepLaw μ {x | pathWalk n x ∈ Metric.ball 0 ε} ≠ ∞
  · obtain ⟨ε, hε, h⟩ := h
    have hf := isBoundedlyFinite_of_tsum_ne_top μ hε h
    exact Or.inr ⟨isTransientWalk_of_isBoundedlyFinite (aemeasurable_pathWalk μ) hf, hf⟩
  · push Not at h
    left
    set A := recurrenceSet pathWalk (stepLaw μ) with hA
    have h0 : (0 : E) ∈ A := by
      refine mem_recurrenceSet_iff.2 fun ε hε ↦ ae_frequently_of_avoid μ fun k ↦ ?_
      have := stepLaw_avoid_eq_zero μ (h (ε / 2) (by positivity)) k
      rwa [mul_div_cancel₀ ε two_ne_zero] at this
    have hAS : A ⊆ (occupationIntensity pathWalk (stepLaw μ)).support := recurrenceSet_subset_support μ
    have hneg {x : E} (hx : x ∈ (occupationIntensity pathWalk (stepLaw μ)).support) : -x ∈ A := by
      simpa using sub_mem_recurrenceSet μ h0 hx
    have hSA : A = (occupationIntensity pathWalk (stepLaw μ)).support := by
      refine hAS.antisymm fun x hx ↦ ?_
      simpa using hneg (hAS (hneg hx))
    refine ⟨isRecurrentWalk_iff_ae_occupationMeasure_ball_eq_top.2 h0, hSA,
      { carrier := A
        zero_mem' := h0
        add_mem' := fun {x y} hx hy ↦ by
          simpa using sub_mem_recurrenceSet μ hx (hAS (hneg (hAS hy)))
        neg_mem' := fun {x} hx ↦ hneg (hAS hx) }, rfl, ?_⟩
    change IsClosed A
    rw [hSA]
    exact Measure.isClosed_support

end Path

/-! ### 12.1 and 12.3 -/

section Items

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {X : ℕ → Ω → E}

/-- A random walk has the law of the walk on the space of steps. -/
private lemma exists_identDistrib_pathWalk (hX : IsRandomWalk X P) :
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧
      IdentDistrib (fun ω n ↦ X n ω) (fun x n ↦ pathWalk n x) P (stepLaw μ) := by
  let ξ : ℕ → Ω → E := fun n ω ↦ X (n + 1) ω - X n ω
  have hξ n : AEMeasurable (ξ n) P := (hX.identDistrib_step n).aemeasurable_fst
  let μ : Measure E := P.map (ξ 0)
  have hμ : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (P.map (ξ 0)))
  refine ⟨μ, hμ, ?_⟩
  have h1 : IdentDistrib (fun ω n ↦ ξ n ω) (fun (x : ℕ → E) n ↦ x n) P (stepLaw μ) := by
    refine IdentDistrib.pi (Y := fun n (x : ℕ → E) ↦ x n)
      (fun n ↦ ⟨hξ n, (measurable_pi_apply n).aemeasurable, ?_⟩) hX.iIndepFun_step
      (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id)
    rw [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) n).map_eq]
    exact (hX.identDistrib_step n).map_eq
  have h2 := h1.comp (u := fun x n ↦ pathWalk n x) (Measurable.of_eval measurable_pathWalk)
  refine IdentDistrib.trans (IdentDistrib.symm (IdentDistrib.of_ae_eq h2.aemeasurable_fst ?_)) h2
  filter_upwards [hX.zero_ae] with ω hω
  funext n
  simp only [Function.comp_apply, pathWalk, ξ]
  rw [Finset.sum_range_sub (fun i ↦ X i ω), hω, sub_zero]

/-- [kallenberg2021], Theorem 12.1: for a random walk, exactly one of two cases occurs. (i) `X` is
recurrent, its recurrence set is the support of `E ξ`, and this set is a closed additive subgroup.
(ii) `X` is transient and `E ξ` is locally finite. -/
theorem recurrence_dichotomy (hX : IsRandomWalk X P) :
    Xor (IsRecurrentWalk X P ∧ recurrenceSet X P = (occupationIntensity X P).support ∧
        ∃ G : AddSubgroup E, (G : Set E) = recurrenceSet X P ∧ IsClosed (G : Set E))
      (IsTransientWalk X P ∧ (occupationIntensity X P).IsBoundedlyFinite) := by
  obtain ⟨μ, hμ, h⟩ := exists_identDistrib_pathWalk hX
  have hc := isRecurrentWalk_and_isTransientWalk_congr h
  have hd := pathWalk_dichotomy μ
  rw [← hc.1, ← hc.2, ← recurrenceSet_congr h, ← occupationIntensity_congr h] at hd
  rcases hd with hd | hd
  · exact Or.inl ⟨hd, fun h' ↦ not_isRecurrentWalk_and_isTransientWalk hd.1 h'.1⟩
  · exact Or.inr ⟨hd, fun h' ↦ not_isRecurrentWalk_and_isTransientWalk h'.1 hd.1⟩

/-- [kallenberg2021], Theorem 12.1, in the form used later: a random walk is transient iff it is not
recurrent, and iff `E ξ` is locally finite. -/
theorem isTransientWalk_iff_not_isRecurrentWalk_and_iff_isBoundedlyFinite (hX : IsRandomWalk X P) :
    (IsTransientWalk X P ↔ ¬ IsRecurrentWalk X P) ∧
      (IsTransientWalk X P ↔ (occupationIntensity X P).IsBoundedlyFinite) := by
  have hm n : AEMeasurable (X n) P := by
    obtain ⟨μ, hμ, h⟩ := exists_identDistrib_pathWalk hX
    exact (h.comp (measurable_pi_apply n)).aemeasurable_fst
  have hd := (recurrence_dichotomy hX).or
  refine ⟨⟨fun ht hr ↦ not_isRecurrentWalk_and_isTransientWalk hr ht, fun hr ↦ ?_⟩, fun ht ↦ ?_,
    isTransientWalk_of_isBoundedlyFinite hm⟩
  · exact (hd.resolve_left fun h ↦ hr h.1).1
  · exact (hd.resolve_left fun h ↦ not_isRecurrentWalk_and_isTransientWalk h.1 ht).2

/-- [kallenberg2021], Lemma 12.3: for `r ≥ 1` and `ε > 0`, the expected number of visits to the
closed ball of radius `r ε` is at most `c r ^ d` times the one for the radius `ε`. The constant
`c = 5 ^ d` only depends on the dimension `d` of the space. Both sums may be infinite. -/
theorem tsum_measure_norm_le_mul_le {r ε : ℝ} (hX : IsRandomWalk X P) (hr : 1 ≤ r) (hε : 0 < ε) :
    ∑' n, P {ω | ‖X n ω‖ ≤ r * ε} ≤
      5 ^ Module.finrank ℝ E * ENNReal.ofReal (r ^ Module.finrank ℝ E) * ∑' n, P {ω | ‖X n ω‖ ≤ ε} := by
  obtain ⟨μ, hμ, h⟩ := exists_identDistrib_pathWalk hX
  have key (R : ℝ) (n : ℕ) : P {ω | ‖X n ω‖ ≤ R} = stepLaw μ {x | pathWalk n x ∈ Metric.closedBall 0 R} := by
    have h' := (h.comp (measurable_pi_apply n)).measure_mem_eq
      (Metric.isClosed_closedBall (x := (0 : E)) (ε := R)).measurableSet
    rw [← Set.preimage_ofPred_eq (p := fun x : E ↦ x ∈ Metric.closedBall 0 R) (f := pathWalk n)]
    refine Eq.trans (congrArg P ?_) h'
    ext ω
    simp
  simp_rw [key]
  exact tsum_stepLaw_closedBall_le μ hr hε

end Items

end Kallenberg.Internal.RandomWalk
