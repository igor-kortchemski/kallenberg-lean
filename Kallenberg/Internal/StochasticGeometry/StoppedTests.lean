/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
public import Kallenberg.StochasticCalculus.LocalMartingales
public import Kallenberg.Internal.StochasticEquations.MartingaleProblemFiltration

/-! # Auxiliary results: Canonical localization and transfer

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.RateProblemLaws`.

A countable family of tests `f i`, with densities `g i`, on a Polish space `Z` defines a local
martingale problem for continuous paths: the processes `f i (X t) - f i (X 0) - ∫_0^t g i (X r) dr`
are local martingales. Stopped when their absolute value exceeds an integer, they are bounded
martingales, and this is a property of the law of `X`, for the raw filtration of the evaluations. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory ContinuousMap
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticGeometry.StoppedTests

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-! ### Definitions -/

/-- The data of a local martingale problem with countably many tests: a measurable set `good` of
continuous paths, continuous functions `f i` and measurable functions `g i` on the state space. -/
structure Spec (Z : Type*) [TopologicalSpace Z] [MeasurableSpace Z] where
  /-- The set of the admissible paths. -/
  good : Set C(ℝ≥0, Z)
  /-- The set of the admissible paths is measurable. -/
  mg : MeasurableSet good
  /-- The test functions. -/
  f : ℕ → C(Z, ℝ)
  /-- The densities of the compensators of the test functions. -/
  g : ℕ → Z → ℝ
  /-- The densities are measurable. -/
  mg' : ∀ i, Measurable (g i)

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]

/-- The test process `f i (p t) - f i (p 0) - ∫_0^t g i (p r) dr` of the path `p`. -/
noncomputable def val (D : Spec Z) (i : ℕ) (t : ℝ≥0) (p : C(ℝ≥0, Z)) : ℝ :=
  D.f i (p t) - D.f i (p 0) - ∫ r in Set.Ioc 0 t, D.g i (p r) ∂lebesgueNNReal

/-- The path `p` is admissible, and all the densities are integrable along `p` on bounded intervals.
-/
def IsOK (D : Spec Z) (p : C(ℝ≥0, Z)) : Prop :=
  p ∈ D.good ∧ ∀ i t, IntegrableOn (fun r ↦ D.g i (p r)) (Set.Ioc 0 t) lebesgueNNReal

/-- The random path `X` solves the problem `D` for the filtration `𝓕`: it is adapted, almost surely
admissible with integrable densities, and all its test processes are continuous local martingales.
-/
def IsRuns {Ω : Type*} {m : MeasurableSpace Ω} (D : Spec Z) (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : Ω → C(ℝ≥0, Z)) : Prop :=
  Adapted 𝓕 (fun t ω ↦ X ω t) ∧ (∀ᵐ ω ∂P, IsOK D (X ω)) ∧ ∀ i, IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ val D i t (X ω))

/-- The measure `Q` on the path space solves the problem `D`: it is a probability measure, and the
canonical path solves `D` for the augmentation of the filtration of the evaluations. -/
def IsLaw [BorelSpace Z] (D : Spec Z) (Q : Measure C(ℝ≥0, Z)) : Prop :=
  IsProbabilityMeasure Q ∧ IsRuns (Ω := NullMeasurableSpace C(ℝ≥0, Z) Q) D ((evalFiltration Z).augmentation Q) Q.completion id

/-- The infimum of the rational times when the absolute value of the test process `i` exceeds `n`,
equal to `∞` if there are none. -/
noncomputable def hit (D : Spec Z) (i n : ℕ) (p : C(ℝ≥0, Z)) : WithTop ℝ≥0 :=
  ⨅ q : ℚ≥0, ⨅ (_ : n < |val D i q p|), ((q : ℝ≥0) : WithTop ℝ≥0)

/-! ### The test processes along a fixed path -/

section Paths

variable {D : Spec Z} {i n : ℕ} {t : ℝ≥0} {p : C(ℝ≥0, Z)}

/-- The test processes start at `0`. -/
@[simp] theorem val_zero (D : Spec Z) (i : ℕ) (p : C(ℝ≥0, Z)) : val D i 0 p = 0 := by
  simp [val]

/-- If the densities are integrable along the path, the test processes are continuous. -/
theorem continuous_val (h : IsOK D p) (i : ℕ) : Continuous fun t ↦ val D i t p :=
  (((D.f i).continuous.comp p.continuous).sub continuous_const).sub
    (Kallenberg.Internal.StochasticEquations.continuous_integral_Ioc (h.2 i))

/-- The time `hit D i n` is less than `t` iff the test process exceeds `n` at a rational time before
`t`. -/
theorem hit_lt_iff : hit D i n p < t ↔ ∃ q : ℚ≥0, n < |val D i q p| ∧ (q : ℝ≥0) < t := by
  simp only [hit, iInf_lt_iff, WithTop.coe_lt_coe, exists_prop]

/-- The times `hit D i n` are nondecreasing in `n`. -/
theorem hit_mono (D : Spec Z) (i : ℕ) (p : C(ℝ≥0, Z)) : Monotone fun n ↦ hit D i n p := by
  intro k n hkn
  refine le_iInf₂ fun q hq ↦ iInf₂_le q ?_
  exact lt_of_le_of_lt (Nat.cast_le.2 hkn) hq

/-- Strictly before the time `hit D i n` the test process is bounded by `n`. -/
theorem abs_val_le_of_lt_hit (h : IsOK D p) (ht : (t : WithTop ℝ≥0) < hit D i n p) : |val D i t p| ≤ n := by
  by_contra! hlt
  have hU : IsOpen {s : ℝ≥0 | (n : ℝ) < |val D i s p| ∧ (s : WithTop ℝ≥0) < hit D i n p} :=
    (isOpen_lt continuous_const (continuous_val h i).abs).inter (isOpen_lt WithTop.continuous_coe continuous_const)
  have hU' : {s : ℝ≥0 | (n : ℝ) < |val D i s p| ∧ (s : WithTop ℝ≥0) < hit D i n p} ∈ 𝓝[>] t :=
    mem_nhdsWithin_of_mem_nhds (hU.mem_nhds ⟨hlt, ht⟩)
  obtain ⟨u, htu, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU'
  obtain ⟨q, hq0, hq1, hq2⟩ := (NNReal.lt_iff_exists_rat_btwn _ _).1 htu
  lift q to ℚ≥0 using hq0
  have hq : Real.toNNReal ((q : ℚ) : ℝ) = (q : ℝ≥0) := by
    have hc : ((q : ℚ) : ℝ) = ((q : ℝ≥0) : ℝ) := Rat.cast_nnratCast q
    rw [hc, Real.toNNReal_coe]
  rw [hq] at hq1 hq2
  obtain ⟨h1, h2⟩ := hu ⟨hq1, hq2⟩
  exact absurd (iInf₂_le (f := fun (q : ℚ≥0) (_ : n < |val D i q p|) ↦ ((q : ℝ≥0) : WithTop ℝ≥0)) q h1) (not_le.2 h2)

/-- Up to and including the time `hit D i n` the test process is bounded by `n`. -/
theorem abs_val_le_of_le_hit (h : IsOK D p) (ht : (t : WithTop ℝ≥0) ≤ hit D i n p) : |val D i t p| ≤ n := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  have h1 : Tendsto (fun s ↦ |val D i s p|) (𝓝[<] t) (𝓝 |val D i t p|) :=
    (continuous_val h i).abs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht0⟩
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact abs_val_le_of_lt_hit h ((WithTop.coe_lt_coe.2 (show s < t from hs)).trans_le ht)

/-- The test process stopped at `hit D i n` is bounded by `n`. -/
theorem abs_stoppedProcess_le (h : IsOK D p) (i n : ℕ) (t : ℝ≥0) : |stoppedProcess (val D i) (hit D i n) t p| ≤ n :=
  abs_val_le_of_le_hit h ((Kallenberg.Internal.StochasticCalculus.coe_untopA_min t _).trans_le (min_le_right _ _))

/-- If the densities are integrable along the path, the times `hit D i n` tend to `∞`. -/
theorem tendsto_hit (h : IsOK D p) (i : ℕ) : Tendsto (fun n ↦ hit D i n p) atTop (𝓝 ⊤) := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ absurd hc not_top_lt⟩
  obtain ⟨t, rfl⟩ := WithTop.ne_top_iff_exists.1 hc.ne
  obtain ⟨C, hC⟩ := Kallenberg.Internal.StochasticCalculus.exists_abs_le_of_continuous (continuous_val h i) (t + 1)
  obtain ⟨n, hn⟩ := exists_nat_ge C
  filter_upwards [eventually_ge_atTop n] with k hk
  refine (WithTop.coe_lt_coe.2 (lt_add_one t)).trans_le (not_lt.1 fun hlt ↦ ?_)
  obtain ⟨q, hq, hqt⟩ := hit_lt_iff.1 hlt
  exact absurd hq (not_lt.2 ((hC q hqt.le).trans (hn.trans (Nat.cast_le.2 hk))))

end Paths

/-! ### Measurability -/

section Measurability

variable [PolishSpace Z] [BorelSpace Z]

/-- The evaluation process is strongly progressive for the raw filtration of the evaluations. -/
theorem isStronglyProgressive_eval : IsStronglyProgressive (evalFiltration Z) fun (t : ℝ≥0) (p : C(ℝ≥0, Z)) ↦ p t := by
  have h : Adapted (evalFiltration Z) fun s (p : C(ℝ≥0, Z)) ↦ p s := fun s ↦
    measurable_iff_comap_le.2 (Kallenberg.Internal.StochasticEquations.comap_eval_le s)
  exact h.stronglyAdapted.isStronglyProgressive_of_continuous fun p ↦ p.continuous

/-- The densities along the path are strongly progressive. -/
theorem isStronglyProgressive_density (D : Spec Z) (i : ℕ) :
    IsStronglyProgressive (evalFiltration Z) fun (t : ℝ≥0) (p : C(ℝ≥0, Z)) ↦ D.g i (p t) := fun t ↦
  ((D.mg' i).comp (isStronglyProgressive_eval t).measurable).stronglyMeasurable

/-- The test processes are strongly progressive for the raw filtration of the evaluations. -/
theorem isStronglyProgressive_val (D : Spec Z) (i : ℕ) : IsStronglyProgressive (evalFiltration Z) (val D i) := by
  have h0 : IsStronglyProgressive (evalFiltration Z) fun (_ : ℝ≥0) (p : C(ℝ≥0, Z)) ↦ D.f i (p 0) :=
    StronglyAdapted.isStronglyProgressive_of_continuous
      (fun t ↦ ((D.f i).continuous.comp_stronglyMeasurable (isStronglyProgressive_eval.stronglyAdapted 0)).mono
        ((evalFiltration Z).mono zero_le)) fun p ↦ continuous_const
  have h1 : IsStronglyProgressive (evalFiltration Z) fun (t : ℝ≥0) (p : C(ℝ≥0, Z)) ↦ D.f i (p t) := fun t ↦
    (D.f i).continuous.comp_stronglyMeasurable (isStronglyProgressive_eval t)
  exact fun t ↦ ((h1 t).sub (h0 t)).sub
    (Kallenberg.Internal.StochasticEquations.isStronglyProgressive_integral_Ioc (isStronglyProgressive_density D i) t)

/-- The event `hit D i n < t` belongs to the raw past at time `t`. -/
theorem measurableSet_hit_lt (D : Spec Z) (i n : ℕ) (t : ℝ≥0) : MeasurableSet[evalFiltration Z t] {p | hit D i n p < t} := by
  have h : {p : C(ℝ≥0, Z) | hit D i n p < t} = ⋃ q : ℚ≥0, ⋃ (_ : (q : ℝ≥0) < t), {p | (n : ℝ) < |val D i q p|} := by
    ext p
    simp only [Set.mem_ofPred_eq, hit_lt_iff, Set.mem_iUnion, exists_prop]
    exact exists_congr fun q ↦ and_comm
  rw [h]
  refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun hq ↦ (evalFiltration Z).mono hq.le _ ?_
  let _ : MeasurableSpace C(ℝ≥0, Z) := evalFiltration Z q
  exact measurableSet_lt measurable_const (continuous_abs.measurable.comp ((isStronglyProgressive_val D i).stronglyAdapted q).measurable)

/-- The test processes stopped at the times `hit D i n` are adapted to the raw filtration of the
evaluations. -/
theorem stronglyAdapted_stoppedProcess (D : Spec Z) (i n : ℕ) :
    StronglyAdapted (evalFiltration Z) (stoppedProcess (val D i) (hit D i n)) := by
  intro t
  let _ : MeasurableSpace C(ℝ≥0, Z) := evalFiltration Z t
  have hle (p : C(ℝ≥0, Z)) : (min (t : WithTop ℝ≥0) (hit D i n p)).untopA ≤ t :=
    WithTop.coe_le_coe.1 ((Kallenberg.Internal.StochasticCalculus.coe_untopA_min t _).trans_le (min_le_left _ _))
  have hm : Measurable fun p : C(ℝ≥0, Z) ↦ (min (t : WithTop ℝ≥0) (hit D i n p)).untopA := by
    refine measurable_of_Iio fun s ↦ ?_
    have h : (fun p : C(ℝ≥0, Z) ↦ (min (t : WithTop ℝ≥0) (hit D i n p)).untopA) ⁻¹' Set.Iio s = {p | t < s ∨ hit D i n p < s} := by
      ext p
      rw [Set.mem_preimage, Set.mem_Iio, ← WithTop.coe_lt_coe, Kallenberg.Internal.StochasticCalculus.coe_untopA_min, min_lt_iff, WithTop.coe_lt_coe]
      rfl
    rw [h]
    by_cases hts : t < s
    · simp [hts]
    · simp only [hts, false_or]
      exact (evalFiltration Z).mono (not_lt.1 hts) _ (measurableSet_hit_lt D i n s)
  exact (isStronglyProgressive_val D i t).comp_measurable ((hm.subtype_mk (h := hle)).prodMk measurable_id)

/-- The set of the admissible paths with integrable densities is measurable. -/
theorem measurableSet_ok (D : Spec Z) : MeasurableSet {p | IsOK D p} := by
  have h : {p | IsOK D p} = D.good ∩ ⋂ i : ℕ, ⋂ k : ℕ, {p | ∫⁻ r in Set.Ioc 0 (k : ℝ≥0), ‖D.g i (p r)‖ₑ ∂lebesgueNNReal < ∞} := by
    ext p
    simp only [IsOK, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ⟨fun hp k ↦ hasFiniteIntegral_iff_enorm.1 (hp k).2, fun hp t ↦ ?_⟩
    obtain ⟨k, hk⟩ := exists_nat_ge t
    exact (Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top ((D.mg' i).comp p.continuous.measurable) (hp k)).mono_set
      (Set.Ioc_subset_Ioc_right hk)
  rw [h]
  refine D.mg.inter (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun k ↦ measurableSet_lt ?_ measurable_const)
  have h1 : IsProgressive (evalFiltration Z) fun (t : ℝ≥0) (p : C(ℝ≥0, Z)) ↦ ‖D.g i (p t)‖ₑ := fun t ↦
    measurable_enorm.comp (isStronglyProgressive_density D i t).measurable
  exact ((Kallenberg.Internal.StochasticEquations.isProgressive_lintegral_Ioc h1).adapted k).mono ((evalFiltration Z).le _) le_rfl

end Measurability

/-! ### Solutions on a filtered space -/

section Solutions

variable [PolishSpace Z] [BorelSpace Z] {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} {P : Measure Ω} {D : Spec Z}
  {X : Ω → C(ℝ≥0, Z)}

omit [PolishSpace Z] in
/-- An adapted random path is measurable from the past `𝓕 t` to the raw past of the evaluations at
time `t`. -/
theorem measurable_evalFiltration (hX : Adapted 𝓕 fun t ω ↦ X ω t) (t : ℝ≥0) : Measurable[𝓕 t, evalFiltration Z t] X :=
  measurable_iff_comap_le.2 (Kallenberg.Internal.StochasticEquations.comap_evalFiltration_le hX t)

/-- For a right-continuous filtration, the times `hit D i n` along an adapted random path are
optional. -/
theorem isStoppingTime_hit [𝓕.IsRightContinuous] (hX : Adapted 𝓕 fun t ω ↦ X ω t) (D : Spec Z) (i n : ℕ) :
    IsStoppingTime 𝓕 fun ω ↦ hit D i n (X ω) :=
  isStoppingTime_of_measurableSet_lt_of_isRightContinuous fun t ↦ measurable_evalFiltration hX t (measurableSet_hit_lt D i n t)

/-- The test processes of a solution, stopped at the times `hit D i n`, are martingales. -/
theorem martingale_of_runs [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) (h : IsRuns D 𝓕 P X) (i n : ℕ) :
    Martingale (fun t ω ↦ stoppedProcess (val D i) (hit D i n) t (X ω)) 𝓕 P :=
  martingale_of_isLocalMartingale_of_bounded
    (isLocalMartingale_stoppedProcess h𝓕 (h.2.2 i).toIsLocalMartingale
      ((h.2.2 i).continuous.mono fun _ hω _ ↦ hω.continuousWithinAt) (isStoppingTime_hit h.1 D i n))
    (h.2.1.mono fun _ hω ↦ abs_stoppedProcess_le hω i n)

/-- If the test processes of an adapted random path, stopped at the times `hit D i n`, are
martingales, then the path is a solution. -/
theorem runs_of_martingale [𝓕.IsRightContinuous] (hX : Adapted 𝓕 fun t ω ↦ X ω t) (ho : ∀ᵐ ω ∂P, IsOK D (X ω))
    (h : ∀ i n, Martingale (fun t ω ↦ stoppedProcess (val D i) (hit D i n) t (X ω)) 𝓕 P) : IsRuns D 𝓕 P X := by
  refine ⟨hX, ho, fun i ↦ ⟨⟨fun t ↦ ?_, fun n ω ↦ hit D i n (X ω), ⟨⟨isStoppingTime_hit hX D i, ?_⟩, ?_⟩, fun n ↦ ?_⟩, ?_⟩⟩
  · exact ((isStronglyProgressive_val D i).stronglyAdapted t).comp_measurable (measurable_evalFiltration hX t)
  · exact ho.mono fun ω hω ↦ tendsto_hit hω i
  · exact .of_forall fun ω ↦ hit_mono D i (X ω)
  · convert h i n using 1
    funext t ω
    rw [val_zero, sub_zero]
    rfl
  · exact ho.mono fun ω hω ↦ continuous_val hω i

/-- The local martingale problem in terms of bounded martingales: a probability measure `Q` on the
path space, under which almost every path is admissible with integrable densities, solves the
problem `D` iff all test processes, stopped at the times `hit D i n`, are martingales for the raw
filtration of the evaluations. -/
theorem bounded (D : Spec Z) (Q : Measure C(ℝ≥0, Z)) [IsProbabilityMeasure Q] (ho : ∀ᵐ p ∂Q, IsOK D p) :
    IsLaw D Q ↔ ∀ i n, Martingale (stoppedProcess (val D i) (hit D i n)) (evalFiltration Z) Q := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := Kallenberg.augmentation_isLeast (evalFiltration Z) Q
  have hQ : IsProbabilityMeasure Q.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion Q
  refine ⟨fun h i n ↦ ?_, fun h ↦ ⟨inferInstance, ?_⟩⟩
  · exact Kallenberg.Internal.StochasticEquations.martingale_of_martingale_augmentation (martingale_of_runs h2 h.2 i n) h3
      (stronglyAdapted_stoppedProcess D i n)
  · refine runs_of_martingale (fun t ↦ ?_) ho fun i n ↦ ?_
    · exact ((isStronglyProgressive_eval (Z := Z)).stronglyAdapted t).measurable.mono (h3 t) le_rfl
    · exact Kallenberg.Internal.StochasticEquations.martingale_augmentation_of_continuous (m := (inferInstance : MeasurableSpace C(ℝ≥0, Z))) (P := Q)
        (𝓕 := evalFiltration Z) (h i n) (ho.mono fun p hp ↦ Kallenberg.Internal.StochasticCalculus.continuous_stoppedProcess (continuous_val hp i) (hit D i n))

/-- The law of a solution of the problem `D`, on any filtered probability space, solves the problem
`D`. -/
theorem map [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {D : Spec Z} {X : Ω → C(ℝ≥0, Z)}
    (h : IsRuns D 𝓕 P X) : IsLaw D (P.map X) := by
  have hX : Measurable X := ContinuousMap.measurable_iff_eval.2 fun t ↦ (h.1 t).mono (𝓕.le t) le_rfl
  have hP : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  exact (bounded D _ ((ae_map_iff hX.aemeasurable (measurableSet_ok D)).2 h.2.1)).2 fun i n ↦
    Kallenberg.Internal.StochasticEquations.martingale_map hX (measurable_evalFiltration h.1) (stronglyAdapted_stoppedProcess D i n)
      (martingale_of_runs h𝓕 h i n)

end Solutions

end Kallenberg.Internal.StochasticGeometry.StoppedTests
