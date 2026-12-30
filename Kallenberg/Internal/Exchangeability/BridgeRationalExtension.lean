/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.RationalTimes
public import Mathlib.Data.NNRat.Encodable
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.Topology.UniformSpace.HeineCantor

/-! # The continuous extension of a function of the rational times

For a function `x` on `ℚ≥0` with values in a Banach space, the function `extendRat x` on `ℝ≥0`
depends measurably on `x`. It is a continuous extension of `x` if `x` is uniformly continuous on
every bounded set, the property `IsRatUniformContinuous`. This property holds for the restriction of
a continuous function to `ℚ≥0`, and it defines a measurable set of functions, for the product
σ-field. -/

@[expose] public section

open Filter MeasureTheory
open scoped NNReal Topology

namespace Kallenberg.Internal.Exchangeability

/-- Every nonnegative real number is the limit of a sequence of nonnegative rational numbers. -/
theorem exists_seq_tendsto_nnratCast (t : ℝ≥0) :
    ∃ r : ℕ → ℚ≥0, Tendsto (fun k ↦ (r k : ℝ≥0)) atTop (𝓝 t) := by
  obtain ⟨x, hx, hxt⟩ := mem_closure_iff_seq_limit.1
    (Kallenberg.Internal.LevyProcesses.denseRange_nnratCast t)
  choose r hr using hx
  exact ⟨r, by simpa only [hr] using hxt⟩

/-- A sequence of nonnegative rational numbers with the limit `t`. -/
noncomputable def ratSeq (t : ℝ≥0) : ℕ → ℚ≥0 :=
  Classical.choose (exists_seq_tendsto_nnratCast t)

/-- The sequence `ratSeq t` converges to `t`. -/
theorem tendsto_ratSeq (t : ℝ≥0) :
    Tendsto (fun k ↦ (ratSeq t k : ℝ≥0)) atTop (𝓝 t) :=
  Classical.choose_spec (exists_seq_tendsto_nnratCast t)

/-- The function `x` on `ℚ≥0` is uniformly continuous on every bounded set. The definition uses only
countably many conditions. -/
def IsRatUniformContinuous {E : Type*} [PseudoMetricSpace E] (x : ℚ≥0 → E) : Prop :=
  ∀ (n N : ℕ), ∃ m : ℕ, ∀ q r : ℚ≥0,
    ((q : ℝ≥0) : ℝ) ≤ N → ((r : ℝ≥0) : ℝ) ≤ N →
      dist ((q : ℝ≥0) : ℝ) ((r : ℝ≥0) : ℝ) < 1 / ((m : ℝ) + 1) →
        dist (x q) (x r) < 1 / ((n : ℝ) + 1)

/-- The sequence `ratSeq t` converges to `t`, as a sequence of real numbers. -/
theorem tendsto_coe_ratSeq (t : ℝ≥0) :
    Tendsto (fun k ↦ ((ratSeq t k : ℝ≥0) : ℝ)) atTop (𝓝 (t : ℝ)) :=
  NNReal.tendsto_coe.mpr (tendsto_ratSeq t)

/-- The set of the functions on `ℚ≥0` that are uniformly continuous on every bounded set is
measurable, for the product σ-field. -/
theorem measurableSet_isRatUniformContinuous {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] :
    MeasurableSet {x : ℚ≥0 → E | IsRatUniformContinuous x} := by
  let S : ℕ → ℕ → Set (ℚ≥0 → E) := fun n N ↦ ⋃ m : ℕ, ⋂ q : ℚ≥0, ⋂ r : ℚ≥0,
    {x | ((q : ℝ≥0) : ℝ) ≤ N → ((r : ℝ≥0) : ℝ) ≤ N →
      dist ((q : ℝ≥0) : ℝ) ((r : ℝ≥0) : ℝ) < 1 / ((m : ℝ) + 1) →
        dist (x q) (x r) < 1 / ((n : ℝ) + 1)}
  have hS : {x : ℚ≥0 → E | IsRatUniformContinuous x} = ⋂ n : ℕ, ⋂ N : ℕ, S n N := by
    ext x
    simp [IsRatUniformContinuous, S]
  rw [hS]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun N ↦ ?_
  refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun r ↦ ?_
  by_cases hq : ((q : ℝ≥0) : ℝ) ≤ N ∧ ((r : ℝ≥0) : ℝ) ≤ N ∧
      dist ((q : ℝ≥0) : ℝ) ((r : ℝ≥0) : ℝ) < 1 / ((m : ℝ) + 1)
  · have hmeas : Measurable fun x : ℚ≥0 → E ↦ dist (x q) (x r) := by fun_prop
    have hconst : Measurable fun _ : ℚ≥0 → E ↦ (1 / ((n : ℝ) + 1) : ℝ) := measurable_const
    have h := measurableSet_lt hmeas hconst
    have hset : {x : ℚ≥0 → E | ((q : ℝ≥0) : ℝ) ≤ N → ((r : ℝ≥0) : ℝ) ≤ N →
        dist ((q : ℝ≥0) : ℝ) ((r : ℝ≥0) : ℝ) < 1 / ((m : ℝ) + 1) →
          dist (x q) (x r) < 1 / ((n : ℝ) + 1)} =
        {x : ℚ≥0 → E | dist (x q) (x r) < 1 / ((n : ℝ) + 1)} := by
      ext x
      constructor
      · intro hh
        exact hh hq.1 hq.2.1 hq.2.2
      · intro hh _ _ _
        exact hh
    rw [hset]
    exact h
  · have hset : {x : ℚ≥0 → E | ((q : ℝ≥0) : ℝ) ≤ N → ((r : ℝ≥0) : ℝ) ≤ N →
        dist ((q : ℝ≥0) : ℝ) ((r : ℝ≥0) : ℝ) < 1 / ((m : ℝ) + 1) →
          dist (x q) (x r) < 1 / ((n : ℝ) + 1)} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro h1 h2 h3
      exact absurd ⟨h1, h2, h3⟩ hq
    rw [hset]
    exact MeasurableSet.univ

/-- The restriction of a continuous function to `ℚ≥0` is uniformly continuous on every bounded set.
-/
theorem isRatUniformContinuous_of_continuous {E : Type*} [PseudoMetricSpace E]
    {f : ℝ≥0 → E} (hf : Continuous f) :
    IsRatUniformContinuous (fun q : ℚ≥0 ↦ f (q : ℝ≥0)) := by
  intro n N
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hunif : UniformContinuousOn f (Set.Icc (0 : ℝ≥0) N) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hunif _ hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (K := ℝ) hδ
  refine ⟨m, fun q r hq hr hqr ↦ ?_⟩
  have hq' : (q : ℝ≥0) ∈ Set.Icc (0 : ℝ≥0) N := ⟨by positivity, by exact_mod_cast hq⟩
  have hr' : (r : ℝ≥0) ∈ Set.Icc (0 : ℝ≥0) N := ⟨by positivity, by exact_mod_cast hr⟩
  have hdist : dist (q : ℝ≥0) (r : ℝ≥0) < δ := by
    rw [NNReal.dist_eq]
    exact hqr.trans hm
  exact hδ' _ hq' _ hr' hdist

/-- The extension to `ℝ≥0` of a function `x` on `ℚ≥0`: the limit of `x` along the sequence
`ratSeq t`, an arbitrary value if there is no limit. -/
noncomputable def extendRat {E : Type*} [NormedAddCommGroup E]
    (x : ℚ≥0 → E) (t : ℝ≥0) : E :=
  limUnder atTop fun n ↦ x (ratSeq t n)

/-- The value `extendRat x t` is a measurable function of `x`, for the product σ-field. -/
theorem measurable_extendRat {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [TopologicalSpace.IsCompletelyMetrizableSpace E]
    (t : ℝ≥0) : Measurable fun x : ℚ≥0 → E ↦ extendRat x t := by
  classical
  have h : StronglyMeasurable fun x : ℚ≥0 → E ↦ extendRat x t := by
    refine StronglyMeasurable.limUnder (l := atTop) (f := fun n (x : ℚ≥0 → E) ↦ x (ratSeq t n)) ?_
    intro n
    exact ((measurable_pi_apply (ratSeq t n)).stronglyMeasurable).comp_measurable measurable_id
  exact h.measurable

private lemma exists_dist_lt_of_isRatUniformContinuous {E : Type*} [PseudoMetricSpace E] {x : ℚ≥0 → E} (hx : IsRatUniformContinuous x)
    {N : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q r : ℚ≥0, ((q : ℝ≥0) : ℝ) ≤ N → ((r : ℝ≥0) : ℝ) ≤ N →
      dist ((q : ℝ≥0) : ℝ) ((r : ℝ≥0) : ℝ) < δ → dist (x q) (x r) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℝ) hε
  obtain ⟨m, hm⟩ := hx n N
  refine ⟨1 / ((m : ℝ) + 1), by positivity, fun q r hq hr hqr ↦ ?_⟩
  exact (hm q r hq hr hqr).trans hn

private lemma eventually_ratSeq_le {t : ℝ≥0} {N : ℕ} (hN : (t : ℝ) < N) :
    ∀ᶠ k : ℕ in atTop, ((ratSeq t k : ℝ≥0) : ℝ) ≤ N :=
  (tendsto_coe_ratSeq t).eventually (Iic_mem_nhds hN)

/-- If `x` is uniformly continuous on every bounded set, then `x` converges to `extendRat x t` along
the sequence `ratSeq t`. -/
theorem tendsto_extendRat {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {x : ℚ≥0 → E} (hx : IsRatUniformContinuous x) (t : ℝ≥0) :
    Tendsto (fun k ↦ x (ratSeq t k)) atTop (𝓝 (extendRat x t)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t : ℝ)
  have hle : ∀ᶠ k : ℕ in atTop, ((ratSeq t k : ℝ≥0) : ℝ) ≤ N := eventually_ratSeq_le hN
  have hcauchy : CauchySeq fun k ↦ x (ratSeq t k) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := exists_dist_lt_of_isRatUniformContinuous (N := N) hx hε
    obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.1
      ((tendsto_coe_ratSeq t).eventually (Metric.ball_mem_nhds (t : ℝ) (half_pos hδ)))
    obtain ⟨K2, hK2⟩ := Filter.eventually_atTop.1 hle
    refine ⟨max K1 K2, fun m hm n hn ↦ ?_⟩
    have hm1 : dist ((ratSeq t m : ℝ≥0) : ℝ) (t : ℝ) < δ / 2 :=
      hK1 m (le_trans (le_max_left _ _) hm)
    have hn1 : dist ((ratSeq t n : ℝ≥0) : ℝ) (t : ℝ) < δ / 2 :=
      hK1 n (le_trans (le_max_left _ _) hn)
    have hm2 : ((ratSeq t m : ℝ≥0) : ℝ) ≤ N := hK2 m (le_trans (le_max_right _ _) hm)
    have hn2 : ((ratSeq t n : ℝ≥0) : ℝ) ≤ N := hK2 n (le_trans (le_max_right _ _) hn)
    have hmn : dist ((ratSeq t m : ℝ≥0) : ℝ) ((ratSeq t n : ℝ≥0) : ℝ) < δ := by
      calc dist ((ratSeq t m : ℝ≥0) : ℝ) ((ratSeq t n : ℝ≥0) : ℝ)
          ≤ dist ((ratSeq t m : ℝ≥0) : ℝ) (t : ℝ) +
              dist (t : ℝ) ((ratSeq t n : ℝ≥0) : ℝ) := dist_triangle _ _ _
        _ < δ / 2 + δ / 2 := add_lt_add hm1 (by simpa [dist_comm] using hn1)
        _ = δ := by ring
    exact hδ' (ratSeq t m) (ratSeq t n) hm2 hn2 hmn
  exact hcauchy.tendsto_limUnder

/-- If `x` is uniformly continuous on every bounded set, then `extendRat x` extends `x`. -/
theorem extendRat_coe {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {x : ℚ≥0 → E} (hx : IsRatUniformContinuous x) (q : ℚ≥0) :
    extendRat x (q : ℝ≥0) = x q := by
  have hconv := tendsto_extendRat hx (q : ℝ≥0)
  have hxq : Tendsto (fun k ↦ x (ratSeq (q : ℝ≥0) k)) atTop (𝓝 (x q)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (((q : ℝ≥0) : ℝ))
    obtain ⟨δ, hδ, hδ'⟩ := exists_dist_lt_of_isRatUniformContinuous (N := N) hx hε
    have hqN : ((q : ℝ≥0) : ℝ) ≤ N := le_of_lt hN
    have hle : ∀ᶠ k : ℕ in atTop, ((ratSeq (q : ℝ≥0) k : ℝ≥0) : ℝ) ≤ N :=
      eventually_ratSeq_le hN
    have hclose : ∀ᶠ k : ℕ in atTop,
        dist ((ratSeq (q : ℝ≥0) k : ℝ≥0) : ℝ) ((q : ℝ≥0) : ℝ) < δ :=
      (tendsto_coe_ratSeq (q : ℝ≥0)).eventually (Metric.ball_mem_nhds _ hδ)
    exact Filter.eventually_atTop.1 (by
      filter_upwards [hle, hclose] with k hk hcl
      exact hδ' (ratSeq (q : ℝ≥0) k) q hk hqN hcl)
  exact tendsto_nhds_unique hconv hxq

/-- If `x` is uniformly continuous on every bounded set, then `extendRat x` is continuous. -/
theorem continuous_extendRat {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {x : ℚ≥0 → E} (hx : IsRatUniformContinuous x) :
    Continuous (extendRat x) := by
  rw [continuous_iff_continuousAt]
  intro t
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((t : ℝ) + 1)
  obtain ⟨δ, hδ, hδ'⟩ := exists_dist_lt_of_isRatUniformContinuous (N := N) hx (show 0 < ε / 3 by positivity)
  refine ⟨min (δ / 4) (1 / 2), by positivity, fun s hs ↦ ?_⟩
  have hs_real : dist ((s : ℝ≥0) : ℝ) ((t : ℝ≥0) : ℝ) < min (δ / 4) (1 / 2) := by
    simpa [NNReal.dist_eq, Real.dist_eq] using hs
  have hst : dist ((s : ℝ≥0) : ℝ) ((t : ℝ≥0) : ℝ) < δ / 4 :=
    lt_of_lt_of_le hs_real (min_le_left _ _)
  have hst_le : ((s : ℝ≥0) : ℝ) < (t : ℝ) + 1 := by
    have h2 : dist ((s : ℝ≥0) : ℝ) ((t : ℝ≥0) : ℝ) < 1 := by
      have h1 : dist ((s : ℝ≥0) : ℝ) ((t : ℝ≥0) : ℝ) < 1 / 2 :=
        lt_of_lt_of_le hs_real (min_le_right _ _)
      exact lt_trans h1 (by norm_num)
    rw [Real.dist_eq] at h2
    linarith [abs_lt.1 h2]
  have htN : (t : ℝ) ≤ N := le_of_lt (by linarith)
  have hsN : ((s : ℝ≥0) : ℝ) ≤ N := le_of_lt (by linarith)
  have hconv_t := tendsto_extendRat hx t
  have hconv_s := tendsto_extendRat hx s
  have hqle : ∀ᶠ k : ℕ in atTop, ((ratSeq t k : ℝ≥0) : ℝ) ≤ N :=
    eventually_ratSeq_le (by linarith)
  have hrle : ∀ᶠ k : ℕ in atTop, ((ratSeq s k : ℝ≥0) : ℝ) ≤ N :=
    eventually_ratSeq_le (by linarith)
  have hqclose : ∀ᶠ k : ℕ in atTop,
      dist ((ratSeq t k : ℝ≥0) : ℝ) ((t : ℝ≥0) : ℝ) < δ / 4 :=
    (tendsto_coe_ratSeq t).eventually (Metric.ball_mem_nhds _ (by positivity))
  have hrclose : ∀ᶠ k : ℕ in atTop,
      dist ((ratSeq s k : ℝ≥0) : ℝ) ((s : ℝ≥0) : ℝ) < δ / 4 :=
    (tendsto_coe_ratSeq s).eventually (Metric.ball_mem_nhds _ (by positivity))
  have hst' : dist ((t : ℝ≥0) : ℝ) ((s : ℝ≥0) : ℝ) < δ / 4 := by
    simpa [dist_comm] using hst
  have hdist_eventually : ∀ᶠ k : ℕ in atTop,
      dist ((ratSeq t k : ℝ≥0) : ℝ) ((ratSeq s k : ℝ≥0) : ℝ) < δ := by
    filter_upwards [hqclose, hrclose] with k hk1 hk2
    have hbase : dist ((ratSeq t k : ℝ≥0) : ℝ) ((ratSeq s k : ℝ≥0) : ℝ)
        ≤ dist ((ratSeq t k : ℝ≥0) : ℝ) ((t : ℝ≥0) : ℝ) +
          dist ((t : ℝ≥0) : ℝ) ((s : ℝ≥0) : ℝ) +
          dist ((s : ℝ≥0) : ℝ) ((ratSeq s k : ℝ≥0) : ℝ) := by
      calc dist ((ratSeq t k : ℝ≥0) : ℝ) ((ratSeq s k : ℝ≥0) : ℝ)
          ≤ dist ((ratSeq t k : ℝ≥0) : ℝ) ((t : ℝ≥0) : ℝ) +
              dist ((t : ℝ≥0) : ℝ) ((ratSeq s k : ℝ≥0) : ℝ) := dist_triangle _ _ _
        _ ≤ dist ((ratSeq t k : ℝ≥0) : ℝ) ((t : ℝ≥0) : ℝ) +
              (dist ((t : ℝ≥0) : ℝ) ((s : ℝ≥0) : ℝ) +
                dist ((s : ℝ≥0) : ℝ) ((ratSeq s k : ℝ≥0) : ℝ)) := by
              gcongr; exact dist_triangle _ _ _
        _ = _ := by ring
    have hbsum : dist ((ratSeq t k : ℝ≥0) : ℝ) ((t : ℝ≥0) : ℝ) +
          dist ((t : ℝ≥0) : ℝ) ((s : ℝ≥0) : ℝ) +
          dist ((s : ℝ≥0) : ℝ) ((ratSeq s k : ℝ≥0) : ℝ) <
        δ / 4 + δ / 4 + δ / 4 :=
      add_lt_add (add_lt_add hk1 hst') (by simpa [dist_comm] using hk2)
    exact hbase.trans_lt (hbsum.trans (by linarith))
  have hval : ∀ᶠ k : ℕ in atTop,
      dist (x (ratSeq t k)) (x (ratSeq s k)) < ε / 3 := by
    filter_upwards [hqle, hrle, hdist_eventually] with k hk1 hk2 hk3
    exact hδ' _ _ hk1 hk2 hk3
  have hlim : Tendsto (fun k ↦ dist (x (ratSeq t k)) (x (ratSeq s k))) atTop
      (𝓝 (dist (extendRat x t) (extendRat x s))) :=
    hconv_t.dist hconv_s
  have hle_eps : dist (extendRat x t) (extendRat x s) ≤ ε / 3 :=
    le_of_tendsto hlim (hval.mono fun _ hk ↦ le_of_lt hk)
  exact (by simpa [dist_comm] using lt_of_le_of_lt hle_eps (by linarith : ε / 3 < ε))

end Kallenberg.Internal.Exchangeability
