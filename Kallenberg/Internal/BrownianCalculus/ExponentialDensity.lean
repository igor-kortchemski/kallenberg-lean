/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.DensityMartingales
public import Kallenberg.Internal.BrownianCalculus.PositiveDensity
public import Kallenberg.Internal.BrownianCalculus.RealExponentialMartingale

/-! # Auxiliary results: the density process of an equivalent measure is an exponential

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Exponential`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

section DensityPositivity

/-- The countable set of times used to test positivity: rational times in `[0, T]`. -/
private def rationalTimesUpTo (T : ℝ≥0) : Set ℝ≥0 :=
  (fun q : ℚ => Real.toNNReal (q : ℝ)) '' {q : ℚ | 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (T : ℝ)}

/-- The set `rationalTimesUpTo T` is countable. -/
private lemma countable_rationalTimesUpTo (T : ℝ≥0) : (rationalTimesUpTo T).Countable :=
  (Set.to_countable _).image _

/-- Every time in `rationalTimesUpTo T` is at most `T`. -/
private lemma le_of_mem_rationalTimesUpTo {T r : ℝ≥0} (hr : r ∈ rationalTimesUpTo T) : r ≤ T := by
  rcases hr with ⟨q, hq, rfl⟩
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq.1]
  exact hq.2

/-- The event that, for every `k`, some rational time at most `n` has `Z` below `1 / (k + 1)`. -/
private def rationalInfZeroEvent {Ω : Type*} (Z : ℝ≥0 → Ω → ℝ) (n : ℕ) : Set Ω :=
  ⋂ k : ℕ, ⋃ r ∈ rationalTimesUpTo (n : ℝ≥0), {ω | Z r ω < (1 : ℝ) / ((k : ℝ) + 1)}

/-- The event `rationalInfZeroEvent Z n` is measurable for `𝓕 n`. -/
private lemma measurableSet_rationalInfZeroEvent {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {Z : ℝ≥0 → Ω → ℝ} (hZ : StronglyAdapted 𝓕 Z) (n : ℕ) :
    MeasurableSet[𝓕 (n : ℝ≥0)] (rationalInfZeroEvent Z n) := by
  unfold rationalInfZeroEvent
  refine MeasurableSet.iInter fun k => ?_
  refine MeasurableSet.biUnion (countable_rationalTimesUpTo (n : ℝ≥0)) fun r hr => ?_
  have hrle : r ≤ (n : ℝ≥0) := le_of_mem_rationalTimesUpTo hr
  have hmeas : StronglyMeasurable[𝓕 (n : ℝ≥0)] (Z r) :=
    hZ.stronglyMeasurable_le hrle
  exact hmeas.measurableSet_lt stronglyMeasurable_const

/-- A positive indexed infimum forces the indexed family to be bounded below. -/
private lemma bddBelow_of_pos_iInf {f : ℝ≥0 → ℝ} {n : ℝ≥0}
    (h : 0 < ⨅ s : Set.Iic n, f s) : BddBelow (Set.range fun s : Set.Iic n => f s) := by
  by_contra hb
  have h0 : (⨅ s : Set.Iic n, f s) = 0 := by
    rw [iInf, csInf_of_not_bddBelow hb, Real.sInf_empty]
  linarith

/-- Almost surely for `Q`, the event `rationalInfZeroEvent Z n` does not occur. -/
private lemma ae_notMem_rationalInfZeroEvent {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
    {Z : ℝ≥0 → Ω → ℝ}
    (hQpos : ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, 0 < ⨅ s : Set.Iic t, Z s ω) (n : ℕ) :
    ∀ᵐ ω ∂Q, ω ∉ rationalInfZeroEvent Z n := by
  filter_upwards [hQpos] with ω hω hmem
  obtain ⟨k, hk⟩ :=
    exists_nat_one_div_lt (show 0 < (⨅ s : Set.Iic (n : ℝ≥0), Z s ω) from hω (n : ℝ≥0))
  have hmemk : ω ∈ ⋃ r ∈ rationalTimesUpTo (n : ℝ≥0),
      {ω | Z r ω < (1 : ℝ) / ((k : ℝ) + 1)} :=
    Set.mem_iInter.mp hmem k
  rcases Set.mem_iUnion₂.mp hmemk with ⟨r, hr, hlt⟩
  have hlt' : Z r ω < (1 : ℝ) / ((k : ℝ) + 1) := hlt
  have hrle : r ≤ (n : ℝ≥0) := le_of_mem_rationalTimesUpTo hr
  have hδle : (⨅ s : Set.Iic (n : ℝ≥0), Z s ω) ≤ Z r ω := by
    have h : (⨅ s : Set.Iic (n : ℝ≥0), Z (s : ℝ≥0) ω) ≤ Z (⟨r, hrle⟩ : Set.Iic (n : ℝ≥0)) ω :=
      ciInf_le (f := fun s : Set.Iic (n : ℝ≥0) => Z (s : ℝ≥0) ω)
        (bddBelow_of_pos_iInf (f := fun s : ℝ≥0 => Z s ω) (hω (n : ℝ≥0)))
        (⟨r, hrle⟩ : Set.Iic (n : ℝ≥0))
    simpa using h
  linarith [hk, hδle, hlt']

end DensityPositivity

section Exponential

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], before Lemma 19.22: if `Q = Z_t · P` on `𝓕 t`, and also `P ≪ Q` on `𝓕 t`, for
every `t`, and if `Z` is continuous almost surely for `P`, then almost surely for `P` it is positive
at all times, and it is an exponential martingale `𝓔(M)`. -/
theorem exists_realExponential_of_isLocalDensity (h𝓕 : 𝓕.IsCompleteFor P) {Q : Measure Ω} [IsProbabilityMeasure Q] {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsLocalDensity 𝓕 P Q Z) (hPQ : ∀ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A → Q A = 0 → P A = 0)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) :
    (∀ᵐ ω ∂P, ∀ t, 0 < Z t ω) ∧ ∃ M R : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P M ∧ IsCovariation 𝓕 P M M R ∧
      Indistinguishable P Z (realExponential M R) := by
  have hright : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω :=
    hZc.mono fun ω h => h.isRightContinuous
  have hQinf : ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, 0 < ⨅ s : Set.Iic t, Z s ω :=
    ae_forall_iInf_pos_of_isLocalDensity h𝓕 hZ hright
  have hPzero : ∀ n : ℕ, P (rationalInfZeroEvent Z n) = 0 := by
    intro n
    have hQzero : Q (rationalInfZeroEvent Z n) = 0 := by
      simpa using (ae_iff.mp (ae_notMem_rationalInfZeroEvent hQinf n))
    exact hPQ (n : ℝ≥0) _ (measurableSet_rationalInfZeroEvent hZ.stronglyAdapted n) hQzero
  have hPunion : P (⋃ n : ℕ, rationalInfZeroEvent Z n) = 0 :=
    measure_iUnion_null hPzero
  have hPae : ∀ᵐ ω ∂P, ω ∉ ⋃ n : ℕ, rationalInfZeroEvent Z n := by
    rw [ae_iff]
    have hset : {a : Ω | ¬ a ∉ ⋃ n : ℕ, rationalInfZeroEvent Z n} =
        ⋃ n : ℕ, rationalInfZeroEvent Z n := by
      ext a
      simp
    rw [hset]
    exact hPunion
  have hpos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < Z t ω := by
    filter_upwards [hZc, hPae] with ω hcont hnot t
    by_contra hnotpos
    have hle : Z t ω ≤ 0 := le_of_not_gt hnotpos
    obtain ⟨N, hN⟩ := exists_nat_ge (t : ℝ)
    have htN : t ≤ (N : ℝ≥0) := by exact_mod_cast hN
    have hmem : ω ∈ rationalInfZeroEvent Z N := by
      refine Set.mem_iInter.mpr fun k => ?_
      refine Set.mem_iUnion₂.mpr ?_
      let ε : ℝ := (1 : ℝ) / ((k : ℝ) + 1)
      have hε : 0 < ε := by positivity
      have hcontAt : ContinuousAt (fun s : ℝ≥0 => Z s ω) t := hcont.continuousAt
      have hev : ∀ᶠ r in 𝓝 t, Z r ω < ε :=
        hcontAt.eventually (Iio_mem_nhds (lt_of_le_of_lt hle hε))
      rw [Metric.nhds_basis_ball.eventually_iff] at hev
      rcases hev with ⟨δ, hδpos, hδsub⟩
      by_cases ht0 : t = 0
      · refine ⟨0, ?_, ?_⟩
        · refine ⟨(0 : ℚ), ⟨by simp, by simp⟩, ?_⟩
          simp
        · have hdist : dist (0 : ℝ≥0) t < δ := by
            rw [ht0, dist_self]
            exact hδpos
          exact hδsub (by rwa [Metric.mem_ball])
      · have htne : (t : ℝ) ≠ 0 := by exact_mod_cast ht0
        have htpos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.coe_nonneg (Ne.symm htne)
        let δ' : ℝ := min δ ((t : ℝ) / 2)
        have hδ'pos : 0 < δ' := lt_min hδpos (by linarith)
        have ht_sub_pos : 0 < (t : ℝ) - δ' := by
          have hle' : δ' ≤ (t : ℝ) / 2 := min_le_right _ _
          linarith
        obtain ⟨q, hq_low, hq_high⟩ :=
          exists_rat_btwn (show (t : ℝ) - δ' < (t : ℝ) by linarith)
        let r : ℝ≥0 := Real.toNNReal (q : ℝ)
        have hq_nonneg : 0 ≤ (q : ℝ) := by linarith [ht_sub_pos, hq_low]
        have hr_coe : (r : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hq_nonneg
        have hr_mem : r ∈ rationalTimesUpTo (N : ℝ≥0) := by
          refine ⟨q, ⟨hq_nonneg, ?_⟩, rfl⟩
          have hNt : (t : ℝ) ≤ ((N : ℝ≥0) : ℝ) := by exact_mod_cast htN
          linarith [hq_high]
        refine ⟨r, hr_mem, ?_⟩
        have hdist : dist r t < δ := by
          rw [dist_comm, NNReal.dist_eq]
          have hnonneg : 0 ≤ (t : ℝ) - (r : ℝ) := by
            rw [hr_coe]
            linarith [hq_high]
          rw [abs_of_nonneg hnonneg, hr_coe]
          have h1 : (t : ℝ) - (q : ℝ) < δ' := by linarith [hq_low]
          exact lt_of_lt_of_le h1 (min_le_left _ _)
        exact hδsub (by rwa [Metric.mem_ball])
    exact hnot (Set.mem_iUnion.mpr ⟨N, hmem⟩)
  refine ⟨hpos, ?_⟩
  have hZmart : Martingale Z 𝓕 P := martingale_of_isLocalDensity hZ
  have hZlm : IsLocalMartingale 𝓕 P Z :=
    Kallenberg.Internal.StochasticCalculus.isLocalMartingale_of_martingale hZmart
  exact (isLocalMartingale_iff_exists_realExponential h𝓕 hZc hpos).1 hZlm

end Exponential

end Kallenberg.Internal.BrownianCalculus
