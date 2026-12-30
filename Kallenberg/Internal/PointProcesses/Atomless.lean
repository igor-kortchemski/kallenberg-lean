/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions
public import Mathlib.Probability.CDF

/-! # Atomless measures and distribution functions

The distribution function of an atomless probability measure on `ℝ` transforms it into Lebesgue
measure on `[0, 1]`. Hence an atomless measure on a Borel space takes on subsets of a set `E` of
finite measure all values between `0` and the measure of `E`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.PointProcesses

/-- The image of an atomless measure under a measurable injective map is atomless. -/
lemma nullSingletonClass_map_of_injective {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] [MeasurableSingletonClass T]
    {m : Measure S} [NullSingletonClass m] {f : S → T} (hf : Function.Injective f)
    (hfm : Measurable f) : NullSingletonClass (m.map f) := by
  refine ⟨fun t ↦ ?_⟩
  rw [Measure.map_apply hfm (measurableSet_singleton t)]
  exact (Set.subsingleton_singleton.preimage hf).measure_zero m

/-- The distribution function of an atomless probability measure is continuous. -/
lemma continuous_cdf_of_nullSingletonClass {ν : Measure ℝ} [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : Continuous (cdf ν) := by
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  have hmono : Monotone (cdf ν) := monotone_cdf ν
  have hsing := StieltjesFunction.measure_singleton (cdf ν) x
  rw [measure_cdf, measure_singleton] at hsing
  have hleft : Function.leftLim (cdf ν) x = cdf ν x :=
    le_antisymm (hmono.leftLim_le le_rfl) (sub_nonpos.1 (ENNReal.ofReal_eq_zero.1 hsing.symm))
  exact hmono.continuousAt_iff_leftLim_eq_rightLim.2 (hleft.trans ((cdf ν).rightLim_eq x).symm)

/-- For an atomless probability measure `ν` on `ℝ` with distribution function `F`, we have
`ν {F ≤ x} = x` for `x ∈ [0, 1]`. -/
lemma measure_cdf_Iic_le {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν] (x : I) :
    ν {y : ℝ | cdf ν y ≤ x.val} = ENNReal.ofReal x.val := by
  have hcont : Continuous (cdf ν) := continuous_cdf_of_nullSingletonClass
  let A : Set ℝ := {y : ℝ | cdf ν y ≤ x.val}
  change ν A = ENNReal.ofReal x.val
  by_cases h1 : x.val = 1
  · have hA : A = Set.univ := Set.eq_univ_of_forall fun y ↦ (cdf_le_one ν y).trans h1.ge
    rw [hA, measure_univ, h1, ENNReal.ofReal_one]
  obtain ⟨b, hb⟩ : ∃ b, x.val < cdf ν b :=
    ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds (lt_of_le_of_ne x.2.2 h1))).exists
  have hbdd : BddAbove A :=
    ⟨b, fun y hy ↦ le_of_not_gt fun h ↦ (hb.trans_le (monotone_cdf ν h.le)).not_ge hy⟩
  rcases A.eq_empty_or_nonempty with hA | hA
  · have hx : x.val ≤ 0 := ge_of_tendsto (tendsto_cdf_atBot ν)
      (.of_forall fun y ↦ (not_le.1 fun hy ↦ (hA ▸ Set.notMem_empty y : y ∉ A) hy).le)
    rw [hA, measure_empty, ENNReal.ofReal_of_nonpos hx]
  · have hs : sSup A ∈ A := (isClosed_le hcont continuous_const).csSup_mem hA hbdd
    have heq : A = Set.Iic (sSup A) := Set.Subset.antisymm (fun y hy ↦ le_csSup hbdd hy)
      fun y hy ↦ (monotone_cdf ν hy).trans hs
    have hval : cdf ν (sSup A) = x.val := by
      refine le_antisymm hs (ge_of_tendsto (hcont.continuousWithinAt (s := Set.Ioi (sSup A))) ?_)
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (not_le.1 fun h ↦ (not_le.2 hy) (le_csSup hbdd h)).le
    rw [heq, ← ofReal_cdf ν, hval]

/-- The distribution function of an atomless probability measure on `ℝ`, as a map to `[0, 1]`,
transforms the measure into Lebesgue measure. -/
lemma measurePreserving_cdfMap {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    MeasurePreserving (fun y : ℝ ↦ (⟨cdf ν y, cdf_nonneg ν y, cdf_le_one ν y⟩ : I)) ν volume := by
  have hmeas : Measurable fun y : ℝ ↦ (⟨cdf ν y, cdf_nonneg ν y, cdf_le_one ν y⟩ : I) :=
    continuous_cdf_of_nullSingletonClass.measurable.subtype_mk
  refine ⟨hmeas, Measure.ext_of_Iic _ _ fun a ↦ ?_⟩
  rw [Measure.map_apply hmeas measurableSet_Iic, unitInterval.volume_Iic]
  exact measure_cdf_Iic_le a

/-- An atomless probability measure on a Borel space is transformed into Lebesgue measure on
`[0, 1]` by some measurable map. -/
lemma exists_measurePreserving_unitInterval {S : Type*} [MeasurableSpace S] [StandardBorelSpace S]
    {m : Measure S} [IsProbabilityMeasure m] [NullSingletonClass m] :
    ∃ g : S → I, MeasurePreserving g m volume := by
  have he : MeasurableEmbedding (embeddingReal S) := measurableEmbedding_embeddingReal S
  have : IsProbabilityMeasure (m.map (embeddingReal S)) :=
    ⟨by rw [Measure.map_apply he.measurable .univ, Set.preimage_univ, measure_univ]⟩
  have : NullSingletonClass (m.map (embeddingReal S)) :=
    nullSingletonClass_map_of_injective he.injective he.measurable
  exact ⟨_, measurePreserving_cdfMap.comp ⟨he.measurable, rfl⟩⟩

/-- An atomless measure on a Borel space takes on the measurable subsets of a set `E` of finite
measure all values up to the measure of `E`. -/
lemma exists_measurable_subset_measure_eq {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] {μ : Measure S} [NullSingletonClass μ]
    {E : Set S} (hE : MeasurableSet E) (hEfin : μ E < ∞) {s : ℝ≥0∞} (hs : s ≤ μ E) :
    ∃ A : Set S, MeasurableSet A ∧ A ⊆ E ∧ μ A = s := by
  by_cases hE0 : μ E = 0
  · exact ⟨∅, .empty, Set.empty_subset _, measure_empty.trans (le_antisymm zero_le (hs.trans hE0.le))⟩
  have : IsProbabilityMeasure (ProbabilityTheory.cond μ E) :=
    cond_isProbabilityMeasure_of_finite hE0 hEfin.ne
  have : NullSingletonClass (ProbabilityTheory.cond μ E) :=
    ⟨fun x ↦ cond_absolutelyContinuous (measure_singleton x)⟩
  obtain ⟨g, hg⟩ := exists_measurePreserving_unitInterval (m := ProbabilityTheory.cond μ E)
  have hdiv : s / μ E ≤ 1 := ENNReal.div_le_of_le_mul (by rwa [one_mul])
  let p : I := ⟨(s / μ E).toReal, ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hdiv)⟩
  refine ⟨E ∩ g ⁻¹' Set.Iio p, hE.inter (hg.measurable measurableSet_Iio), Set.inter_subset_left, ?_⟩
  have h := hg.measure_preimage (s := Set.Iio p) measurableSet_Iio.nullMeasurableSet
  rw [unitInterval.volume_Iio, ProbabilityTheory.cond_apply hE,
    ENNReal.ofReal_toReal (hdiv.trans_lt ENNReal.one_lt_top).ne] at h
  calc
    μ (E ∩ g ⁻¹' Set.Iio p) = μ E * ((μ E)⁻¹ * μ (E ∩ g ⁻¹' Set.Iio p)) :=
      (ENNReal.mul_inv_cancel_left hE0 hEfin.ne).symm
    _ = s := by rw [h, ENNReal.mul_div_cancel hE0 hEfin.ne]

/-- For an atomless measure `μ` on a Borel space and an increasing sequence of sets `C n` with
`μ (C n) ≤ μ U < ∞`, the set `U` contains an increasing sequence of measurable sets with the same
measures. -/
lemma exists_nested_measurable_subset_measure_eq {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] {μ : Measure S} [NullSingletonClass μ] {U : Set S}
    (hU : MeasurableSet U) (hUfin : μ U < ∞) {C : ℕ → Set S}
    (hCmono : Monotone C) (hCle : ∀ n, μ (C n) ≤ μ U) :
    ∃ B : ℕ → Set S, (∀ n, MeasurableSet (B n) ∧ B n ⊆ U ∧ μ (B n) = μ (C n)) ∧ Monotone B := by
  let Good : ℕ → Set S → Prop := fun n B ↦ MeasurableSet B ∧ B ⊆ U ∧ μ B = μ (C n)
  have hbase : ∃ B, Good 0 B := exists_measurable_subset_measure_eq hU hUfin (hCle 0)
  have hstep : ∀ (n : ℕ) (B : Set S), Good n B → ∃ B' : Set S, Good (n + 1) B' ∧ B ⊆ B' := by
    rintro n B ⟨hBm, hBU, hBμ⟩
    have hBfin : μ B ≠ ∞ := hBμ ▸ ((hCle n).trans_lt hUfin).ne
    have htarget : μ (C (n + 1)) - μ (C n) ≤ μ (U \ B) := by
      rw [measure_sdiff hBU hBm.nullMeasurableSet hBfin, hBμ]
      exact tsub_le_tsub_right (hCle (n + 1)) (μ (C n))
    obtain ⟨D, hDm, hDE, hDμ⟩ := exists_measurable_subset_measure_eq (hU.diff hBm)
      ((measure_mono Set.sdiff_subset).trans_lt hUfin) htarget
    refine ⟨B ∪ D, ⟨hBm.union hDm, Set.union_subset hBU (hDE.trans Set.sdiff_subset), ?_⟩,
      Set.subset_union_left⟩
    rw [measure_union (Set.disjoint_left.2 fun x hxB hxD ↦ (hDE hxD).2 hxB) hDm, hBμ, hDμ]
    exact add_tsub_cancel_of_le (measure_mono (hCmono n.le_succ))
  choose! next hnext hsub using hstep
  obtain ⟨B₀, hB₀⟩ := hbase
  let B : ℕ → Set S := fun n ↦ Nat.rec B₀ (fun k B ↦ next k B) n
  have hB : ∀ n, Good n (B n) := fun n ↦ by
    induction n with
    | zero => exact hB₀
    | succ n ih => exact hnext n (B n) ih
  exact ⟨B, hB, monotone_nat_of_le_succ fun n ↦ hsub n (B n) (hB n)⟩

/-- A nonzero measure on a localized space charges one of the sets of the localizing sequence. -/
lemma exists_localized_seq_positive {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {μ : Measure S} (hμ : μ ≠ 0) :
    ∃ n₀ : ℕ, 0 < μ (LocalizedSpace.seq S n₀) := by
  by_contra! h
  refine hμ (Measure.measure_univ_eq_zero.1 ?_)
  rw [← LocalizedSpace.iUnion_seq (S := S)]
  exact measure_iUnion_null fun n ↦ le_antisymm (h n) zero_le

end Kallenberg.Internal.PointProcesses
