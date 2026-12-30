/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsEquilibrium
public import Kallenberg.Internal.PotentialTheory.DomainTransfer
import Kallenberg.Internal.PotentialTheory.CountKernels
import Kallenberg.Internal.PotentialTheory.RegularUnions
import Kallenberg.Internal.PotentialTheory.TraceHit
import Kallenberg.Internal.PotentialTheory.UnitPotential
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Group

/-! # Auxiliary results: Domain antitonicity

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.DomainDependence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
  {D D' : Set (EuclideanSpace ℝ (Fin d))}

namespace DomainOrder

variable {K : Set (EuclideanSpace ℝ (Fin d))}

/-- The number of indices `j` for which the `j`-th excursion in `D` hits `K` before exiting
from `D'`, along a continuous path. -/
noncomputable def count (D D' K : Set (EuclideanSpace ℝ (Fin d)))
    (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ∑' j, {w | excursionHittingTime D D' K j w < ⊤}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω

/-- The excursion count `DomainOrder.count` is measurable. The hypotheses `D ⊆ D'` and
`K ⊆ D` are kept in the interface. -/
theorem meas (hD : IsOpen D) (hD' : IsOpen D') (_hDD' : D ⊆ D') (hK : IsCompact K) (_hKD : K ⊆ D) :
    Measurable (count D D' K) := by
  refine Measurable.tsum fun j => ?_
  have hτ : Measurable (excursionHittingTime D D' K j) :=
    (CountKernels.times hD hD' hK.isClosed j).1
  exact measurable_const.indicator (measurableSet_lt hτ measurable_const)

/-- The capacity of `K` in `D` is the integral of the number of excursions in `D` hitting `K`
before exiting from `D'` against the law of the path started at the equilibrium measure of `K`
in `D'`. -/
theorem mass (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hD' : IsOpen D')
    (hDD' : D ⊆ D') (hG : IsGreenian Q D') (hK : K ∈ regularCompacts Q D) :
    greenCapacity Q D K = ∫⁻ ω, count D D' K ω ∂(equilibriumMeasure Q D' K).bind Q := by
  have hK' : K ∈ regularCompacts Q D' := by
    rw [mem_regularCompacts_iff Q] at hK ⊢
    exact ⟨hK.1, hK.2.1.trans hDD', hK.2.2⟩
  have hKcomp : IsCompact K := hK.1
  have hKD : K ⊆ D := by
    rw [mem_regularCompacts_iff Q] at hK
    exact hK.2.1
  have hDm : Measurable (count D D' K) := meas hD hD' hDD' hKcomp hKD
  have htransfer := (equilibriumMeasure_eq_bind_extendedHittingKernel_and_eq_bind_extendedQuittingKernel
    hQ hD hD' hG hDD' hK hK' (le_refl K)).1
  calc
    greenCapacity Q D K = (equilibriumMeasure Q D K) Set.univ := rfl
    _ = ((equilibriumMeasure Q D' K).bind (extendedHittingKernel Q D D' K)) Set.univ := by
        rw [htransfer]
    _ = ∫⁻ x, (extendedHittingKernel Q D D' K) x Set.univ ∂(equilibriumMeasure Q D' K) := by
        rw [Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _)]
    _ = ∫⁻ x, (∑' j, Q x {ω | excursionHittingTime D D' K j ω < ⊤ ∧
          ω.1 ((excursionHittingTime D D' K j ω).untopD 0) ∈ Set.univ}) ∂(equilibriumMeasure Q D' K) := by
        refine lintegral_congr fun x => ?_
        exact (extendedHittingKernel_apply_and_extendedQuittingKernel_apply Q hD hD' hKcomp.isClosed x
          MeasurableSet.univ).1
    _ = ∫⁻ x, (∑' j, Q x {ω | excursionHittingTime D D' K j ω < ⊤}) ∂(equilibriumMeasure Q D' K) := by
        refine lintegral_congr fun x => ?_
        congr 1
        funext j
        congr 1
        ext ω
        simp
    _ = ∫⁻ x, ∫⁻ ω, count D D' K ω ∂Q x ∂(equilibriumMeasure Q D' K) := by
        refine lintegral_congr fun x => ?_
        change (∑' j, Q x {ω | excursionHittingTime D D' K j ω < ⊤}) =
          ∫⁻ ω, (∑' j, {w | excursionHittingTime D D' K j w < ⊤}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω) ∂Q x
        have hmeasj : ∀ j : ℕ, Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
            {w | excursionHittingTime D D' K j w < ⊤}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω :=
          fun j => measurable_const.indicator
            (measurableSet_lt (CountKernels.times hD hD' hKcomp.isClosed j).1 measurable_const)
        rw [lintegral_tsum (fun j => (hmeasj j).aemeasurable)]
        refine tsum_congr fun j => ?_
        exact (lintegral_indicator_one
          (measurableSet_lt (CountKernels.times hD hD' hKcomp.isClosed j).1 measurable_const)).symm
    _ = ∫⁻ ω, count D D' K ω ∂((equilibriumMeasure Q D' K).bind Q) := by
        rw [Measure.lintegral_bind (Kernel.aemeasurable Q) hDm.aemeasurable]

/-- If `a ≤ b` are finite measures, the mass gap on any set is bounded by the mass gap on the
whole space. -/
private lemma abs_toReal_sub_le {α : Type*} [MeasurableSpace α] {a b : Measure α}
    [IsFiniteMeasure a] [IsFiniteMeasure b] (h : a ≤ b) (A : Set α) :
    |(b A).toReal - (a A).toReal| ≤ ((b - a) Set.univ).toReal := by
  have hbA : b A ≠ ⊤ := measure_ne_top b A
  have haA : a A ≠ ⊤ := measure_ne_top a A
  have hdA : (b - a) A ≠ ⊤ :=
    ne_top_of_le_ne_top hbA (Measure.le_iff'.1 Measure.sub_le A)
  have hdU : (b - a) Set.univ ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top b Set.univ) (Measure.le_iff'.1 Measure.sub_le Set.univ)
  have hbA_eq : b A = (b - a) A + a A := by
    conv_lhs => rw [← Measure.sub_add_cancel_of_le h]
    exact Measure.add_apply (b - a) a A
  have hsubA : (b A).toReal - (a A).toReal = ((b - a) A).toReal := by
    have h' : (b A).toReal = ((b - a) A).toReal + (a A).toReal := by
      conv_lhs => rw [hbA_eq]
      exact ENNReal.toReal_add hdA haA
    linarith
  have hnonneg : 0 ≤ (b A).toReal - (a A).toReal := by
    have := ENNReal.toReal_mono hbA (h A)
    linarith
  rw [abs_of_nonneg hnonneg, hsubA]
  exact ENNReal.toReal_mono hdU (measure_mono (Set.subset_univ A))

/-- If a sequence of finite measures is eventually comparable to a finite measure `μ` in the
order of measures and its total masses converge to that of `μ`, then it converges to `μ` on every
set, measurable or not. -/
theorem sets {ν : ℕ → Measure (EuclideanSpace ℝ (Fin d))} [∀ n, IsFiniteMeasure (ν n)]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (ho : ∀ᶠ n in atTop, ν n ≤ μ ∨ μ ≤ ν n)
    (ht : Tendsto (fun n ↦ ν n Set.univ) atTop (𝓝 (μ Set.univ)))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun n ↦ ν n A) atTop (𝓝 (μ A)) := by
  have hμU : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  have ht_real : Tendsto (fun n ↦ (ν n Set.univ).toReal) atTop (𝓝 (μ Set.univ).toReal) :=
    (ENNReal.tendsto_toReal hμU).comp ht
  have hzero : Tendsto (fun n ↦ |(ν n Set.univ).toReal - (μ Set.univ).toReal|) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ (ν n Set.univ).toReal - (μ Set.univ).toReal) atTop (𝓝 0) := by
      simpa using ht_real.sub (tendsto_const_nhds (x := (μ Set.univ).toReal) (f := atTop))
    simpa using hsub.abs
  have hev : ∀ᶠ n in atTop, |(ν n A).toReal - (μ A).toReal| ≤
      |(ν n Set.univ).toReal - (μ Set.univ).toReal| := by
    filter_upwards [ho] with n hn
    rcases hn with hn | hn
    · have h1 := abs_toReal_sub_le hn A
      have hgap : ((μ - ν n) Set.univ).toReal = |(ν n Set.univ).toReal - (μ Set.univ).toReal| := by
        rw [Measure.sub_apply MeasurableSet.univ hn]
        have hle : (ν n Set.univ).toReal ≤ (μ Set.univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ Set.univ) (hn Set.univ)
        rw [ENNReal.toReal_sub_of_le (hn Set.univ) (measure_ne_top μ Set.univ),
          abs_sub_comm, abs_of_nonneg (by linarith)]
      calc |(ν n A).toReal - (μ A).toReal| = |(μ A).toReal - (ν n A).toReal| := abs_sub_comm _ _
        _ ≤ ((μ - ν n) Set.univ).toReal := h1
        _ = |(ν n Set.univ).toReal - (μ Set.univ).toReal| := hgap
    · have h1 := abs_toReal_sub_le hn A
      have hgap : ((ν n - μ) Set.univ).toReal = |(ν n Set.univ).toReal - (μ Set.univ).toReal| := by
        rw [Measure.sub_apply MeasurableSet.univ hn]
        have hle : (μ Set.univ).toReal ≤ (ν n Set.univ).toReal :=
          ENNReal.toReal_mono (measure_ne_top (ν n) Set.univ) (hn Set.univ)
        rw [ENNReal.toReal_sub_of_le (hn Set.univ) (measure_ne_top (ν n) Set.univ),
          abs_of_nonneg (by linarith)]
      exact h1.trans_eq hgap
  have habs_zero : Tendsto (fun n ↦ |(ν n A).toReal - (μ A).toReal|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun n => abs_nonneg _) hev
  have hsub_zero : Tendsto (fun n ↦ (ν n A).toReal - (μ A).toReal) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero (fun n : ℕ => (ν n A).toReal - (μ A).toReal)).2 habs_zero
  have hadd : Tendsto (fun n ↦ ((ν n A).toReal - (μ A).toReal) + (μ A).toReal) atTop
      (𝓝 (0 + (μ A).toReal)) :=
    hsub_zero.add (tendsto_const_nhds (x := (μ A).toReal) (f := atTop))
  have hreal : Tendsto (fun n ↦ (ν n A).toReal) atTop (𝓝 (μ A).toReal) := by
    simpa using hadd
  have hof : Tendsto (fun n ↦ ENNReal.ofReal ((ν n A).toReal)) atTop
      (𝓝 (ENNReal.ofReal ((μ A).toReal))) :=
    ENNReal.continuous_ofReal.tendsto _ |>.comp hreal
  have hν : ∀ n, ENNReal.ofReal ((ν n A).toReal) = ν n A := fun n =>
    ENNReal.ofReal_toReal (measure_ne_top (ν n) A)
  have hμ : ENNReal.ofReal ((μ A).toReal) = μ A :=
    ENNReal.ofReal_toReal (measure_ne_top μ A)
  simpa [hν, hμ] using hof

end DomainOrder

/-- [kallenberg2021], Corollary 34.20, monotonicity: for open sets `D ⊆ D'`, `D'` Greenian, and a
compact set `K ⊆ D` with regular boundary, `μ_K^{D'} ≤ μ_K^D`, as measures. -/
theorem equilibriumMeasure_anti_domain (hQ : IsBrownianFamily Q) (hD : IsOpen D) (hD' : IsOpen D')
    (hG : IsGreenian Q D') (hDD' : D ⊆ D') {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK : K ∈ regularCompacts Q D) : equilibriumMeasure Q D' K ≤ equilibriumMeasure Q D K := by
  have hK' : K ∈ regularCompacts Q D' := by
    rw [mem_regularCompacts_iff Q] at hK ⊢
    exact ⟨hK.1, hK.2.1.trans hDD', hK.2.2⟩
  have hKcomp : IsCompact K := hK.1
  have htransfer := (equilibriumMeasure_eq_bind_extendedHittingKernel_and_eq_bind_extendedQuittingKernel
    hQ hD hD' hG hDD' hK hK' (le_refl K)).1
  let ρ : Measure (EuclideanSpace ℝ (Fin d)) := equilibriumMeasure Q D' K
  let H : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
    extendedHittingKernel Q D D' K
  have htransfer' : equilibriumMeasure Q D K = ρ.bind H := htransfer
  have hρ_supp : ρ Kᶜ = 0 := (greenPotential_equilibriumMeasure_eq_one_and_unique hQ hD' hG hK').1
  rw [htransfer']
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.bind_apply hA (Kernel.aemeasurable H)]
  conv_lhs => rw [← lintegral_indicator_one (μ := ρ) hA]
  refine lintegral_mono_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hρ_supp] with x hxK
  have hxK' : x ∈ K := by simpa using hxK
  by_cases hxA : x ∈ A
  · rw [Set.indicator_of_mem hxA]
    have hH := (extendedHittingKernel_apply_and_extendedQuittingKernel_apply Q hD hD'
      hKcomp.isClosed x hA).1
    rw [hH]
    refine le_trans ?_ (ENNReal.le_tsum (0 : ℕ))
    have hprob : IsProbabilityMeasure (Q x) :=
      (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure x
    have htrans : Kallenberg.Internal.LocalTime.IsTranslationFamily Q :=
      Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
    have hae0 : ∀ᵐ ω ∂Q x, ω.1 0 = x := htrans.ae_eval_zero x
    have hinst : ∀ᵐ ω ∂Q x,
        hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) K ω = 0 ∧
          0 < domainExitTime D' ω :=
      TraceHit.instant hQ hD' hK'.2 hxK'
    have hae : ∀ᵐ ω ∂Q x,
        excursionHittingTime D D' K 0 ω < ⊤ ∧
          ω.1 ((excursionHittingTime D D' K 0 ω).untopD 0) ∈ A := by
      filter_upwards [hae0, hinst] with ω hω0 hωinst
      have hpos0 : hittingPos (fun t (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) K ω = 0 :=
        hωinst.1
      have hτ0 : excursionHittingTime D D' K 0 ω = 0 := by
        rw [excursionHittingTime, hittingTimeBeforeExit]
        have hlt' : (0 : WithTop ℝ≥0) < domainExitTime D' ω := by
          simpa [hpos0] using hωinst.2
        rw [hpos0]
        simp [hlt']
      refine ⟨?_, ?_⟩
      · rw [hτ0]
        exact WithTop.coe_lt_top 0
      · rw [hτ0]
        simp [hω0, hxA]
    have hset : (Q x) {ω | excursionHittingTime D D' K 0 ω < ⊤ ∧
        ω.1 ((excursionHittingTime D D' K 0 ω).untopD 0) ∈ A} = (Q x) Set.univ := by
      apply MeasureTheory.measure_congr
      filter_upwards [hae] with ω hω
      exact eq_true hω
    rw [hset, hprob.measure_univ]
    simp
  · rw [Set.indicator_of_notMem hxA]
    exact zero_le

end Kallenberg.Internal.PotentialTheory
