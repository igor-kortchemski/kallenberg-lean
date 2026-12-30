/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.DefinitionsExcessive
public import Kallenberg.Internal.PotentialTheory.GreenFiniteness
public import Kallenberg.Internal.PotentialTheory.GreenLoss
import Kallenberg.Internal.PotentialTheory.BoundedGreenPotentials
import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! # Auxiliary results: Recovering a measure on bounded opens

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.InducedFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory.GreenInjective

private lemma exists_pos_le_of_pos_withTop {ζ : WithTop ℝ≥0} (h : 0 < ζ) :
    ∃ δ : ℝ≥0, 0 < δ ∧ (δ : WithTop ℝ≥0) ≤ ζ := by
  by_cases htop : ζ = ⊤
  · exact ⟨1, one_pos, by simp [htop]⟩
  · obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 htop
    have hcpos : 0 < c := by
      rw [← hc] at h
      exact WithTop.coe_lt_coe.mp h
    exact ⟨c, hcpos, by rw [hc]⟩

private lemma eventually_one_div_succ_lt {δ : ℝ≥0} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (1 : ℝ≥0) / (n + 1) < δ := by
  simpa only [Set.mem_Iio] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).eventually (Iio_mem_nhds hδ)

private lemma greenPotential_eq {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {ν ν' : Measure (EuclideanSpace ℝ (Fin d))} {D : Set (EuclideanSpace ℝ (Fin d))}
    (h : ∀ x ∈ D, greenPotential Q D ν x = greenPotential Q D ν' x) :
    ∀ x, greenPotential Q D ν x = greenPotential Q D ν' x := by
  intro x
  by_cases hx : x ∈ D
  · exact h x hx
  · rw [greenPotential_of_notMem Q ν hx, greenPotential_of_notMem Q ν' hx]

private lemma const_mul_loss_rhs {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (t : ℝ≥0) (c : ℝ≥0∞) :
    c * (∫⁻ y in D, ∫⁻ ω,
        lebesgueNNReal {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} ∂Q y ∂ν)
      = ∫⁻ y in D, ∫⁻ ω,
        c * lebesgueNNReal {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} ∂Q y ∂ν := by
  have hmeas : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) =>
      lebesgueNNReal {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} :=
    GreenLoss.measurable_occupationLength hD t
  have hHmeas : Measurable fun y : EuclideanSpace ℝ (Fin d) =>
      ∫⁻ ω, lebesgueNNReal {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} ∂Q y :=
    hmeas.lintegral_kernel
  rw [← lintegral_const_mul c hHmeas]
  refine lintegral_congr fun y => ?_
  exact (lintegral_const_mul c hmeas).symm

private lemma inner_tendsto {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ D) :
    Tendsto (fun n : ℕ => ∫⁻ ω,
      ((1 : ℝ≥0) / (n + 1) : ℝ≥0∞)⁻¹ *
        lebesgueNNReal {s : ℝ≥0 | s ≤ (1 : ℝ≥0) / (n + 1) ∧
          (s : WithTop ℝ≥0) < domainExitTime D ω} ∂Q y) atTop (𝓝 1) := by
  let t : ℕ → ℝ≥0 := fun n => (1 : ℝ≥0) / (n + 1)
  let F : ℕ → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun n ω => (t n : ℝ≥0∞)⁻¹ * lebesgueNNReal {s : ℝ≥0 | s ≤ t n ∧
      (s : WithTop ℝ≥0) < domainExitTime D ω}
  have hF_meas : ∀ n, Measurable (F n) := by
    intro n
    exact measurable_const.mul (GreenLoss.measurable_occupationLength hD (t n))
  have hprob : IsProbabilityMeasure (Q y) :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel.isProbabilityMeasure y
  have hbound : ∀ n, F n ≤ᵐ[Q y] fun _ => (1 : ℝ≥0∞) := by
    intro n
    refine Filter.Eventually.of_forall fun ω => ?_
    have ht_pos : 0 < t n := by
      dsimp [t]
      positivity
    have hsub : {s : ℝ≥0 | s ≤ t n ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} ⊆ Set.Iic (t n) :=
      fun s hs => hs.1
    have hle : lebesgueNNReal {s : ℝ≥0 | s ≤ t n ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} ≤
        (t n : ℝ≥0∞) := by
      calc
        lebesgueNNReal {s : ℝ≥0 | s ≤ t n ∧ (s : WithTop ℝ≥0) < domainExitTime D ω}
            ≤ lebesgueNNReal (Set.Iic (t n)) := measure_mono hsub
        _ = (t n : ℝ≥0∞) := Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic (t n)
    have ht0 : (t n : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ht_pos.ne'
    have httop : (t n : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
    calc
      F n ω = (t n : ℝ≥0∞)⁻¹ * lebesgueNNReal {s : ℝ≥0 | s ≤ t n ∧
          (s : WithTop ℝ≥0) < domainExitTime D ω} := rfl
      _ ≤ (t n : ℝ≥0∞)⁻¹ * (t n : ℝ≥0∞) := by gcongr
      _ = 1 := ENNReal.inv_mul_cancel ht0 httop
  have h_fin : ∫⁻ ω, (1 : ℝ≥0∞) ∂Q y ≠ ∞ := by
    rw [lintegral_one, hprob.measure_univ]
    exact ENNReal.one_ne_top
  have h_lim : ∀ᵐ ω ∂Q y, Tendsto (fun n => F n ω) atTop (𝓝 (1 : ℝ≥0∞)) := by
    have hae0 : ∀ᵐ ω ∂Q y, ω.1 0 = y :=
      (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero y
    filter_upwards [hae0] with ω hω0
    have hζ : 0 < domainExitTime D ω :=
      domainExitTime_pos_of_mem hD (by rw [hω0]; exact hy)
    obtain ⟨δ, hδpos, hδle⟩ := exists_pos_le_of_pos_withTop hζ
    have hev : ∀ᶠ n : ℕ in atTop, t n < δ := eventually_one_div_succ_lt hδpos
    have hEq : ∀ᶠ n : ℕ in atTop, F n ω = 1 := by
      filter_upwards [hev] with n hn
      have hset : {s : ℝ≥0 | s ≤ t n ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} = Set.Iic (t n) := by
        ext s
        constructor
        · intro hs; exact hs.1
        · intro hs
          refine ⟨hs, ?_⟩
          have h1 : (s : WithTop ℝ≥0) ≤ (t n : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hs
          have h2 : (t n : WithTop ℝ≥0) < (δ : WithTop ℝ≥0) := WithTop.coe_lt_coe.mpr hn
          exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hδle)
      have ht_pos : 0 < t n := by
        dsimp [t]
        positivity
      have ht0 : (t n : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ht_pos.ne'
      have httop : (t n : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
      calc
        F n ω = (t n : ℝ≥0∞)⁻¹ * lebesgueNNReal {s : ℝ≥0 | s ≤ t n ∧
            (s : WithTop ℝ≥0) < domainExitTime D ω} := rfl
        _ = (t n : ℝ≥0∞)⁻¹ * lebesgueNNReal (Set.Iic (t n)) := by rw [hset]
        _ = (t n : ℝ≥0∞)⁻¹ * (t n : ℝ≥0∞) := by rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
        _ = 1 := ENNReal.inv_mul_cancel ht0 httop
    exact tendsto_const_nhds.congr' (hEq.mono fun n hn => hn.symm)
  have h := tendsto_lintegral_of_dominated_convergence (μ := Q y)
    (F := F) (f := fun _ => (1 : ℝ≥0∞)) (bound := fun _ => (1 : ℝ≥0∞))
    hF_meas hbound h_fin h_lim
  have hlim1 : ∫⁻ ω, (1 : ℝ≥0∞) ∂Q y = 1 := by
    rw [lintegral_one, hprob.measure_univ]
  rw [hlim1] at h
  simpa [F, t] using h

private lemma outer_tendsto {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsLocallyFiniteMeasure μ] {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) :
    Tendsto (fun n : ℕ => ∫⁻ y in D, ∫⁻ ω,
      ((1 : ℝ≥0) / (n + 1) : ℝ≥0∞)⁻¹ *
        lebesgueNNReal {s : ℝ≥0 | s ≤ (1 : ℝ≥0) / (n + 1) ∧
          (s : WithTop ℝ≥0) < domainExitTime D ω} ∂Q y ∂μ) atTop (𝓝 (μ D)) := by
  let t : ℕ → ℝ≥0 := fun n => (1 : ℝ≥0) / (n + 1)
  let F : ℕ → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    fun n ω => (t n : ℝ≥0∞)⁻¹ * lebesgueNNReal {s : ℝ≥0 | s ≤ t n ∧
      (s : WithTop ℝ≥0) < domainExitTime D ω}
  let H : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun n y => ∫⁻ ω, F n ω ∂Q y
  have hF_meas : ∀ n, Measurable (F n) := by
    intro n
    exact measurable_const.mul (GreenLoss.measurable_occupationLength hD (t n))
  have hH_meas : ∀ n, Measurable (H n) := by
    intro n
    exact (hF_meas n).lintegral_kernel
  have hMarkov : IsMarkovKernel Q :=
    (Kallenberg.Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have hbound : ∀ n, H n ≤ᵐ[μ.restrict D] fun _ => (1 : ℝ≥0∞) := by
    intro n
    refine Filter.Eventually.of_forall fun y => ?_
    have hprob : IsProbabilityMeasure (Q y) := hMarkov.isProbabilityMeasure y
    have hle : ∀ ω, F n ω ≤ (1 : ℝ≥0∞) := by
      intro ω
      have ht_pos : 0 < t n := by
        dsimp [t]; positivity
      have hsub : {s : ℝ≥0 | s ≤ t n ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} ⊆ Set.Iic (t n) :=
        fun s hs => hs.1
      have hle' : lebesgueNNReal {s : ℝ≥0 | s ≤ t n ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} ≤
          (t n : ℝ≥0∞) := by
        calc
          lebesgueNNReal _ ≤ lebesgueNNReal (Set.Iic (t n)) := measure_mono hsub
          _ = (t n : ℝ≥0∞) := Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic (t n)
      have ht0 : (t n : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr ht_pos.ne'
      have httop : (t n : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
      calc
        F n ω = (t n : ℝ≥0∞)⁻¹ * lebesgueNNReal {s : ℝ≥0 | s ≤ t n ∧
            (s : WithTop ℝ≥0) < domainExitTime D ω} := rfl
        _ ≤ (t n : ℝ≥0∞)⁻¹ * (t n : ℝ≥0∞) := by gcongr
        _ = 1 := ENNReal.inv_mul_cancel ht0 httop
    calc
      H n y = ∫⁻ ω, F n ω ∂Q y := rfl
      _ ≤ ∫⁻ ω, (1 : ℝ≥0∞) ∂Q y := lintegral_mono hle
      _ = 1 := by rw [lintegral_one, hprob.measure_univ]
  have h_fin : ∫⁻ y, (1 : ℝ≥0∞) ∂μ.restrict D ≠ ∞ := by
    rw [lintegral_one, Measure.restrict_apply_univ]
    exact (hb.measure_lt_top (μ := μ)).ne
  have h_lim : ∀ᵐ y ∂μ.restrict D, Tendsto (fun n => H n y) atTop (𝓝 (1 : ℝ≥0∞)) := by
    rw [ae_restrict_iff' hD.measurableSet]
    refine Filter.Eventually.of_forall fun y hy => ?_
    simpa [H, F, t] using inner_tendsto hQ hD hy
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ.restrict D)
    (F := H) (f := fun _ => (1 : ℝ≥0∞)) (bound := fun _ => (1 : ℝ≥0∞))
    hH_meas hbound h_fin h_lim
  have hlim : ∫⁻ y, (1 : ℝ≥0∞) ∂μ.restrict D = μ D := by
    rw [lintegral_one, Measure.restrict_apply_univ]
  rw [hlim] at h
  simpa [H, F, t] using h

/-- A measure is determined by the Green potentials of its restrictions to bounded open sets:
if `G^D ν = G^D ν'` on every bounded open set `D`, then `ν = ν'`. -/
theorem eq_of_forall_greenPotential_eq {d : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    (hQ : IsBrownianFamily Q) {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : HasBoundedGreenPotentials Q ν) {ν' : Measure (EuclideanSpace ℝ (Fin d))}
    (he : ∀ D : Set (EuclideanSpace ℝ (Fin d)), IsOpen D → Bornology.IsBounded D → ∀ x ∈ D,
      greenPotential Q D ν x = greenPotential Q D ν' x) :
    ν = ν' := by
  have hν' : HasBoundedGreenPotentials Q ν' := by
    intro D hD hb
    obtain ⟨C, hC⟩ := hν D hD hb
    refine ⟨C, fun x hx => ?_⟩
    rw [← he D hD hb x hx]
    exact hC x hx
  have : IsLocallyFiniteMeasure ν := Kallenberg.Internal.PotentialTheory.GreenFiniteness.finite hQ hν
  have : IsLocallyFiniteMeasure ν' := Kallenberg.Internal.PotentialTheory.GreenFiniteness.finite hQ hν'
  refine Measure.OuterRegular.ext_isOpen_isBounded fun D hD hb => ?_
  have hG : greenPotential Q D ν = greenPotential Q D ν' :=
    funext (greenPotential_eq (he D hD hb))
  have hRHS : ∀ t : ℝ≥0,
      (∫⁻ y in D, ∫⁻ ω,
        lebesgueNNReal {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} ∂Q y ∂ν)
      = ∫⁻ y in D, ∫⁻ ω,
        lebesgueNNReal {s : ℝ≥0 | s ≤ t ∧ (s : WithTop ℝ≥0) < domainExitTime D ω} ∂Q y ∂ν' := by
    intro t
    have hlossν := GreenLoss.lintegral_greenPotential_sub_killedTransition_eq_occupation hQ hν hD hb t
    have hlossν' := GreenLoss.lintegral_greenPotential_sub_killedTransition_eq_occupation hQ hν' hD hb t
    have hLHS :
        (∫⁻ x in D, (greenPotential Q D ν x -
          killedTransitionENNReal Q (fun s ω ↦ ω.1 s) (domainExitTime D) t
            (greenPotential Q D ν) x))
        = ∫⁻ x in D, (greenPotential Q D ν' x -
          killedTransitionENNReal Q (fun s ω ↦ ω.1 s) (domainExitTime D) t
            (greenPotential Q D ν') x) := by
      rw [hG]
    exact hlossν.symm.trans (hLHS.trans hlossν')
  have hseq : ∀ n : ℕ,
      (∫⁻ y in D, ∫⁻ ω,
        ((1 : ℝ≥0) / (n + 1) : ℝ≥0∞)⁻¹ *
          lebesgueNNReal {s : ℝ≥0 | s ≤ (1 : ℝ≥0) / (n + 1) ∧
            (s : WithTop ℝ≥0) < domainExitTime D ω} ∂Q y ∂ν)
      = ∫⁻ y in D, ∫⁻ ω,
        ((1 : ℝ≥0) / (n + 1) : ℝ≥0∞)⁻¹ *
          lebesgueNNReal {s : ℝ≥0 | s ≤ (1 : ℝ≥0) / (n + 1) ∧
            (s : WithTop ℝ≥0) < domainExitTime D ω} ∂Q y ∂ν' := by
    intro n
    let t : ℝ≥0 := (1 : ℝ≥0) / (n + 1)
    let c : ℝ≥0∞ := (t : ℝ≥0∞)⁻¹
    have h := congrArg (fun x : ℝ≥0∞ => c * x) (hRHS t)
    rw [const_mul_loss_rhs (Q := Q) (ν := ν) hD t c] at h
    rw [const_mul_loss_rhs (Q := Q) (ν := ν') hD t c] at h
    simpa [t, c] using h
  have hlimν := outer_tendsto (Q := Q) (μ := ν) hQ hD hb
  have hlimν' := outer_tendsto (Q := Q) (μ := ν') hQ hD hb
  have hlimν_shift : Tendsto (fun n : ℕ => ∫⁻ y in D, ∫⁻ ω,
        ((1 : ℝ≥0) / (n + 1) : ℝ≥0∞)⁻¹ *
          lebesgueNNReal {s : ℝ≥0 | s ≤ (1 : ℝ≥0) / (n + 1) ∧
            (s : WithTop ℝ≥0) < domainExitTime D ω} ∂Q y ∂ν') atTop (𝓝 (ν D)) :=
    hlimν.congr' (Filter.Eventually.of_forall fun n => hseq n)
  exact tendsto_nhds_unique hlimν_shift hlimν'

end Kallenberg.Internal.PotentialTheory.GreenInjective
