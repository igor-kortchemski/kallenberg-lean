/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.LevyProcesses.CompoundPoissonCoupling
-- `import all` for the private `iSup_eq_max_iSup_nnrat_of_isRightContinuous`
import all Kallenberg.Internal.LevyProcesses.CompoundPoissonCoupling
import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-! # Auxiliary results: Measurable suprema and uniform errors

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.ProcessCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses.PathBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}

/-- Two sequences of paths are uniformly close in probability on every bounded time interval:
the running supremum of the difference tends to `0` in probability for every `t`. -/
def Near (P : Measure Ω) (U V : ℕ → ℝ≥0 → Ω → (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ t, TendstoInMeasure P (fun n ↦ runningSup (fun s ω ↦ U n s ω - V n s ω) t) atTop (fun _ ↦ 0)

/-- The running supremum of an almost surely right-continuous measurable process is almost
everywhere measurable. -/
theorem sup {Z : ℝ≥0 → Ω → (EuclideanSpace ℝ (Fin d))} (hm : ∀ s, Measurable (Z s))
    (hc : ∀ᵐ ω ∂P, IsRightContinuous fun s ↦ Z s ω) (t : ℝ≥0) :
    AEMeasurable (runningSup Z t) P := by
  have hend : Measurable fun ω ↦ ‖Z t ω‖ₑ := (hm t).enorm
  have hrat : Measurable fun ω ↦ ⨆ q : ℚ≥0, ⨆ (_ : (q : ℝ≥0) ≤ t), ‖Z (q : ℝ≥0) ω‖ₑ := by
    refine Measurable.iSup fun q ↦ Measurable.iSup_Prop _ ?_
    exact (hm (q : ℝ≥0)).enorm
  refine (hend.max hrat).aemeasurable.congr ?_
  filter_upwards [hc] with ω hω
  have hrc : IsRightContinuous fun s ↦ ‖Z s ω‖ₑ := hω.continuous_comp continuous_enorm
  exact (iSup_eq_max_iSup_nnrat_of_isRightContinuous hrc t).symm

variable {U V W Z : ℕ → ℝ≥0 → Ω → (EuclideanSpace ℝ (Fin d))}

/-- Uniform convergence in probability is transitive. -/
theorem triangle (h : Near P U V) (g : Near P W V) : Near P U W := by
  intro t
  have hbound : ∀ n, runningSup (fun s ω ↦ U n s ω - W n s ω) t ≤ᵐ[P]
      (fun ω ↦ runningSup (fun s ω ↦ U n s ω - V n s ω) t ω +
        runningSup (fun s ω ↦ W n s ω - V n s ω) t ω) := by
    intro n
    refine Eventually.of_forall fun ω ↦ ?_
    refine iSup₂_le fun s hs ↦ ?_
    have htri : ‖U n s ω - W n s ω‖ₑ ≤
        ‖U n s ω - V n s ω‖ₑ + ‖W n s ω - V n s ω‖ₑ := by
      have heq : U n s ω - W n s ω = (U n s ω - V n s ω) + (-(W n s ω - V n s ω)) := by
        abel
      rw [heq]
      calc ‖(U n s ω - V n s ω) + (-(W n s ω - V n s ω))‖ₑ
          ≤ ‖U n s ω - V n s ω‖ₑ + ‖-(W n s ω - V n s ω)‖ₑ := enorm_add_le _ _
        _ = ‖U n s ω - V n s ω‖ₑ + ‖W n s ω - V n s ω‖ₑ := by rw [enorm_neg]
    exact htri.trans (add_le_add
      (le_iSup₂_of_le (f := fun s (_ : s ≤ t) ↦ ‖U n s ω - V n s ω‖ₑ) s hs le_rfl)
      (le_iSup₂_of_le (f := fun s (_ : s ≤ t) ↦ ‖W n s ω - V n s ω‖ₑ) s hs le_rfl))
  exact Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_of_le hbound
    (Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_add (h t) (g t))

/-- Uniform convergence in probability is preserved by sums. -/
theorem add (h : Near P U V) (g : Near P W Z) : Near P (U + W) (V + Z) := by
  intro t
  have hbound : ∀ n, runningSup (fun s ω ↦ (U + W) n s ω - (V + Z) n s ω) t ≤ᵐ[P]
      (fun ω ↦ runningSup (fun s ω ↦ U n s ω - V n s ω) t ω +
        runningSup (fun s ω ↦ W n s ω - Z n s ω) t ω) := by
    intro n
    refine Eventually.of_forall fun ω ↦ ?_
    refine iSup₂_le fun s hs ↦ ?_
    have htri : ‖(U + W) n s ω - (V + Z) n s ω‖ₑ ≤
        ‖U n s ω - V n s ω‖ₑ + ‖W n s ω - Z n s ω‖ₑ := by
      have heq : (U + W) n s ω - (V + Z) n s ω =
          (U n s ω - V n s ω) + (W n s ω - Z n s ω) := by
        change (U n s ω + W n s ω) - (V n s ω + Z n s ω) = _
        abel
      rw [heq]
      exact enorm_add_le _ _
    exact htri.trans (add_le_add
      (le_iSup₂_of_le (f := fun s (_ : s ≤ t) ↦ ‖U n s ω - V n s ω‖ₑ) s hs le_rfl)
      (le_iSup₂_of_le (f := fun s (_ : s ≤ t) ↦ ‖W n s ω - Z n s ω‖ₑ) s hs le_rfl))
  exact Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_of_le hbound
    (Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_add (h t) (g t))

/-- Uniform convergence in probability is preserved by composition with a measure-preserving map. -/
theorem pull {Λ : Type*} [MeasurableSpace Λ] {Q : Measure Λ} {π : Λ → Ω}
    (p : MeasurePreserving π Q P) (h : Near P U V) :
    Near Q (fun n s ω ↦ U n s (π ω)) (fun n s ω ↦ V n s (π ω)) := by
  intro t
  rw [Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_iff]
  intro ε hε
  have ht := (Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_iff
    (fun n ↦ runningSup (fun s ω ↦ U n s ω - V n s ω) t)).mp (h t) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ ↦ zero_le) fun n ↦ ?_
  have hpre : {ω : Λ | ε ≤ runningSup (fun s ω ↦ U n s (π ω) - V n s (π ω)) t ω} =
      π ⁻¹' {ω : Ω | ε ≤ runningSup (fun s ω ↦ U n s ω - V n s ω) t ω} := by
    ext ω
    rfl
  rw [hpre]
  exact p.measure_preimage_le _

/-- A linearly time-rescaled convergent sequence of drifts is uniformly close in probability. -/
theorem drift {b c : ℕ → (EuclideanSpace ℝ (Fin d))}
    (h : Tendsto (fun n ↦ b n - c n) atTop (𝓝 0)) :
    Near P (fun n t _ ↦ (t : ℝ) • b n) (fun n t _ ↦ (t : ℝ) • c n) := by
  intro t
  have hbound : ∀ (n : ℕ) (ω : Ω),
      runningSup (fun s ω ↦ (s : ℝ) • b n - (s : ℝ) • c n) t ω ≤
        ENNReal.ofReal ((t : ℝ) * ‖b n - c n‖) := by
    intro n ω
    unfold runningSup
    refine iSup₂_le fun s hs ↦ ?_
    have hsle : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hs
    have hsnonneg : (0 : ℝ) ≤ (s : ℝ) := NNReal.coe_nonneg s
    have hnorm : ‖(s : ℝ) • b n - (s : ℝ) • c n‖ = (s : ℝ) * ‖b n - c n‖ := by
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsnonneg]
    calc ‖(s : ℝ) • b n - (s : ℝ) • c n‖ₑ
        = ENNReal.ofReal ‖(s : ℝ) • b n - (s : ℝ) • c n‖ := (ofReal_norm _).symm
      _ = ENNReal.ofReal ((s : ℝ) * ‖b n - c n‖) := by rw [hnorm]
      _ ≤ ENNReal.ofReal ((t : ℝ) * ‖b n - c n‖) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hsle (norm_nonneg _))
  have hlim : Tendsto (fun n ↦ ENNReal.ofReal ((t : ℝ) * ‖b n - c n‖)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ (t : ℝ) * ‖b n - c n‖) atTop (𝓝 0) := by
      simpa using h.norm.const_mul (t : ℝ)
    simpa [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hmul
  rw [Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_iff]
  intro ε hε
  rw [ENNReal.tendsto_atTop_zero]
  intro δ _
  by_cases hεtop : ε = ∞
  · refine ⟨0, fun n _ ↦ ?_⟩
    have hempty : {ω : Ω | ε ≤
        runningSup (fun s ω ↦ (s : ℝ) • b n - (s : ℝ) • c n) t ω} = ∅ := by
      rw [hεtop]
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt (hbound n ω) ENNReal.ofReal_lt_top
    rw [hempty, measure_empty]
    exact zero_le
  · have hε0 : ε ≠ 0 := hε.ne'
    have hhalf_pos : 0 < ε / 2 := ENNReal.div_pos hε0 (by norm_num)
    have hhalf_lt : ε / 2 < ε := ENNReal.half_lt_self hε0 hεtop
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp hlim (ε / 2) hhalf_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hempty : {ω : Ω | ε ≤
        runningSup (fun s ω ↦ (s : ℝ) • b n - (s : ℝ) • c n) t ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_le_of_lt (hbound n ω) (lt_of_le_of_lt (hN n hn) hhalf_lt)
    rw [hempty, measure_empty]
    exact zero_le

end Kallenberg.Internal.LevyProcesses.PathBounds
