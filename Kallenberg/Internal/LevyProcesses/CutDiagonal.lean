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
public import Kallenberg.Internal.LevyProcesses.TailLimits
public import Kallenberg.Internal.LevyProcesses.ClockPairs
public import Kallenberg.Internal.LevyProcesses.CutLaw
-- `import all` for the private `exists_tendsto_atTop_eventually`
import all Kallenberg.Internal.InfinitelyDivisible.CountableNullArrays
import Kallenberg.InfinitelyDivisible.LevyKhinchin
import Kallenberg.Internal.StochasticCalculus.RunningSupremum
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Auxiliary results: Slowly shrinking cut and matched large jumps

A cut radius that decreases to `0` slowly enough along a weakly convergent sequence of infinitely
divisible laws: the truncated characteristics still converge, and the compound Poisson processes of
the jumps above the cut can be matched. Lemmas for the proofs of the statements of
`Kallenberg.LevyProcesses.ProcessCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses.CutDiagonal

/-- Along a weakly convergent sequence of laws with characteristics `S n` and limit characteristics
`T`, there are cut radii `r n → 0` in `(0, 1]` for which the truncated covariances converge to the
Gaussian covariance of `T`, the truncated drifts of `S n` and `T` become close, and the compound
Poisson processes of the jumps larger than `r n` can be realized on one probability space so that
they are uniformly close in probability on bounded time intervals. -/
theorem exists_cut_radii {d : ℕ} {S : ℕ → LevyTriple d} {T : LevyTriple d}
    {μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (hs : ∀ n, HasCharacteristics (μ n : Measure (EuclideanSpace ℝ (Fin d))) (S n))
    (ht : HasCharacteristics (ν : Measure (EuclideanSpace ℝ (Fin d))) T)
    (hw : Tendsto μ atTop (𝓝 ν)) :
    ∃ (r : ℕ → ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (U V : ℕ → ℝ≥0 → Ω → (EuclideanSpace ℝ (Fin d))),
      (∀ n, 0 < r n ∧ r n ≤ 1) ∧ Tendsto r atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (S n).truncCov (r n)) atTop (𝓝 T.cov) ∧
      Tendsto (fun n ↦ (S n).truncDrift (r n) - T.truncDrift (r n)) atTop (𝓝 0) ∧
      IsProbabilityMeasure P ∧ (∀ n t, Measurable (U n t)) ∧ (∀ n t, Measurable (V n t)) ∧
      (∀ n, IsCompoundPoissonProcess (U n) ((S n).levy.restrict {x | r n < ‖x‖}) P) ∧
      (∀ n, IsCompoundPoissonProcess (V n) (T.levy.restrict {x | r n < ‖x‖}) P) ∧
      PathBounds.Near P U V := by
  let a : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ha (k : ℕ) : 0 < a k := Nat.one_div_pos_of_nat
  have ha1 (k : ℕ) : a k ≤ 1 := by
    have h := Nat.one_div_le_one_div (α := ℝ) (Nat.zero_le k)
    simpa [a] using h
  have ha0 : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose b hb hbs using fun k ↦ TailLimits.radius T (ha k)
  have hc (k : ℕ) := (tendsto_iff_characteristics hs ht (hb k).1 (hbs k)).1 hw
  obtain ⟨Ω, mΩ, P, U, V, hP, hUm, hVm, hU, hV, hnear⟩ :=
    ClockPairs.exists_compoundPoisson_models (fun k n ↦ TailLimits.tail (S n) (b k) (hb k).1)
      (fun k ↦ TailLimits.tail T (b k) (hb k).1)
      fun k ↦ TailLimits.tail_tendsto (hb k).1 (hbs k) (hc k).1 (hc k).2.2
  have hev (k : ℕ) : ∀ᶠ n in atTop,
      (∀ i l, dist ((S n).truncCov (b k) i l) (T.truncCov (b k) i l) < a k) ∧
      dist ((S n).truncDrift (b k)) (T.truncDrift (b k)) < a k ∧
      P {ω | ENNReal.ofReal (a k) ≤ runningSup (fun s ω ↦ U k n s ω - V k s ω) (k : ℝ≥0) ω} ≤
        ENNReal.ofReal (a k) := by
    have hpos : 0 < ENNReal.ofReal (a k) := ENNReal.ofReal_pos.2 (ha k)
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · refine eventually_all.2 fun i ↦ eventually_all.2 fun l ↦ ?_
      exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hc k).1 i) l).eventually
        (Metric.ball_mem_nhds _ (ha k))
    · exact (hc k).2.1.eventually (Metric.ball_mem_nhds _ (ha k))
    · exact ENNReal.tendsto_nhds_zero.1
        ((Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_iff _).1 (hnear k k) _ hpos) _ hpos
  obtain ⟨j, hj, hjQ⟩ := Kallenberg.Internal.InfinitelyDivisible.Countable.exists_tendsto_atTop_eventually
    (Q := fun n k ↦
      (∀ i l, dist ((S n).truncCov (b k) i l) (T.truncCov (b k) i l) < a k) ∧
      dist ((S n).truncDrift (b k)) (T.truncDrift (b k)) < a k ∧
      P {ω | ENNReal.ofReal (a k) ≤ runningSup (fun s ω ↦ U k n s ω - V k s ω) (k : ℝ≥0) ω} ≤
        ENNReal.ofReal (a k))
    hev
  have haj : Tendsto (fun n ↦ a (j n)) atTop (𝓝 0) := ha0.comp hj
  have hr : ∀ n, 0 < b (j n) ∧ b (j n) ≤ 1 := fun n ↦
    ⟨(hb (j n)).1, (hb (j n)).2.le.trans (ha1 (j n))⟩
  have hr0 : Tendsto (fun n ↦ b (j n)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hr n).1.le) (fun n ↦ (hb (j n)).2.le) haj
  refine ⟨fun n ↦ b (j n), Ω, mΩ, P, fun n ↦ U (j n) n, fun n ↦ V (j n), hr, hr0, ?_, ?_, hP,
    fun n ↦ hUm (j n) n, fun n ↦ hVm (j n), fun n ↦ ?_, fun n ↦ ?_, fun t ↦ ?_⟩
  · refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun l ↦ ?_
    have hlim := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (CutLaw.limit T hr hr0) i) l
    refine hlim.congr_dist (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_ haj)
    filter_upwards [hjQ] with n hn
    rw [dist_comm]
    exact (hn.1 i l).le
  · refine squeeze_zero_norm' ?_ haj
    filter_upwards [hjQ] with n hn
    rw [← dist_eq_norm]
    exact hn.2.1.le
  · simpa only [TailLimits.coe_tail] using hU (j n) n
  · simpa only [TailLimits.coe_tail] using hV (j n)
  · rw [Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_iff]
    intro ε hε
    have haj' : Tendsto (fun n ↦ ENNReal.ofReal (a (j n))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal haj
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds haj'
      (.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hjQ, ENNReal.tendsto_nhds_zero.1 haj' ε hε,
      ((tendsto_natCast_atTop_atTop (R := ℝ≥0)).comp hj).eventually_ge_atTop t] with n hn hεn htn
    refine (measure_mono fun ω hω ↦ ?_).trans hn.2.2
    exact hεn.trans (le_trans hω (biSup_mono fun s hs ↦ hs.trans htn))

end Kallenberg.Internal.LevyProcesses.CutDiagonal
