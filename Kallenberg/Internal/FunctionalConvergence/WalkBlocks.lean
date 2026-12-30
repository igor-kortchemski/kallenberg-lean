/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathTightness
public import Kallenberg.Internal.FunctionalConvergence.BlockPowers
import Kallenberg.Internal.RandomWalk.Returns
-- `import all` for the private `charFun_map_walk`
import all Kallenberg.Internal.RandomWalk.CharFunCriteria
import Kallenberg.LimitTheorems.CharacteristicFunctions
import Kallenberg.Feller.Characteristics
import Kallenberg.Internal.Feller.LevyProcessChecks
import Kallenberg.Internal.InfinitelyDivisible.Uniqueness
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Auxiliary results: Limits at arbitrary block lengths

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.OptionalTimeCriteria`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence.WalkBlocks

/-- If `r n → ∞` and `u n → t`, then `⌊r n * u n⌋₊ / r n → t`. -/
theorem tendsto_floor_mul_div {r u : ℕ → ℝ≥0} {t : ℝ≥0}
    (hr : Tendsto r atTop atTop) (hu : Tendsto u atTop (𝓝 t)) :
    Tendsto (fun n => (⌊r n * u n⌋₊ : ℝ) / (r n : ℝ)) atTop (𝓝 (t : ℝ)) := by
  have hr' : Tendsto (fun n => (r n : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr hr
  have hev : ∀ᶠ n in atTop, 0 < (r n : ℝ) := hr'.eventually (eventually_gt_atTop 0)
  have hinv : Tendsto (fun n => 1 / (r n : ℝ)) atTop (𝓝 0) := by
    simpa [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp hr')
  have hu' : Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (t : ℝ)) := NNReal.tendsto_coe.mpr hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun n => (⌊r n * u n⌋₊ : ℝ) / (r n : ℝ))
    (g := fun n => (u n : ℝ) - 1 / (r n : ℝ)) (h := fun n => (u n : ℝ)) ?_ hu' ?_ ?_
  · simpa [sub_zero] using hu'.sub hinv
  · filter_upwards [hev] with n hn
    have hlt : r n * u n < ((⌊r n * u n⌋₊ : ℕ) : ℝ≥0) + 1 :=
      Nat.lt_floor_add_one (r n * u n)
    have hlt' : (r n : ℝ) * (u n : ℝ) < ((⌊r n * u n⌋₊ : ℕ) : ℝ) + 1 := by
      exact_mod_cast hlt
    have hdiv : (u n : ℝ) - 1 / (r n : ℝ) = ((r n : ℝ) * (u n : ℝ) - 1) / (r n : ℝ) := by
      field_simp
    rw [hdiv, div_le_div_iff_of_pos_right hn]
    linarith
  · filter_upwards [hev] with n hn
    have hle : ((⌊r n * u n⌋₊ : ℕ) : ℝ≥0) ≤ r n * u n :=
      Nat.floor_le (by positivity)
    have hle' : ((⌊r n * u n⌋₊ : ℕ) : ℝ) ≤ (r n : ℝ) * (u n : ℝ) := by
      exact_mod_cast hle
    rw [div_le_iff₀ hn]
    simpa [mul_comm] using hle'

/-- If a random walk `Y n` converges in distribution at the blocks `⌊r n⌋₊` to a Lévy process `Z`
at time `1`, with `r n → ∞`, then it converges in distribution at blocks of any length `k n` whose
ratio `k n / r n` tends to `t`, to `Z t`. -/
theorem tendstoInDistribution_of_block_ratio {d : ℕ} {Ω : ℕ → Type*} {Ω' : Type*}
    {m : ∀ n, MeasurableSpace (Ω n)}
    {m' : MeasurableSpace Ω'} {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {Y : ∀ n, ℕ → Ω n → EuclideanSpace ℝ (Fin d)}
    {Z : Ω' → CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d))} {r : ℕ → ℝ≥0}
    (hy : ∀ n, IsRandomWalk (Y n) (P n)) (hz : IsLevyProcess (fun t ω => Z ω t) P')
    (hr : Tendsto r atTop atTop)
    (h : TendstoInDistribution (fun n => Y n ⌊r n⌋₊) atTop (fun ω => Z ω 1) P P') :
    ∀ (k : ℕ → ℕ) (t : ℝ≥0), Tendsto (fun n => (k n : ℝ) / (r n : ℝ)) atTop (𝓝 (t : ℝ)) →
      TendstoInDistribution (fun n => Y n (k n)) atTop (fun ω => Z ω t) P P' := by
  intro k t hkt
  let E := EuclideanSpace ℝ (Fin d)
  let f : ℕ → E → ℂ := fun n => charFun ((P n).map (Y n 1))
  obtain ⟨T, hT, -⟩ := Kallenberg.IsLevyProcess.existsUnique_hasCharacteristics hz
  let g : E → ℂ := fun x => Kallenberg.Internal.InfinitelyDivisible.levyExponent T x
  have hg_cont : Continuous g := Kallenberg.Internal.InfinitelyDivisible.continuous_levyExponent T
  have hg0 : g 0 = 0 := Kallenberg.Internal.InfinitelyDivisible.levyExponent_zero T
  have hf_cont : ∀ n, Continuous (f n) := fun n => continuous_charFun
  have hf0 : ∀ n, f n 0 = 1 := by
    intro n
    simp [f, charFun_zero]
  have hr' : Tendsto (fun n => (r n : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr hr
  let M : ℕ → ℕ := fun n => ⌊r n⌋₊
  have hM : Tendsto M atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [hr'.eventually (eventually_ge_atTop ((b : ℝ) + 1))] with n hn
    have hlt : (r n : ℝ) < ((M n : ℕ) : ℝ) + 1 := by
      exact_mod_cast Nat.lt_floor_add_one (r n)
    exact le_of_lt (by exact_mod_cast (by linarith : (b : ℝ) < ((M n : ℕ) : ℝ)))
  have hMr : Tendsto (fun n => ((M n : ℕ) : ℝ) / (r n : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    have h := tendsto_floor_mul_div hr (tendsto_const_nhds (x := (1 : ℝ≥0)))
    simpa [M] using h
  have hkM : Tendsto (fun n => (k n : ℝ) / ((M n : ℕ) : ℝ)) atTop (𝓝 (t : ℝ)) := by
    have hdiv := hkt.div hMr one_ne_zero
    rw [div_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hr'.eventually (eventually_gt_atTop 0),
      hM.eventually (eventually_ge_atTop 1)] with n hrpos hMpos
    have hrne : (r n : ℝ) ≠ 0 := ne_of_gt hrpos
    have hMne : ((M n : ℕ) : ℝ) ≠ 0 := by
      have : M n ≠ 0 := by omega
      exact_mod_cast this
    change ((k n : ℝ) / (r n : ℝ)) / (((M n : ℕ) : ℝ) / (r n : ℝ)) =
      (k n : ℝ) / ((M n : ℕ) : ℝ)
    field_simp
  let μ : ℕ → ProbabilityMeasure E := fun n => ⟨(P n).map (Y n ⌊r n⌋₊), inferInstance⟩
  let ν : ProbabilityMeasure E := ⟨P'.map (fun ω => Z ω 1), inferInstance⟩
  have hμν : Tendsto μ atTop (𝓝 ν) := h.tendsto
  have hlaw (n : ℕ) : HasLaw (Y n 1) ((P n).map (Y n 1)) (P n) :=
    hasLaw_map (Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk (hy n) 1)
  have hu : ∀ R : ℝ, 0 ≤ R →
      TendstoUniformlyOn (fun n x => f n x ^ (M n)) (fun x => Complex.exp (g x))
        atTop (Metric.closedBall 0 R) := by
    intro R _
    have hweak := Kallenberg.uniformOn_charFun_of_weak_convergence μ ν hμν
      (Metric.isBounded_closedBall (x := (0 : E)) (r := R))
    have hweak' : TendstoUniformlyOn (fun n x => f n x ^ (M n))
        (fun x => Complex.exp (g x)) atTop (Metric.closedBall 0 R) := by
      refine hweak.congr ?_ |>.congr_right ?_
      · filter_upwards with n x _
        exact Kallenberg.Internal.RandomWalk.charFun_map_walk (hy n) (hlaw n) ⌊r n⌋₊ x
      · intro x _
        exact (Kallenberg.Internal.Feller.IsLevyProcess.charFun_eq hz hT 1 x).trans (by simp [g])
    exact hweak'
  have hchar : ∀ u : E, Tendsto (fun n => charFun ((P n).map (Y n (k n))) u) atTop
      (𝓝 (charFun (P'.map (fun ω => Z ω t)) u)) := by
    intro u
    have hres := Kallenberg.Internal.FunctionalConvergence.BlockPowers.tendsto_pow_of_tendsto_div
      (f := f) hf_cont hf0 hg_cont hg0 hM hu hkM u
    have hleft : (fun n => f n u ^ k n) = (fun n => charFun ((P n).map (Y n (k n))) u) := by
      funext n
      exact (Kallenberg.Internal.RandomWalk.charFun_map_walk (hy n) (hlaw n) (k n) u).symm
    have hright : Complex.exp (((t : ℝ) : ℂ) * g u) =
        charFun (P'.map (fun ω => Z ω t)) u := by
      exact (Kallenberg.Internal.Feller.IsLevyProcess.charFun_eq hz hT t u).symm
    rw [← hleft, ← hright]
    exact hres
  refine MeasureTheory.TendstoInDistribution.of_tendsto_charFun ?_ ?_ hchar
  · intro n
    exact Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk (hy n) (k n)
  · exact (Kallenberg.IsLevyProcess.isProbabilityMeasure_and_aemeasurable hz).2 t

end Kallenberg.Internal.FunctionalConvergence.WalkBlocks
