/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.ArrayLaws
public import Kallenberg.Internal.PointProcesses.ExtendedPoissonDirac
-- `import all` for the private `iIndepFun_of_const`
import all Kallenberg.Internal.PointProcesses.ExtendedPoissonDirac

/-! # Auxiliary results: Deterministic infinite rows escaping to infinity

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.PoissonSuperpositions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.ParticleSystems

/-- A bounded set of reals eventually avoids the natural numbers tending to infinity. -/
private lemma eventually_not_mem_of_isBounded {B : Set ℝ} (hb : Bornology.IsBounded B) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ∉ B := by
  obtain ⟨r, hr⟩ := hb.subset_closedBall (0 : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt r
  refine eventually_atTop.2 ⟨N, fun n hn hmem => ?_⟩
  have hdist : dist (n : ℝ) 0 ≤ r := Metric.mem_closedBall.mp (hr hmem)
  have habs : |(n : ℝ)| ≤ r := by simpa [Real.dist_eq] using hdist
  have hle : (n : ℝ) ≤ r := (abs_le.mp habs).2
  have hNle : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  linarith

/-- The natural-number Dirac measures vanish on a bounded measurable set eventually. -/
private lemma eventually_dirac_nat_apply_eq_zero {B : Set ℝ} (hB : MeasurableSet B)
    (hb : Bornology.IsBounded B) :
    ∀ᶠ n : ℕ in atTop, (Measure.dirac (n : ℝ)) B = 0 := by
  filter_upwards [eventually_not_mem_of_isBounded hb] with n hn
  rw [Measure.dirac_apply' (n : ℝ) hB]
  exact Set.indicator_of_notMem hn _

/-- A countable sum of the same Dirac measure is not boundedly finite. -/
private lemma not_isBoundedlyFinite_sum_const_dirac (x : ℝ) :
    ¬ (Measure.sum fun _ : ℕ => Measure.dirac x).IsBoundedlyFinite := by
  intro h
  have hfin : (Measure.sum fun _ : ℕ => Measure.dirac x) {x} < ∞ :=
    h.measure_lt_top_of_isBounded Bornology.isBounded_singleton
  have htop : (Measure.sum fun _ : ℕ => Measure.dirac x) {x} = ∞ := by
    rw [Measure.sum_apply _ (measurableSet_singleton x)]
    simp only [Measure.dirac_apply_of_mem (Set.mem_singleton x)]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := (1 : ℝ≥0∞)) one_ne_zero
  rw [htop] at hfin
  exact lt_irrefl ∞ hfin

/-- [kallenberg2021], Theorems 30.1 to 30.3: the row sums of a null array of point processes need
not be finite on bounded sets. On the line, let `ξ_{nj} = δ_n` for every `j`. On each bounded set
all the terms of the row `n` vanish for large `n`, so that the numerical conditions of Theorems 30.1
and 30.3 hold for the intensity `0`; but each row sum is infinite at the point `n`, and is not a
random measure. -/
theorem exists_isNullRandomMeasureArray_ae_not_isBoundedlyFinite_sum :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : ℕ → ℕ → Ω → Measure ℝ),
      IsProbabilityMeasure P ∧ IsNullRandomMeasureArray (ι := fun _ ↦ ℕ) ξ P ∧ (∀ n j, IsPointProcess (ξ n j) P) ∧
        (∀ B : Set ℝ, MeasurableSet B → Bornology.IsBounded B → ∀ᶠ n in atTop, ∀ j ω, ξ n j ω B = 0) ∧
          ∀ n, ∀ᵐ ω ∂P, ¬ (Measure.sum fun j ↦ ξ n j ω).IsBoundedlyFinite := by
  refine ⟨Unit, inferInstance, Measure.dirac (), fun n _ _ => Measure.dirac (n : ℝ), inferInstance, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro n j
      exact { measurable := measurable_const
              ae_isBoundedlyFinite := Filter.Eventually.of_forall fun _ => inferInstance }
    · intro n
      exact Kallenberg.Internal.PointProcesses.iIndepFun_of_const (P := Measure.dirac ())
        (g := fun _ : ℕ => Measure.dirac (n : ℝ))
    · intro B hBmeas hBbdd
      have hev := eventually_dirac_nat_apply_eq_zero hBmeas hBbdd
      have heq : (fun n : ℕ => ⨆ j : ℕ, ∫⁻ _ : Unit, min ((Measure.dirac (n : ℝ)) B) 1 ∂Measure.dirac ()) =ᶠ[atTop]
          fun _ => (0 : ℝ≥0∞) := by
        filter_upwards [hev] with n hn
        have hj : ∀ j : ℕ, ∫⁻ _ : Unit, min ((Measure.dirac (n : ℝ)) B) 1 ∂Measure.dirac () = 0 := by
          intro j
          have hzero : ∀ _ : Unit, min ((Measure.dirac (n : ℝ)) B) (1 : ℝ≥0∞) = 0 := by
            intro
            rw [hn]
            simp
          rw [lintegral_congr hzero, lintegral_zero]
        exact le_antisymm (iSup_le fun j => le_of_eq (hj j)) zero_le
      exact tendsto_const_nhds.congr' heq.symm
  · intro n j
    exact { measurable := measurable_const
            ae_isBoundedlyFinite := Filter.Eventually.of_forall fun _ => inferInstance
            ae_isPointMeasure := Filter.Eventually.of_forall fun _ =>
              Kallenberg.Internal.PointProcesses.dirac_isPointMeasure (n : ℝ) }
  · intro B hBmeas hBbdd
    filter_upwards [eventually_dirac_nat_apply_eq_zero hBmeas hBbdd] with n hn
    intro j ω
    exact hn
  · intro n
    refine Filter.Eventually.of_forall fun ω => ?_
    change ¬ (Measure.sum fun _ : ℕ => Measure.dirac (n : ℝ)).IsBoundedlyFinite
    exact not_isBoundedlyFinite_sum_const_dirac (n : ℝ)

end Kallenberg.Internal.ParticleSystems
