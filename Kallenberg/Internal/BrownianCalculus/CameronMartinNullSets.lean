/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.Brownian.BrownianTimeInversion
public import Kallenberg.Internal.JumpProcess.Points

/-! # Auxiliary results: a null set of the completed filtration of full measure after the shift

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.CameronMartin`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

private theorem ae_tendsto_coordinate_div {d : ℕ} {P : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))}
    [IsProbabilityMeasure P] (hB : IsBrownianVec ContinuousPath.eval P) (i : Fin d) :
    ∀ᵐ x ∂P, Tendsto (fun n : ℕ ↦ x.1 (n + 1) i / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 0) := by
  have hY := Kallenberg.Internal.Brownian.isBrownianReal_inversion (hB.isBrownianReal i)
  have hn : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.1
    simpa [NNReal.coe_div, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  filter_upwards [hY.tendsto_nhds_zero] with x hx
  have hlim := hx.comp hn
  simpa [ContinuousPath.eval, Function.comp_def, one_div, div_eq_mul_inv, mul_comm] using hlim

private theorem measurable_coordinate {d : ℕ} (t : ℝ≥0) (i : Fin d) :
    Measurable (fun x : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ x.1 t i) := by
  exact (measurable_pi_apply i).comp ((WithLp.measurable_ofLp 2 _).comp
    ((measurable_pi_apply t).comp measurable_subtype_coe))

private theorem measurable_pathTranslate {d : ℕ} (h : ContinuousPath (EuclideanSpace ℝ (Fin d))) :
    Measurable (ContinuousPath.translate h) := by
  apply Measurable.subtype_mk
  exact Measurable.of_eval fun t ↦
    ((measurable_pi_apply t).comp measurable_subtype_coe).add measurable_const

/-- Counterexample to [kallenberg2021], Theorem 19.23 for the globally completed filtration:
global completion puts a drift-detecting null event at time zero. -/
theorem exists_isCameronMartinDensity_not_absolutelyContinuous_map_translate {d : ℕ}
    {P₀ : Measure (ContinuousPath (EuclideanSpace ℝ (Fin d)))} [IsProbabilityMeasure P₀] [NeZero d]
    (hB : IsBrownianVec ContinuousPath.eval P₀) :
    ∃ (h : ContinuousPath (EuclideanSpace ℝ (Fin d))) (f : ℝ≥0 → EuclideanSpace ℝ (Fin d))
      (A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))), IsCameronMartinDensity f h.1 ∧ MeasurableSet A ∧
        MeasurableSet[(Filtration.pathInduced Continuous).completed P₀ 0] A ∧ P₀ A = 0 ∧
          P₀.map (ContinuousPath.translate h) A = 1 := by
  let i : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let f : ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun _ ↦ e
  let h : ContinuousPath (EuclideanSpace ℝ (Fin d)) :=
    ⟨fun t ↦ (t : ℝ) • e, by fun_prop⟩
  have hf : IsCameronMartinDensity f h.1 := by
    refine ⟨measurable_const, ?_, ?_⟩
    · intro t
      simp [f, e, enorm_eq_nnnorm, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    · intro t
      simp [f, h, Measure.real, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  let A : Set (ContinuousPath (EuclideanSpace ℝ (Fin d))) :=
    {x | Tendsto (fun n : ℕ ↦ x.1 (n + 1) i / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1)}
  have hAm : MeasurableSet A := by
    exact measurableSet_tendsto (𝓝 1) fun n ↦ (measurable_coordinate (n + 1) i).div_const _
  have hlim := ae_tendsto_coordinate_div hB i
  have hP₀ : P₀ A = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hlim] with x hx
    intro hxA
    change Tendsto (fun n : ℕ ↦ x.1 (n + 1) i / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) at hxA
    exact zero_ne_one (tendsto_nhds_unique hx hxA)
  refine ⟨h, f, A, hf, hAm, ?_, hP₀, ?_⟩
  · have hAE : A =ᵐ[P₀] (∅ : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))) :=
      (ae_eq_empty (μ := P₀)).2 hP₀
    exact ⟨∅, @MeasurableSet.empty _ (Filtration.pathInduced Continuous 0), hAE⟩
  · rw [Measure.map_apply (measurable_pathTranslate h) hAm]
    have hpre : ContinuousPath.translate h ⁻¹' A =ᵐ[P₀] Set.univ := by
      filter_upwards [hlim] with x hx
      simp only [Set.mem_preimage, Set.mem_univ]
      apply eq_true_intro
      change Tendsto (fun n : ℕ ↦ (ContinuousPath.translate h x).1 (n + 1) i /
        ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1)
      have heq : (fun n : ℕ ↦ (ContinuousPath.translate h x).1 (n + 1) i /
          ((n + 1 : ℕ) : ℝ)) =
          (fun n : ℕ ↦ 1 + x.1 (n + 1) i / ((n + 1 : ℕ) : ℝ)) := by
        funext n
        simp [ContinuousPath.translate, h, e, add_div]
        field_simp
        ring
      rw [heq]
      simpa using hx.const_add 1
    rw [measure_congr hpre, measure_univ]

end Kallenberg.Internal.BrownianCalculus
