/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.AbstractMeanErgodicTheorem
public import Kallenberg.Internal.ErgodicTheory.ShiftTailFields
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Auxiliary results: The mean ergodic theorem fails with the exactly invariant sets of paths

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ConvexAverages`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- The fair Bernoulli measure on `Bool`, with mass `1 / 2` at each point. -/
private noncomputable def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- The fair Bernoulli measure is a probability measure. -/
private local instance isProbabilityMeasure_fairBoolMeasure :
    IsProbabilityMeasure fairBoolMeasure := by
  constructor
  simpa [fairBoolMeasure] using ENNReal.inv_two_add_inv_two

/-- [kallenberg2021], Corollary 25.18 does not hold if `𝓘_X` is given by the exactly invariant sets
of the space of all paths: for the constant process taking the values `0` and `1` with probability
`1 / 2`, the averages are the process itself, while the exactly invariant σ-field of the path space
is trivial. -/
theorem exists_isStationaryProcess_not_tendsto_condExp_jointInvariants :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : EuclideanSpace ℝ (Fin 1) → Ω → ℝ) (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 1))),
      IsProbabilityMeasure P ∧ (Measurable fun q : EuclideanSpace ℝ (Fin 1) × Ω ↦ X q.1 q.2) ∧ IsStationaryProcess X P ∧
        MemLp (X 0) 1 P ∧ (∀ n, IsProbabilityMeasure (μ n)) ∧ Measure.IsAsymptoticallyInvariant μ atTop ∧
          ¬ Tendsto (fun n ↦ eLpNorm (fun ω ↦ ∫ s, X s ω ∂μ n -
            P[X 0 | (MeasurableSpace.jointInvariants fun s : EuclideanSpace ℝ (Fin 1) ↦ shiftPath (S := ℝ) s).comap fun ω s ↦ X s ω] ω)
              1 P) atTop (𝓝 0) := by
  let X : EuclideanSpace ℝ (Fin 1) → Bool → ℝ := fun _ ω ↦ if ω then 1 else 0
  let μ : ℕ → Measure (EuclideanSpace ℝ (Fin 1)) := fun n ↦
    (ProbabilityTheory.cond volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)).map
      (((n : ℝ) + 1) • ·)
  have hμ := isAsymptoticallyInvariant_map_smul_cond_ball 1
  refine ⟨Bool, inferInstance, fairBoolMeasure, X, μ, ?_, ?_, ?_, ?_, hμ.1, hμ.2, ?_⟩
  · infer_instance
  · exact (measurable_of_finite (fun ω : Bool ↦ if ω then (1 : ℝ) else 0)).comp measurable_snd
  · intro t
    have hpath : Measurable fun ω : Bool ↦ fun s : EuclideanSpace ℝ (Fin 1) ↦ X s ω :=
      measurable_of_finite _
    have hfun : (fun ω : Bool ↦ shiftPath t fun s : EuclideanSpace ℝ (Fin 1) ↦ X s ω) =
        (fun ω : Bool ↦ fun s : EuclideanSpace ℝ (Fin 1) ↦ X s ω) := by
      funext ω s
      rfl
    rw [hfun]
    exact IdentDistrib.refl hpath.aemeasurable
  · refine MemLp.of_bound ?_ 1 (Eventually.of_forall fun ω ↦ ?_)
    · exact (measurable_of_finite (X 0)).aestronglyMeasurable
    · cases ω <;> simp [X]
  · have hζint : ∫ ω : Bool, X 0 ω ∂fairBoolMeasure = (1 / 2 : ℝ) := by
      rw [integral_fintype Integrable.of_finite]
      simp [fairBoolMeasure, X, Measure.real]
    have hcond : fairBoolMeasure[X 0 | (MeasurableSpace.jointInvariants fun s : EuclideanSpace ℝ (Fin 1) ↦
        shiftPath (S := ℝ) s).comap fun ω s ↦ X s ω] = fun _ : Bool ↦ (1 / 2 : ℝ) := by
      rw [jointInvariants_shiftPath_euclideanSpace_eq_bot (S := ℝ) (d := 1) one_pos,
        MeasurableSpace.comap_bot, condExp_bot, hζint]
    have hInt (n : ℕ) (ω : Bool) : ∫ s, X s ω ∂μ n = if ω then (1 : ℝ) else 0 := by
      have huniv : (μ n) Set.univ = 1 := (hμ.1 n).measure_univ
      have hreal : (μ n).real Set.univ = 1 := by
        rw [Measure.real, huniv]
        simp
      simp [X, hreal]
    have hnorm (n : ℕ) :
        eLpNorm (fun ω : Bool ↦ ∫ s, X s ω ∂μ n -
          fairBoolMeasure[X 0 | (MeasurableSpace.jointInvariants fun s : EuclideanSpace ℝ (Fin 1) ↦
            shiftPath (S := ℝ) s).comap fun ω s ↦ X s ω] ω) 1 fairBoolMeasure =
          ENNReal.ofReal (1 / 2) := by
      have hω : ∀ ω : Bool,
          ‖(∫ s, X s ω ∂μ n -
            fairBoolMeasure[X 0 | (MeasurableSpace.jointInvariants fun s : EuclideanSpace ℝ (Fin 1) ↦
              shiftPath (S := ℝ) s).comap fun ω s ↦ X s ω] ω)‖ = ‖((1 / 2 : ℝ))‖ := by
        intro ω
        rw [hInt n ω, congr_fun hcond ω]
        cases ω <;> norm_num
      have hmeas : AEStronglyMeasurable (fun ω : Bool ↦ ∫ s, X s ω ∂μ n -
          fairBoolMeasure[X 0 | (MeasurableSpace.jointInvariants fun s : EuclideanSpace ℝ (Fin 1) ↦
            shiftPath (S := ℝ) s).comap fun ω s ↦ X s ω] ω) fairBoolMeasure :=
        (measurable_of_finite _).aestronglyMeasurable
      have hconst : AEStronglyMeasurable (fun _ : Bool ↦ (1 / 2 : ℝ)) fairBoolMeasure :=
        aestronglyMeasurable_const
      rw [eLpNorm_congr_norm_ae hmeas hconst (Eventually.of_forall hω)]
      rw [eLpNorm_const (1 / 2 : ℝ) (by norm_num) (IsProbabilityMeasure.ne_zero fairBoolMeasure)]
      rw [measure_univ]
      norm_num [Real.enorm_eq_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [show (fun n : ℕ ↦ eLpNorm (fun ω : Bool ↦ ∫ s, X s ω ∂μ n -
        fairBoolMeasure[X 0 | (MeasurableSpace.jointInvariants fun s : EuclideanSpace ℝ (Fin 1) ↦
          shiftPath (S := ℝ) s).comap fun ω s ↦ X s ω] ω) 1 fairBoolMeasure) =
        fun _ : ℕ ↦ ENNReal.ofReal (1 / 2) from funext hnorm, tendsto_const_nhds_iff]
    exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)).ne'

end Kallenberg.Internal.ErgodicTheory
