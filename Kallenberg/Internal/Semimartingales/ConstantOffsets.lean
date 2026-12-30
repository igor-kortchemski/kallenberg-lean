/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
public import Kallenberg.Internal.Semimartingales.ModerateGrowth
public import Kallenberg.Internal.Compensator.TimeProcesses
-- `import all` for the private `node_isCompensator_zero`
import all Kallenberg.Internal.Compensator.TimeProcesses
import Kallenberg.Internal.LevyProcesses.CadlagPaths
import Kallenberg.Internal.Semimartingales.LocalMartingales
import Kallenberg.Internal.StochasticCalculus.Zero
-- `import all` for the private `isLocalMartingale_zero`, `isContinuousLocalMartingale_zero`
import all Kallenberg.Internal.StochasticCalculus.BasicCovariationChecks

/-! # Auxiliary results: Constant processes

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialMaxima`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-- The jump point measure of a constant path is zero. -/
private lemma jumpPointMeasure_const {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (c : E) :
    jumpPointMeasure (fun _ : ℝ≥0 => c) = 0 := by
  ext B hB
  rw [jumpPointMeasure, Measure.sum_apply _ hB]
  have : IsEmpty {t : ℝ≥0 // 0 < t ∧ pathJump (fun _ : ℝ≥0 => c) t ≠ 0} := by
    constructor
    intro t
    exact t.2.2 (Kallenberg.Internal.LevyProcesses.pathJump_const c t)
  simp

/-- The jump measure of a constant process is zero. -/
private lemma jumpMeasure_const {Ω E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (c : E) (ω : Ω) :
    jumpMeasure (fun (_ : ℝ≥0) (_ : Ω) => c) ω = 0 := by
  simp [jumpMeasure, jumpPointMeasure_const]

/-- The large-jump sum of a constant process is zero. -/
private lemma largeJumpSum_const {Ω : Type*} {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) :
    largeJumpSum (fun (_ : ℝ≥0) (_ : Ω) => c) t ω = 0 := by
  rw [largeJumpSum, jumpMeasure_const, Measure.restrict_zero, integral_zero_measure]

/-- The zero measure is a marked random measure. -/
private lemma isMarkedRandomMeasure_zero {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    [Bornology S] :
    IsMarkedRandomMeasure (fun _ : Ω => (0 : Measure (ℝ≥0 × S))) where
  measurable := measurable_const
  measure_zero := fun _ => by simp
  isBoundedlyFinite := fun _ => inferInstance

/-- The zero measure is a compensator of itself. -/
private lemma isCompensatorMeasure_zero {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S] (𝓕 : Filtration ℝ≥0 m) :
    IsCompensatorMeasure 𝓕 P (fun _ : Ω => (0 : Measure (ℝ≥0 × S)))
      (fun _ : Ω => (0 : Measure (ℝ≥0 × S))) where
  source := isMarkedRandomMeasure_zero
  isMarkedRandomMeasure := isMarkedRandomMeasure_zero
  isCompensator := by
    intro B _ _
    have hzero : markProcess (fun _ : Ω => (0 : Measure (ℝ≥0 × S))) B = fun _ _ => (0 : ℝ) := by
      funext t ω
      simp [markProcess]
    simp only [hzero]
    exact Kallenberg.Internal.Compensator.node_isCompensator_zero 𝓕 P

/-- A constant real process is a local martingale. -/
private lemma isLocalMartingale_const_real {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} (c : ℝ) :
    IsLocalMartingale 𝓕 P (fun _ : ℝ≥0 => fun _ : Ω => c) :=
  isLocalMartingale_const_of_stronglyMeasurable (P := P) (𝓕 := 𝓕)
    (ξ := fun _ : Ω => c) stronglyMeasurable_const

/-- The zero real process is predictable. -/
private lemma isPredictableProcess_zero_real {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} :
    IsPredictableProcess 𝓕 P (fun _ (_ : Ω) => (0 : ℝ)) := by
  refine ⟨fun _ _ => (0 : ℝ), ?_, .of_forall fun _ _ => rfl⟩
  exact (measurable_const : Measurable[𝓕.predictable]
    (Function.uncurry fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ))).stronglyMeasurable

/-- The zero real process has locally integrable variation. -/
private lemma hasLocallyIntegrableVariation_zero_real {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} :
    HasLocallyIntegrableVariation 𝓕 P (fun _ (_ : Ω) => (0 : ℝ)) := by
  refine ⟨hasLocallyFiniteVariation_zero, ?_⟩
  refine ⟨fun _ _ => ⊤, isLocalizingSequence_const_top 𝓕 P, fun _ => ?_⟩
  simp only [stoppedProcess_const_top]
  have hconst : eVariationOn (fun _ : ℝ≥0 => (0 : ℝ)) Set.univ = 0 :=
    eVariationOn.constant_on (by simp)
  simp [hconst]

/-- A constant real process has the semimartingale decomposition `c = c + 0`. -/
private lemma isSemimartingaleDecomposition_const_real {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} (c : ℝ) :
    IsSemimartingaleDecomposition 𝓕 P (fun _ (_ : Ω) => c) (fun _ (_ : Ω) => c)
      (fun _ (_ : Ω) => (0 : ℝ)) where
  adapted := adapted_const 𝓕 c
  isLocalMartingale := isLocalMartingale_const_real c
  isCadlag_martingale := .of_forall fun _ => IsCadlag.const
  adapted_variation := adapted_const 𝓕 0
  isCadlag_variation := .of_forall fun _ => IsCadlag.const
  zero_variation := .of_forall fun _ => rfl
  hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero
  indistinguishable := .of_forall fun _ _ => (add_zero c).symm

/-- A constant real process is a semimartingale. -/
private lemma isSemimartingale_const_real {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} (c : ℝ) :
    IsSemimartingale 𝓕 P (fun _ (_ : Ω) => c) :=
  ⟨fun _ _ => c, fun _ _ => (0 : ℝ), isSemimartingaleDecomposition_const_real c⟩

/-- The zero real process has the special semimartingale decomposition `0 = 0 + 0`. -/
private lemma isSpecialSemimartingaleDecomposition_zero_real {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} :
    IsSpecialSemimartingaleDecomposition 𝓕 P (fun _ (_ : Ω) => (0 : ℝ))
      (fun _ (_ : Ω) => (0 : ℝ)) (fun _ (_ : Ω) => (0 : ℝ)) :=
  ⟨isSemimartingaleDecomposition_const_real 0, isPredictableProcess_zero_real,
    hasLocallyIntegrableVariation_zero_real⟩

/-- The zero real process is a purely discontinuous semimartingale. -/
private lemma isPurelyDiscontinuousSemimartingale_zero_real {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} :
    IsPurelyDiscontinuousSemimartingale 𝓕 P (fun _ (_ : Ω) => (0 : ℝ)) := by
  refine ⟨fun _ _ => (0 : ℝ), fun _ _ => (0 : ℝ), isSemimartingaleDecomposition_const_real 0,
    fun _ => fun _ _ => (0 : ℝ), ?_, ?_⟩
  · intro _
    exact ⟨Kallenberg.Internal.StochasticCalculus.isLocalMartingale_zero, .of_forall fun _ => IsCadlag.const,
      hasLocallyFiniteVariation_zero⟩
  · intro t _
    have hseq : (fun n : ℕ => ∫⁻ ω, runningSup
        (fun s ω => (fun _ (_ : Ω) => (0 : ℝ)) s ω -
          (fun _ (_ : Ω) => (0 : ℝ)) n ω) t ω ^ 2 ∂P) = fun _ : ℕ => (0 : ℝ≥0∞) := by
      funext n
      have hrun : runningSup (fun s (_ : Ω) => (0 : ℝ) - 0) t = fun _ => (0 : ℝ≥0∞) := by
        funext ω
        simp [runningSup]
      rw [hrun]
      simp
    rw [hseq]
    exact tendsto_const_nhds

/-- The zero real process has zero covariation with itself. -/
private lemma isCovariation_zero_real {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} :
    IsCovariation 𝓕 P (fun _ (_ : Ω) => (0 : ℝ)) (fun _ (_ : Ω) => (0 : ℝ))
      (fun _ (_ : Ω) => (0 : ℝ)) where
  continuous := .of_forall fun _ => continuous_const
  zero := .of_forall fun _ => rfl
  hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero
  isLocalMartingale := by
    have h : (fun t : ℝ≥0 => fun _ : Ω => (0 : ℝ) * 0 - 0) =
        (fun _ : ℝ≥0 => fun _ : Ω => (0 : ℝ)) := by
      funext t ω
      simp
    rw [h]
    exact Kallenberg.Internal.StochasticCalculus.isLocalMartingale_zero

/-- A constant real process has the zero process as continuous martingale part. -/
private lemma isContinuousMartingalePart_const_real {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} (c : ℝ) :
    IsContinuousMartingalePart 𝓕 P (fun _ (_ : Ω) => c) (fun _ (_ : Ω) => (0 : ℝ)) where
  isSemimartingale := isSemimartingale_const_real c
  isContinuousLocalMartingale := Kallenberg.Internal.StochasticCalculus.isContinuousLocalMartingale_zero
  zero := .of_forall fun _ => rfl
  isPurelyDiscontinuous := by
    have h : (fun t : ℝ≥0 => fun _ : Ω => c - c - (0 : ℝ)) =
        (fun _ : ℝ≥0 => fun _ : Ω => (0 : ℝ)) := by
      funext t ω
      simp
    rw [h]
    exact isPurelyDiscontinuousSemimartingale_zero_real

/-- A constant process in `ℝᵈ` has the zero local characteristics. -/
private lemma isLocalCharacteristics_const {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) :
    IsLocalCharacteristics 𝓕 P (fun _ _ => c)
      (fun _ : Ω => (0 : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))))
      (fun _ _ _ _ => (0 : ℝ))
      (fun _ _ => (0 : EuclideanSpace ℝ (Fin d))) where
  exists_isCompensatorMeasure := by
    refine ⟨fun _ : Ω => (0 : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))),
      .of_forall fun ω => (jumpMeasure_const c ω).symm, ?_⟩
    exact isCompensatorMeasure_zero 𝓕
  exists_isContinuousMartingalePart := by
    refine ⟨fun _ _ => (0 : EuclideanSpace ℝ (Fin d)), ?_, ?_⟩
    · intro i
      convert isContinuousMartingalePart_const_real (c i) using 1
      funext t ω
      rfl
    · intro i j
      convert isCovariation_zero_real (𝓕 := 𝓕) (P := P) using 1
      · funext t ω
        simp
      · funext t ω
        simp
  exists_isSpecialSemimartingaleDecomposition := by
    intro i
    refine ⟨fun _ _ => (0 : ℝ), ?_⟩
    have hX : (fun (t : ℝ≥0) (ω : Ω) => (fun _ (_ : Ω) => c) t ω i -
        (fun _ (_ : Ω) => c) 0 ω i -
        largeJumpSum (fun _ (_ : Ω) => c) t ω i) =
        fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ) := by
      funext t ω
      simp [largeJumpSum_const]
    have hA : (fun (t : ℝ≥0) (ω : Ω) => (fun _ (_ : Ω) =>
        (0 : EuclideanSpace ℝ (Fin d))) t ω i) = fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ) := by
      funext t ω
      simp
    rw [hX, hA]
    exact isSpecialSemimartingaleDecomposition_zero_real

/-- The total supremum of the constant-one real process is one. -/
private lemma totalSup_const_one {Ω : Type*} (ω : Ω) :
    totalSup (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)) ω = 1 := by
  unfold totalSup
  rw [iSup_const]
  simp

/-- The total supremum of the constant-zero real process is zero. -/
private lemma totalSup_const_zero {Ω : Type*} (ω : Ω) :
    totalSup (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) ω = 0 := by
  unfold totalSup
  rw [iSup_const]
  simp

/-- A counterexample for [kallenberg2021], Theorem 16.22 and Lemma 16.23 (ii), without a condition
on the initial values. The constant processes `1` and `0` are tangential and locally symmetric. For
any nondecreasing `φ : ℝ₊ → ℝ₊` with `φ 0 = 0`, the expectations of `φ` of their total suprema are
`φ 1` and `0`, respectively. The total supremum of the first process exceeds `1/2` with probability
`1`, and that of the second exceeds any nonnegative threshold with probability `0`. -/
theorem isTangential_const_one_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} :
    IsTangential 𝓕 P (fun _ _ => !₂[(1 : ℝ)]) (fun _ _ => !₂[(0 : ℝ)]) ∧
      IsLocallySymmetric 𝓕 P (fun _ _ => !₂[(1 : ℝ)]) ∧
        IsLocallySymmetric 𝓕 P (fun _ _ => !₂[(0 : ℝ)]) ∧
          (∀ φ : ℝ≥0 → ℝ≥0, Monotone φ → φ 0 = 0 →
            ∫⁻ ω, NNReal.monotoneExtension φ (totalSup (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)) ω) ∂P = φ 1 ∧
              ∫⁻ ω, NNReal.monotoneExtension φ (totalSup (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) ω) ∂P = 0) ∧
            P {ω | (1 / 2 : ℝ≥0∞) < totalSup (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)) ω} = 1 ∧
              ∀ x : ℝ≥0∞, P {ω | x < totalSup (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) ω} = 0 := by
  have hlc1 : IsLocalCharacteristics 𝓕 P (fun _ _ => !₂[(1 : ℝ)])
      (fun _ : Ω => (0 : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))))
      (fun _ _ _ _ => (0 : ℝ)) (fun _ _ => (0 : EuclideanSpace ℝ (Fin 1))) :=
    isLocalCharacteristics_const (P := P) (𝓕 := 𝓕) (!₂[(1 : ℝ)])
  have hlc0 : IsLocalCharacteristics 𝓕 P (fun _ _ => !₂[(0 : ℝ)])
      (fun _ : Ω => (0 : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))))
      (fun _ _ _ _ => (0 : ℝ)) (fun _ _ => (0 : EuclideanSpace ℝ (Fin 1))) :=
    isLocalCharacteristics_const (P := P) (𝓕 := 𝓕) (!₂[(0 : ℝ)])
  have hsymm : ∀ c : EuclideanSpace ℝ (Fin 1),
      IsLocallySymmetric 𝓕 P (fun _ _ => c) := by
    intro c
    refine ⟨fun _ => (0 : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))),
      fun _ _ _ _ => (0 : ℝ), isLocalCharacteristics_const (P := P) (𝓕 := 𝓕) c, ?_⟩
    exact .of_forall fun _ => by simp
  refine ⟨⟨fun _ => (0 : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))),
      fun _ _ _ _ => (0 : ℝ), fun _ _ => (0 : EuclideanSpace ℝ (Fin 1)), hlc1, hlc0⟩,
    hsymm _, hsymm _, ?_, ?_, ?_⟩
  · intro φ hφ hφ0
    constructor
    · have h1 : NNReal.monotoneExtension φ (1 : ℝ≥0∞) = (φ 1 : ℝ≥0∞) := by
        simpa using (monotoneExtension_coe_and_totalSup.{0, 0} hφ).1 1
      calc
        ∫⁻ ω, NNReal.monotoneExtension φ (totalSup (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)) ω) ∂P
            = ∫⁻ ω, (φ 1 : ℝ≥0∞) ∂P := by
              apply lintegral_congr
              intro ω
              rw [totalSup_const_one, h1]
        _ = φ 1 := by simp
    · have h0 : NNReal.monotoneExtension φ (0 : ℝ≥0∞) = 0 := by
        have h := (monotoneExtension_coe_and_totalSup.{0, 0} hφ).1 0
        simpa [hφ0] using h
      calc
        ∫⁻ ω, NNReal.monotoneExtension φ (totalSup (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) ω) ∂P
            = ∫⁻ ω, (0 : ℝ≥0∞) ∂P := by
              apply lintegral_congr
              intro ω
              rw [totalSup_const_zero, h0]
        _ = 0 := by simp
  · have hset : {ω : Ω | (1 / 2 : ℝ≥0∞) < totalSup (fun (_ : ℝ≥0) (_ : Ω) => (1 : ℝ)) ω} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, totalSup_const_one, Set.mem_univ, iff_true]
      rw [div_eq_mul_inv, one_mul, ENNReal.inv_lt_one]
      exact ENNReal.one_lt_two
    rw [hset, measure_univ]
  · intro x
    have hset : {ω : Ω | x < totalSup (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, totalSup_const_zero, Set.mem_empty_iff_false, iff_false]
      exact not_lt.mpr zero_le
    rw [hset, measure_empty]

end Kallenberg.Internal.Semimartingales
