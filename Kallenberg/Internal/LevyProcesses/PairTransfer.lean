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
public import Kallenberg.Internal.LevyProcesses.PathBounds
public import Kallenberg.Internal.LevyProcesses.CompoundPoissonCoupling
-- `import all` for the private `iSup_eq_max_iSup_nnrat_of_isRightContinuous`
import all Kallenberg.Internal.LevyProcesses.CompoundPoissonCoupling
import Kallenberg.Internal.FunctionalConvergence.TransferSequenceGluing
import Kallenberg.Internal.FunctionalConvergence.CadlagPathSpaceChecks
import Kallenberg.Internal.FunctionalConvergence.CadlagPathStandardBorel
import Kallenberg.Internal.LevyProcesses.CadlagPaths
import Kallenberg.Internal.LevyProcesses.IndependentIncrements
import Kallenberg.Internal.LevyProcesses.InfiniteDivisibility
import Kallenberg.Internal.StochasticCalculus.RunningSupremum

/-! # Auxiliary results: Transfer coupled rows onto one extension

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.ProcessCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses.PairTransfer

open Kallenberg.Internal.LevyProcesses.PathBounds Kallenberg.Internal.FunctionalConvergence

universe u v

variable {d : ℕ} {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Λ : Type v} [MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]

/-- Two Lévy processes, possibly on different spaces, whose paths are almost everywhere measurable
and whose values at time `1` have the same law, have the same law as random paths. -/
theorem law {U : ℝ≥0 → Ω → (EuclideanSpace ℝ (Fin d))} {V : ℝ≥0 → Λ → (EuclideanSpace ℝ (Fin d))}
    (hu : IsLevyProcess U P) (hv : IsLevyProcess V Q)
    (mu : AEMeasurable (fun ω t ↦ U t ω) P) (mv : AEMeasurable (fun ω t ↦ V t ω) Q)
    (h : P.map (U 1) = Q.map (V 1)) :
    IdentDistrib (fun ω t ↦ U t ω) (fun ω t ↦ V t ω) P Q := by
  let U' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ mu.mk _ ω t
  let V' : ℝ≥0 → Λ → EuclideanSpace ℝ (Fin d) := fun t ω ↦ mv.mk _ ω t
  have hU (t : ℝ≥0) : U t =ᵐ[P] U' t := mu.ae_eq_mk.mono fun ω hω ↦ congrFun hω t
  have hV (t : ℝ≥0) : V t =ᵐ[Q] V' t := mv.ae_eq_mk.mono fun ω hω ↦ congrFun hω t
  have mU (t : ℝ≥0) : Measurable (U' t) := (measurable_pi_apply t).comp mu.measurable_mk
  have mV (t : ℝ≥0) : Measurable (V' t) := (measurable_pi_apply t).comp mv.measurable_mk
  have h1 : IdentDistrib (U' 1) (V' 1) P Q :=
    ⟨(mU 1).aemeasurable, (mV 1).aemeasurable, by
      rw [← Measure.map_congr (hU 1), ← Measure.map_congr (hV 1), h]⟩
  exact (mu.identDistrib_mk.trans (identDistrib_of_isLevyProcess_of_identDistrib_one mU
    (isLevyProcess_of_isVersion hu hU) mV (isLevyProcess_of_isVersion hv hV) h1)).trans
      mv.identDistrib_mk.symm

/-- The uniform distance on `[0, t]` between a path and a càdlàg path, computed on the rational
times and at `t`. -/
private noncomputable def gap (t : ℝ≥0)
    (p : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) × CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  max ‖p.2 t - p.1 t‖ₑ (⨆ q : ℚ≥0, ⨆ (_ : (q : ℝ≥0) ≤ t), ‖p.2 (q : ℝ≥0) - p.1 (q : ℝ≥0)‖ₑ)

private lemma measurable_gap (t : ℝ≥0) : Measurable (gap (d := d) t) := by
  have h (s : ℝ≥0) : Measurable fun p : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) ×
      CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d)) ↦ ‖p.2 s - p.1 s‖ₑ :=
    (((measurable_cadlagMap_iff.1 measurable_id s).comp measurable_snd).sub
      ((measurable_pi_apply s).comp measurable_fst)).enorm
  exact (h t).max (Measurable.iSup fun q ↦ Measurable.iSup_Prop _ (h q))

private lemma iSup_eq_gap (t : ℝ≥0) {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hx : IsCadlag x)
    (y : CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d))) :
    (⨆ s ≤ t, ‖y s - x s‖ₑ) = gap t (x, y) := by
  have hrc : IsRightContinuous fun s ↦ ‖y s - x s‖ₑ := fun s ↦
    ((y.isCadlag.isRightContinuous s).sub (hx.isRightContinuous s)).enorm
  exact iSup_eq_max_iSup_nnrat_of_isRightContinuous hrc t

/-- Transfer of coupled rows onto one extension: if, for each `n`, the path `X n` has the law of
`A n`, and the rows `Y n` and `A n` on another space are uniformly close in probability on bounded
time intervals, then on one extension of the space of the `X n` there are càdlàg processes `W n`
with the laws of the `Y n` that are close in the same sense to the `X n`. -/
theorem exists_near_of_identDistrib {X : ℕ → ℝ≥0 → Ω → (EuclideanSpace ℝ (Fin d))}
    {A Y : ℕ → ℝ≥0 → Λ → (EuclideanSpace ℝ (Fin d))}
    (mx : ∀ n t, Measurable (X n t)) (cx : ∀ n ω, IsCadlag fun t ↦ X n t ω)
    (ma : ∀ n t, Measurable (A n t)) (ca : ∀ n, ∀ᵐ ω ∂Q, IsCadlag fun t ↦ A n t ω)
    (my : ∀ n t, Measurable (Y n t)) (cy : ∀ n, ∀ᵐ ω ∂Q, IsCadlag fun t ↦ Y n t ω)
    (h : ∀ n, IdentDistrib (fun ω t ↦ X n t ω) (fun ω t ↦ A n t ω) P Q) (e : Near Q Y A) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
      (W : ℕ → ℝ≥0 → Ω' → (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
      (∀ n t, Measurable (W n t)) ∧ (∀ n ω, IsCadlag fun t ↦ W n t ω) ∧
      (∀ n, IdentDistrib (fun ω t ↦ W n t ω) (fun ω t ↦ Y n t ω) P' Q) ∧
      Near P' W (fun n t ω ↦ X n t (π ω)) := by
  choose Z mz cz hz using fun n ↦
    exists_measurable_eq_of_aemeasurable_isCadlag (fun t ↦ (my n t).aemeasurable) (cy n)
  let ζ : ℕ → Λ → CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d)) := fun n ω ↦ ⟨fun t ↦ Z n t ω, cz n ω⟩
  have mζ (n : ℕ) : Measurable (ζ n) := measurable_cadlagMap_iff.2 (mz n)
  have hstd : StandardBorelSpace (CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d))) :=
    (standardBorelSpace_cadlagMap (EuclideanSpace ℝ (Fin d))).2
  obtain ⟨Ω', m', P', π, η, hP', hπ, hs, mη, hη⟩ := exists_extension_transfer_seq
    (P := P) (P₀ := fun _ : ℕ ↦ Q) (T := fun _ ↦ CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d)))
    (fun n ↦ measurable_pi_iff.2 (mx n)) (fun n ↦ measurable_pi_iff.2 (ma n)) mζ h
  have hpath : Measurable fun (y : CadlagMap ℝ≥0 (EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) ↦ y t :=
    measurable_pi_iff.2 fun t ↦ measurable_cadlagMap_iff.1 measurable_id t
  refine ⟨Ω', m', P', π, fun n t ω ↦ η n ω t, hP', hπ, hs,
    fun n ↦ measurable_cadlagMap_iff.1 (mη n), fun n ω ↦ (η n ω).isCadlag, fun n ↦ ?_, fun t ↦ ?_⟩
  · have hZ : IdentDistrib (fun ω t ↦ Z n t ω) (fun ω t ↦ Y n t ω) Q Q :=
      IdentDistrib.of_ae_eq (measurable_pi_iff.2 (mz n)).aemeasurable
        ((hz n).mono fun ω hω ↦ funext hω)
    exact ((hη n).comp (hpath.comp measurable_snd)).trans hZ
  · rw [Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_iff]
    intro ε hε
    refine ((Kallenberg.Internal.StochasticCalculus.tendstoInMeasure_zero_iff _).1 (e t) ε hε).congr
      fun n ↦ ?_
    have hleft : {ω | ε ≤ runningSup (fun s ω ↦ η n ω s - X n s (π ω)) t ω} =
        (fun ω ↦ ((fun s ↦ X n s (π ω)), η n ω)) ⁻¹' {p | ε ≤ gap t p} := by
      ext ω
      exact iff_of_eq (congrArg (ε ≤ ·) (iSup_eq_gap t (cx n (π ω)) (η n ω)))
    have hright : {ω | ε ≤ runningSup (fun s ω ↦ Y n s ω - A n s ω) t ω} =ᵐ[Q]
        (fun ω ↦ ((fun s ↦ A n s ω), ζ n ω)) ⁻¹' {p | ε ≤ gap t p} := by
      filter_upwards [ca n, hz n] with ω ha hω
      have hsup : runningSup (fun s ω ↦ Y n s ω - A n s ω) t ω =
          gap t ((fun s ↦ A n s ω), ζ n ω) := by
        rw [← iSup_eq_gap t ha (ζ n ω)]
        exact iSup_congr fun s ↦ iSup_congr fun _ ↦
          congrArg (fun z ↦ ‖z - A n s ω‖ₑ) (hω s).symm
      exact congrArg (ε ≤ ·) hsup
    rw [measure_congr hright, hleft]
    exact ((hη n).measure_mem_eq (measurable_gap t measurableSet_Ici)).symm

end Kallenberg.Internal.LevyProcesses.PairTransfer
