/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Brownian.BrownianMotion
public import Kallenberg.Compensator.Definitions
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.Feller.LevyProcessExamples
-- `import all` for the private `isLevyProcess_of_isBrownianVec`
import all Kallenberg.Internal.Feller.LevyProcessExamples
public import Kallenberg.FunctionalConvergence.VectorWalkApproximation
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.LevyProcesses.IndependentIncrements
public import Kallenberg.Internal.LevyProcesses.CompoundPoissonCoupling
-- `import all` for the private `isLevyProcess_of_identDistrib_path`
import all Kallenberg.Internal.LevyProcesses.CompoundPoissonCoupling
public import Kallenberg.Internal.LevyProcesses.CutLaw
public import Kallenberg.Internal.LevyProcesses.JumpMesh
public import Kallenberg.Internal.LevyProcesses.PathBounds
public import Kallenberg.Internal.LevyProcesses.SmallModels
public import Kallenberg.StochasticCalculus.DefinitionsCovariation

/-! # Auxiliary results: Brownian comparison for the truncated rows

Lévy processes with vanishing jumps and converging truncated covariances, realized on one
probability space together with Brownian motions that approximate them uniformly on bounded
intervals, in probability.

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.ProcessCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses.GaussianRows

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}

/-- The Lévy measure of the small-jump triple does not charge the large jumps. -/
private lemma small_levy_gt (T : LevyTriple d) (r : ℝ) : (CutLaw.small T r).levy {x | r < ‖x‖} = 0 := by
  rw [(CutLaw.small_cov_drift_levy T r).2.2, Measure.restrict_apply (measurableSet_lt measurable_const measurable_norm)]
  convert measure_empty (μ := T.levy)
  ext x
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  exact fun h ↦ absurd h.1 (not_lt.2 h.2)

/-- The truncated drift at radius `1` of the small-jump triple vanishes. -/
private lemma small_truncDrift_one (T : LevyTriple d) (r : ℝ) : (CutLaw.small T r).truncDrift 1 = 0 := by
  have h : {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖ ∧ ‖x‖ ≤ 1} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h ↦ absurd h.1 (not_lt.2 h.2)
  simp [LevyTriple.truncDrift, h, (CutLaw.small_cov_drift_levy T r).2.1]

/-- Uniform closeness in probability is symmetric. -/
private lemma near_symm {U V : ℕ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (h : PathBounds.Near P U V) :
    PathBounds.Near P V U := by
  intro t
  refine (h t).congr_left fun n ↦ .of_forall fun ω ↦ ?_
  simp only [runningSup]
  exact iSup_congr fun s ↦ iSup_congr fun _ ↦ by rw [← enorm_neg, neg_sub]

/-- A Brownian motion in `ℝᵈ` agrees almost surely, at all times simultaneously, with a measurable
Lévy process whose paths are all right-continuous with left limits. -/
private lemma exists_regular {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P) :
    ∃ Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), (∀ t, Measurable (Z t)) ∧ (∀ ω, IsCadlag fun t ↦ Z t ω) ∧
      IsLevyProcess Z P ∧ HasLaw (Z 1) (multivariateGaussian 0 1) P ∧ ∀ᵐ ω ∂P, ∀ t, Z t ω = B t ω := by
  have hlaw := Kallenberg.Internal.Brownian.hasLaw_of_isBrownianVec hB
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  have hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ B t ω := by
    filter_upwards [(Kallenberg.Internal.Brownian.isBrownianVec_iff.1 hB).2.2] with ω hω
    exact hω.isCadlag
  obtain ⟨Z, hZm, hZc, hZB⟩ :=
    exists_measurable_eq_of_aemeasurable_isCadlag (fun t ↦ (hlaw t).aemeasurable) hcad
  refine ⟨Z, hZm, hZc, ?_, ?_, hZB⟩
  · refine isLevyProcess_of_isVersion (Kallenberg.Internal.Feller.isLevyProcess_of_isBrownianVec hB) fun t ↦ ?_
    filter_upwards [hZB] with ω hω
    exact (hω t).symm
  · have h1 : HasLaw (B 1) (multivariateGaussian 0 1) P := by simpa using hlaw 1
    exact h1.congr (hZB.mono fun ω hω ↦ hω 1)

/-- Let the truncated covariances of the triples `S n` at radii `r n → 0` converge to `σ σᵀ`. On one
probability space there are Lévy processes `U n` with the characteristics of the centered small-jump
part of `S n`, and Brownian motions `B n`, given as Lévy processes with standard Gaussian value at
time `1`, such that `U n - σ (B n)` tends to `0` in probability, uniformly on every bounded time
interval. The matrix `σ` may be singular, and nothing is asserted on the dependence between the
`B n`. -/
theorem approx {d : ℕ} (S : ℕ → LevyTriple d) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n ∧ r n ≤ 1)
    (hz : Tendsto r atTop (𝓝 0)) (σ : Matrix (Fin d) (Fin d) ℝ)
    (hc : Tendsto (fun n ↦ (S n).truncCov (r n)) atTop (𝓝 (σ * σ.transpose))) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (U B : ℕ → ℝ≥0 → Ω → (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure P ∧ (∀ n t, Measurable (U n t)) ∧ (∀ n, IsLevyProcess (U n) P) ∧
        (∀ n, HasCharacteristics (P.map (U n 1)) (CutLaw.small (S n) (r n))) ∧
        (∀ n, ∀ᵐ ω ∂P, IsCadlag fun t ↦ U n t ω) ∧ (∀ n t, Measurable (B n t)) ∧
        (∀ n ω, IsCadlag fun t ↦ B n t ω) ∧ (∀ n, IsLevyProcess (B n) P) ∧
        (∀ n, HasLaw (B n 1) (multivariateGaussian 0 1) P) ∧
        PathBounds.Near P U (fun n t ω ↦ Matrix.toEuclideanLin σ (B n t ω)) := by
  obtain ⟨Ω₀, _, P₀, U, hP₀, hUm, hUL, hUch, hUc⟩ :=
    SmallModels.realize (fun n ↦ CutLaw.small (S n) (r n)) r (fun n ↦ (hr n).1) fun n ↦ small_levy_gt (S n) (r n)
  obtain ⟨m, hm0, hm, hmesh⟩ := JumpMesh.mesh hUm hz hUc
  have hone (n : ℕ) : ((m n : ℕ) : ℝ≥0) / (m n : ℝ≥0) = 1 := div_self (by exact_mod_cast (hm0 n).ne')
  -- the endpoint laws converge to the Gaussian law
  have hlim : TendstoInDistribution (fun n ↦ U n (((m n : ℕ) : ℝ≥0) / (m n : ℝ≥0))) atTop
      (id : EuclideanSpace ℝ (Fin d) → _) (fun _ ↦ P₀) (multivariateGaussian 0 (σ * σ.transpose)) := by
    refine ⟨fun n ↦ (hUm n _).aemeasurable, aemeasurable_id, ?_⟩
    have hN := SmallModels.normal (S := fun n ↦ CutLaw.small (S n) (r n))
      (μ := fun n ↦ ⟨P₀.map (U n 1), inferInstance⟩) hUch hz
      (fun n ↦ small_levy_gt (S n) (r n)) (fun n ↦ small_truncDrift_one (S n) (r n)) σ
      (hc.congr fun n ↦ (CutLaw.cov (S n) (hr n).2).symm)
    simp only [hone, Measure.map_id]
    exact hN
  obtain ⟨Ω', _, P', π, B, hP', hπ, -, hB, hwalk⟩ :=
    exists_isBrownianVec_tendstoInMeasure_runningSup_of_isRandomWalk
      (X := fun n k ↦ U n ((k : ℝ≥0) / (m n : ℝ≥0))) (fun n ↦ JumpMesh.walk (hUL n) (m n)) hm σ hlim
  choose Z hZm hZc hZL hZ1 hZB using fun n ↦ exists_regular (hB n)
  have hwalk' : PathBounds.Near P' (fun n s ω ↦ U n ((⌊m n * s⌋₊ : ℝ≥0) / (m n : ℝ≥0)) (π ω))
      (fun n s ω ↦ Matrix.toEuclideanLin σ (Z n s ω)) := by
    intro t
    refine (hwalk t).congr_left fun n ↦ ?_
    filter_upwards [hZB n] with ω hω
    simp only [runningSup, hω]
  refine ⟨Ω', inferInstance, P', fun n t ω ↦ U n t (π ω), Z, hP', fun n t ↦ (hUm n t).comp hπ.measurable,
    fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, hZm, hZc, hZL, hZ1,
    PathBounds.triangle (PathBounds.pull hπ hmesh) (near_symm hwalk')⟩
  · have hpath : Measurable fun ω t ↦ U n t ω := measurable_pi_iff.2 (hUm n)
    refine isLevyProcess_of_identDistrib_path (fun t ↦ (hUm n t).comp hπ.measurable) (hUL n)
      ⟨(hpath.comp hπ.measurable).aemeasurable, hpath.aemeasurable, ?_⟩
    rw [← hπ.map_eq, Measure.map_map hpath hπ.measurable]
    rfl
  · have h : P'.map (fun ω ↦ U n 1 (π ω)) = P₀.map (U n 1) := by
      rw [← hπ.map_eq, Measure.map_map (hUm n 1) hπ.measurable]
      rfl
    rw [h]
    exact hUch n
  · exact hπ.quasiMeasurePreserving.ae ((hUc n).mono fun ω hω ↦ hω.1)

end Kallenberg.Internal.LevyProcesses.GaussianRows
