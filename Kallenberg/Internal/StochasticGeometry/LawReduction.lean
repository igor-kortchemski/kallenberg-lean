/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.ManifoldDiffusionData
public import Kallenberg.StochasticGeometry.DiffusionKernels
import Kallenberg.Internal.Measure.Groups
import Kallenberg.StochasticGeometry.ConnectionChecks
import Kallenberg.Internal.StochasticGeometry.SmallRealization
import Kallenberg.Internal.StochasticGeometry.TestClosure
import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! # Auxiliary results: Small spaces with pointwise symmetry

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.RateProblemLaws`. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

open Kallenberg.Internal.StochasticCalculus

open scoped Classical in
/-- If a real-valued strongly progressive process is kept on a set measurable at every time and
replaced by its value at time `0` outside, the resulting process is strongly progressive. -/
private lemma isStronglyProgressive_ite_mem {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}
    {G : Set Ω} (hG : ∀ t, MeasurableSet[𝓕 t] G) {u : ℝ≥0 → Ω → ℝ}
    (hu : IsStronglyProgressive 𝓕 u) :
    IsStronglyProgressive 𝓕 (fun t ω ↦ if ω ∈ G then u t ω else u 0 ω) := by
  intro t
  let _ : MeasurableSpace Ω := 𝓕 t
  have hu_t : StronglyMeasurable (fun p : Set.Iic t × Ω ↦ u p.1 p.2) := hu t
  have h0 : StronglyMeasurable (fun p : Set.Iic t × Ω ↦ u 0 p.2) :=
    ((hu.stronglyAdapted 0).mono (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t))).comp_measurable measurable_snd
  have hG' : MeasurableSet {p : Set.Iic t × Ω | p.2 ∈ G} := measurable_snd (hG t)
  have hite : StronglyMeasurable (fun p : Set.Iic t × Ω ↦
      if p.2 ∈ G then u p.1 p.2 else u 0 p.2) := hu_t.ite hG' h0
  exact hite

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [T2Space S] [SecondCountableTopology S]

/-- Check of `IsRateProblemLaw`: the restriction to sample spaces in `Type` is harmless: for
measurable rates, the law of every solution on any filtered probability space is such a law. -/
theorem IsRateMartingaleProblemSolution_isRateProblemLaw_map [MeasurableSpace S] [BorelSpace S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {D : HessianConnection I S}
    {a : ∀ x : S, TangentSpace I x} (ha : IsMeasurableVectorField I a) {c : ∀ x : S, (TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    (hc : IsMeasurableTensorField I c) {X : ℝ≥0 → Ω → S}
    (hX : IsRateMartingaleProblemSolution D 𝓕 P X (fun t ω ↦ a (X t ω)) (fun t ω ↦ c (X t ω))) :
    IsRateProblemLaw D a c (P.map fun ω t ↦ X t ω) := by
  classical
  have hlc : LocallyCompactSpace S := Manifold.locallyCompact_of_finiteDimensional I
  have hpol : PolishSpace S := Kallenberg.Internal.Measure.polishSpace_of_locallyCompact S
  let G : Set Ω := {ω | Continuous fun t ↦ X t ω}
  let Y : Ω → C(ℝ≥0, S) := fun ω ↦
    if hω : ω ∈ G then ⟨fun t ↦ X t ω, hω⟩ else ⟨fun _ ↦ X 0 ω, continuous_const⟩
  have hG_ae : ∀ᵐ ω ∂P, ω ∈ G := by
    simpa [G] using hX.isManifoldSemimartingale.continuous
  have hG_m (t : ℝ≥0) : MeasurableSet[𝓕 t] G := by
    have h0 : MeasurableSet[𝓕 t] Gᶜ := h𝓕.measurableSet_of_null t Gᶜ (ae_iff.1 hG_ae)
    simpa using h0.compl
  have hY_val (t : ℝ≥0) (ω : Ω) : Y ω t = if ω ∈ G then X t ω else X 0 ω := by
    by_cases hω : ω ∈ G
    · have hYω : Y ω = ⟨fun t ↦ X t ω, hω⟩ := by
        dsimp only [Y]
        exact dite_eq_left hω
      rw [hYω]
      change X t ω = (if ω ∈ G then X t ω else X 0 ω)
      rw [ite_eq_left hω]
    · have hYω : Y ω = ⟨fun _ ↦ X 0 ω, continuous_const⟩ := by
        dsimp only [Y]
        exact dite_eq_right hω
      rw [hYω]
      change X 0 ω = (if ω ∈ G then X t ω else X 0 ω)
      rw [ite_eq_right hω]
  have hsymmY : ∀ (t : ℝ≥0) (ω : Ω) (b b' : TangentSpace I (Y ω t) →L[ℝ] TangentSpace I (Y ω t) →L[ℝ] ℝ),
      (∀ u v, b' u v = b v u) → c (Y ω t) b' = c (Y ω t) b := by
    intro t ω b b' hb
    by_cases hω : ω ∈ G
    · have hYt : Y ω t = X t ω := by simp [hY_val, hω]
      rw [hYt]
      exact hX.symm t ω b b' hb
    · have hYt : Y ω t = X 0 ω := by simp [hY_val, hω]
      rw [hYt]
      exact hX.symm 0 ω b b' hb
  have hYsol : IsRateMartingaleProblemSolution D 𝓕 P (fun t ω ↦ Y ω t) (fun t ω ↦ a (Y ω t))
      (fun t ω ↦ c (Y ω t)) := by
    refine ⟨?_, hsymmY, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · exact Filter.Eventually.of_forall fun ω ↦ (Y ω).continuous
      · intro f
        obtain ⟨M, A, hdec⟩ := hX.isManifoldSemimartingale.isContinuousSemimartingale f
        have hind : Indistinguishable P (fun t ω ↦ f (X t ω)) (fun t ω ↦ f (Y ω t)) := by
          filter_upwards [hG_ae] with ω hω t
          simp [Y, hω]
        exact ⟨M, A, Kallenberg.Internal.StochasticCalculus.IsContinuousSemimartingaleDecomposition.congr h𝓕 hdec hind
          (Indistinguishable.refl P M) (Indistinguishable.refl P A)⟩
    · intro f
      let u : ℝ≥0 → Ω → ℝ := fun t ω ↦ mvfderiv I f (X t ω) (a (X t ω))
      have hu : IsStronglyProgressive 𝓕 u := hX.isStronglyProgressive_drift f
      have hfun : (fun t ω ↦ mvfderiv I f (Y ω t) (a (Y ω t))) =
          fun t ω ↦ if ω ∈ G then u t ω else u 0 ω := by
        funext t ω
        by_cases hω : ω ∈ G
        · have hYt : Y ω t = X t ω := by simp [hY_val, hω]
          rw [hYt]
          simp [u, hω]
        · have hYt : Y ω t = X 0 ω := by simp [hY_val, hω]
          rw [hYt]
          simp [u, hω]
      rw [hfun]
      exact isStronglyProgressive_ite_mem hG_m hu
    · intro b
      let u : ℝ≥0 → Ω → ℝ := fun t ω ↦ c (X t ω) (b (X t ω))
      have hu : IsStronglyProgressive 𝓕 u := hX.isStronglyProgressive_diffusion b
      have hfun : (fun t ω ↦ c (Y ω t) (b (Y ω t))) =
          fun t ω ↦ if ω ∈ G then u t ω else u 0 ω := by
        funext t ω
        by_cases hω : ω ∈ G
        · have hYt : Y ω t = X t ω := by simp [hY_val, hω]
          rw [hYt]
          simp [u, hω]
        · have hYt : Y ω t = X 0 ω := by simp [hY_val, hω]
          rw [hYt]
          simp [u, hω]
      rw [hfun]
      exact isStronglyProgressive_ite_mem hG_m hu
    · intro f
      filter_upwards [hX.lintegral_drift_lt_top f, hG_ae] with ω hω hGω t
      have hcongr : ∀ s : ℝ≥0, mvfderiv I f (Y ω s) (a (Y ω s)) =
          mvfderiv I f (X s ω) (a (X s ω)) := by
        intro s
        have hYs : Y ω s = X s ω := by simp [hY_val, hGω]
        rw [hYs]
      have hnorm : (fun s : ℝ≥0 ↦ ‖mvfderiv I f (Y ω s) (a (Y ω s))‖ₑ) =
          fun s : ℝ≥0 ↦ ‖mvfderiv I f (X s ω) (a (X s ω))‖ₑ := by
        funext s
        rw [hcongr s]
      rw [hnorm]
      exact hω t
    · intro b
      filter_upwards [hX.lintegral_diffusion_lt_top b, hG_ae] with ω hω hGω t
      have hcongr : ∀ s : ℝ≥0, c (Y ω s) (b (Y ω s)) = c (X s ω) (b (X s ω)) := by
        intro s
        have hYs : Y ω s = X s ω := by simp [hY_val, hGω]
        rw [hYs]
      have hnorm : (fun s : ℝ≥0 ↦ ‖c (Y ω s) (b (Y ω s))‖ₑ) =
          fun s : ℝ≥0 ↦ ‖c (X s ω) (b (X s ω))‖ₑ := by
        funext s
        rw [hcongr s]
      rw [hnorm]
      exact hω t
    · intro f
      have hind : Indistinguishable P
          (fun t ω ↦ f (X t ω) - ∫ s in Set.Ioc 0 t,
            (1 / 2 * c (X s ω) (D.hessian f (X s ω)) + mvfderiv I f (X s ω) (a (X s ω))) ∂lebesgueNNReal)
          (fun t ω ↦ f (Y ω t) - ∫ s in Set.Ioc 0 t,
            (1 / 2 * c (Y ω s) (D.hessian f (Y ω s)) + mvfderiv I f (Y ω s) (a (Y ω s))) ∂lebesgueNNReal) := by
        filter_upwards [hG_ae] with ω hGω t
        have hfun : (fun s : ℝ≥0 ↦
            (1 / 2 * c (Y ω s) (D.hessian f (Y ω s)) + mvfderiv I f (Y ω s) (a (Y ω s)))) =
            fun s : ℝ≥0 ↦
            (1 / 2 * c (X s ω) (D.hessian f (X s ω)) + mvfderiv I f (X s ω) (a (X s ω))) := by
          funext s
          have hYs : Y ω s = X s ω := by simp [hY_val, hGω]
          rw [hYs]
        have hYt : Y ω t = X t ω := by simp [hY_val, hGω]
        rw [hfun, hYt]
      exact Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.congr h𝓕 (hX.isContinuousLocalMartingale f) hind
  let d : StoppedTests.Spec S := TestClosure.spec D a c ha hc
  have hRunsY : StoppedTests.IsRuns d 𝓕 P Y :=
    ((TestClosure.characterize D a c ha hc).2.2 Ω m P 𝓕 h𝓕 Y hsymmY).2 hYsol
  obtain ⟨Ω', m', P', 𝓕', Y', hP', hrc', hcomp', hRunsY', hmapY', hrangeY'⟩ :=
    SmallRealization.shrink h𝓕 d Y hRunsY
  have hsymm_path : ∀ p : C(ℝ≥0, S), p ∈ Set.range Y →
      ∀ (t : ℝ≥0) (b b' : TangentSpace I (p t) →L[ℝ] TangentSpace I (p t) →L[ℝ] ℝ),
        (∀ u v, b' u v = b v u) → c (p t) b' = c (p t) b := by
    rintro p ⟨ω, rfl⟩ t b b' hb
    exact hsymmY t ω b b' hb
  have hsymmY' : ∀ (t : ℝ≥0) (ω' : Ω') (b b' : TangentSpace I (Y' ω' t) →L[ℝ] TangentSpace I (Y' ω' t) →L[ℝ] ℝ),
      (∀ u v, b' u v = b v u) → c (Y' ω' t) b' = c (Y' ω' t) b :=
    fun t ω' b b' hb ↦ hsymm_path (Y' ω') (hrangeY' ⟨ω', rfl⟩) t b b' hb
  have hY'sol : IsRateMartingaleProblemSolution D 𝓕' P' (fun t ω' ↦ Y' ω' t)
      (fun t ω' ↦ a (Y' ω' t)) (fun t ω' ↦ c (Y' ω' t)) :=
    ((TestClosure.characterize D a c ha hc).2.2 Ω' m' P' 𝓕' hcomp' Y' hsymmY').1 hRunsY'
  have hX'_meas : Measurable (fun ω' : Ω' ↦ fun t : ℝ≥0 ↦ Y' ω' t) := by
    rw [measurable_pi_iff]
    intro t
    exact (hRunsY'.1 t).mono (𝓕'.le t) le_rfl
  have hY'_meas : Measurable Y' :=
    ContinuousMap.measurable_iff_eval.2 fun t ↦ (hRunsY'.1 t).mono (𝓕'.le t) le_rfl
  have hY_adapted : Adapted 𝓕 fun t ω ↦ Y ω t :=
    IsManifoldSemimartingale_adapted hYsol.isManifoldSemimartingale
  have hY_meas : Measurable Y :=
    ContinuousMap.measurable_iff_eval.2 fun t ↦ (hY_adapted t).mono (𝓕.le t) le_rfl
  have hcoef_meas : Measurable fun p : C(ℝ≥0, S) ↦ (fun t : ℝ≥0 ↦ p t) :=
    measurable_pi_iff.2 fun t ↦ ContinuousMap.measurable_eval t
  have hmapX' : P'.map (fun ω' : Ω' ↦ fun t : ℝ≥0 ↦ Y' ω' t) =
      P.map (fun ω : Ω ↦ fun t : ℝ≥0 ↦ X t ω) := by
    calc
      P'.map (fun ω' : Ω' ↦ fun t : ℝ≥0 ↦ Y' ω' t)
          = P'.map ((fun p : C(ℝ≥0, S) ↦ fun t : ℝ≥0 ↦ p t) ∘ Y') := rfl
      _ = (P'.map Y').map (fun p : C(ℝ≥0, S) ↦ fun t : ℝ≥0 ↦ p t) := by
            rw [Measure.map_map hcoef_meas hY'_meas]
      _ = (P.map Y).map (fun p : C(ℝ≥0, S) ↦ fun t : ℝ≥0 ↦ p t) := by rw [hmapY']
      _ = P.map ((fun p : C(ℝ≥0, S) ↦ fun t : ℝ≥0 ↦ p t) ∘ Y) := by
            rw [Measure.map_map hcoef_meas hY_meas]
      _ = P.map (fun ω : Ω ↦ fun t : ℝ≥0 ↦ X t ω) := by
            refine Measure.map_congr ?_
            filter_upwards [hG_ae] with ω hω
            funext t
            simp [Y, hω]
  refine ⟨Ω', m', P', 𝓕', fun t ω' ↦ Y' ω' t, hP', hrc', hcomp', hY'sol, hX'_meas, hmapX'⟩

end Kallenberg.Internal.StochasticGeometry
