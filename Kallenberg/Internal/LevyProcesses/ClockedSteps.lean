/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.RandomWalk.Definitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.RandomWalk.RenewalDefinitions
public import Kallenberg.LevyProcesses.ProcessCoupling
import Kallenberg.Internal.RandomWalk.Walks
import Kallenberg.Internal.InfinitelyDivisible.Exponents
public import Kallenberg.Internal.LevyProcesses.CompoundPoissonCoupling
-- `import all` for the private `isCompoundPoissonProcess_of_version`, `isCompoundPoisson_partialSums`, `measurable_partialSum_counting`
import all Kallenberg.Internal.LevyProcesses.CompoundPoissonCoupling
public import Kallenberg.Internal.Feller.LevyProcessExamples
-- `import all` for the private `isLevyProcess_uniform_motion`
import all Kallenberg.Internal.Feller.LevyProcessExamples

/-! # Auxiliary results: Measurable marks and a rescaled independent clock

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.PoissonizedWalks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses.ClockedSteps

/-- Precomposition by a positive scalar preserves paths of pure jump type. -/
private lemma isPureJumpPath_comp_mul {α : Type*} {f : ℝ≥0 → α} (hf : IsPureJumpPath f)
    {k : ℝ≥0} (hk : 0 < k) : IsPureJumpPath fun t ↦ f (k * t) := by
  have hcont : Continuous fun s : ℝ≥0 ↦ k * s := by fun_prop
  constructor
  · intro t
    have hmap : Tendsto (fun s : ℝ≥0 ↦ k * s) (𝓝[>] t) (𝓝[>] (k * t)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      exact mem_of_superset self_mem_nhdsWithin fun s hs ↦ mul_lt_mul_of_pos_left hs hk
    exact hmap.eventually (hf.eventually_right (k * t))
  · intro t
    have hmap : Tendsto (fun s : ℝ≥0 ↦ k * s) (𝓝[<] t) (𝓝[<] (k * t)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      exact mem_of_superset self_mem_nhdsWithin fun s hs ↦ mul_lt_mul_of_pos_left hs hk
    obtain ⟨a, ha⟩ := hf.eventually_left (k * t)
    exact ⟨a, hmap.eventually ha⟩

/-- Rescaling the time of a Poisson counting process by a positive factor multiplies its rate. -/
private lemma isPoissonCounting_comp_mul_pos {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {c r : ℝ≥0} (hN : IsPoissonCounting N c P) (hr : 0 < r) :
    IsPoissonCounting (fun t ω ↦ N (r * t) ω) (r * c) P where
  measurable t := hN.measurable (r * t)
  zero_ae := by
    filter_upwards [hN.zero_ae] with ω hω
    simpa using hω
  monotone_ae := by
    filter_upwards [hN.monotone_ae] with ω hω
    exact fun s t hst ↦ hω (mul_le_mul_of_nonneg_left hst zero_le)
  pureJump_ae := by
    filter_upwards [hN.pureJump_ae] with ω hω
    exact isPureJumpPath_comp_mul hω hr
  hasLaw_increment s h := by
    have h1 := hN.hasLaw_increment (r * s) (r * h)
    have hfun : (fun ω ↦ N (r * (s + h)) ω - N (r * s) ω) =
        fun ω ↦ N (r * s + r * h) ω - N (r * s) ω := by
      simp [mul_add]
    have hrate : (r * c) * h = c * (r * h) := by rw [mul_assoc, mul_left_comm]
    rw [hfun, hrate]
    exact h1
  hasIndepIncrements n t ht := by
    have h1 := hN.hasIndepIncrements n (fun i ↦ r * t i)
      (fun i j hij ↦ mul_le_mul_of_nonneg_left (ht hij) zero_le)
    simpa using h1

/-- The compound Poisson law of the zero measure is the Dirac mass at zero. -/
private lemma zero_compoundPoisson_eq_dirac {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [CompleteSpace E] : ((0 : Measure E).compoundPoisson) = Measure.dirac 0 := by
  let hprob : IsProbabilityMeasure ((0 : Measure E).compoundPoisson) :=
    Kallenberg.Internal.InfinitelyDivisible.isProbabilityMeasure_compoundPoisson (0 : Measure E)
  apply Measure.ext_of_charFun
  funext u
  rw [Kallenberg.Internal.InfinitelyDivisible.charFun_compoundPoisson]
  simp [charFun_dirac]

/-- The constant zero process is a compound Poisson process with zero characteristic measure. -/
private lemma isCompoundPoissonProcess_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} (q : Measure (EuclideanSpace ℝ (Fin d))) :
    IsCompoundPoissonProcess (fun _ (_ : Ω) ↦ (0 : EuclideanSpace ℝ (Fin d)))
      ((0 : ℝ≥0) • q) P := by
  let E := EuclideanSpace ℝ (Fin d)
  have hlevUniform := Kallenberg.Internal.Feller.isLevyProcess_uniform_motion (0 : E) (Ω := Ω) (P := P)
  have hfun : (fun (t : ℝ≥0) (_ : Ω) ↦ (t : ℝ) • (0 : E)) = fun _ (_ : Ω) ↦ (0 : E) := by
    funext t x
    simp
  have hlev : IsLevyProcess (fun t (_ : Ω) ↦ (0 : E)) P := by
    rwa [hfun] at hlevUniform
  have hν0 : (0 : ℝ≥0) • q = (0 : Measure E) := by simp
  have hlaw : HasLaw (fun (_ : Ω) ↦ (0 : E)) (((0 : ℝ≥0) • q).compoundPoisson) P := by
    rw [hν0, zero_compoundPoisson_eq_dirac]
    refine ⟨aemeasurable_const, ?_⟩
    simp [Measure.map_const]
  exact
    { zero := hlev.zero
      hasStationaryIncrements := hlev.hasStationaryIncrements
      hasIndepIncrements := hlev.hasIndepIncrements
      tendstoInMeasure := hlev.tendstoInMeasure
      isCadlag := Eventually.of_forall fun _ ↦ IsCadlag.const
      hasLaw_one := hlaw }

/-- For a random walk and an independent Poisson clock, there is a measurable i.i.d. sequence of
differences whose partial sums recover the walk almost surely, and the rescaled clocked walk is a
compound Poisson process with the scaled step law. -/
theorem exists_compoundPoisson_of_isRandomWalk {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {S : ℕ → Ω → (EuclideanSpace ℝ (Fin d))} {N : ℝ≥0 → Ω → ℕ} (h : IsRandomWalk S P)
    (c : IsPoissonCounting N 1 P) (i : IndepFun (fun ω j ↦ S j ω) (fun ω t ↦ N t ω) P) (k : ℕ) :
    ∃ V : ℕ → Ω → (EuclideanSpace ℝ (Fin d)), (∀ j, Measurable (V j)) ∧ iIndepFun V P ∧
      (∀ j, IdentDistrib (V j) (V 0) P P) ∧
      (∀ᵐ ω ∂P, ∀ j, S j ω = ∑ a ∈ Finset.range j, V a ω) ∧
      AEMeasurable (fun ω t ↦ S (N (k*t) ω) ω) P ∧
      IsCompoundPoissonProcess (fun t ω ↦ S (N (k*t) ω) ω) ((k : ℝ≥0) • P.map (V 0)) P := by
  let E := EuclideanSpace ℝ (Fin d)
  let step : ℕ → Ω → E := fun j ω ↦ S (j + 1) ω - S j ω
  have hstep_aem : ∀ j, AEMeasurable (step j) P := fun j ↦
    (h.identDistrib_step j).aemeasurable_fst
  let V : ℕ → Ω → E := fun j ↦ (hstep_aem j).mk (step j)
  have hVmeas : ∀ j, Measurable (V j) := fun j ↦ (hstep_aem j).measurable_mk
  have hVae : ∀ j, step j =ᵐ[P] V j := fun j ↦ (hstep_aem j).ae_eq_mk
  have hVind : iIndepFun V P := h.iIndepFun_step.congr hVae
  have hVident : ∀ j, IdentDistrib (V j) (V 0) P P := fun j ↦
    Internal.RandomWalk.identDistrib_congr_ae (h.identDistrib_step j) (hVae j) (hVae 0)
  have hS_sum : ∀ᵐ ω ∂P, ∀ j, S j ω = ∑ a ∈ Finset.range j, V a ω := by
    filter_upwards [Internal.RandomWalk.ae_eq_sum_steps h, ae_all_iff.2 hVae] with ω hsum hstep
    intro j
    rw [hsum j]
    exact Finset.sum_congr rfl fun a _ ↦ hstep a
  let Nk : ℝ≥0 → Ω → ℕ := fun t ω ↦ N ((k : ℝ≥0) * t) ω
  let Z : ℝ≥0 → Ω → E := fun t ω ↦ ∑ a ∈ Finset.range (Nk t ω), V a ω
  have hZ_meas_t : ∀ t : ℝ≥0, Measurable (fun ω ↦ ∑ a ∈ Finset.range (Nk t ω), V a ω) :=
    fun t ↦ measurable_partialSum_counting hVmeas (c.measurable ((k : ℝ≥0) * t))
  have hZpath_meas : Measurable (fun ω (t : ℝ≥0) ↦ Z t ω) :=
    measurable_pi_iff.2 fun t ↦ hZ_meas_t t
  have hXpath_ae : (fun ω (t : ℝ≥0) ↦ S (Nk t ω) ω) =ᵐ[P]
      (fun ω (t : ℝ≥0) ↦ Z t ω) := by
    filter_upwards [hS_sum] with ω hS
    funext t
    exact hS (Nk t ω)
  have hX_aem : AEMeasurable (fun ω (t : ℝ≥0) ↦ S (Nk t ω) ω) P :=
    hZpath_meas.aemeasurable.congr hXpath_ae.symm
  have hdiff : Measurable fun x : ℕ → E ↦ fun j ↦ x (j + 1) - x j := by
    rw [measurable_pi_iff]
    intro j
    exact (measurable_pi_apply (j + 1)).sub (measurable_pi_apply j)
  have hSdiff : IndepFun (fun ω j ↦ S (j + 1) ω - S j ω) (fun ω t ↦ N t ω) P :=
    i.comp hdiff measurable_id
  have hVae_fun : (fun ω j ↦ S (j + 1) ω - S j ω) =ᵐ[P] (fun ω j ↦ V j ω) := by
    filter_upwards [ae_all_iff.2 hVae] with ω hω
    funext j
    exact hω j
  have hVN_orig : IndepFun (fun ω j ↦ V j ω) (fun ω t ↦ N t ω) P :=
    hSdiff.congr hVae_fun (EventuallyEq.refl _ _)
  have hclockMap : Measurable fun x : ℝ≥0 → ℕ ↦ fun t : ℝ≥0 ↦ x ((k : ℝ≥0) * t) := by
    rw [measurable_pi_iff]
    intro t
    exact measurable_pi_apply ((k : ℝ≥0) * t)
  have hVNk : IndepFun (fun ω j ↦ V j ω) (fun ω t ↦ N ((k : ℝ≥0) * t) ω) P := by
    have h1 := hVN_orig.comp measurable_id hclockMap
    simpa only [Function.comp_def, id_eq] using h1
  refine ⟨V, hVmeas, hVind, hVident, hS_sum, ?_, ?_⟩
  · simpa [Nk] using hX_aem
  · let q : Measure E := P.map (V 0)
    let hqprob : IsProbabilityMeasure q := inferInstance
    by_cases hk0 : k = 0
    · have hzero_cp : IsCompoundPoissonProcess (fun t (_ : Ω) ↦ (0 : E)) ((0 : ℝ≥0) • q) P :=
        isCompoundPoissonProcess_zero (P := P) q
      have hXY0 : IsVersion P (fun t (_ : Ω) ↦ (0 : E))
          (fun t ω ↦ S (N (k * t) ω) ω) := by
        intro t
        filter_upwards [c.zero_ae, h.zero_ae] with ω hN0 hS0
        simp [hk0, hN0, hS0]
      have hXcad0 : ∀ᵐ ω ∂P, IsCadlag fun t ↦ S (N (k * t) ω) ω := by
        filter_upwards [c.zero_ae, h.zero_ae] with ω hN0 hS0
        have hpath : (fun t ↦ S (N (k * t) ω) ω) = fun _ ↦ (0 : E) := by
          funext t
          simp [hk0, hN0, hS0]
        rw [hpath]
        exact IsCadlag.const
      have h := isCompoundPoissonProcess_of_version hzero_cp hXY0 hXcad0
      simpa [q, hk0] using h
    · have hkpos : 0 < (k : ℝ≥0) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hNk_pos : IsPoissonCounting Nk (k : ℝ≥0) P := by
        have h1 := isPoissonCounting_comp_mul_pos c hkpos
        simpa [Nk] using h1
      let Y : ℕ → Ω → E := fun j ω ↦ ∑ a ∈ Finset.range j, V a ω
      have hVlaw : ∀ j, HasLaw (V j) q P := fun j ↦
        ⟨(hVident j).aemeasurable_fst, (hVident j).map_eq⟩
      have hcp : IsCompoundPoisson Z Y Nk q (k : ℝ≥0) P :=
        isCompoundPoisson_partialSums hVmeas hVind hVlaw hNk_pos hkpos hVNk
      have hZcp : IsCompoundPoissonProcess (fun t ω ↦ Z t ω - Z 0 ω) ((k : ℝ≥0) • q) P :=
        isCompoundPoissonProcess_of_isCompoundPoisson hcp
      have hZ0_ae : ∀ᵐ ω ∂P, Z 0 ω = 0 := by
        filter_upwards [c.zero_ae] with ω h0
        simp [Z, Nk, h0]
      have hXY : IsVersion P (fun t ω ↦ Z t ω - Z 0 ω) (fun t ω ↦ S (Nk t ω) ω) := by
        intro t
        filter_upwards [hS_sum, hZ0_ae] with ω hS hZ0
        rw [hZ0, sub_zero]
        exact (hS (Nk t ω)).symm
      have hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ S (Nk t ω) ω := by
        filter_upwards [hZcp.isCadlag, hS_sum, hZ0_ae] with ω hcad hS hZ0
        have hpath : (fun t ↦ S (Nk t ω) ω) = (fun t ↦ Z t ω - Z 0 ω) := by
          funext t
          rw [hZ0, sub_zero]
          exact hS (Nk t ω)
        rwa [hpath]
      have hXcp : IsCompoundPoissonProcess (fun t ω ↦ S (Nk t ω) ω) ((k : ℝ≥0) • q) P :=
        isCompoundPoissonProcess_of_version hZcp hXY hXcad
      simpa [Nk, q] using hXcp

end Kallenberg.Internal.LevyProcesses.ClockedSteps
