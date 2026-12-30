/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Kallenberg.Internal.LargeDeviations.IntegralEquationSolutions
import Kallenberg.Internal.LargeDeviations.HalfLineSchilderPrinciple
import Kallenberg.Internal.LargeDeviations.ContractionPrinciple
import Kallenberg.Internal.LargeDeviations.PathEnergyDensities
import Kallenberg.Internal.LargeDeviations.BrownianPathOscillations
import Kallenberg.Internal.LargeDeviations.ExponentialRateCalculus
import Kallenberg.Internal.BrownianCalculus.BrownianPathChecks
import Kallenberg.Internal.Semimartingales.ElementaryInequalities

/-! # Auxiliary results: The Freidlin–Wentzell principle

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.PerturbedSystems`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg.Internal.LargeDeviations

/-- The square of the extended norm of a continuous path is integrable on `(0, t]` for
`lebesgueNNReal`. -/
private lemma setLIntegral_norm_sq_continuous_lt_top {d : ℕ}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hg : Continuous g) (t : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 t, ‖g s‖ₑ ^ 2 ∂lebesgueNNReal < ∞ := by
  have hmeasure : lebesgueNNReal (Set.Ioc 0 t) ≠ ∞ := by
    have hle : lebesgueNNReal (Set.Ioc 0 t) ≤ lebesgueNNReal (Set.Iic t) :=
      measure_mono Set.Ioc_subset_Iic_self
    rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic] at hle
    exact ne_top_of_le_ne_top (by simp) hle
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    (f := g) hg.continuousOn
  let M : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  refine setLIntegral_lt_top_of_le_nnreal hmeasure ⟨M ^ 2, fun s hs => ?_⟩
  have hs' : s ∈ Set.Icc (0 : ℝ≥0) t := Set.Ioc_subset_Icc_self hs
  have h1 : ‖g s‖₊ ≤ M := by
    rw [← NNReal.coe_le_coe]
    change ‖g s‖ ≤ max C 0
    exact (hC s hs').trans (le_max_left _ _)
  calc ‖g s‖ₑ ^ 2 = ((‖g s‖₊ : ℝ≥0) : ℝ≥0∞) ^ 2 := rfl
    _ ≤ (M : ℝ≥0∞) ^ 2 := by gcongr
    _ = ((M ^ 2 : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.coe_pow]

/-- Finiteness of the square integral of the sum of a square-integrable path and a continuous path.
-/
private lemma setLIntegral_enorm_add_sq_lt_top {d : ℕ}
    {g : ℝ≥0 → EuclideanSpace ℝ (Fin d)} {h : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hg_meas : Measurable g)
    (hg_lt : ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖g s‖ₑ ^ 2 ∂lebesgueNNReal < ∞)
    (hh : Continuous h) (t : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 t, ‖g s + h s‖ₑ ^ 2 ∂lebesgueNNReal < ∞ := by
  have hh_lt : ∫⁻ s in Set.Ioc 0 t, ‖h s‖ₑ ^ 2 ∂lebesgueNNReal < ∞ :=
    setLIntegral_norm_sq_continuous_lt_top hh t
  have hmeas_g : Measurable (fun s : ℝ≥0 => ‖g s‖ₑ ^ 2) := hg_meas.enorm.pow_const 2
  have hmeas_h : Measurable (fun s : ℝ≥0 => ‖h s‖ₑ ^ 2) := hh.measurable.enorm.pow_const 2
  have hbound : ∀ s : ℝ≥0, ‖g s + h s‖ₑ ^ 2 ≤ 4 * ‖g s‖ₑ ^ 2 + 4 * ‖h s‖ₑ ^ 2 := by
    intro s
    calc ‖g s + h s‖ₑ ^ 2 ≤ (‖g s‖ₑ + ‖h s‖ₑ) ^ 2 := pow_le_pow_left' (enorm_add_le (g s) (h s)) 2
      _ ≤ 4 * ‖g s‖ₑ ^ 2 + 4 * ‖h s‖ₑ ^ 2 := (Kallenberg.Internal.Semimartingales.add_sq_le_four_mul _ _).trans_eq (mul_add _ _ _)
  calc ∫⁻ s in Set.Ioc 0 t, ‖g s + h s‖ₑ ^ 2 ∂lebesgueNNReal
      ≤ ∫⁻ s in Set.Ioc 0 t, (4 * ‖g s‖ₑ ^ 2 + 4 * ‖h s‖ₑ ^ 2) ∂lebesgueNNReal :=
        setLIntegral_mono' measurableSet_Ioc (fun s _ => hbound s)
    _ = 4 * (∫⁻ s in Set.Ioc 0 t, ‖g s‖ₑ ^ 2 ∂lebesgueNNReal) +
          4 * (∫⁻ s in Set.Ioc 0 t, ‖h s‖ₑ ^ 2 ∂lebesgueNNReal) := by
        rw [lintegral_add_left (μ := lebesgueNNReal.restrict (Set.Ioc 0 t))
            (f := fun s : ℝ≥0 => 4 * ‖g s‖ₑ ^ 2) (g := fun s : ℝ≥0 => 4 * ‖h s‖ₑ ^ 2)
            (Measurable.const_mul hmeas_g 4),
          lintegral_const_mul 4 hmeas_g, lintegral_const_mul 4 hmeas_h]
    _ < ∞ := by
        rw [ENNReal.add_lt_top]
        exact ⟨ENNReal.mul_lt_top (by simp) (hg_lt t), ENNReal.mul_lt_top (by simp) hh_lt⟩

/-- Adding the drift along a path gives a density of the path if and only if one starts from a
density of the image of the path under the inverse solution map. -/
private lemma isCameronMartinDensity_solutionMapInv_iff {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (g : ℝ≥0 → EuclideanSpace ℝ (Fin d)) :
    IsCameronMartinDensity g (solutionMapInv hb x) ↔
      IsCameronMartinDensity (fun s ↦ g s + b (x s)) x := by
  have hbcont : Continuous (fun s : ℝ≥0 => b (x s)) := hb.continuous.comp x.continuous
  have hbmeas : Measurable (fun s : ℝ≥0 => b (x s)) := hbcont.measurable
  have hbint : ∀ t : ℝ≥0, IntegrableOn (fun s : ℝ≥0 => b (x s)) (Set.Ioc 0 t) lebesgueNNReal :=
    fun t => integrableOn_Ioc_lebesgueNNReal hbcont t
  constructor
  · intro hg
    refine ⟨hg.measurable.add hbmeas, fun t => ?_, fun t => ?_⟩
    · exact setLIntegral_enorm_add_sq_lt_top hg.measurable hg.lintegral_lt_top hbcont t
    · have hgintg : IntegrableOn g (Set.Ioc 0 t) lebesgueNNReal :=
        (Kallenberg.Internal.BrownianCalculus.continuous_and_ae_eq_of_isCameronMartinDensity hg).2.2.1 t
      have ht : x t = (∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal) +
          ∫ s in Set.Ioc 0 t, b (x s) ∂lebesgueNNReal := by
        have h := hg.eq_integral t
        rw [solutionMapInv_apply hb x t] at h
        exact sub_eq_iff_eq_add.mp h
      rw [ht, ← integral_add hgintg (hbint t)]
  · intro hf
    have hsub : (fun s : ℝ≥0 => g s + b (x s) - b (x s)) = g := by funext s; abel
    have hneg : (fun s : ℝ≥0 => (g s + b (x s)) + (-b (x s))) = g := by funext s; abel
    refine ⟨?_, fun t => ?_, fun t => ?_⟩
    · rw [← hsub]
      exact hf.measurable.sub hbmeas
    · rw [← hneg]
      exact setLIntegral_enorm_add_sq_lt_top (h := fun s : ℝ≥0 => -b (x s))
        hf.measurable hf.lintegral_lt_top hbcont.neg t
    · have hfintg : IntegrableOn (fun s : ℝ≥0 => g s + b (x s)) (Set.Ioc 0 t) lebesgueNNReal :=
        (Kallenberg.Internal.BrownianCalculus.continuous_and_ae_eq_of_isCameronMartinDensity hf).2.2.1 t
      have ht : solutionMapInv hb x t = (∫ s in Set.Ioc 0 t, (g s + b (x s)) ∂lebesgueNNReal) -
          ∫ s in Set.Ioc 0 t, b (x s) ∂lebesgueNNReal := by
        rw [solutionMapInv_apply, hf.eq_integral t]
      have h_int : (∫ s in Set.Ioc 0 t, (g s + b (x s)) ∂lebesgueNNReal) -
          ∫ s in Set.Ioc 0 t, b (x s) ∂lebesgueNNReal =
          ∫ s in Set.Ioc 0 t, g s ∂lebesgueNNReal := by
        rw [← integral_sub hfintg (hbint t)]
        simp only [add_sub_cancel_right]
      rw [ht, h_int]

/-- Step for [kallenberg2021], Theorem 24.14: the energy of the image of a path `x` under the
inverse solution map is the action of `x`. -/
theorem pathEnergy_solutionMapInv {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hb : LipschitzWith K b)
    (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) :
    pathEnergy (solutionMapInv hb x) = pathAction b x := by
  unfold pathEnergy pathAction
  apply le_antisymm
  · refine le_iInf₂ fun f hf => ?_
    have hg : IsCameronMartinDensity (fun s => f s - b (x s)) (solutionMapInv hb x) := by
      refine (isCameronMartinDensity_solutionMapInv_iff hb x (fun s => f s - b (x s))).mpr ?_
      have hfun : (fun s : ℝ≥0 => (f s - b (x s)) + b (x s)) = f := by funext s; abel
      rw [hfun]
      exact hf
    exact iInf₂_le (fun s => f s - b (x s)) hg
  · refine le_iInf₂ fun g hg => ?_
    have hf : IsCameronMartinDensity (fun s => g s + b (x s)) x :=
      (isCameronMartinDensity_solutionMapInv_iff hb x g).mp hg
    refine (iInf₂_le (fun s => g s + b (x s)) hf).trans_eq ?_
    simp only [add_sub_cancel_right]

/-- [kallenberg2021], Theorem 24.14 (Freidlin, Wentzell): if `b` is Lipschitz, `B` a Brownian motion
and the continuous processes `X ε` satisfy `X^ε_t = √ε B_t + ∫_0^t b(X^ε_s) ds`, then their laws
satisfy the large deviation principle with speed `ε` and the good rate `pathAction b`. -/
theorem hasLargeDeviationPrinciple_perturbed_dynamical_system {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hb : LipschitzWith K b) {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsBrownianVec B P) {X : ℝ → Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}
    (hX : ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X ε ω t = √ε • B t ω + ∫ s in Set.Ioc 0 t, b (X ε ω s) ∂lebesgueNNReal) :
    HasLargeDeviationPrinciple (fun ε ↦ P.map (X ε)) (fun ε ↦ ε) (𝓝[>] 0) (fun x ↦ pathAction b x) ∧
      IsGoodRateFunction fun x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) ↦ pathAction b x := by
  classical
  obtain ⟨W, hWm, -, hWB, hWbrown⟩ := exists_continuousMap_of_isBrownianVec hB
  have hmap : ∀ ε : ℝ, 0 < ε → P.map (X ε) = (P.map fun ω => √ε • W ω).map (solutionMap hb) := by
    intro ε hε
    have h1 : P.map (X ε) = P.map (fun ω => solutionMap hb (√ε • W ω)) := by
      refine Measure.map_congr ?_
      filter_upwards [hWB, hX ε hε] with ω hωB hωX
      have hsol : ∀ t : ℝ≥0, X ε ω t = (√ε • W ω) t + ∫ s in Set.Ioc 0 t, b (X ε ω s) ∂lebesgueNNReal := by
        intro t
        rw [hωX t, ContinuousMap.smul_apply, hωB t]
      exact (existsUnique_continuousMap_eq_add_integral hb (√ε • W ω)).unique hsol
        (solutionMap_spec hb (√ε • W ω))
    rw [h1]
    have hsmul_aem : AEMeasurable (fun ω => √ε • W ω) P :=
      (continuous_const_smul (√ε)).measurable.comp_aemeasurable hWm
    have hF_aem : AEMeasurable (solutionMap hb) (P.map (fun ω => √ε • W ω)) :=
      (continuous_solutionMap hb).aemeasurable
    rw [AEMeasurable.map_map_of_aemeasurable hF_aem hsmul_aem]
    rfl
  have hW := hasLargeDeviationPrinciple_sqrt_smul_brownianMotion_halfLine hWbrown
  have hcont : Continuous (solutionMap hb) := continuous_solutionMap hb
  have hLDP_map := hasLargeDeviationPrinciple_map (f := solutionMap hb) hW.1 hcont
  have hgood_map := isGoodRateFunction_iInf_fiber (f := solutionMap hb) hW.2 hcont
  have hfiber : ∀ x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)),
      (⨅ (z : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (_ : solutionMap hb z = x), pathEnergy z) =
        pathAction b x := by
    intro x
    have hle : (⨅ (z : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (_ : solutionMap hb z = x), pathEnergy z) ≤
        pathEnergy (solutionMapInv hb x) :=
      iInf₂_le (solutionMapInv hb x) (solutionMap_apply_inv hb x)
    have hge : pathEnergy (solutionMapInv hb x) ≤
        (⨅ (z : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (_ : solutionMap hb z = x), pathEnergy z) := by
      refine le_iInf₂ fun z hz => ?_
      have hz' : z = solutionMapInv hb x := by
        simpa [solutionMapInv_solutionMap] using congrArg (solutionMapInv hb) hz
      rw [hz']
    exact (le_antisymm hle hge).trans (pathEnergy_solutionMapInv hb x)
  have hrate : (fun x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) =>
      ⨅ (z : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) (_ : solutionMap hb z = x), pathEnergy z) =
      fun x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) => pathAction b x := funext hfiber
  rw [hrate] at hLDP_map hgood_map
  have hLDP_X : HasLargeDeviationPrinciple (fun ε ↦ P.map (X ε)) (fun ε ↦ ε) (𝓝[>] 0) (fun x ↦ pathAction b x) := by
    have h_ev : (fun ε : ℝ => P.map (X ε)) =ᶠ[𝓝[>] 0]
        (fun ε : ℝ => (P.map fun ω => √ε • W ω).map (solutionMap hb)) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hmap ε hε
    exact (hasLargeDeviationPrinciple_congr h_ev (EventuallyEq.refl _ _)).mpr hLDP_map
  exact ⟨hLDP_X, hgood_map⟩

end Kallenberg.Internal.LargeDeviations
