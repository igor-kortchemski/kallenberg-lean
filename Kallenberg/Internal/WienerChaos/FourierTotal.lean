/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.WienerChaos.WickIntegrals
public import Kallenberg.WienerChaos.GaussianProcessCompleteness
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # Auxiliary results: Finite-dimensional Fourier tests determine versions

Lemmas for the proofs of the statements of `Kallenberg.WienerChaos.ChaosExpansion`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

universe u w

namespace Kallenberg.Internal.WienerChaos.FourierTotal

variable {Ω : Type w} {ι : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma apply_eq_sum (I : Finset ι) [DecidableEq I] (L : (I → ℝ) →L[ℝ] ℝ) (x : I → ℝ) :
    L x = ∑ i : I, L (Pi.single i 1) * x i := by
  classical
  rw [← ContinuousLinearMap.sum_comp_single ℝ (fun _ : I ↦ ℝ) L x]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply]
  change L (Pi.single i (x i)) = L (Pi.single i 1) * x i
  have hs : Pi.single i (x i) = x i • Pi.single i (1 : ℝ) := by
    simpa using (Pi.single_smul' i (x i) (1 : ℝ))
  rw [hs, map_smul, smul_eq_mul, mul_comm]

omit [IsProbabilityMeasure P] in
private lemma setIntegral_eq_zero_of_forall_integral_exp {X : ι → Ω → ℝ}
    (hm : ∀ i, Measurable (X i)) {η : Ω → ℝ} (hη : Integrable η P)
    (ht : ∀ (I : Finset ι) (c : I → ℝ),
      (∫ ω, (η ω : ℂ) * Complex.exp (Complex.I *
        (↑(∑ i : I, c i * X i.val ω) : ℂ)) ∂P) = 0)
    {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap (fun ω i ↦ X i ω) inferInstance] A) :
    ∫ ω in A, η ω ∂P = 0 := by
  classical
  let Z : Ω → ι → ℝ := fun ω i ↦ X i ω
  have hZ : Measurable Z := measurable_pi_iff.2 hm
  let μ : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (η ω)
  let ν : Measure Ω := P.withDensity fun ω ↦ ENNReal.ofReal (-η ω)
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hη.2
  have hν : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hη.neg.2
  have hmap : μ.map Z = ν.map Z := by
    refine IsProjectiveLimit.unique (P := fun I : Finset ι ↦ (ν.map Z).map I.restrict)
      (fun I ↦ ?_) fun _ ↦ rfl
    have hr : Measurable (I.restrict (π := fun _ ↦ ℝ)) := Finset.measurable_restrict I
    change (μ.map Z).map I.restrict = (ν.map Z).map I.restrict
    rw [Measure.map_map hr hZ, Measure.map_map hr hZ]
    refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
    let c : I → ℝ := fun i ↦ L (Pi.single i 1)
    let g : Ω → ℂ := fun ω ↦ Complex.exp (Complex.I *
      (↑(∑ i : I, c i * X i.val ω) : ℂ))
    have hgm : Measurable g := by
      have hs : Measurable fun ω ↦ ∑ i : I, c i * X i.val ω := by
        exact Finset.measurable_fun_sum _ fun i _ ↦ (hm i).const_mul _
      exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hs).const_mul _)
    have hgn (ω : Ω) : ‖g ω‖ ≤ 1 := (Complex.norm_exp_I_mul_ofReal _).le
    have e (ρ : Measure Ω) : charFunDual (ρ.map (I.restrict ∘ Z)) L = ∫ ω, g ω ∂ρ := by
      rw [charFunDual_apply, integral_map (hr.comp hZ).aemeasurable (by fun_prop)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      have hx := apply_eq_sum I L (fun i ↦ X i.val ω)
      simp only [g, c]
      change Complex.exp (↑(L (fun i : I ↦ X i.val ω)) * Complex.I) =
        Complex.exp (Complex.I * ↑(∑ i : I, L (Pi.single i 1) * X i.val ω))
      rw [hx, mul_comm Complex.I]
    have hi {f : Ω → ℝ} (hf : Integrable f P) :
        Integrable (fun ω ↦ (ENNReal.ofReal (f ω)).toReal • g ω) P := by
      have h1 : Integrable (fun ω ↦ (ENNReal.ofReal (f ω)).toReal) P := by
        simpa only [ENNReal.toReal_ofReal'] using hf.pos_part
      exact h1.smul_bdd 1 hgm.aestronglyMeasurable (.of_forall hgn)
    have e1 : ∫ ω, g ω ∂μ = ∫ ω, (ENNReal.ofReal (η ω)).toReal • g ω ∂P :=
      integral_withDensity_eq_integral_toReal_smul₀ hη.aemeasurable.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g
    have e2 : ∫ ω, g ω ∂ν = ∫ ω, (ENNReal.ofReal ((-η) ω)).toReal • g ω ∂P :=
      integral_withDensity_eq_integral_toReal_smul₀ hη.neg.aemeasurable.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) g
    rw [e, e, e1, e2, ← sub_eq_zero, ← integral_sub (hi hη) (hi hη.neg), ← ht I c]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    simp only [ENNReal.toReal_ofReal', ← sub_smul, Pi.neg_apply]
    rw [max_zero_sub_eq_self, Complex.real_smul]
  obtain ⟨D, hD, rfl⟩ := hA
  have h1 : μ.map Z D = ν.map Z D := by rw [hmap]
  rw [Measure.map_apply hZ hD, Measure.map_apply hZ hD,
    withDensity_apply _ (hZ hD), withDensity_apply _ (hZ hD)] at h1
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hη.integrableOn]
  exact sub_eq_zero.2 (congrArg ENNReal.toReal h1)

/-- A generated `L²` variable vanishes when every finite-dimensional complex Fourier test against it
vanishes. -/
theorem zero {X : ι → Ω → ℝ} (hm : ∀ i, Measurable (X i)) (Y : IsonormalL2 X P)
    (ht : ∀ (I : Finset ι) (c : I → ℝ),
      (∫ ω, (((Y : Lp ℝ 2 P) ω : ℝ) : ℂ) * Complex.exp (Complex.I *
        (↑(∑ i : I, c i * X i.val ω) : ℂ)) ∂P) = 0) : (Y : Lp ℝ 2 P) = 0 := by
  have hY : Integrable (Y : Lp ℝ 2 P) P := (Lp.memLp (Y : Lp ℝ 2 P)).integrable (by norm_num)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine lpMeas.ae_eq_zero_of_forall_setIntegral_eq_zero (processMeasurableSpace_le hm) Y
    (by norm_num) (by norm_num) (fun _ _ _ ↦ hY.integrableOn) fun A hA _ ↦ ?_
  apply setIntegral_eq_zero_of_forall_integral_exp hm hY ht
  rwa [MeasurableSpace.comap_process_pi]

end Kallenberg.Internal.WienerChaos.FourierTotal
