/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LargeDeviations.Definitions
public import Kallenberg.Internal.LargeDeviations.PathEnergyDensities
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Topology.MetricSpace.Equicontinuity

/-! # Auxiliary results: Compactness of the energy levels

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.SchilderTheorem`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology BigOperators

namespace Kallenberg.Internal.LargeDeviations

variable {d : ℕ}

private theorem setOf_pathEnergy_le_eq (r : ℝ≥0) :
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) | pathEnergy x ≤ r} =
      {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) |
        ∃ f, IsCameronMartinDensity f x ∧ ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal ≤ 2 * r} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    have hfin : pathEnergy x < ∞ := lt_of_le_of_lt hx ENNReal.coe_lt_top
    obtain ⟨f, hf, -⟩ := (pathEnergy_lt_top_iff x).mp hfin
    refine ⟨f, hf, ?_⟩
    rw [pathEnergy_eq_of_isCameronMartinDensity hf] at hx
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))] at hx
    simpa [mul_comm] using hx
  · rintro ⟨f, hf, hfint⟩
    rw [pathEnergy_eq_of_isCameronMartinDensity hf]
    calc (∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal) / 2
        ≤ (2 * r) / 2 := ENNReal.div_le_div_right hfint 2
      _ ≤ (r : ℝ≥0∞) := by
        rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        rw [mul_comm]

private theorem setOf_pathEnergy_iicExtend_le_eq (T r : ℝ≥0) :
    {x : C(Set.Iic T, EuclideanSpace ℝ (Fin d)) | pathEnergy (Set.IicExtend x) ≤ r} =
        {x : C(Set.Iic T, EuclideanSpace ℝ (Fin d)) |
          ∃ f, IsCameronMartinDensity f (Set.IicExtend x) ∧ ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal ≤ 2 * r} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    have hfin : pathEnergy (Set.IicExtend x) < ∞ := lt_of_le_of_lt hx ENNReal.coe_lt_top
    obtain ⟨f, hf, -⟩ := (pathEnergy_lt_top_iff (Set.IicExtend x)).mp hfin
    refine ⟨f, hf, ?_⟩
    rw [pathEnergy_eq_of_isCameronMartinDensity hf] at hx
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))] at hx
    simpa [mul_comm] using hx
  · rintro ⟨f, hf, hfint⟩
    rw [pathEnergy_eq_of_isCameronMartinDensity hf]
    calc (∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal) / 2
        ≤ (2 * r) / 2 := ENNReal.div_le_div_right hfint 2
      _ ≤ (r : ℝ≥0∞) := by
        rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
        rw [mul_comm]

private noncomputable def testLp (d : ℕ) (t : ℝ≥0) (i : Fin d) :
    Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal :=
  indicatorConstLp (s := Set.Ioc 0 t) 2 measurableSet_Ioc
    (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp)
    (EuclideanSpace.single i (1 : ℝ))

private noncomputable def weakPathMap (d : ℕ) :
    WeakDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal) →
      (ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
  fun ℓ t => (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => ℓ (testLp d t i))

private lemma continuous_weakPathMap (d : ℕ) : Continuous (weakPathMap d) := by
  rw [continuous_pi_iff]
  intro t
  change Continuous fun ℓ : WeakDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal) =>
    (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i => ℓ (testLp d t i))
  refine (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro i
  exact WeakDual.eval_continuous (testLp d t i)

private lemma weakPathMap_toDual
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal) (t : ℝ≥0) :
    weakPathMap d (StrongDual.toWeakDual
        (InnerProductSpace.toDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal) g)) t =
      ∫ s in Set.Ioc 0 t, (g : ℝ≥0 → EuclideanSpace ℝ (Fin d)) s ∂lebesgueNNReal := by
  apply (EuclideanSpace.equiv (Fin d) ℝ).injective
  ext i
  change (StrongDual.toWeakDual
      (InnerProductSpace.toDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal) g))
        (testLp d t i) =
    (∫ s in Set.Ioc 0 t, (g : ℝ≥0 → EuclideanSpace ℝ (Fin d)) s ∂lebesgueNNReal) i
  have h1 : (StrongDual.toWeakDual
      (InnerProductSpace.toDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal) g))
        (testLp d t i) = ⟪g, testLp d t i⟫ := by
    change (InnerProductSpace.toDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal) g)
        (testLp d t i) = ⟪g, testLp d t i⟫
    rfl
  rw [h1, real_inner_comm]
  have h2 := L2.inner_indicatorConstLp_eq_inner_setIntegral ℝ (μ := lebesgueNNReal)
    (s := Set.Ioc 0 t) measurableSet_Ioc
    (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; simp)
    (EuclideanSpace.single i (1 : ℝ)) g
  have h2' : ⟪testLp d t i, g⟫ =
      ⟪EuclideanSpace.single i (1 : ℝ),
        ∫ s in Set.Ioc 0 t, (g : ℝ≥0 → EuclideanSpace ℝ (Fin d)) s ∂lebesgueNNReal⟫ := by
    simpa [testLp] using h2
  rw [h2']
  simp [EuclideanSpace.inner_single_left]

private lemma isCameronMartinDensity_weakPathMap
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal) :
    IsCameronMartinDensity (g : ℝ≥0 → EuclideanSpace ℝ (Fin d))
      (weakPathMap d (StrongDual.toWeakDual
        (InnerProductSpace.toDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal) g))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Lp.stronglyMeasurable g).measurable
  · intro t
    have hglobal : ∫⁻ s, ‖(g : ℝ≥0 → EuclideanSpace ℝ (Fin d)) s‖ₑ ^ 2 ∂lebesgueNNReal < ∞ := by
      have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (μ := lebesgueNNReal)
        (p := (2 : ℝ≥0∞)) (f := (g : ℝ≥0 → EuclideanSpace ℝ (Fin d))) (by norm_num) (by norm_num)
        (Lp.eLpNorm_lt_top g)
      simpa [ENNReal.rpow_natCast] using h
    exact (setLIntegral_le_lintegral (Set.Ioc 0 t)
      (fun s => ‖(g : ℝ≥0 → EuclideanSpace ℝ (Fin d)) s‖ₑ ^ 2)).trans_lt hglobal
  · intro t
    exact weakPathMap_toDual g t

private lemma lintegral_enorm_sq_le_of_norm_le
    {g : Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal} {r : ℝ≥0}
    (hg : ‖g‖ ≤ Real.sqrt (2 * (r : ℝ))) :
    ∫⁻ s, ‖(g : ℝ≥0 → EuclideanSpace ℝ (Fin d)) s‖ₑ ^ 2 ∂lebesgueNNReal ≤ 2 * r := by
  have hR : eLpNorm (g : ℝ≥0 → EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal
      ≤ (2 * (r : ℝ≥0∞)) ^ (1 / 2 : ℝ) := by
    calc eLpNorm (g : ℝ≥0 → EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal
        = ‖g‖ₑ := (Lp.enorm_def g).symm
      _ = ENNReal.ofReal ‖g‖ := (ofReal_norm g).symm
      _ ≤ ENNReal.ofReal (Real.sqrt (2 * (r : ℝ))) := ENNReal.ofReal_le_ofReal hg
      _ = (2 * (r : ℝ≥0∞)) ^ (1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        congr 1
        rw [ENNReal.ofReal_mul (by norm_num)]
        simp
  have hsq : eLpNorm (g : ℝ≥0 → EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal ^ (2 : ℝ)
      ≤ 2 * (r : ℝ≥0∞) := by
    calc eLpNorm (g : ℝ≥0 → EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal ^ (2 : ℝ)
        ≤ ((2 * (r : ℝ≥0∞)) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
          ENNReal.rpow_le_rpow hR (by norm_num)
      _ = 2 * (r : ℝ≥0∞) := by
        rw [← ENNReal.rpow_mul]
        norm_num
  have hlin : ∫⁻ s, ‖(g : ℝ≥0 → EuclideanSpace ℝ (Fin d)) s‖ₑ ^ (2 : ℝ) ∂lebesgueNNReal
      ≤ 2 * (r : ℝ≥0∞) := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (μ := lebesgueNNReal) (p := (2 : ℝ≥0)) (by norm_num)
      (Lp.aestronglyMeasurable g)
    have h2 : eLpNorm (g : ℝ≥0 → EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal ^ (2 : ℝ)
        = ∫⁻ s, ‖(g : ℝ≥0 → EuclideanSpace ℝ (Fin d)) s‖ₑ ^ (2 : ℝ) ∂lebesgueNNReal := by
      simpa using h
    rw [← h2]
    exact hsq
  simpa [ENNReal.rpow_natCast] using hlin

private lemma ofReal_sqrt_eq_rpow (r : ℝ≥0) :
    ENNReal.ofReal (Real.sqrt (2 * (r : ℝ))) = (2 * (r : ℝ≥0∞)) ^ (1 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  congr 1
  rw [ENNReal.ofReal_mul (by norm_num)]
  simp

private lemma image_weakPathMap_ball_subset (r : ℝ≥0) :
    weakPathMap d '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall
        (0 : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal))
        (Real.sqrt (2 * (r : ℝ)))) ⊆
      {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) |
        ∃ f, IsCameronMartinDensity f x ∧ ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal ≤ 2 * r} := by
  rintro x ⟨ℓ, hℓ, rfl⟩
  let g : Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal :=
    (InnerProductSpace.toDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal)).symm
      ℓ.toStrongDual
  have hℓg : StrongDual.toWeakDual
      (InnerProductSpace.toDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal) g) = ℓ := by
    have h1 : InnerProductSpace.toDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal) g =
        ℓ.toStrongDual := by
      dsimp [g]
      exact (InnerProductSpace.toDual ℝ
        (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal)).apply_symm_apply ℓ.toStrongDual
    rw [h1]
    exact WeakDual.toWeakDual_toStrongDual ℓ
  have hℓ_norm : ‖g‖ ≤ Real.sqrt (2 * (r : ℝ)) := by
    have hmem : ℓ.toStrongDual ∈ Metric.closedBall
        (0 : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal))
        (Real.sqrt (2 * (r : ℝ))) := hℓ
    have hnorm : ‖ℓ.toStrongDual‖ ≤ Real.sqrt (2 * (r : ℝ)) := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    calc ‖g‖ = ‖ℓ.toStrongDual‖ :=
          (InnerProductSpace.toDual ℝ
            (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal)).symm.norm_map ℓ.toStrongDual
      _ ≤ Real.sqrt (2 * (r : ℝ)) := hnorm
  refine ⟨(g : ℝ≥0 → EuclideanSpace ℝ (Fin d)), ?_, ?_⟩
  · simpa [hℓg] using isCameronMartinDensity_weakPathMap g
  · exact lintegral_enorm_sq_le_of_norm_le hℓ_norm

private lemma subset_image_weakPathMap_ball (r : ℝ≥0) :
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) |
        ∃ f, IsCameronMartinDensity f x ∧ ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal ≤ 2 * r} ⊆
      weakPathMap d '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall
        (0 : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal))
        (Real.sqrt (2 * (r : ℝ)))) := by
  rintro x ⟨f, hf, hfin⟩
  have hmeas : AEStronglyMeasurable f lebesgueNNReal := hf.measurable.aestronglyMeasurable
  have hfin_rpow : ∫⁻ s, ‖f s‖ₑ ^ (2 : ℝ) ∂lebesgueNNReal < ∞ := by
    have h1 : ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal < ∞ :=
      lt_of_le_of_lt hfin (ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top)
    simpa [ENNReal.rpow_natCast] using h1
  have hmemLp : MemLp f 2 lebesgueNNReal := by
    rw [memLp_iff]
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := 2) (by norm_num) (by norm_num) hmeas]
    exact hfin_rpow
  let g : Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal := hmemLp.toLp f
  have hcoe : (g : ℝ≥0 → EuclideanSpace ℝ (Fin d)) =ᵐ[lebesgueNNReal] f := hmemLp.coeFn_toLp
  have hg_norm : ‖g‖ ≤ Real.sqrt (2 * (r : ℝ)) := by
    have heLp_eq : eLpNorm (g : ℝ≥0 → EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal =
        eLpNorm f 2 lebesgueNNReal := eLpNorm_congr_ae hcoe
    have hpow : eLpNorm f 2 lebesgueNNReal ^ (2 : ℝ) ≤ 2 * (r : ℝ≥0∞) := by
      have h := eLpNorm_nnreal_pow_eq_lintegral (μ := lebesgueNNReal) (p := (2 : ℝ≥0))
        (by norm_num) hmeas
      have h' : eLpNorm f 2 lebesgueNNReal ^ (2 : ℝ) =
          ∫⁻ s, ‖f s‖ₑ ^ (2 : ℝ) ∂lebesgueNNReal := by simpa using h
      rw [h']
      simpa [ENNReal.rpow_natCast] using hfin
    have heLp_le : eLpNorm f 2 lebesgueNNReal ≤ (2 * (r : ℝ≥0∞)) ^ (1 / 2 : ℝ) := by
      have hx : eLpNorm f 2 lebesgueNNReal = (eLpNorm f 2 lebesgueNNReal ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_mul]
        norm_num
      rw [hx]
      exact ENNReal.rpow_le_rpow hpow (by norm_num)
    rw [Lp.norm_def, heLp_eq]
    calc (eLpNorm f 2 lebesgueNNReal).toReal
        ≤ (ENNReal.ofReal (Real.sqrt (2 * (r : ℝ)))).toReal := by
          refine ENNReal.toReal_mono (by finiteness) ?_
          rwa [ofReal_sqrt_eq_rpow r]
      _ = Real.sqrt (2 * (r : ℝ)) := ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
  let ℓ₀ : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal) :=
    InnerProductSpace.toDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal) g
  let ℓ : WeakDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal) :=
    StrongDual.toWeakDual ℓ₀
  refine ⟨ℓ, ?_, ?_⟩
  · change ℓ.toStrongDual ∈ Metric.closedBall
      (0 : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal))
      (Real.sqrt (2 * (r : ℝ)))
    rw [Metric.mem_closedBall, dist_zero_right]
    have hℓ₀ : ℓ.toStrongDual = ℓ₀ := by simp [ℓ]
    have hℓ₀norm : ‖ℓ₀‖ = ‖g‖ :=
      (InnerProductSpace.toDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal)).norm_map g
    rw [hℓ₀, hℓ₀norm]
    exact hg_norm
  · have hℓ_eq : ℓ = StrongDual.toWeakDual
        (InnerProductSpace.toDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal) g) := by
      simp [ℓ, ℓ₀]
    funext t
    rw [show weakPathMap d ℓ = weakPathMap d (StrongDual.toWeakDual
        (InnerProductSpace.toDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal) g)) by
      rw [hℓ_eq]]
    rw [weakPathMap_toDual]
    have hcoe_restrict : (g : ℝ≥0 → EuclideanSpace ℝ (Fin d)) =ᵐ[lebesgueNNReal.restrict (Set.Ioc 0 t)] f :=
      ae_mono Measure.restrict_le_self hcoe
    rw [integral_congr_ae hcoe_restrict]
    exact (hf.eq_integral t).symm

private lemma continuous_of_isCameronMartinDensity
    {f x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hf : IsCameronMartinDensity f x)
    (hfin : ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal < ∞) : Continuous x := by
  have hE : pathEnergy x < ∞ := by
    rw [pathEnergy_eq_of_isCameronMartinDensity hf]
    exact ENNReal.div_lt_top hfin.ne (by norm_num)
  rw [continuous_iff_continuousAt]
  intro t0
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C : ℝ := Real.sqrt (2 * (pathEnergy x).toReal)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  let δ : ℝ := (ε / (C + 1)) ^ 2
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, ?_⟩
  intro t ht
  rw [NNReal.dist_eq] at ht
  have hbound : ‖x t - x t0‖ ≤ Real.sqrt (2 * δ * (pathEnergy x).toReal) := by
    rcases le_total t t0 with hle | hle
    · have hleR : (t : ℝ) ≤ (t0 : ℝ) := by exact_mod_cast hle
      have hcoe : (t0 : ℝ) - (t : ℝ) = ((t0 - t : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_sub hle]
      have habs : (t0 : ℝ) - (t : ℝ) = |(t : ℝ) - (t0 : ℝ)| := by
        rw [abs_of_nonpos (sub_nonpos.mpr hleR)]
        ring
      have hsub_le : ((t0 - t : ℝ≥0) : ℝ) ≤ δ := by
        rw [← hcoe, habs]
        exact le_of_lt ht
      have h := norm_sub_le_sqrt_mul_pathEnergy hE hle
      rw [norm_sub_rev]
      refine h.trans (Real.sqrt_le_sqrt ?_)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsub_le (by norm_num : (0 : ℝ) ≤ 2)) (by positivity)
    · have hleR : (t0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast hle
      have hcoe : (t : ℝ) - (t0 : ℝ) = ((t - t0 : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_sub hle]
      have habs : (t : ℝ) - (t0 : ℝ) = |(t : ℝ) - (t0 : ℝ)| := by
        rw [abs_of_nonneg (sub_nonneg.mpr hleR)]
      have hsub_le : ((t - t0 : ℝ≥0) : ℝ) ≤ δ := by
        rw [← hcoe, habs]
        exact le_of_lt ht
      have h := norm_sub_le_sqrt_mul_pathEnergy hE hle
      refine h.trans (Real.sqrt_le_sqrt ?_)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsub_le (by norm_num : (0 : ℝ) ≤ 2)) (by positivity)
  have hlt : Real.sqrt (2 * δ * (pathEnergy x).toReal) < ε := by
    have hsqrt : Real.sqrt (2 * δ * (pathEnergy x).toReal) = C * (ε / (C + 1)) := by
      have hC2 : C ^ 2 = 2 * (pathEnergy x).toReal := by
        dsimp [C]
        rw [Real.sq_sqrt (by positivity)]
      have harg : 2 * δ * (pathEnergy x).toReal = (C * (ε / (C + 1))) ^ 2 := by
        dsimp [δ]
        calc 2 * (ε / (C + 1)) ^ 2 * (pathEnergy x).toReal
            = (2 * (pathEnergy x).toReal) * (ε / (C + 1)) ^ 2 := by ring
          _ = C ^ 2 * (ε / (C + 1)) ^ 2 := by rw [hC2]
          _ = (C * (ε / (C + 1))) ^ 2 := by ring
      rw [harg, Real.sqrt_sq (by positivity)]
    rw [hsqrt]
    have hC1 : 0 < C + 1 := by linarith
    calc C * (ε / (C + 1)) = ε * (C / (C + 1)) := by ring
      _ < ε * 1 := by
        refine mul_lt_mul_of_pos_left ?_ hε
        rw [div_lt_one hC1]
        linarith
      _ = ε := mul_one ε
  calc dist (x t) (x t0) = ‖x t - x t0‖ := dist_eq_norm _ _
    _ ≤ Real.sqrt (2 * δ * (pathEnergy x).toReal) := hbound
    _ < ε := hlt

private lemma dist_apply_le_sqrt_mul_dist_of_pathEnergy_le
    {x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))} {r : ℝ≥0} (hx : pathEnergy x ≤ r) (s t : ℝ≥0) :
    dist (x s) (x t) ≤ Real.sqrt (2 * (r : ℝ) * dist s t) := by
  have hx_fin : pathEnergy (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) < ∞ :=
    lt_of_le_of_lt hx ENNReal.coe_lt_top
  have hE_le : (pathEnergy (x : ℝ≥0 → EuclideanSpace ℝ (Fin d))).toReal ≤ (r : ℝ) :=
    ENNReal.toReal_mono ENNReal.coe_ne_top hx
  rw [dist_eq_norm, NNReal.dist_eq]
  rcases le_total s t with hle | hle
  · have hleR : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hle
    have hdist : |(s : ℝ) - (t : ℝ)| = ((t - s : ℝ≥0) : ℝ) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hleR), NNReal.coe_sub hle]
      ring
    rw [hdist, norm_sub_rev]
    refine (norm_sub_le_sqrt_mul_pathEnergy hx_fin hle).trans (Real.sqrt_le_sqrt ?_)
    nlinarith [hE_le, NNReal.coe_nonneg (t - s)]
  · have hleR : (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast hle
    have hdist : |(s : ℝ) - (t : ℝ)| = ((s - t : ℝ≥0) : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hleR), NNReal.coe_sub hle]
    rw [hdist]
    refine (norm_sub_le_sqrt_mul_pathEnergy hx_fin hle).trans (Real.sqrt_le_sqrt ?_)
    nlinarith [hE_le, NNReal.coe_nonneg (s - t)]

private lemma equicontinuous_setOf_pathEnergy_le (r : ℝ≥0) :
    Equicontinuous ((↑) : {x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | pathEnergy x ≤ r} →
      ℝ≥0 → EuclideanSpace ℝ (Fin d)) := by
  have hunif : UniformEquicontinuous
      ((↑) : {x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | pathEnergy x ≤ r} →
        ℝ≥0 → EuclideanSpace ℝ (Fin d)) := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    let δ : ℝ := ε ^ 2 / (2 * (r : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    refine ⟨δ, hδ, ?_⟩
    intro s t hst x
    have hx : pathEnergy (x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) ≤ r := x.2
    calc dist ((x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) s)
          ((x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))) t)
        ≤ Real.sqrt (2 * (r : ℝ) * dist s t) :=
          dist_apply_le_sqrt_mul_dist_of_pathEnergy_le hx s t
      _ < ε := by
        rw [Real.sqrt_lt' hε]
        have h1 : 2 * (r : ℝ) * dist s t ≤ 2 * (r : ℝ) * δ :=
          mul_le_mul_of_nonneg_left (le_of_lt hst) (by positivity)
        have h2 : 2 * (r : ℝ) * δ < ε ^ 2 := by
          have hpos : 0 < 2 * (r : ℝ) + 1 := by positivity
          have hlt1 : 2 * (r : ℝ) / (2 * (r : ℝ) + 1) < 1 := by
            rw [div_lt_one hpos]
            linarith
          dsimp [δ]
          calc 2 * (r : ℝ) * (ε ^ 2 / (2 * (r : ℝ) + 1))
              = (2 * (r : ℝ) / (2 * (r : ℝ) + 1)) * ε ^ 2 := by field_simp
            _ < 1 * ε ^ 2 := mul_lt_mul_of_pos_right hlt1 (by positivity)
            _ = ε ^ 2 := one_mul _
        exact lt_of_le_of_lt h1 h2
  exact hunif.equicontinuous

/-- Step for [kallenberg2021], Lemma 24.7: the energy levels `{x | pathEnergy x ≤ r}` are compact in
`C(ℝ≥0, ℝ^d)`, the space of paths on the half-line. -/
theorem isCompact_setOf_pathEnergy_le_halfLine (r : ℝ≥0) :
    IsCompact {x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | pathEnergy x ≤ r} := by
  let S : Set C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := {x | pathEnergy x ≤ r}
  refine ArzelaAscoli.isCompact_of_equicontinuous S ?_ ?_
  · have hball : IsCompact (WeakDual.toStrongDual ⁻¹' Metric.closedBall
        (0 : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal))
        (Real.sqrt (2 * (r : ℝ)))) :=
      WeakDual.isCompact_closedBall 0 (Real.sqrt (2 * (r : ℝ)))
    have himg : IsCompact (weakPathMap d '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall
        (0 : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal))
        (Real.sqrt (2 * (r : ℝ))))) :=
      hball.image (continuous_weakPathMap d)
    have heq : weakPathMap d '' (WeakDual.toStrongDual ⁻¹' Metric.closedBall
        (0 : StrongDual ℝ (Lp (EuclideanSpace ℝ (Fin d)) 2 lebesgueNNReal))
        (Real.sqrt (2 * (r : ℝ)))) =
        {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) |
          ∃ f, IsCameronMartinDensity f x ∧ ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal ≤ 2 * r} :=
      subset_antisymm (image_weakPathMap_ball_subset r) (subset_image_weakPathMap_ball r)
    have himage_eq : ContinuousMap.toFun '' S =
        {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) |
          ∃ f, IsCameronMartinDensity f x ∧ ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal ≤ 2 * r} := by
      apply subset_antisymm
      · rintro y ⟨x, hx, rfl⟩
        have hx' : (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) ∈
            {z : ℝ≥0 → EuclideanSpace ℝ (Fin d) | pathEnergy z ≤ r} := hx
        rwa [setOf_pathEnergy_le_eq r] at hx'
      · rintro y ⟨f, hf, hfin⟩
        have hfin_lt : ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal < ∞ :=
          lt_of_le_of_lt hfin (ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top)
        have hcont : Continuous y := continuous_of_isCameronMartinDensity hf hfin_lt
        let yC : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) := ⟨y, hcont⟩
        have hyE : pathEnergy y ≤ r := by
          have hy' : y ∈ {z : ℝ≥0 → EuclideanSpace ℝ (Fin d) |
              ∃ f, IsCameronMartinDensity f z ∧ ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal ≤ 2 * r} :=
            ⟨f, hf, hfin⟩
          rwa [← setOf_pathEnergy_le_eq r] at hy'
        exact ⟨yC, hyE, rfl⟩
    rw [himage_eq, ← heq]
    exact himg
  · exact equicontinuous_setOf_pathEnergy_le r

private lemma isCompact_setOf_pathEnergy_iicExtend_le (T r : ℝ≥0) :
    IsCompact {x : C(Set.Iic T, EuclideanSpace ℝ (Fin d)) |
      pathEnergy (Set.IicExtend x) ≤ r} := by
  let restrictMap : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) →
      C(Set.Iic T, EuclideanSpace ℝ (Fin d)) :=
    fun x => x.restrict (Set.Iic T)
  have hrestrict : Continuous restrictMap :=
    ContinuousMap.continuous_restrict (Set.Iic T)
  have himage : restrictMap '' {x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | pathEnergy x ≤ r} =
      {x : C(Set.Iic T, EuclideanSpace ℝ (Fin d)) | pathEnergy (Set.IicExtend x) ≤ r} := by
    apply subset_antisymm
    · rintro y ⟨x, hx, rfl⟩
      change pathEnergy (Set.IicExtend (restrictMap x : Set.Iic T → EuclideanSpace ℝ (Fin d))) ≤ r
      have hExt : (Set.IicExtend (restrictMap x : Set.Iic T → EuclideanSpace ℝ (Fin d))) =
          fun t => x (min T t) := by
        funext t
        rw [Set.IicExtend_apply]
        rfl
      have hstop : (fun t : ℝ≥0 => x (min T t)) = fun t => x (min t T) := by
        funext t
        rw [min_comm]
      rw [hExt, hstop]
      exact (pathEnergy_stop_le (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) T).trans hx
    · rintro y hy
      have hproj : Continuous fun s : ℝ≥0 => (⟨min T s, min_le_left T s⟩ : Set.Iic T) :=
        Continuous.subtype_mk (f := fun s : ℝ≥0 => min T s) (by fun_prop) (fun _ => min_le_left T _)
      have hcont : Continuous (Set.IicExtend (y : Set.Iic T → EuclideanSpace ℝ (Fin d))) := by
        have h := y.continuous.comp hproj
        change Continuous (fun s : ℝ≥0 => y ⟨min T s, min_le_left T s⟩)
        exact h
      let x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
        ⟨Set.IicExtend y, hcont⟩
      refine ⟨x, hy, ?_⟩
      apply ContinuousMap.ext
      intro t
      change Set.IicExtend (y : Set.Iic T → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) = y t
      rw [Set.IicExtend_apply]
      have harg : (⟨min T (t : ℝ≥0), min_le_left T t⟩ : Set.Iic T) = t := by
        ext
        exact min_eq_right t.2
      rw [harg]
  rw [← himage]
  exact (isCompact_setOf_pathEnergy_le_halfLine r).image hrestrict

/-- Used for [kallenberg2021], Theorems 24.14 and 24.18: the energy is a good rate on `C(ℝ≥0, ℝ^d)`.
-/
theorem isGoodRateFunction_pathEnergy {d : ℕ} :
    IsGoodRateFunction (fun x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) => pathEnergy x) :=
  fun r => isCompact_setOf_pathEnergy_le_halfLine r

/-- Used for [kallenberg2021], Theorem 24.6: the energy is a good rate on `C([0, T], ℝ^d)`. -/
theorem isGoodRateFunction_pathEnergy_iicExtend {d : ℕ} {T : ℝ≥0} :
    IsGoodRateFunction (fun x : C(Set.Iic T, EuclideanSpace ℝ (Fin d)) =>
      pathEnergy (Set.IicExtend x)) :=
  fun r => isCompact_setOf_pathEnergy_iicExtend_le T r

private theorem strassenSet_eq_setOf_pathEnergy_le {d : ℕ} :
    strassenSet d =
      {x : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) | pathEnergy x ≤ (1 / 2 : ℝ≥0)} := by
  ext x
  simp only [strassenSet, Set.mem_ofPred_eq]
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ≥0∞) * 2 = 1 := by norm_cast; norm_num
  constructor
  · rintro ⟨f, hf, hfint⟩
    rw [pathEnergy_eq_of_isCameronMartinDensity hf]
    refine ENNReal.div_le_of_le_mul ?_
    calc (∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal)
        ≤ 1 := hfint
      _ = ((1 / 2 : ℝ≥0) : ℝ≥0∞) * 2 := hhalf.symm
  · intro hx
    have hfin : pathEnergy (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) < ∞ :=
      lt_of_le_of_lt hx ENNReal.coe_lt_top
    obtain ⟨f, hf, -⟩ := (pathEnergy_lt_top_iff (x : ℝ≥0 → EuclideanSpace ℝ (Fin d))).mp hfin
    refine ⟨f, hf, ?_⟩
    rw [pathEnergy_eq_of_isCameronMartinDensity hf] at hx
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))] at hx
    rwa [hhalf] at hx

/-- Used for [kallenberg2021], Theorem 24.18: the Strassen set is compact in `C(ℝ≥0, ℝ^d)`. -/
theorem isCompact_strassenSet {d : ℕ} : IsCompact (strassenSet d) := by
  rw [strassenSet_eq_setOf_pathEnergy_le]
  exact isCompact_setOf_pathEnergy_le_halfLine (1 / 2)

/-- The Strassen set is not empty: it contains the zero path. -/
theorem strassenSet_nonempty {d : ℕ} : (strassenSet d).Nonempty := by
  refine ⟨0, ?_⟩
  rw [strassenSet_eq_setOf_pathEnergy_le]
  change pathEnergy (0 : ℝ≥0 → EuclideanSpace ℝ (Fin d)) ≤ (1 / 2 : ℝ≥0)
  rw [pathEnergy_zero]
  exact zero_le

/-- [kallenberg2021], Lemma 24.7: the energy level sets on `C([0, T], ℝ^d)` are the Cameron–Martin
balls of radius `√(2 r)` and are compact. -/
theorem isCompact_setOf_pathEnergy_le {d : ℕ} (T r : ℝ≥0) :
    {x : C(Set.Iic T, EuclideanSpace ℝ (Fin d)) | pathEnergy (Set.IicExtend x) ≤ r} =
        {x : C(Set.Iic T, EuclideanSpace ℝ (Fin d)) |
          ∃ f, IsCameronMartinDensity f (Set.IicExtend x) ∧ ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal ≤ 2 * r} ∧
      IsCompact {x : C(Set.Iic T, EuclideanSpace ℝ (Fin d)) | pathEnergy (Set.IicExtend x) ≤ r} :=
  ⟨setOf_pathEnergy_iicExtend_le_eq T r, isCompact_setOf_pathEnergy_iicExtend_le T r⟩

end Kallenberg.Internal.LargeDeviations
