/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.TensorDerivatives
public import Kallenberg.Internal.WienerChaos.ProcessVersions
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Auxiliary results: Uniform boundedness from restricted weak convergence

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.CylinderCalculus`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

/-- Check of `TendstoWeaklyInGaussianLp`: the zero sequence converges weakly to zero. -/
theorem tendstoWeaklyInGaussianLp_zero {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ζ : H → Ω → ℝ) (P : Measure Ω) (p : ℝ≥0∞) (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    TendstoWeaklyInGaussianLp ζ P p (fun _ ↦ (0 : Ω → H)) (0 : Ω → H) := by
  refine ⟨hp, hp_top, fun _ ↦ memGaussianLp_zero ζ p P, memGaussianLp_zero ζ p P, ?_⟩
  intro q hpq V hV
  simp

private noncomputable def normingVector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (s : ℝ) (x : H) : H :=
  ‖x‖ ^ (s - 2) • x

private lemma norm_normingVector_rpow {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {s t : ℝ} (hs : 1 < s) (hst : Real.HolderConjugate s t) (x : H) :
    ‖normingVector s x‖ ^ t = ‖x‖ ^ s := by
  by_cases hx : x = 0
  · simp [normingVector, hx, Real.zero_rpow (zero_lt_one.trans hs).ne',
      Real.zero_rpow hst.symm.pos.ne']
  · have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hpow : ‖x‖ ^ (s - 2) * ‖x‖ = ‖x‖ ^ (s - 1) := by
      rw [← Real.rpow_add_one hxnorm (s - 2)]
      congr 1
      ring
    rw [normingVector, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), hpow,
      ← Real.rpow_mul (norm_nonneg x), hst.sub_one_mul_conj]

private lemma inner_normingVector {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {s : ℝ} (hs : 1 < s) (x : H) :
    inner ℝ x (normingVector s x) = ‖x‖ ^ s := by
  by_cases hx : x = 0
  · simp [normingVector, hx, Real.zero_rpow (zero_lt_one.trans hs).ne']
  · have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    rw [normingVector, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_add (norm_pos_iff.mpr hx)]
    congr 1
    ring

private lemma aestronglyMeasurable_normingVector {Ω H : Type*} {m m₀ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω} {s : ℝ} {X : Ω → H}
    (hX : AEStronglyMeasurable[m] X P) :
    AEStronglyMeasurable[m] (fun ω ↦ normingVector s (X ω)) P := by
  refine ⟨fun ω ↦ normingVector s (hX.mk X ω), ?_, ?_⟩
  · borelize H
    exact (hX.stronglyMeasurable_mk.norm.measurable.pow_const
      (s - 2)).stronglyMeasurable.smul hX.stronglyMeasurable_mk
  · filter_upwards [hX.ae_eq_mk] with ω hω
    simp only [hω]

private lemma memGaussianLp_normingVector {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ} {P : Measure Ω}
    {p q : ℝ≥0∞} {s t : ℝ} {X : Ω → H} (hs : 1 < s) (hst : Real.HolderConjugate s t)
    (hps : p.toReal = s) (hqt : q.toReal = t) (hp₀ : p ≠ 0) (hp_top : p ≠ ∞)
    (hq₀ : q ≠ 0) (hq_top : q ≠ ∞) (hX : MemGaussianLp ζ X p P) :
    MemGaussianLp ζ (fun ω ↦ normingVector s (X ω)) q P := by
  refine ⟨?_, aestronglyMeasurable_normingVector (m := processMeasurableSpace ζ) (s := s) (X := X) (P := P) hX.2⟩
  apply (integrable_norm_rpow_iff (aestronglyMeasurable_normingVector (s := s) (X := X)
    hX.1.aestronglyMeasurable) hq₀ hq_top).mp
  simpa only [hqt, hps, norm_normingVector_rpow hs hst] using
    hX.1.integrable_norm_rpow hp₀ hp_top

private lemma lpNorm_normingVector {Ω H : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω}
    {p q : ℝ≥0∞} {s t : ℝ} {X : Ω → H} (hs : 1 < s) (hst : Real.HolderConjugate s t)
    (hps : p.toReal = s) (hqt : q.toReal = t) (hp₀ : p ≠ 0) (hp_top : p ≠ ∞)
    (hq₀ : q ≠ 0) (hq_top : q ≠ ∞) (hX : MemLp X p P) :
    lpNorm (fun ω ↦ normingVector s (X ω)) q P = lpNorm X p P ^ (s - 1) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal hq₀ hq_top
      (aestronglyMeasurable_normingVector (s := s) (X := X) hX.aestronglyMeasurable),
    lpNorm_eq_integral_norm_rpow_toReal hp₀ hp_top hX.aestronglyMeasurable]
  simp only [hqt, hps, norm_normingVector_rpow hs hst]
  have hA : 0 ≤ ∫ ω, ‖X ω‖ ^ s ∂P :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_mul hA]
  congr 1
  rw [hst.conjugate_eq]
  field_simp [(zero_lt_one.trans hs).ne', hst.sub_one_ne_zero]

/-- Uniform boundedness of a weakly convergent sequence in the generated Gaussian `Lᵖ` space.
This is the necessity direction of [kallenberg2021], Theorem 21.6. -/
theorem NormingTests.bounded {Ω : Type*} {H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {ζ : H → Ω → ℝ}
    {P : Measure Ω} (hm : ∀ h, Measurable (ζ h)) {p : ℝ≥0∞}
    (hp : 1 < p) {U : ℕ → Ω → H} {V : Ω → H} (hw : TendstoWeaklyInGaussianLp ζ P p U V) :
    (⨆ n, eLpNorm (U n) p P) < ∞ := by
  let s := p.toReal
  let t := Real.conjExponent s
  let q := ENNReal.ofReal t
  have hp_top : p ≠ ∞ := hw.2.1
  have hs : 1 < s := by
    simpa only [s, ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have hst : Real.HolderConjugate s t := Real.HolderConjugate.conjExponent hs
  have hps : p.toReal = s := rfl
  have hqt : q.toReal = t := by simp [q, hst.symm.nonneg]
  have hpq : p.HolderConjugate q := by
    change p.HolderConjugate (ENNReal.ofReal t)
    rw [← ENNReal.ofReal_toReal hp_top]
    exact hst.ennrealOfReal
  let : ENNReal.HolderConjugate p q := hpq
  let : Fact (1 ≤ p) := ⟨hp.le⟩
  let : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let : Fact (processMeasurableSpace ζ ≤ (inferInstance : MeasurableSpace Ω)) :=
    ⟨processMeasurableSpace_le hm⟩
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hq₀ : q ≠ 0 := ENNReal.HolderConjugate.ne_zero q p
  have hq_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  let T : ℕ → GaussianLp ζ H q P →L[ℝ] ℝ := fun n ↦
    (((innerSL ℝ).lpPairing P p q) ((hw.2.2.1 n).1.toLp (U n))).comp
      (GaussianLp ζ H q P).subtypeL
  have hpoint (w : GaussianLp ζ H q P) : ∃ C, ∀ n, ‖T n w‖ ≤ C := by
    have hwmeas : AEStronglyMeasurable[processMeasurableSpace ζ] (w : Ω → H) P :=
      mem_lpMeas_iff_aestronglyMeasurable.mp w.property
    have hwmem : MemGaussianLp ζ (w : Ω → H) q P :=
      ⟨Lp.memLp (w : Lp H q P), hwmeas⟩
    have hTw (n : ℕ) : T n w = ∫ ω, inner ℝ (U n ω) ((w : Ω → H) ω) ∂P := by
      change (innerSL ℝ).lpPairing P p q ((hw.2.2.1 n).1.toLp (U n)) (w : Lp H q P) = _
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      apply integral_congr_ae
      filter_upwards [(hw.2.2.1 n).1.coeFn_toLp] with ω hω
      rw [hω]
      exact innerSL_apply_apply ℝ _ _
    have ht := hw.2.2.2.2 q hpq (w : Ω → H) hwmem
    simp_rw [← hTw] at ht
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ ht).exists_norm_le
    exact ⟨C, fun n ↦ hC _ ⟨n, rfl⟩⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := T) hpoint
  have hbound (n : ℕ) : lpNorm (U n) p P ≤ C := by
    let W : Ω → H := fun ω ↦ normingVector s (U n ω)
    have hWmem : MemGaussianLp ζ W q P :=
      memGaussianLp_normingVector hs hst hps hqt hp₀ hp_top hq₀ hq_top (hw.2.2.1 n)
    let w : GaussianLp ζ H q P :=
      ⟨hWmem.1.toLp W, (Kallenberg.Internal.WienerChaos.memGaussianLp_iff_toLp_mem hWmem.1).mp hWmem⟩
    have hTw : T n w = ∫ ω, inner ℝ (U n ω) (W ω) ∂P := by
      change (innerSL ℝ).lpPairing P p q ((hw.2.2.1 n).1.toLp (U n)) (hWmem.1.toLp W) = _
      rw [ContinuousLinearMap.lpPairing_eq_integral]
      apply integral_congr_ae
      filter_upwards [(hw.2.2.1 n).1.coeFn_toLp, hWmem.1.coeFn_toLp] with ω hUω hWω
      rw [hUω, hWω]
      exact innerSL_apply_apply ℝ _ _
    have hWnorm : ‖w‖ = lpNorm (U n) p P ^ (s - 1) := by
      change ‖hWmem.1.toLp W‖ = _
      rw [Lp.norm_toLp]
      exact lpNorm_normingVector hs hst hps hqt hp₀ hp_top hq₀ hq_top (hw.2.2.1 n).1
    have hA_nonneg : 0 ≤ ∫ ω, ‖U n ω‖ ^ s ∂P :=
      integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hUs : lpNorm (U n) p P ^ s = ∫ ω, ‖U n ω‖ ^ s ∂P := by
      rw [lpNorm_eq_integral_norm_rpow_toReal hp₀ hp_top (hw.2.2.1 n).1.aestronglyMeasurable]
      simp only [hps]
      exact Real.rpow_inv_rpow hA_nonneg (zero_lt_one.trans hs).ne'
    have hPair : (∫ ω, inner ℝ (U n ω) (W ω) ∂P) = ∫ ω, ‖U n ω‖ ^ s ∂P := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω ↦ inner_normingVector hs (U n ω)
    have hIntegralNorm : ‖∫ ω, inner ℝ (U n ω) (W ω) ∂P‖ = lpNorm (U n) p P ^ s := by
      rw [hPair, Real.norm_eq_abs, abs_of_nonneg hA_nonneg, ← hUs]
    have hop := (T n).le_of_opNorm_le (hC n) w
    rw [hTw, hWnorm] at hop
    have hpow_bound : lpNorm (U n) p P ^ s ≤ C * lpNorm (U n) p P ^ (s - 1) := by
      rw [← hIntegralNorm]
      exact hop
    by_cases hzero : lpNorm (U n) p P = 0
    · rw [hzero]
      exact (norm_nonneg (T n)).trans (hC n)
    · have hpos : 0 < lpNorm (U n) p P := lt_of_le_of_ne lpNorm_nonneg (Ne.symm hzero)
      have hfactor : lpNorm (U n) p P ^ s =
          lpNorm (U n) p P ^ (s - 1) * lpNorm (U n) p P := by
        simpa only [sub_add_cancel] using Real.rpow_add_one hzero (s - 1)
      rw [hfactor, mul_comm C (lpNorm (U n) p P ^ (s - 1))] at hpow_bound
      exact (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hpos (s - 1))).mp hpow_bound
  refine (iSup_le fun n ↦ ?_).trans_lt (ENNReal.ofReal_lt_top (r := C))
  rw [← ofReal_lpNorm (hw.2.2.1 n).1]
  exact ENNReal.ofReal_le_ofReal (hbound n)

end
end Kallenberg.Internal.MalliavinCalculus
