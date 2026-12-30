/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Kallenberg.Internal.Semimartingales.JumpSums
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.Semimartingales.PathJumpSum

/-! # Paths with jumps: left limits, continuous part, Stieltjes integral, sums of increments

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableProcesses`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

/-- [kallenberg2021], after Theorem 20.4: checks of `leftLimProcess`: for a cadlag path, the process
of left limits is the left-limit process, `X_{0-} = X_0`, and `X = X_- + ΔX`. -/
theorem tendsto_leftLimProcess_and_eq_add_pathJump {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hX : IsCadlag fun t ↦ X t ω) :
    (∀ t, Tendsto (fun s ↦ X s ω) (𝓝[<] t) (𝓝 (leftLimProcess X t ω))) ∧ leftLimProcess X 0 ω = X 0 ω ∧
      ∀ t, X t ω = leftLimProcess X t ω + pathJump (fun s ↦ X s ω) t := by
  refine ⟨fun t ↦ hX.tendsto_nhdsLT_leftLim t, ?_, ?_⟩
  · apply leftLim_eq_of_isBot
    intro b
    exact bot_le
  · intro t
    unfold leftLimProcess pathJump
    ring

/-! ### Elementary left-limit helpers -/

private lemma monotone_pos_neg_of_locallyBoundedVariation {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) :
    Monotone (fun r ↦ (pathVariation x r + (x r - x 0)) / 2) ∧
      IsRightContinuous (fun r ↦ (pathVariation x r + (x r - x 0)) / 2) ∧
      Monotone (fun r ↦ (pathVariation x r - (x r - x 0)) / 2) ∧
      IsRightContinuous (fun r ↦ (pathVariation x r - (x r - x 0)) / 2) := by
  have hv_mono := Kallenberg.Internal.StochasticCalculus.monotone_pathVariation hx
  have hv_rc := Kallenberg.Internal.StochasticCalculus.isRightContinuous_pathVariation hx hrc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s t hst
    have h := (abs_le.1 (Kallenberg.Internal.StochasticCalculus.abs_sub_le_pathVariation_sub hx hst)).1
    dsimp only
    linarith
  · exact hv_rc.continuous_comp₂ hrc (φ := fun a b ↦ (a + (b - x 0)) / 2) (by fun_prop)
  · intro s t hst
    have h := (abs_le.1 (Kallenberg.Internal.StochasticCalculus.abs_sub_le_pathVariation_sub hx hst)).2
    dsimp only
    linarith
  · exact hv_rc.continuous_comp₂ hrc (φ := fun a b ↦ (a - (b - x 0)) / 2) (by fun_prop)

/-- Step for [kallenberg2021], Theorem 20.7: for a right-continuous path of locally bounded
variation, the jumps on `[0, t]` are absolutely summable. -/
theorem summable_abs_pathJump {x : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ)
    (hrc : IsRightContinuous x) (t : ℝ≥0) :
    Summable fun s : Set.Iic t ↦ |pathJump x (s : ℝ≥0)| := by
  set p : ℝ≥0 → ℝ := fun r ↦ (pathVariation x r + (x r - x 0)) / 2
  set q : ℝ≥0 → ℝ := fun r ↦ (pathVariation x r - (x r - x 0)) / 2
  obtain ⟨hp_mono, hp_rc, hq_mono, hq_rc⟩ := monotone_pos_neg_of_locallyBoundedVariation hx hrc
  have hx_eq : ∀ r, x r = x 0 + p r - q r := by
    intro r
    simp only [p, q]
    ring
  have hpj_nonneg (s : ℝ≥0) : 0 ≤ pathJump p s := pathJump_nonneg_of_monotone hp_mono s
  have hqj_nonneg (s : ℝ≥0) : 0 ≤ pathJump q s := pathJump_nonneg_of_monotone hq_mono s
  have hbound (s : Set.Iic t) : |pathJump x (s : ℝ≥0)| ≤ pathJump p (s : ℝ≥0) + pathJump q (s : ℝ≥0) := by
    rw [pathJump_sub_eq_of_monotone hx_eq hp_mono hq_mono (s : ℝ≥0)]
    have hp := hpj_nonneg (s : ℝ≥0)
    have hq := hqj_nonneg (s : ℝ≥0)
    rw [abs_le]
    constructor <;> linarith
  have hsum_pq : Summable fun s : Set.Iic t ↦ pathJump p (s : ℝ≥0) + pathJump q (s : ℝ≥0) :=
    (summable_pathJump_of_monotone hp_mono hp_rc t).add (summable_pathJump_of_monotone hq_mono hq_rc t)
  exact Summable.of_nonneg_of_le (fun s ↦ abs_nonneg _) hbound hsum_pq

/-! ### Integrals against an increasing path -/

private lemma integral_eq_add_tsum_of_monotone {a v : ℝ≥0 → ℝ} (ha : Monotone a)
    (hrc : IsRightContinuous a) {t : ℝ≥0}
    (hv : IntegrableOn v (Set.Ioc 0 t) (pathMeasure a)) :
    (∫ s in Set.Ioc 0 t, v s ∂pathMeasure a) =
      (∫ s in Set.Ioc 0 t, v s ∂pathMeasure (fun r => a r - pathJumpSum a r)) +
        ∑' s : Set.Iic t, v s * pathJump a (s : ℝ≥0) := by
  classical
  let μsub : Measure ℝ≥0 := pathMeasure (fun r => a r - pathJumpSum a r)
  let μatom : Measure ℝ≥0 := Measure.sum (fun s : ℝ≥0 => pathMeasure a {s} • Measure.dirac s)
  have hdecomp : pathMeasure a = μsub + μatom := pathMeasure_eq_sub_add_atoms ha hrc
  have hle_sub : μsub ≤ pathMeasure a := by
    rw [hdecomp]
    exact Measure.le_add_right le_rfl
  have hle_atom : μatom ≤ pathMeasure a := by
    rw [hdecomp]
    exact Measure.le_add_left le_rfl
  have hv_sub : IntegrableOn v (Set.Ioc 0 t) μsub := hv.mono_measure hle_sub
  have hv_atom : IntegrableOn v (Set.Ioc 0 t) μatom := hv.mono_measure hle_atom
  have hsplit : (∫ s in Set.Ioc 0 t, v s ∂pathMeasure a) =
      (∫ s in Set.Ioc 0 t, v s ∂μsub) + (∫ s in Set.Ioc 0 t, v s ∂μatom) := by
    have h1 : (pathMeasure a).restrict (Set.Ioc 0 t) =
        μsub.restrict (Set.Ioc 0 t) + μatom.restrict (Set.Ioc 0 t) := by
      rw [hdecomp, Measure.restrict_add]
    have hint := integral_add_measure (f := v) hv_sub hv_atom
    rw [h1]
    exact hint
  have hterm : ∀ s : ℝ≥0,
      (∫ x, v x ∂((pathMeasure a {s} • Measure.dirac s).restrict (Set.Ioc 0 t))) =
        (Set.Ioc 0 t).indicator (fun r : ℝ≥0 => v r * pathJump a r) s := by
    intro s
    rw [Measure.restrict_smul, MeasureTheory.restrict_dirac]
    by_cases hs : s ∈ Set.Ioc 0 t
    · rw [ite_eq_left hs, integral_smul_measure, integral_dirac]
      have htoReal : (pathMeasure a {s}).toReal = pathJump a s := by
        rw [(Kallenberg.Internal.Compensator.pathMeasure_spec ha hrc).2.1 s,
          ENNReal.toReal_ofReal (pathJump_nonneg_of_monotone ha s)]
      rw [htoReal, smul_eq_mul, Set.indicator_of_mem hs, mul_comm]
    · rw [ite_eq_right hs]
      simp [Set.indicator_of_notMem hs]
  have hsum_eq : (∫ s in Set.Ioc 0 t, v s ∂μatom) =
      ∑' s : ℝ≥0, (Set.Ioc 0 t).indicator (fun r : ℝ≥0 => v r * pathJump a r) s := by
    have hv_atom' : Integrable v (Measure.sum (fun s : ℝ≥0 =>
        (pathMeasure a {s} • Measure.dirac s).restrict (Set.Ioc 0 t))) := by
      rw [← Measure.restrict_sum _ measurableSet_Ioc]
      exact hv_atom
    have hrewrite : (∫ s in Set.Ioc 0 t, v s ∂μatom) =
        ∫ s, v s ∂Measure.sum (fun r : ℝ≥0 =>
          (pathMeasure a {r} • Measure.dirac r).restrict (Set.Ioc 0 t)) := by
      simp only [μatom]
      rw [Measure.restrict_sum _ measurableSet_Ioc]
    rw [hrewrite, integral_sum_measure (f := v) hv_atom']
    exact tsum_congr hterm
  have hind_eq : (Set.Ioc 0 t).indicator (fun r : ℝ≥0 => v r * pathJump a r) =
      (Set.Iic t).indicator (fun r : ℝ≥0 => v r * pathJump a r) := by
    funext r
    by_cases hr0 : r = 0
    · subst hr0
      simp [Kallenberg.Internal.Compensator.pathJump_zero]
    · have hpos : 0 < r := pos_iff_ne_zero.2 hr0
      by_cases hrt : r ≤ t
      · have hmem_ioc : r ∈ Set.Ioc 0 t := ⟨hpos, hrt⟩
        have hmem_iic : r ∈ Set.Iic t := hrt
        simp [Set.indicator_of_mem hmem_ioc, Set.indicator_of_mem hmem_iic]
      · have hmem_iic : r ∉ Set.Iic t := hrt
        have hmem_ioc : r ∉ Set.Ioc 0 t := fun h => hrt h.2
        simp [Set.indicator_of_notMem hmem_ioc, Set.indicator_of_notMem hmem_iic]
  have htsum_eq : (∑' s : Set.Ioc 0 t, v s * pathJump a (s : ℝ≥0)) =
      ∑' s : Set.Iic t, v s * pathJump a (s : ℝ≥0) := by
    calc
      ∑' s : Set.Ioc 0 t, v s * pathJump a (s : ℝ≥0)
          = ∑' s : ℝ≥0, (Set.Ioc 0 t).indicator (fun r : ℝ≥0 => v r * pathJump a r) s :=
              (tsum_subtype (Set.Ioc 0 t) (fun r : ℝ≥0 => v r * pathJump a r))
      _ = ∑' s : ℝ≥0, (Set.Iic t).indicator (fun r : ℝ≥0 => v r * pathJump a r) s := by
              rw [hind_eq]
      _ = ∑' s : Set.Iic t, v s * pathJump a (s : ℝ≥0) :=
              (tsum_subtype (Set.Iic t) (fun r : ℝ≥0 => v r * pathJump a r)).symm
  rw [hsplit, hsum_eq]
  simp only [μsub]
  rw [← tsum_subtype (Set.Ioc 0 t) (fun r : ℝ≥0 => v r * pathJump a r), htsum_eq]

private lemma summable_mul_pathJump_of_monotone {a v : ℝ≥0 → ℝ} (ha : Monotone a)
    (hrc : IsRightContinuous a) {t : ℝ≥0}
    (hv : IntegrableOn v (Set.Ioc 0 t) (pathMeasure a)) :
    Summable fun s : Set.Iic t => v s * pathJump a (s : ℝ≥0) := by
  classical
  have hle_atom : Measure.sum (fun s : ℝ≥0 => pathMeasure a {s} • Measure.dirac s) ≤
      pathMeasure a := by
    calc Measure.sum (fun s : ℝ≥0 => pathMeasure a {s} • Measure.dirac s)
        ≤ pathMeasure (fun r => a r - pathJumpSum a r) +
            Measure.sum (fun s : ℝ≥0 => pathMeasure a {s} • Measure.dirac s) :=
          Measure.le_add_left le_rfl
      _ = pathMeasure a := (pathMeasure_eq_sub_add_atoms ha hrc).symm
  have hv_atom : IntegrableOn v (Set.Ioc 0 t)
      (Measure.sum (fun s : ℝ≥0 => pathMeasure a {s} • Measure.dirac s)) :=
    hv.mono_measure hle_atom
  have hv_sum : Integrable v (Measure.sum (fun s : ℝ≥0 =>
      (pathMeasure a {s} • Measure.dirac s).restrict (Set.Ioc 0 t))) := by
    rw [← Measure.restrict_sum _ measurableSet_Ioc]
    exact hv_atom
  have hsumm_int := Integrable.summable_integral (f := v) hv_sum
  have hterm_norm : ∀ s : ℝ≥0,
      (∫ x, ‖v x‖ ∂((pathMeasure a {s} • Measure.dirac s).restrict (Set.Ioc 0 t))) =
        (Set.Ioc 0 t).indicator (fun r : ℝ≥0 => |v r| * pathJump a r) s := by
    intro s
    rw [Measure.restrict_smul, MeasureTheory.restrict_dirac]
    by_cases hs : s ∈ Set.Ioc 0 t
    · rw [ite_eq_left hs, integral_smul_measure, integral_dirac]
      have htoReal : (pathMeasure a {s}).toReal = pathJump a s := by
        rw [(Kallenberg.Internal.Compensator.pathMeasure_spec ha hrc).2.1 s,
          ENNReal.toReal_ofReal (pathJump_nonneg_of_monotone ha s)]
      rw [htoReal, smul_eq_mul, Set.indicator_of_mem hs, Real.norm_eq_abs]
      ring
    · rw [ite_eq_right hs]
      simp [Set.indicator_of_notMem hs]
  have hsumm_Ioc : Summable fun s : ℝ≥0 =>
      (Set.Ioc 0 t).indicator (fun r : ℝ≥0 => |v r| * pathJump a r) s :=
    hsumm_int.congr hterm_norm
  have hind_eq : (Set.Ioc 0 t).indicator (fun r : ℝ≥0 => |v r| * pathJump a r) =
      (Set.Iic t).indicator (fun r : ℝ≥0 => |v r| * pathJump a r) := by
    funext r
    by_cases hr0 : r = 0
    · subst hr0
      simp [Kallenberg.Internal.Compensator.pathJump_zero]
    · have hpos : 0 < r := pos_iff_ne_zero.2 hr0
      by_cases hrt : r ≤ t
      · have h1 : r ∈ Set.Ioc 0 t := ⟨hpos, hrt⟩
        have h2 : r ∈ Set.Iic t := hrt
        simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · have h1 : r ∉ Set.Ioc 0 t := fun h => hrt h.2
        have h2 : r ∉ Set.Iic t := hrt
        simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [hind_eq] at hsumm_Ioc
  have hsumm_sub : Summable fun s : Set.Iic t => |v s| * pathJump a (s : ℝ≥0) :=
    (summable_subtype_iff_indicator (f := fun r : ℝ≥0 => |v r| * pathJump a r)
      (s := Set.Iic t)).mpr hsumm_Ioc
  have hnorm : (fun s : Set.Iic t => ‖v (s : ℝ≥0) * pathJump a (s : ℝ≥0)‖) =
      fun s : Set.Iic t => |v (s : ℝ≥0)| * pathJump a (s : ℝ≥0) := by
    funext s
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pathJump_nonneg_of_monotone ha (s : ℝ≥0))]
  refine Summable.of_norm ?_
  rw [hnorm]
  exact hsumm_sub

/-- [kallenberg2021], before Theorem 20.7: checks of `finiteVariationContinuousPart` for a
right-continuous path of locally bounded variation: absolute summability of the jumps on `[0, t]`,
continuity and local finite variation of `A^c`, `A^c_0 = A_0`, and decomposition of the Stieltjes
integral into the continuous part and the sum over the jumps. -/
theorem continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum {Ω : Type*}
    {A : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hA : LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ)
    (hrc : IsRightContinuous fun t ↦ A t ω) :
    (∀ t : ℝ≥0, Summable fun s : Set.Iic t ↦ |pathJump (fun r ↦ A r ω) (s : ℝ≥0)|) ∧
      (Continuous fun t ↦ finiteVariationContinuousPart A t ω) ∧ finiteVariationContinuousPart A 0 ω = A 0 ω ∧
      LocallyBoundedVariationOn (fun t ↦ finiteVariationContinuousPart A t ω) Set.univ ∧
      ∀ (v : ℝ≥0 → ℝ) (t : ℝ≥0), IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure fun s ↦ A s ω) →
        pathIntegral v (fun s ↦ A s ω) t = pathIntegral v (fun s ↦ finiteVariationContinuousPart A s ω) t +
          ∑' s : Set.Iic t, v s * pathJump (fun r ↦ A r ω) (s : ℝ≥0) := by
  let x : ℝ≥0 → ℝ := fun t => A t ω
  let p : ℝ≥0 → ℝ := fun r => (pathVariation x r + (x r - x 0)) / 2
  let q : ℝ≥0 → ℝ := fun r => (pathVariation x r - (x r - x 0)) / 2
  let pc : ℝ≥0 → ℝ := fun r => p r - pathJumpSum p r
  let qc : ℝ≥0 → ℝ := fun r => q r - pathJumpSum q r
  obtain ⟨hp_mono, hp_rc, hq_mono, hq_rc⟩ := monotone_pos_neg_of_locallyBoundedVariation hA hrc
  have hx_eq : ∀ r, x r = x 0 + p r - q r := by
    intro r
    simp only [p, q]
    ring
  have hpj : ∀ s : ℝ≥0, pathJump x s = pathJump p s - pathJump q s :=
    fun s => pathJump_sub_eq_of_monotone hx_eq hp_mono hq_mono s
  have hpjSum : ∀ t : ℝ≥0, pathJumpSum x t = pathJumpSum p t - pathJumpSum q t := by
    intro t
    have hp_sum := summable_pathJump_of_monotone hp_mono hp_rc t
    have hq_sum := summable_pathJump_of_monotone hq_mono hq_rc t
    rw [pathJumpSum, pathJumpSum, pathJumpSum, ← hp_sum.tsum_sub hq_sum]
    exact tsum_congr fun s => hpj (s : ℝ≥0)
  have hac_eq : ∀ t : ℝ≥0, finiteVariationContinuousPart A t ω = x 0 + pc t - qc t := by
    intro t
    change x t - (∑' s : Set.Iic t, pathJump x (s : ℝ≥0)) = x 0 + pc t - qc t
    rw [show (∑' s : Set.Iic t, pathJump x (s : ℝ≥0)) = pathJumpSum x t from rfl,
      hpjSum, hx_eq t]
    simp only [pc, qc]
    ring
  have hpc_cont : Continuous pc := continuous_sub_pathJumpSum hp_mono hp_rc
  have hqc_cont : Continuous qc := continuous_sub_pathJumpSum hq_mono hq_rc
  have hpc_mono : Monotone pc := monotone_sub_pathJumpSum hp_mono hp_rc
  have hqc_mono : Monotone qc := monotone_sub_pathJumpSum hq_mono hq_rc
  have hcont_fv : Continuous fun t => finiteVariationContinuousPart A t ω := by
    have hfun : (fun t : ℝ≥0 => finiteVariationContinuousPart A t ω) =
        (fun t => x 0 + (pc t - qc t)) := by
      funext t
      rw [hac_eq t]
      ring
    rw [hfun]
    exact continuous_const.add (hpc_cont.sub hqc_cont)
  have hrv_fv : IsRightContinuous fun t => finiteVariationContinuousPart A t ω :=
    hcont_fv.isRightContinuous
  have hp0 : p 0 = 0 := by simp [p, Kallenberg.Internal.StochasticCalculus.pathVariation_zero]
  have hq0 : q 0 = 0 := by simp [q, Kallenberg.Internal.StochasticCalculus.pathVariation_zero]
  have hpc0 : pc 0 = 0 := by simp [pc, hp0, pathJumpSum_zero]
  have hqc0 : qc 0 = 0 := by simp [qc, hq0, pathJumpSum_zero]
  have hFV_aux : LocallyBoundedVariationOn (fun t => x 0 + pc t - qc t) Set.univ := by
    refine Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_of_abs_sub_le
      (x := fun t => x 0 + pc t - qc t) (g := fun t => pc t + qc t) ?_
    intro s t hst
    have hpc_st : pc s ≤ pc t := hpc_mono hst
    have hqc_st : qc s ≤ qc t := hqc_mono hst
    have hdiff : (x 0 + pc t - qc t) - (x 0 + pc s - qc s) = (pc t - pc s) - (qc t - qc s) := by ring
    rw [hdiff, abs_le]
    constructor <;> linarith
  have hFV : LocallyBoundedVariationOn (fun t => finiteVariationContinuousPart A t ω) Set.univ := by
    simpa only [hac_eq, x] using hFV_aux
  refine ⟨fun t => summable_abs_pathJump hA hrc t, hcont_fv, ?_, hFV, ?_⟩
  · simp only [finiteVariationContinuousPart]
    rw [tsum_Iic_zero (f := pathJump fun r => A r ω) (Kallenberg.Internal.Compensator.pathJump_zero _)]
    ring
  · intro v t hv
    have hpq_measure : pathMeasure p + pathMeasure q = pathVariationMeasure x :=
      Kallenberg.Internal.StochasticCalculus.pathMeasure_posPart_add_negPart hA hrc
    have hvp : IntegrableOn v (Set.Ioc 0 t) (pathMeasure p) := by
      refine hv.mono_measure ?_
      rw [← hpq_measure]
      exact Measure.le_add_right le_rfl
    have hvq : IntegrableOn v (Set.Ioc 0 t) (pathMeasure q) := by
      refine hv.mono_measure ?_
      rw [← hpq_measure]
      exact Measure.le_add_left le_rfl
    have hpc_meas_le : pathMeasure pc ≤ pathMeasure p := by
      calc pathMeasure pc
          ≤ pathMeasure pc + Measure.sum (fun s : ℝ≥0 => pathMeasure p {s} • Measure.dirac s) :=
            Measure.le_add_right le_rfl
        _ = pathMeasure p := (pathMeasure_eq_sub_add_atoms hp_mono hp_rc).symm
    have hqc_meas_le : pathMeasure qc ≤ pathMeasure q := by
      calc pathMeasure qc
          ≤ pathMeasure qc + Measure.sum (fun s : ℝ≥0 => pathMeasure q {s} • Measure.dirac s) :=
            Measure.le_add_right le_rfl
        _ = pathMeasure q := (pathMeasure_eq_sub_add_atoms hq_mono hq_rc).symm
    have hvpc : IntegrableOn v (Set.Ioc 0 t) (pathMeasure pc) := hvp.mono_measure hpc_meas_le
    have hvqc : IntegrableOn v (Set.Ioc 0 t) (pathMeasure qc) := hvq.mono_measure hqc_meas_le
    have hsum_p := integral_eq_add_tsum_of_monotone hp_mono hp_rc hvp
    have hsum_q := integral_eq_add_tsum_of_monotone hq_mono hq_rc hvq
    have hsumm_p : Summable fun s : Set.Iic t => v s * pathJump p (s : ℝ≥0) :=
      summable_mul_pathJump_of_monotone hp_mono hp_rc hvp
    have hsumm_q : Summable fun s : Set.Iic t => v s * pathJump q (s : ℝ≥0) :=
      summable_mul_pathJump_of_monotone hq_mono hq_rc hvq
    have htsum_sub : (∑' s : Set.Iic t, v s * pathJump p (s : ℝ≥0)) -
        (∑' s : Set.Iic t, v s * pathJump q (s : ℝ≥0)) =
        ∑' s : Set.Iic t, v s * pathJump x (s : ℝ≥0) := by
      rw [← hsumm_p.tsum_sub hsumm_q]
      exact tsum_congr fun s => by
        rw [hpj (s : ℝ≥0)]
        ring
    have hpath_x : pathIntegral v x t =
        (∫ s in Set.Ioc 0 t, v s ∂pathMeasure p) - (∫ s in Set.Ioc 0 t, v s ∂pathMeasure q) := rfl
    have hsub_eq : ∀ s : ℝ≥0,
        finiteVariationContinuousPart A s ω - finiteVariationContinuousPart A 0 ω = pc s - qc s := by
      intro s
      rw [hac_eq s, hac_eq 0, hpc0, hqc0]
      ring
    have hpath_fv : pathIntegral v (fun s => finiteVariationContinuousPart A s ω) t =
        (∫ s in Set.Ioc 0 t, v s ∂pathMeasure pc) - (∫ s in Set.Ioc 0 t, v s ∂pathMeasure qc) :=
      Kallenberg.Internal.StochasticCalculus.pathIntegral_eq_sub hFV hrv_fv hpc_mono
        hpc_cont.isRightContinuous hqc_mono hqc_cont.isRightContinuous hsub_eq hvpc hvqc
    calc
      pathIntegral v x t
          = (∫ s in Set.Ioc 0 t, v s ∂pathMeasure p) - (∫ s in Set.Ioc 0 t, v s ∂pathMeasure q) := hpath_x
      _ = ((∫ s in Set.Ioc 0 t, v s ∂pathMeasure pc) + ∑' s : Set.Iic t, v s * pathJump p (s : ℝ≥0)) -
          ((∫ s in Set.Ioc 0 t, v s ∂pathMeasure qc) + ∑' s : Set.Iic t, v s * pathJump q (s : ℝ≥0)) := by
            rw [hsum_p, hsum_q]
      _ = ((∫ s in Set.Ioc 0 t, v s ∂pathMeasure pc) - (∫ s in Set.Ioc 0 t, v s ∂pathMeasure qc)) +
          ((∑' s : Set.Iic t, v s * pathJump p (s : ℝ≥0)) - (∑' s : Set.Iic t, v s * pathJump q (s : ℝ≥0))) := by
            ring
      _ = pathIntegral v (fun s => finiteVariationContinuousPart A s ω) t +
          ∑' s : Set.Iic t, v s * pathJump x (s : ℝ≥0) := by
            rw [hpath_fv, htsum_sub]

/-- Step for [kallenberg2021], Theorem 20.6 (viii): if `v` vanishes outside the jump times of `x`
and is integrable for the variation measure, then the Stieltjes integral of `v` against `x` is the
sum over the jumps. -/
theorem pathIntegral_eq_tsum_of_support {x v : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (hv : IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x))
    (hsupp : ∀ s : ℝ≥0, pathJump x s = 0 → v s = 0) :
    pathIntegral v x t = ∑' s : Set.Iic t, v s * pathJump x (s : ℝ≥0) := by
  let A : ℝ≥0 → Unit → ℝ := fun s _ => x s
  have hA : LocallyBoundedVariationOn (fun s => A s ()) Set.univ := hx
  have hrcA : IsRightContinuous fun s => A s () := hrc
  have hall := continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum
    (A := A) (ω := ()) hA hrcA
  have hcont_y : Continuous fun s => finiteVariationContinuousPart A s () := hall.2.1
  have hvar_y : LocallyBoundedVariationOn (fun s => finiteVariationContinuousPart A s ()) Set.univ :=
    hall.2.2.2.1
  have hrc_y : IsRightContinuous fun s => finiteVariationContinuousPart A s () :=
    hcont_y.isRightContinuous
  -- The jump set of `x` is countable.
  let p : ℝ≥0 → ℝ := fun r => (pathVariation x r + (x r - x 0)) / 2
  let q : ℝ≥0 → ℝ := fun r => (pathVariation x r - (x r - x 0)) / 2
  obtain ⟨hp_mono, hp_rc, hq_mono, hq_rc⟩ := monotone_pos_neg_of_locallyBoundedVariation hx hrc
  have hx_eq : ∀ r, x r = x 0 + p r - q r := by
    intro r
    simp only [p, q]
    ring
  have hpj : ∀ s : ℝ≥0, pathJump x s = pathJump p s - pathJump q s :=
    fun s => pathJump_sub_eq_of_monotone hx_eq hp_mono hq_mono s
  have hcut : ∀ (a : ℝ≥0 → ℝ), Monotone a → IsRightContinuous a →
      {s : ℝ≥0 | pathJump a s ≠ 0} ⊆ {s : ℝ≥0 | ¬ ContinuousAt a s} := by
    intro a ha har s hs hcont
    have hleft_ne : Function.leftLim a s ≠ a s := by
      intro hle
      apply hs
      simp [pathJump, hle]
    have hs0 : 0 < s := by
      by_contra h0
      have hs_eq0 : s = 0 := le_antisymm (not_lt.mp h0) (zero_le)
      subst hs_eq0
      apply hs
      exact Kallenberg.Internal.Compensator.pathJump_zero a
    have hneBot : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
    have hleft_cont : ContinuousWithinAt a (Set.Iio s) s :=
      ((continuousAt_iff_continuous_left'_right').mp hcont).1
    have hlim : Tendsto a (𝓝[<] s) (𝓝 (a s)) := hleft_cont.tendsto
    exact hleft_ne (leftLim_eq_of_tendsto hlim)
  have hJp : Set.Countable {s : ℝ≥0 | pathJump p s ≠ 0} :=
    (hp_mono.countable_not_continuousAt).mono (hcut p hp_mono hp_rc)
  have hJq : Set.Countable {s : ℝ≥0 | pathJump q s ≠ 0} :=
    (hq_mono.countable_not_continuousAt).mono (hcut q hq_mono hq_rc)
  have hJcount : Set.Countable {s : ℝ≥0 | pathJump x s ≠ 0} := by
    refine (hJp.union hJq).mono ?_
    intro s hs
    have hne : pathJump p s ≠ 0 ∨ pathJump q s ≠ 0 := by
      by_contra h
      have hp0 : pathJump p s = 0 := not_not.mp fun h1 => h (Or.inl h1)
      have hq0 : pathJump q s = 0 := not_not.mp fun h2 => h (Or.inr h2)
      apply hs
      rw [hpj s, hp0, hq0, sub_zero]
    exact hne.elim (fun h => Or.inl h) (fun h => Or.inr h)
  have hJy : pathVariationMeasure (fun s => finiteVariationContinuousPart A s ()) {s : ℝ≥0 | pathJump x s ≠ 0} = 0 := by
    rw [← Set.biUnion_of_singleton {s : ℝ≥0 | pathJump x s ≠ 0}]
    exact (measure_biUnion_null_iff hJcount).2 fun s _ =>
      Kallenberg.Internal.StochasticCalculus.pathVariationMeasure_singleton hvar_y hcont_y s
  have hy_ae : v =ᵐ[pathVariationMeasure (fun s => finiteVariationContinuousPart A s ())] 0 := by
    change ∀ᵐ s ∂pathVariationMeasure (fun s => finiteVariationContinuousPart A s ()), v s = 0
    rw [ae_iff]
    refine measure_mono_null ?_ hJy
    intro s hs
    simp only [Set.mem_ofPred_eq] at hs ⊢
    by_contra hj
    exact hs (hsupp s hj)
  have hy_ae_restrict : v =ᵐ[(pathVariationMeasure (fun s => finiteVariationContinuousPart A s ())).restrict (Set.Ioc 0 t)] 0 :=
    ae_restrict_of_ae hy_ae
  have hzero : pathIntegral v (fun s => finiteVariationContinuousPart A s ()) t = 0 := by
    rw [Kallenberg.Internal.StochasticCalculus.pathIntegral_congr_ae hvar_y hrc_y hy_ae_restrict]
    simp [pathIntegral]
  have hmain := hall.2.2.2.2 v t hv
  simpa only [A, hzero, zero_add] using hmain

end Kallenberg.Internal.Semimartingales
