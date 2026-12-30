/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.MalliavinCalculus.SmoothDivergence
import Kallenberg.Internal.MalliavinCalculus.CylinderComposition
import all Kallenberg.Internal.MalliavinCalculus.GaussianSplit -- for the private helper `inner_eq_zero_of_ae_restrict_eq_zero`
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.Integration

/-! # Auxiliary results: Factoring complementary Gaussian variables

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u v w

namespace Kallenberg.Internal.MalliavinCalculus

noncomputable section

private lemma complementary_process_independent {T : Type w} [MeasurableSpace T]
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω}
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {A : Set T} (hA : MeasurableSet A) (hμA : μ A ≠ ∞) :
    let d : Lp ℝ 2 μ := indicatorConstLp 2 hA hμA (1 : ℝ)
    let I := {h : Lp ℝ 2 μ // h =ᵐ[μ.restrict A] 0}
    IndepFun (fun w (i : I) ↦ ζ i.1 w) (ζ d) P := by
  let d : Lp ℝ 2 μ := indicatorConstLp 2 hA hμA (1 : ℝ)
  have hd0 : d =ᵐ[μ.restrict Aᶜ] 0 :=
    (indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hA) (hμs := hμA) (c := (1 : ℝ))).restrict.trans
      (indicator_ae_eq_restrict_compl hA.nullMeasurableSet)
  let I := {h : Lp ℝ 2 μ // h =ᵐ[μ.restrict A] 0}
  let X : I → Ω → ℝ := fun i ↦ ζ i.1
  let Y : Unit → Ω → ℝ := fun _ ↦ ζ d
  have hjoint : IsGaussianProcess (Sum.elim X Y) P := by
    have h := hζ.isGaussianProcess.comp_right (Sum.elim (fun i : I ↦ i.1) (fun _ : Unit ↦ d))
    convert h using 1
    ext s w
    cases s <;> rfl
  have hproc : IndepFun (fun w i ↦ X i w) (fun (w : Ω) (_ : Unit) ↦ ζ d w) P := by
    apply hjoint.indepFun_of_covariance_eq_zero
    · intro i
      exact (hζm i.1).aemeasurable
    · intro i
      exact (hζm d).aemeasurable
    · intro i j
      rw [hζ.covariance_eval]
      rw [real_inner_comm]
      exact GaussianSplit.inner_eq_zero_of_ae_restrict_eq_zero d i.1 hd0 i.2
  simpa only [d, I, X, Y, Function.comp_def, id_eq] using hproc.comp measurable_id (measurable_pi_apply ())

private lemma complementary_measurableSpace_eq {T : Type w} [MeasurableSpace T]
    {Ω : Type u} {μ : Measure T} {ζ : Lp ℝ 2 μ → Ω → ℝ} {A : Set T} :
    let I := {h : Lp ℝ 2 μ // h =ᵐ[μ.restrict A] 0}
    complementaryGaussianMeasurableSpace μ ζ A = processMeasurableSpace (fun i : I ↦ ζ i.1) := by
  let I := {h : Lp ℝ 2 μ // h =ᵐ[μ.restrict A] 0}
  apply le_antisymm
  · exact iSup_le fun h ↦ iSup_le fun hh ↦
      le_iSup (fun i : I ↦ MeasurableSpace.comap (ζ i.1) inferInstance) ⟨h, hh⟩
  · exact iSup_le fun i ↦ le_iSup₂_of_le i.1 i.2 le_rfl

private lemma memLp_mul_of_indepFun {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hind : IndepFun X Y P) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    MemLp (fun w ↦ X w * Y w) 2 P := by
  have hindSq : IndepFun (fun w ↦ X w ^ 2) (fun w ↦ Y w ^ 2) P :=
    hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hint : Integrable (fun w ↦ X w ^ 2 * Y w ^ 2) P :=
    hindSq.integrable_mul hX.integrable_sq hY.integrable_sq
  rw [memLp_two_iff_integrable_sq (f := fun w ↦ X w * Y w)
    (hX.aestronglyMeasurable.mul hY.aestronglyMeasurable)]
  simpa only [mul_pow] using hint

private lemma eLpNorm_two_eq_ofReal_sqrt {Ω : Type u} {E : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} {X : Ω → E} (hX : MemLp X 2 P) :
    eLpNorm X 2 P = ENNReal.ofReal (Real.sqrt (∫ w, ‖X w‖ ^ 2 ∂P)) := by
  rw [hX.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  norm_num only [ENNReal.toReal_ofNat]
  rw [show (∫ a, ‖X a‖ ^ (2 : ℝ) ∂P) = ∫ a, ‖X a‖ ^ (2 : ℕ) ∂P by
    apply integral_congr_ae
    exact .of_forall fun a ↦ Real.rpow_natCast _ 2]
  norm_num only [Real.sqrt_eq_rpow]

private lemma tendsto_eLpNorm_two_iff_integral_norm_sq {Ω : Type u} {E : Type v}
    [MeasurableSpace Ω] [NormedAddCommGroup E] {P : Measure Ω} {X : ℕ → Ω → E}
    (hX : ∀ n, MemLp (X n) 2 P) :
    Tendsto (fun n ↦ eLpNorm (X n) 2 P) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ ∫ w, ‖X n w‖ ^ 2 ∂P) atTop (𝓝 0) := by
  have heq (n : ℕ) := eLpNorm_two_eq_ofReal_sqrt (hX n)
  have hreal (n : ℕ) : (eLpNorm (X n) 2 P).toReal =
      Real.sqrt (∫ w, ‖X n w‖ ^ 2 ∂P) := by
    rw [heq, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  constructor
  · intro h
    have hs : Tendsto (fun n ↦ Real.sqrt (∫ w, ‖X n w‖ ^ 2 ∂P)) atTop (𝓝 0) := by
      rw [← funext hreal]
      exact (ENNReal.tendsto_toReal_zero_iff (fun n ↦ (hX n).eLpNorm_ne_top)).2 h
    have hs2 := hs.pow 2
    simp only [Real.sq_sqrt (integral_nonneg fun w ↦ sq_nonneg ‖X _ w‖)] at hs2
    simpa using hs2
  · intro h
    have hs : Tendsto (fun n ↦ Real.sqrt (∫ w, ‖X n w‖ ^ 2 ∂P)) atTop (𝓝 0) := by
      simpa using h.sqrt
    rw [funext heq]
    simpa using ENNReal.tendsto_ofReal hs

private lemma integral_norm_sq_smul_const {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : Measure Ω} (X : Ω → ℝ) (d : H) :
    (∫ w, ‖X w • d‖ ^ 2 ∂P) = (∫ w, X w ^ 2 ∂P) * ‖d‖ ^ 2 := by
  simp only [norm_smul, Real.norm_eq_abs, sq_abs, mul_pow]
  exact integral_mul_const _ _

private lemma integral_sq_mul_of_indepFun {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hind : IndepFun X Y P) (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    (∫ w, (X w * Y w) ^ 2 ∂P) = (∫ w, X w ^ 2 ∂P) * ∫ w, Y w ^ 2 ∂P := by
  have hindSq : IndepFun (fun w ↦ X w ^ 2) (fun w ↦ Y w ^ 2) P :=
    hind.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  calc
    (∫ w, (X w * Y w) ^ 2 ∂P) = ∫ w, X w ^ 2 * Y w ^ 2 ∂P := by
      congr 1 with w
      exact mul_pow _ _ _
    _ = (∫ w, X w ^ 2 ∂P) * ∫ w, Y w ^ 2 ∂P :=
      hindSq.integral_fun_mul_eq_mul_integral
        hX.integrable_sq.aestronglyMeasurable hY.integrable_sq.aestronglyMeasurable

private lemma hasDivergence_of_tendsto {Ω : Type u} {H : Type v} [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ζ : H → Ω → ℝ} {P : Measure Ω}
    {Ys : ℕ → Ω → H} {γs : ℕ → Ω → ℝ} {Y : Ω → H} {γ : Ω → ℝ}
    (hs : ∀ n, HasDivergence ζ P (Ys n) (γs n)) (hY : MemGaussianLp ζ Y 2 P)
    (hγ : MemGaussianLp ζ γ 2 P)
    (hYlim : Tendsto (fun n ↦ eLpNorm (fun w ↦ Ys n w - Y w) 2 P) atTop (𝓝 0))
    (hγlim : Tendsto (fun n ↦ eLpNorm (fun w ↦ γs n w - γ w) 2 P) atTop (𝓝 0)) :
    HasDivergence ζ P Y γ := by
  refine ⟨hY, hγ, fun ξ U hξU ↦ ?_⟩
  have hleft : Tendsto (fun n ↦ ∫ w, inner ℝ (U w) (Ys n w) ∂P) atTop
      (𝓝 (∫ w, inner ℝ (U w) (Y w) ∂P)) := by
    have h := AdjointTests.pairLimit (fun n ↦ (hs n).1.1) hY.1 hξU.2.1.1 hYlim
    simpa only [real_inner_comm] using h
  have hright : Tendsto (fun n ↦ ∫ w, ξ w * γs n w ∂P) atTop
      (𝓝 (∫ w, ξ w * γ w ∂P)) := by
    have h := AdjointTests.pairLimit (E := ℝ) (fun n ↦ (hs n).2.1.1) hγ.1 hξU.1.1 hγlim
    simpa only [Real.inner_apply, mul_comm] using h
  have hseq : (fun n ↦ ∫ w, inner ℝ (U w) (Ys n w) ∂P) =
      (fun n ↦ ∫ w, ξ w * γs n w ∂P) := funext fun n ↦ (hs n).2.2 ξ U hξU
  rw [hseq] at hleft
  exact tendsto_nhds_unique hleft hright

/-- [kallenberg2021], Corollary 21.19, for sets of finite measure: divergence factors through an
indicator when the scalar variable is measurable for the complementary Gaussian coordinates.
Finiteness of `μ A`, implicit in the notation, is required for the indicator to be an element of
`L²(μ)`. -/
theorem hasDivergence_indicator_mul_of_complementary_measurable {T : Type w} [MeasurableSpace T]
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure T}
    {ζ : Lp ℝ 2 μ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hζ : IsIsonormal ζ P) (hζm : ∀ h, Measurable (ζ h))
    {ξ : Ω → ℝ} (hξ : MemGaussianLp ζ ξ 2 P) {A : Set T} (hA : MeasurableSet A) (hμA : μ A ≠ ∞)
    (hξA : AEStronglyMeasurable[complementaryGaussianMeasurableSpace μ ζ A] ξ P) :
    let oneA : Lp ℝ 2 μ := indicatorConstLp 2 hA hμA (1 : ℝ)
    HasDivergence ζ P (fun ω ↦ ξ ω • oneA) (fun ω ↦ ξ ω * ζ oneA ω) := by
  classical
  dsimp only
  let d : Lp ℝ 2 μ := indicatorConstLp 2 hA hμA (1 : ℝ)
  have hd0 : d =ᵐ[μ.restrict Aᶜ] 0 :=
    (indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hA) (hμs := hμA) (c := (1 : ℝ))).restrict.trans
      (indicator_ae_eq_restrict_compl hA.nullMeasurableSet)
  let I := {h : Lp ℝ 2 μ // h =ᵐ[μ.restrict A] 0}
  let Z : I → Ω → ℝ := fun i ↦ ζ i.1
  let Zp : Ω → (I → ℝ) := fun w i ↦ Z i w
  change HasDivergence ζ P (fun w ↦ ξ w • d) (fun w ↦ ξ w * ζ d w)
  have hZm : Measurable Zp := Measurable.of_eval fun i ↦ hζm i.1
  have hfield : complementaryGaussianMeasurableSpace μ ζ A = processMeasurableSpace Z := by
    simpa only [I, Z] using (complementary_measurableSpace_eq (μ := μ) (ζ := ζ) (A := A))
  have hZle : processMeasurableSpace Z ≤ processMeasurableSpace ζ := by
    rw [← hfield]
    exact complementaryGaussianMeasurableSpace_le
  have hindZ : IndepFun Zp (ζ d) P := by
    simpa only [Zp, Z, I, d] using complementary_process_independent hζ hζm hA hμA
  let hmapProbability : IsProbabilityMeasure (P.map Zp) :=
    (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).2 inferInstance
  have hξZ : MemGaussianLp Z ξ 2 P := ⟨hξ.1, by rwa [← hfield]⟩
  obtain ⟨F, hFs, hFm, hξF⟩ := GraphLimits.factor (Z := Z) (fun i ↦ hζm i.1) hξZ
  change MemLp F 2 (P.map Zp) at hFm
  have hξF' : ξ =ᵐ[P] fun w ↦ F (Zp w) := by simpa only [Zp] using hξF
  have hF0mZ : AEStronglyMeasurable[processMeasurableSpace Z] (fun w ↦ F (Zp w)) P := by
    rw [show processMeasurableSpace Z = MeasurableSpace.comap Zp inferInstance from
      (MeasurableSpace.comap_process_pi Z).symm]
    exact (hFs.measurable.comp (Measurable.of_comap_le le_rfl)).aestronglyMeasurable
  have hF0mem : MemLp (fun w ↦ F (Zp w)) 2 P := by
    simpa only [Function.comp_def] using
      (memLp_map_measure_iff hFs.aestronglyMeasurable hZm.aemeasurable).1 hFm
  have hF0G : MemGaussianLp ζ (fun w ↦ F (Zp w)) 2 P :=
    ⟨hF0mem, hF0mZ.mono hZle⟩
  have hindF0 : IndepFun (fun w ↦ F (Zp w)) (ζ d) P := by
    simpa only [Function.comp_def, id_eq] using hindZ.comp hFs.measurable measurable_id
  have hζd2 : MemGaussianLp ζ (ζ d) 2 P :=
    (hasMalliavinDerivative_of_isSmoothCylinderDerivative_of_isIsonormal
      hζ (p := 2) (by norm_num) (isSmoothCylinderDerivative_coordinate ζ d)).1
  have hdense (n : ℕ) : ∃ (k : ℕ) (a : Fin k → I) (g : (Fin k → ℝ) → ℝ),
      HasCompactSupport g ∧ ContDiff ℝ 1 g ∧
        eLpNorm (fun z ↦ g (fun j ↦ z (a j)) - F z) 2 (P.map Zp) <
          (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
    exact CylinderDensity.dense (by norm_num) (by norm_num) hFm (ENNReal.inv_pos.2 (by simp))
  choose k a g hgc hgd hg using hdense
  let T : ℕ → Ω → ℝ := fun n w ↦ g n (fun j ↦ Z (a n j) w)
  let E : ℕ → Ω → ℝ := fun n w ↦ T n w - F (Zp w)
  let U : ℕ → Ω → Lp ℝ 2 μ := fun n w ↦
    ∑ j, partialDeriv j (g n) (fun i ↦ Z (a n i) w) • (a n j).1
  have hS (n : ℕ) : IsSmoothCylinderDerivative ζ (T n) (U n) :=
    ⟨k n, fun j ↦ (a n j).1, g n, hgd n, CylinderComposition.compactBound (hgc n) (hgd n), rfl, rfl⟩
  have hTmZ (n : ℕ) : AEStronglyMeasurable[processMeasurableSpace Z] (T n) P := by
    let Q : (I → ℝ) → (Fin (k n) → ℝ) := fun z j ↦ z (a n j)
    have hQm : Measurable Q := Measurable.of_eval fun j ↦ measurable_pi_apply (a n j)
    rw [show processMeasurableSpace Z = MeasurableSpace.comap Zp inferInstance from
      (MeasurableSpace.comap_process_pi Z).symm]
    exact (((hgd n).continuous.measurable.comp hQm).comp
      (Measurable.of_comap_le le_rfl)).aestronglyMeasurable
  have hmapmeas (n : ℕ) : AEStronglyMeasurable
      (fun z ↦ g n (fun j ↦ z (a n j)) - F z) (P.map Zp) :=
    (((hgd n).continuous.measurable.comp
      (Measurable.of_eval fun j ↦ measurable_pi_apply (a n j))).aestronglyMeasurable).sub
        hFs.aestronglyMeasurable
  have hEbound (n : ℕ) : eLpNorm (E n) 2 P < (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
    rw [show E n = (fun z ↦ g n (fun j ↦ z (a n j)) - F z) ∘ Zp from rfl,
      ← eLpNorm_map_measure (hmapmeas n) hZm.aemeasurable]
    exact hg n
  have hEMemLp (n : ℕ) : MemLp (E n) 2 P := lt_trans (hEbound n) (by finiteness)
  have hElim : Tendsto (fun n ↦ eLpNorm (E n) 2 P) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
    · exact Eventually.of_forall fun n ↦ zero_le
    · exact Eventually.of_forall fun n ↦ (hEbound n).le
  have hindE (n : ℕ) : IndepFun (E n) (ζ d) P := by
    let Q : (I → ℝ) → (Fin (k n) → ℝ) := fun z j ↦ z (a n j)
    have hQm : Measurable Q := Measurable.of_eval fun j ↦ measurable_pi_apply (a n j)
    have hfac : Measurable (fun z ↦ g n (Q z) - F z) :=
      ((hgd n).continuous.measurable.comp hQm).sub hFs.measurable
    simpa only [E, T, Zp, Z, Q, Function.comp_def, id_eq] using hindZ.comp hfac measurable_id
  have hUd (n : ℕ) : (fun w ↦ inner ℝ (U n w) d) = 0 := by
    funext w
    simp only [U, sum_inner, real_inner_smul_left, Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro j hj
    rw [real_inner_comm, GaussianSplit.inner_eq_zero_of_ae_restrict_eq_zero d (a n j).1 hd0 (a n j).2,
      mul_zero]
  have hdiv (n : ℕ) : HasDivergence ζ P (fun w ↦ T n w • d) (fun w ↦ T n w * ζ d w) := by
    convert SmoothDivergence.single hζ hζm (hS n) d using 1
    funext w
    rw [congrFun (hUd n) w]
    simp
  have hY0 : MemGaussianLp ζ (fun w ↦ F (Zp w) • d) 2 P :=
    ⟨(ContinuousLinearMap.toSpanSingleton ℝ d).comp_memLp' hF0G.1, hF0G.2.smul_const d⟩
  have hOut0 : MemGaussianLp ζ (fun w ↦ F (Zp w) * ζ d w) 2 P :=
    ⟨memLp_mul_of_indepFun hindF0 hF0G.1 hζd2.1, hF0G.2.mul hζd2.2⟩
  have hEint : Tendsto (fun n ↦ ∫ w, E n w ^ 2 ∂P) atTop (𝓝 0) := by
    have h := (tendsto_eLpNorm_two_iff_integral_norm_sq hEMemLp).1 hElim
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hYmem (n : ℕ) : MemLp (fun w ↦ T n w • d - F (Zp w) • d) 2 P :=
    (hdiv n).1.1.sub hY0.1
  have hYfactor (n : ℕ) : (∫ w, ‖T n w • d - F (Zp w) • d‖ ^ 2 ∂P) =
      (∫ w, E n w ^ 2 ∂P) * ‖d‖ ^ 2 := by
    convert integral_norm_sq_smul_const (E n) d using 1
    congr 1 with w
    simp only [E, sub_smul]
  have hYint : Tendsto (fun n ↦ ∫ w, ‖T n w • d - F (Zp w) • d‖ ^ 2 ∂P) atTop (𝓝 0) := by
    rw [funext hYfactor]
    simpa using hEint.mul_const (‖d‖ ^ 2)
  have hYlim : Tendsto (fun n ↦ eLpNorm (fun w ↦ T n w • d - F (Zp w) • d) 2 P) atTop (𝓝 0) :=
    (tendsto_eLpNorm_two_iff_integral_norm_sq hYmem).2 hYint
  have hOutMem (n : ℕ) : MemLp (fun w ↦ T n w * ζ d w - F (Zp w) * ζ d w) 2 P :=
    (hdiv n).2.1.1.sub hOut0.1
  have hOutFactor (n : ℕ) : (∫ w, ‖T n w * ζ d w - F (Zp w) * ζ d w‖ ^ 2 ∂P) =
      (∫ w, E n w ^ 2 ∂P) * ∫ w, ζ d w ^ 2 ∂P := by
    calc
      (∫ w, ‖T n w * ζ d w - F (Zp w) * ζ d w‖ ^ 2 ∂P) =
          ∫ w, (E n w * ζ d w) ^ 2 ∂P := by
        apply integral_congr_ae
        exact .of_forall fun w ↦ by
          simp only [Real.norm_eq_abs, sq_abs, E]
          congr 1
          ring
      _ = (∫ w, E n w ^ 2 ∂P) * ∫ w, ζ d w ^ 2 ∂P :=
        integral_sq_mul_of_indepFun (hindE n) (hEMemLp n) hζd2.1
  have hOutInt : Tendsto (fun n ↦ ∫ w, ‖T n w * ζ d w - F (Zp w) * ζ d w‖ ^ 2 ∂P) atTop (𝓝 0) := by
    rw [funext hOutFactor]
    simpa using hEint.mul_const (∫ w, ζ d w ^ 2 ∂P)
  have hOutLim : Tendsto (fun n ↦ eLpNorm (fun w ↦ T n w * ζ d w - F (Zp w) * ζ d w) 2 P)
      atTop (𝓝 0) := (tendsto_eLpNorm_two_iff_integral_norm_sq hOutMem).2 hOutInt
  have hlimDiv : HasDivergence ζ P (fun w ↦ F (Zp w) • d) (fun w ↦ F (Zp w) * ζ d w) :=
    hasDivergence_of_tendsto hdiv hY0 hOut0 hYlim hOutLim
  apply HasDivergence.congr hlimDiv
  · filter_upwards [hξF'] with w hw
    simp only [hw]
  · filter_upwards [hξF'] with w hw
    simp only [hw]

end
end Kallenberg.Internal.MalliavinCalculus
