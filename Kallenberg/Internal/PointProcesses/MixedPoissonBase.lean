/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Kallenberg.Internal.LimitTheorems.LindebergFeller
public import Kallenberg.Internal.LimitTheorems.PoissonConvergence
public import Kallenberg.Internal.Conditioning.ConditionalIndependence
public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.BinomialLaw
public import Kallenberg.Internal.PointProcesses.DissectingSemiring
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.Laplace
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.BinomialProcesses
public import Kallenberg.Internal.PointProcesses.CoxCountCharacterization
public import Kallenberg.Internal.PointProcesses.RandomMeasureDefinitions
public import Kallenberg.Internal.PointProcesses.ConditionalLaplaceTransforms
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.LaplaceFunctionalUniqueness
public import Kallenberg.Internal.PointProcesses.MixedProcessUniqueness

/-! Integral representations for mixed Poisson processes and the determination of their base
measure. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.PointProcesses

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S]

private lemma comap_smul_measure_eq [Bornology S] [LocalizedSpace S] {μ : Measure S}
    (hμ : μ ≠ 0) (hfin : μ.IsBoundedlyFinite) :
    MeasurableSpace.comap (fun a : ℝ≥0 => (a : ℝ≥0∞) • μ) inferInstance =
      (inferInstance : MeasurableSpace ℝ≥0) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, μ (LocalizedSpace.seq S n) ≠ 0 := by
    by_contra h
    apply hμ
    rw [← Measure.measure_univ_eq_zero, ← LocalizedSpace.iUnion_seq (S := S)]
    apply measure_iUnion_null
    intro n
    by_contra hn
    exact h ⟨n, hn⟩
  let B : Set S := LocalizedSpace.seq S n
  have hBm : MeasurableSet B := LocalizedSpace.measurableSet_seq n
  have hBtop : μ B ≠ ∞ := ne_of_lt (hfin.measure_lt_top_of_isBounded
    (LocalizedSpace.isBounded_seq n))
  let c : ℝ≥0∞ := μ B
  have hc0 : c ≠ 0 := hn
  have hctop : c ≠ ∞ := hBtop
  let r : Measure S → ℝ≥0 := fun ν => (ν B / c).toNNReal
  have hr : Measurable r :=
    ENNReal.measurable_toNNReal.comp
      ((Measure.measurable_coe hBm).div measurable_const)
  refine le_antisymm measurable_nnreal_smul_measure.comap_le ?_
  intro A hA
  refine ⟨r ⁻¹' A, hr hA, ?_⟩
  ext a
  have harg : r ((a : ℝ≥0∞) • μ) = a := by
    have hval : (((a : ℝ≥0∞) • μ) B / c).toNNReal = a := by
      rw [Measure.smul_apply, smul_eq_mul]
      have heq : (a : ℝ≥0∞) * μ B / c = (a : ℝ≥0∞) := by
        rw [show c = μ B from rfl]
        exact ENNReal.mul_div_cancel_right hc0 hctop
      rw [heq, ENNReal.toNNReal_coe]
    simpa [r] using hval
  change r ((a : ℝ≥0∞) • μ) ∈ A ↔ a ∈ A
  rw [harg]

private lemma condExp_expNeg_of_isMixedPoissonProcess [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {μ : Measure S} {α : Ω → ℝ≥0}
    (hξ : IsMixedPoissonProcess ξ μ α P) (hμ : μ ≠ 0)
    {f : S → ℝ≥0∞} (hf : Measurable f) :
    P[fun ω ↦ ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) | MeasurableSpace.comap α inferInstance] =ᵐ[P]
      fun ω ↦ ENNReal.expNeg ((α ω : ℝ≥0∞) *
        ∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂μ) := by
  let η : Ω → Measure S := fun ω ↦ (α ω : ℝ≥0∞) • μ
  have hcomap : MeasurableSpace.comap η inferInstance =
      MeasurableSpace.comap α inferInstance := by
    have hcomp : η = (fun a : ℝ≥0 => (a : ℝ≥0∞) • μ) ∘ α := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp,
      comap_smul_measure_eq hμ hξ.isBoundedlyFinite]
  have hc := condExp_expNeg_of_isCoxProcess (P := P) (ξ := ξ) (η := η) hξ.isCoxProcess hf
  rw [hcomap] at hc
  refine hc.trans ?_
  filter_upwards with ω
  congr 1
  change ∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂((α ω : ℝ≥0∞) • μ) = _
  rw [lintegral_smul_measure]
  simp [smul_eq_mul]

/-- For `a : ℝ≥0` and `r ≥ 0`, `expNeg (a * ofReal r) = exp (-(a * r))`. -/
lemma expNeg_nnreal_mul_ofReal (a : ℝ≥0) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.expNeg ((a : ℝ≥0∞) * ENNReal.ofReal r) = Real.exp (-((a : ℝ) * r)) := by
  have h1 : (a : ℝ≥0∞) = ENNReal.ofReal (a : ℝ) := by simp
  rw [h1, ← ENNReal.ofReal_mul (NNReal.coe_nonneg a)]
  exact ENNReal.expNeg_ofReal (mul_nonneg (NNReal.coe_nonneg a) hr)

/-- The integral of a constant `c` times an indicator of `K` equals `c * ν K`. -/
lemma lintegral_indicator_const_mul {K : Set S} (hK : MeasurableSet K) (c : ℝ≥0∞)
    (ν : Measure S) :
    ∫⁻ s, K.indicator (fun _ => c) s ∂ν = c * ν K := by
  rw [lintegral_indicator hK, lintegral_const, Measure.restrict_apply_univ, mul_comm]

/-- A bounded measurable function is integrable. -/
lemma integrable_of_abs_le (C : ℝ) {f : Ω → ℝ} (hf : Measurable f) (h : ∀ ω, |f ω| ≤ C) :
    Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C (.of_forall h)

/-- If `P[Y | 𝓜] = g`, then `∫ Y * W = ∫ g * W` for `𝓜`-strongly-measurable `W`. -/
lemma integral_mul_of_condExp_eq {𝓜 : MeasurableSpace Ω} (h𝓜 : 𝓜 ≤ m)
    {Y W g : Ω → ℝ} (hY : Integrable Y P)
    (hYW : Integrable (fun ω => Y ω * W ω) P)
    (hWm : StronglyMeasurable[𝓜] W)
    (hcond : P[Y | 𝓜] =ᵐ[P] g) :
    ∫ ω, Y ω * W ω ∂P = ∫ ω, g ω * W ω ∂P := by
  have h1 : ∫ ω, Y ω * W ω ∂P = ∫ ω, (P[fun ω => Y ω * W ω | 𝓜]) ω ∂P :=
    (integral_condExp h𝓜).symm
  have h2 : P[fun ω => Y ω * W ω | 𝓜] =ᵐ[P] P[Y | 𝓜] * W :=
    condExp_mul_of_stronglyMeasurable_right hWm hYW hY
  calc ∫ ω, Y ω * W ω ∂P
      = ∫ ω, (P[fun ω => Y ω * W ω | 𝓜]) ω ∂P := h1
    _ = ∫ ω, (P[Y | 𝓜]) ω * W ω ∂P := by
        apply integral_congr_ae
        filter_upwards [h2] with ω hω
        simpa using hω
    _ = ∫ ω, g ω * W ω ∂P := by
        apply integral_congr_ae
        filter_upwards [hcond] with ω hω
        rw [hω]

private lemma integral_expNeg_mul_eq_of_isMixedPoissonProcess [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {ν : Measure S} {β : Ω → ℝ≥0}
    (hξ : IsMixedPoissonProcess ξ ν β P) (hν : ν ≠ 0)
    {K : Set S} (hKm : MeasurableSet K) (hKtop : ν K ≠ ∞)
    (c : ℝ≥0∞) {W : Ω → ℝ}
    (hW : StronglyMeasurable[MeasurableSpace.comap β inferInstance] W)
    (hWb : ∀ ω, |W ω| ≤ 1) :
    ∫ ω, ENNReal.expNeg (c * ξ ω K) * W ω ∂P
      = ∫ ω, Real.exp (-((β ω : ℝ) *
          (ENNReal.ofReal (1 - ENNReal.expNeg c) * ν K).toReal)) * W ω ∂P := by
  let f : S → ℝ≥0∞ := K.indicator (fun _ => c)
  have hf : Measurable f := measurable_const.indicator hKm
  have hYeq : (fun ω => ENNReal.expNeg (∫⁻ s, f s ∂ξ ω))
      = fun ω => ENNReal.expNeg (c * ξ ω K) := by
    funext ω
    congr 1
    exact lintegral_indicator_const_mul hKm c (ξ ω)
  have hcond := condExp_expNeg_of_isMixedPoissonProcess (P := P) hξ hν hf
  rw [hYeq] at hcond
  have hlin : ∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂ν
      = ENNReal.ofReal (1 - ENNReal.expNeg c) * ν K := by
    have hfun : (fun s => ENNReal.ofReal (1 - ENNReal.expNeg (f s)))
        = K.indicator (fun _ => ENNReal.ofReal (1 - ENNReal.expNeg c)) := by
      funext s
      by_cases hs : s ∈ K
      · simp [f, hs]
      · simp [f, hs, ENNReal.expNeg]
    rw [hfun, lintegral_indicator_const_mul hKm _ ν]
  have hRHS : (fun ω => ENNReal.expNeg ((β ω : ℝ≥0∞) *
        ∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂ν))
      = fun ω => Real.exp (-((β ω : ℝ) *
          (ENNReal.ofReal (1 - ENNReal.expNeg c) * ν K).toReal)) := by
    funext ω
    rw [hlin]
    -- write the product as ofReal of its toReal
    set r : ℝ := (ENNReal.ofReal (1 - ENNReal.expNeg c) * ν K).toReal
    have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
    have htotal : ENNReal.ofReal r = ENNReal.ofReal (1 - ENNReal.expNeg c) * ν K :=
      ENNReal.ofReal_toReal (by
        refine ENNReal.mul_ne_top ?_ hKtop
        exact ENNReal.ofReal_ne_top)
    rw [← htotal]
    exact expNeg_nnreal_mul_ofReal (β ω) hr0
  rw [hRHS] at hcond
  have hβm : Measurable β := hξ.measurable_mixing
  have hmβ : MeasurableSpace.comap β inferInstance ≤ m :=
    hβm.comap_le
  have hYmeas : Measurable fun ω => ENNReal.expNeg (c * ξ ω K) :=
    measurable_expNeg.comp
      (measurable_const.mul ((Measure.measurable_coe hKm).comp hξ.isCoxProcess.measurable))
  have hYint : Integrable (fun ω => ENNReal.expNeg (c * ξ ω K)) P :=
    integrable_of_abs_le 1 hYmeas fun ω => by
      rw [abs_of_nonneg (expNeg_nonneg _)]
      exact expNeg_le_one _
  have hWmeas : Measurable W := (hW.mono hmβ).measurable
  have hWint : Integrable W P := integrable_of_abs_le 1 hWmeas hWb
  have hYWmeas : Measurable fun ω => ENNReal.expNeg (c * ξ ω K) * W ω := hYmeas.mul hWmeas
  have hYWint : Integrable (fun ω => ENNReal.expNeg (c * ξ ω K) * W ω) P :=
    integrable_of_abs_le 1 hYWmeas fun ω => by
      rw [abs_mul]
      calc |ENNReal.expNeg (c * ξ ω K)| * |W ω|
          ≤ 1 * 1 := by
            apply mul_le_mul
            · rw [abs_of_nonneg (expNeg_nonneg _)]
              exact expNeg_le_one _
            · exact hWb ω
            · exact abs_nonneg _
            · exact zero_le_one
        _ = 1 := one_mul 1
  exact integral_mul_of_condExp_eq hmβ hYint hYWint hW hcond

private lemma expNeg_mul_two (x : ℝ≥0∞) :
    (ENNReal.expNeg x) ^ 2 = ENNReal.expNeg (2 * x) := by
  by_cases hx : x = ∞
  · simp [hx, ENNReal.expNeg]
  · have hx' : x = ENNReal.ofReal x.toReal := (ENNReal.ofReal_toReal hx).symm
    have h2x : (2 : ℝ≥0∞) * x = ENNReal.ofReal (2 * x.toReal) := by
      rw [hx', show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h2x, ENNReal.expNeg_ofReal (by positivity : 0 ≤ 2 * x.toReal)]
    have hxexp : ENNReal.expNeg x = Real.exp (-x.toReal) := by
      conv_lhs => rw [hx']
      exact ENNReal.expNeg_ofReal ENNReal.toReal_nonneg
    rw [hxexp]
    rw [show -(2 * x.toReal) = -x.toReal + -x.toReal by ring, Real.exp_add]
    ring

private lemma tendsto_integral_exp_mul_A {β : Ω → ℝ≥0} (hβ : Measurable β)
    {A : ℕ → ℝ} {τ : ℝ} (hA : Tendsto A atTop (𝓝 τ)) (hA0 : ∀ n, 0 ≤ A n)
    {W : Ω → ℝ} (hW : Measurable W) (hWb : ∀ ω, |W ω| ≤ 1) :
    Tendsto (fun n => ∫ ω, Real.exp (-((β ω : ℝ) * A n)) * W ω ∂P) atTop
      (𝓝 (∫ ω, Real.exp (-((β ω : ℝ) * τ)) * W ω ∂P)) := by
  have hβreal : Measurable fun ω : Ω => (β ω : ℝ) := measurable_subtype_coe.comp hβ
  refine tendsto_integral_of_dominated_convergence (bound := fun _ => (1 : ℝ)) ?_
    (integrable_const (1 : ℝ)) ?_ ?_
  · intro n
    have h1 : Measurable fun ω : Ω => Real.exp (-((β ω : ℝ) * A n)) :=
      Real.continuous_exp.measurable.comp
        (measurable_neg.comp (hβreal.mul measurable_const))
    exact (h1.mul hW).aestronglyMeasurable
  · intro n
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_mul]
    have hexp_nonneg : 0 ≤ Real.exp (-((β ω : ℝ) * A n)) := (Real.exp_pos _).le
    have hexp_le : Real.exp (-((β ω : ℝ) * A n)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr (mul_nonneg (NNReal.coe_nonneg _) (hA0 n))
    calc |Real.exp (-((β ω : ℝ) * A n))| * |W ω|
        ≤ 1 * 1 := by
          apply mul_le_mul
          · rw [abs_of_nonneg hexp_nonneg]; exact hexp_le
          · exact hWb ω
          · exact abs_nonneg _
          · exact zero_le_one
      _ = 1 := one_mul 1
  · filter_upwards with ω
    have h1 : Tendsto (fun n => -((β ω : ℝ) * A n)) atTop (𝓝 (-((β ω : ℝ) * τ))) :=
      (tendsto_const_nhds.mul hA).neg
    have h2 := (Real.continuous_exp.tendsto _).comp h1
    exact h2.mul_const (W ω)

private lemma toReal_oneSubExpNeg_mul_measure {ν : Measure S} {K : Set S} {mass r τ : ℝ}
    (hr0 : 0 ≤ r) (hνK : ν K = ENNReal.ofReal r) (hτ : 0 ≤ τ) (hmp : 0 < mass) :
    (ENNReal.ofReal (1 - ENNReal.expNeg (ENNReal.ofReal (τ / mass))) * ν K).toReal
      = r * (1 - Real.exp (-(τ / mass))) := by
  have hx0 : 0 ≤ τ / mass := div_nonneg hτ hmp.le
  have h1 : ENNReal.expNeg (ENNReal.ofReal (τ / mass)) = Real.exp (-(τ / mass)) :=
    ENNReal.expNeg_ofReal hx0
  have hr01 : 0 ≤ 1 - Real.exp (-(τ / mass)) := by
    have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx0)
    linarith
  rw [h1, hνK, ← ENNReal.ofReal_mul hr01,
    ENNReal.toReal_ofReal (mul_nonneg hr01 hr0)]
  ring

private lemma integral_expNeg_of_mixedPoisson_of_meas [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {ν : Measure S} {β : Ω → ℝ≥0}
    (hξ : IsMixedPoissonProcess ξ ν β P) (hν : ν ≠ 0)
    {K : Set S} (hKm : MeasurableSet K) (hKtop : ν K ≠ ∞)
    {mass r τ : ℝ} (hr : 0 ≤ r) (hτ : 0 ≤ τ) (hmp : 0 < mass)
    (hνK : ν K = ENNReal.ofReal r) {W : Ω → ℝ}
    (hW : StronglyMeasurable[MeasurableSpace.comap β inferInstance] W)
    (hWb : ∀ ω, |W ω| ≤ 1) :
    ∫ ω, ENNReal.expNeg (ENNReal.ofReal (τ / mass) * ξ ω K) * W ω ∂P
      = ∫ ω, Real.exp (-((β ω : ℝ) * (r * (1 - Real.exp (-(τ / mass)))))) * W ω ∂P := by
  have h := integral_expNeg_mul_eq_of_isMixedPoissonProcess (P := P) hξ hν hKm hKtop
    (ENNReal.ofReal (τ / mass)) hW hWb
  have hcalc := toReal_oneSubExpNeg_mul_measure hr hνK hτ hmp
  rw [h]
  apply integral_congr_ae
  filter_upwards with ω
  rw [hcalc]

/-- [kallenberg2021], proof of Theorem 15.4: the base measure of a mixed Poisson process is unique
up to a factor, unless the process is almost surely zero. The law of the mixing variable is then
unique up to the inverse factor. If the base measure is infinite, the mixing variable itself is so,
almost surely. -/
theorem exists_eq_smul_of_isMixedPoissonProcess [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {μ μ' : Measure S}
    {α α' : Ω → ℝ≥0} (hξ : IsMixedPoissonProcess ξ μ α P) (hξ' : IsMixedPoissonProcess ξ μ' α' P)
    (h0 : ¬ ∀ᵐ ω ∂P, ξ ω = 0) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ μ' = (c : ℝ≥0∞) • μ ∧ IdentDistrib α (fun ω ↦ c * α' ω) P P ∧
      (μ Set.univ = ∞ → ∀ᵐ ω ∂P, α ω = c * α' ω) := by
  obtain ⟨c, hc, hμmeas, hid⟩ := exists_eq_smul_and_identDistrib_of_mixed hξ hξ' h0
  refine ⟨c, hc, hμmeas, hid, ?_⟩
  intro hμuniv
  have hμ : μ ≠ 0 := by
    intro hμ0
    rw [hμ0] at hμuniv
    simp at hμuniv
  have hμ' : μ' ≠ 0 := by
    intro hμ'0
    rw [hμmeas] at hμ'0
    simp at hμ'0
    rcases hμ'0 with h | h
    · exact hc h
    · exact hμ h
  let K : ℕ → Set S := fun n => LocalizedSpace.seq S n
  have hKm : ∀ n, MeasurableSet (K n) := fun n => LocalizedSpace.measurableSet_seq n
  have hKb : ∀ n, Bornology.IsBounded (K n) := fun n => LocalizedSpace.isBounded_seq n
  let mass : ℕ → ℝ := fun n => (μ (K n)).toReal
  have hmass0 : ∀ n, 0 ≤ mass n := fun n => ENNReal.toReal_nonneg
  have hmtop : ∀ n, μ (K n) ≠ ∞ := fun n =>
    ne_of_lt (hξ.isBoundedlyFinite.measure_lt_top_of_isBounded (hKb n))
  have hmeq : ∀ n, ENNReal.ofReal (mass n) = μ (K n) := fun n =>
    ENNReal.ofReal_toReal (hmtop n)
  have hmono : Monotone (fun n => μ (K n)) :=
    fun i j hij => measure_mono (LocalizedSpace.monotone_seq hij)
  have hsup : (⨆ n, μ (K n)) = ∞ := by
    rw [← hμuniv, ← LocalizedSpace.iUnion_seq (S := S)]
    exact ((LocalizedSpace.monotone_seq (S := S)).measure_iUnion).symm
  have hμtend : Tendsto (fun n => μ (K n)) atTop (𝓝 (∞ : ℝ≥0∞)) := by
    rw [← hsup]
    exact tendsto_atTop_iSup hmono
  have hm_of : Tendsto (fun n => ENNReal.ofReal (mass n)) atTop (𝓝 (∞ : ℝ≥0∞)) := by
    simpa [mass, hmeq] using hμtend
  have hm_tendsto : Tendsto mass atTop atTop := ENNReal.tendsto_ofReal_nhds_top.mp hm_of
  have hpos : ∀ᶠ n in atTop, 0 < mass n := hm_tendsto.eventually (eventually_gt_atTop (0 : ℝ))
  have hμ'K : ∀ n, μ' (K n) = ENNReal.ofReal ((c : ℝ) * mass n) := by
    intro n
    rw [hμmeas, Measure.smul_apply, smul_eq_mul]
    rw [show (c : ℝ≥0∞) = ENNReal.ofReal (c : ℝ) by simp, ← hmeq n,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg c)]
  let Af : ℝ → ℕ → ℝ := fun τ n => mass n * (1 - Real.exp (-(τ / mass n)))
  have hAtend : ∀ τ : ℝ, 0 ≤ τ → Tendsto (fun n => Af τ n) atTop (𝓝 τ) := fun τ hτ => by
    simpa [Af, Function.comp_def] using
      (tendsto_mul_one_sub_exp_neg_div hτ).comp hm_tendsto
  have hA0 : ∀ τ : ℝ, 0 ≤ τ → ∀ n, 0 ≤ Af τ n := fun τ hτ n => by
    have hx0 : 0 ≤ τ / mass n := div_nonneg hτ (hmass0 n)
    have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx0)
    exact mul_nonneg (hmass0 n) (by linarith)
  let Y : ℕ → Ω → ℝ := fun n ω =>
    ENNReal.expNeg (ENNReal.ofReal (1 / mass n) * ξ ω (K n))
  let Y2 : ℕ → Ω → ℝ := fun n ω =>
    ENNReal.expNeg (ENNReal.ofReal (2 / mass n) * ξ ω (K n))
  have hξm : Measurable ξ := hξ.isCoxProcess.measurable
  have hYmeas : ∀ n, Measurable (Y n) := by
    intro n
    dsimp only [Y]
    exact measurable_expNeg.comp
      (measurable_const.mul ((Measure.measurable_coe (hKm n)).comp hξm))
  have hY2meas : ∀ n, Measurable (Y2 n) := by
    intro n
    dsimp only [Y2]
    exact measurable_expNeg.comp
      (measurable_const.mul ((Measure.measurable_coe (hKm n)).comp hξm))
  have hYbdd : ∀ n ω, |Y n ω| ≤ 1 := by
    intro n ω
    dsimp only [Y]
    rw [abs_of_nonneg (expNeg_nonneg _)]
    exact expNeg_le_one _
  have hY2bdd : ∀ n ω, |Y2 n ω| ≤ 1 := by
    intro n ω
    dsimp only [Y2]
    rw [abs_of_nonneg (expNeg_nonneg _)]
    exact expNeg_le_one _
  let Zα : Ω → ℝ := fun ω => Real.exp (-(α ω : ℝ))
  let Zα' : Ω → ℝ := fun ω => Real.exp (-(((c * α' ω : ℝ≥0) : ℝ)))
  have hα_le : MeasurableSpace.comap α inferInstance ≤ m := hξ.measurable_mixing.comap_le
  have hα'_le : MeasurableSpace.comap α' inferInstance ≤ m := hξ'.measurable_mixing.comap_le
  have hZα_strong : StronglyMeasurable[MeasurableSpace.comap α inferInstance] Zα := by
    have hcont : Measurable fun a : ℝ≥0 => Real.exp (-(a : ℝ)) :=
      Real.continuous_exp.measurable.comp measurable_subtype_coe.neg
    exact (hcont.comp (comap_measurable α)).stronglyMeasurable
  have hZα'_strong : StronglyMeasurable[MeasurableSpace.comap α' inferInstance] Zα' := by
    have hcont : Continuous fun a : ℝ≥0 => Real.exp (-((c : ℝ) * (a : ℝ))) := by fun_prop
    have hm := hcont.measurable.comp (comap_measurable α')
    have heq : (fun ω => Real.exp (-((c : ℝ) * (α' ω : ℝ)))) = Zα' := by
      funext ω
      dsimp only [Zα']
      rw [NNReal.coe_mul]
    rw [← heq]
    exact hm.stronglyMeasurable
  have hZα_meas : Measurable Zα := (hZα_strong.mono hα_le).measurable
  have hZα'_meas : Measurable Zα' := (hZα'_strong.mono hα'_le).measurable
  have hZα_bdd : ∀ ω, |Zα ω| ≤ 1 := by
    intro ω
    dsimp only [Zα]
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNReal.coe_nonneg _))
  have hZα'_bdd : ∀ ω, |Zα' ω| ≤ 1 := by
    intro ω
    dsimp only [Zα']
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (NNReal.coe_nonneg _))
  have hgen_α : ∀ (n : ℕ), 0 < mass n → ∀ (τ : ℝ), 0 ≤ τ → ∀ {W : Ω → ℝ},
      StronglyMeasurable[MeasurableSpace.comap α inferInstance] W → (∀ ω, |W ω| ≤ 1) →
      ∫ ω, ENNReal.expNeg (ENNReal.ofReal (τ / mass n) * ξ ω (K n)) * W ω ∂P
        = ∫ ω, Real.exp (-((α ω : ℝ) * Af τ n)) * W ω ∂P := by
    intro n hn τ hτ W hW hWb
    exact integral_expNeg_of_mixedPoisson_of_meas (P := P) hξ hμ (hKm n) (hmtop n)
      (hmass0 n) hτ hn (hmeq n).symm hW hWb
  have hgen_α' : ∀ (n : ℕ), 0 < mass n → ∀ (τ : ℝ), 0 ≤ τ → ∀ {W : Ω → ℝ},
      StronglyMeasurable[MeasurableSpace.comap α' inferInstance] W → (∀ ω, |W ω| ≤ 1) →
      ∫ ω, ENNReal.expNeg (ENNReal.ofReal (τ / mass n) * ξ ω (K n)) * W ω ∂P
        = ∫ ω, Real.exp (-(((c * α' ω : ℝ≥0) : ℝ) * Af τ n)) * W ω ∂P := by
    intro n hn τ hτ W hW hWb
    have hKtop' : μ' (K n) ≠ ∞ := by
      rw [hμ'K n]; exact ENNReal.ofReal_ne_top
    have h := integral_expNeg_of_mixedPoisson_of_meas (P := P) hξ' hμ' (hKm n) hKtop'
      (mul_nonneg (NNReal.coe_nonneg c) (hmass0 n)) hτ hn (hμ'K n) hW hWb
    rw [h]
    apply integral_congr_ae
    filter_upwards with ω
    have harg : (α' ω : ℝ) * (((c : ℝ) * mass n) * (1 - Real.exp (-(τ / mass n))))
        = ((c * α' ω : ℝ≥0) : ℝ) * Af τ n := by
      dsimp only [Af]
      rw [NNReal.coe_mul]
      ring
    rw [harg]
  have hY1α : ∀ n, 0 < mass n → ∫ ω, Y n ω ∂P
      = ∫ ω, Real.exp (-((α ω : ℝ) * Af 1 n)) ∂P := by
    intro n hn
    have h := hgen_α n hn 1 (by norm_num) (W := fun _ : Ω => (1 : ℝ))
      stronglyMeasurable_const (fun _ => by simp)
    simpa [Y] using h
  have hY1α_Z : ∀ n, 0 < mass n → ∫ ω, Y n ω * Zα ω ∂P
      = ∫ ω, Real.exp (-((α ω : ℝ) * Af 1 n)) * Zα ω ∂P := by
    intro n hn
    simpa [Y] using hgen_α n hn 1 (by norm_num) (W := Zα) hZα_strong hZα_bdd
  have hY2α : ∀ n, 0 < mass n → ∫ ω, Y2 n ω ∂P
      = ∫ ω, Real.exp (-((α ω : ℝ) * Af 2 n)) ∂P := by
    intro n hn
    have h := hgen_α n hn 2 (by norm_num) (W := fun _ : Ω => (1 : ℝ))
      stronglyMeasurable_const (fun _ => by simp)
    simpa [Y2] using h
  have hY1α' : ∀ n, 0 < mass n → ∫ ω, Y n ω ∂P
      = ∫ ω, Real.exp (-(((c * α' ω : ℝ≥0) : ℝ) * Af 1 n)) ∂P := by
    intro n hn
    have h := hgen_α' n hn 1 (by norm_num) (W := fun _ : Ω => (1 : ℝ))
      stronglyMeasurable_const (fun _ => by simp)
    simpa [Y] using h
  have hY1α'_Z : ∀ n, 0 < mass n → ∫ ω, Y n ω * Zα' ω ∂P
      = ∫ ω, Real.exp (-(((c * α' ω : ℝ≥0) : ℝ) * Af 1 n)) * Zα' ω ∂P := by
    intro n hn
    simpa [Y] using hgen_α' n hn 1 (by norm_num) (W := Zα') hZα'_strong hZα'_bdd
  have hY2α' : ∀ n, 0 < mass n → ∫ ω, Y2 n ω ∂P
      = ∫ ω, Real.exp (-(((c * α' ω : ℝ≥0) : ℝ) * Af 2 n)) ∂P := by
    intro n hn
    have h := hgen_α' n hn 2 (by norm_num) (W := fun _ : Ω => (1 : ℝ))
      stronglyMeasurable_const (fun _ => by simp)
    simpa [Y2] using h
  have hβ'm : Measurable fun ω : Ω => c * α' ω := measurable_const.mul hξ'.measurable_mixing
  have hE1α : (fun ω => Real.exp (-((α ω : ℝ) * 1))) = Zα := by
    funext ω; dsimp only [Zα]; congr 1; ring
  have hE2α : (fun ω => Real.exp (-((α ω : ℝ) * 2))) = fun ω => Zα ω ^ 2 := by
    funext ω; dsimp only [Zα]
    rw [show -((α ω : ℝ) * 2) = -(α ω : ℝ) + -(α ω : ℝ) by ring, Real.exp_add]
    ring
  have hE1α' : (fun ω => Real.exp (-(((c * α' ω : ℝ≥0) : ℝ) * 1))) = Zα' := by
    funext ω; dsimp only [Zα']; congr 1; ring
  have hE2α' : (fun ω => Real.exp (-(((c * α' ω : ℝ≥0) : ℝ) * 2))) = fun ω => Zα' ω ^ 2 := by
    funext ω; dsimp only [Zα']
    rw [show -(((c * α' ω : ℝ≥0) : ℝ) * 2) =
      -(((c * α' ω : ℝ≥0) : ℝ)) + -(((c * α' ω : ℝ≥0) : ℝ)) by ring, Real.exp_add]
    ring
  have hF1α : Tendsto (fun n => ∫ ω, Y2 n ω ∂P) atTop (𝓝 (∫ ω, Zα ω * Zα ω ∂P)) := by
    have h := tendsto_integral_exp_mul_A (P := P) hξ.measurable_mixing (hAtend 2 (by norm_num))
      (hA0 2 (by norm_num)) (W := fun _ : Ω => (1 : ℝ)) measurable_const (fun _ => by simp)
    simp only [mul_one] at h
    rw [hE2α] at h
    simp only [sq] at h
    exact h.congr' (by filter_upwards [hpos] with n hn; exact (hY2α n hn).symm)
  have hF2α : Tendsto (fun n => ∫ ω, Y n ω * Zα ω ∂P) atTop (𝓝 (∫ ω, Zα ω * Zα ω ∂P)) := by
    have h := tendsto_integral_exp_mul_A (P := P) hξ.measurable_mixing (hAtend 1 (by norm_num))
      (hA0 1 (by norm_num)) (W := Zα) hZα_meas hZα_bdd
    have hlim : (∫ ω, Real.exp (-((α ω : ℝ) * (1 : ℝ))) * Zα ω ∂P)
        = ∫ ω, Zα ω * Zα ω ∂P := by
      congr 1
      funext ω
      have := congrFun hE1α ω
      rw [this]
    rw [hlim] at h
    exact h.congr' (by filter_upwards [hpos] with n hn; exact (hY1α_Z n hn).symm)
  have hF1α' : Tendsto (fun n => ∫ ω, Y2 n ω ∂P) atTop (𝓝 (∫ ω, Zα' ω * Zα' ω ∂P)) := by
    have h := tendsto_integral_exp_mul_A (P := P) hβ'm (hAtend 2 (by norm_num))
      (hA0 2 (by norm_num)) (W := fun _ : Ω => (1 : ℝ)) measurable_const (fun _ => by simp)
    simp only [mul_one] at h
    rw [hE2α'] at h
    simp only [sq] at h
    exact h.congr' (by filter_upwards [hpos] with n hn; exact (hY2α' n hn).symm)
  have hF2α' : Tendsto (fun n => ∫ ω, Y n ω * Zα' ω ∂P) atTop (𝓝 (∫ ω, Zα' ω * Zα' ω ∂P)) := by
    have h := tendsto_integral_exp_mul_A (P := P) hβ'm (hAtend 1 (by norm_num))
      (hA0 1 (by norm_num)) (W := Zα') hZα'_meas hZα'_bdd
    have hlim : (∫ ω, Real.exp (-(((c * α' ω : ℝ≥0) : ℝ) * (1 : ℝ))) * Zα' ω ∂P)
        = ∫ ω, Zα' ω * Zα' ω ∂P := by
      congr 1
      funext ω
      have := congrFun hE1α' ω
      rw [this]
    rw [hlim] at h
    exact h.congr' (by filter_upwards [hpos] with n hn; exact (hY1α'_Z n hn).symm)
  have hYsq : ∀ n, Y2 n = fun ω => (Y n ω) ^ 2 := by
    intro n
    funext ω
    dsimp only [Y, Y2]
    have hcoef : ENNReal.ofReal (2 / mass n) = (2 : ℝ≥0∞) * ENNReal.ofReal (1 / mass n) := by
      rw [show (2 : ℝ) / mass n = 2 * (1 / mass n) by ring]
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hcoef, mul_assoc, expNeg_mul_two]
  have hdecomp_α : ∀ n, 0 < mass n → ∫ ω, (Y n ω - Zα ω)^2 ∂P
      = (∫ ω, Y2 n ω ∂P) - 2 * (∫ ω, Y n ω * Zα ω ∂P)
          + ∫ ω, Zα ω * Zα ω ∂P := by
    intro n hn
    have hpt : (fun ω => (Y n ω - Zα ω)^2)
        = fun ω => Y2 n ω - 2 * (Y n ω * Zα ω) + Zα ω * Zα ω := by
      funext ω
      have hsq := congrFun (hYsq n) ω
      rw [hsq]
      ring
    rw [hpt]
    have hY2int : Integrable (Y2 n) P :=
      integrable_of_abs_le 1 (hY2meas n) (hY2bdd n)
    have hprod_int : Integrable (fun ω => 2 * (Y n ω * Zα ω)) P := by
      refine integrable_of_abs_le 2 ?_ ?_
      · exact measurable_const.mul ((hYmeas n).mul hZα_meas)
      · intro ω
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
        have hprod : |Y n ω| * |Zα ω| ≤ 1 := by
          calc |Y n ω| * |Zα ω| ≤ 1 * 1 :=
                mul_le_mul (hYbdd n ω) (hZα_bdd ω) (abs_nonneg _) zero_le_one
            _ = 1 := by norm_num
        nlinarith
    have hZ2int : Integrable (fun ω => Zα ω * Zα ω) P := by
      refine integrable_of_abs_le 1 ?_ ?_
      · exact hZα_meas.mul hZα_meas
      · intro ω
        rw [abs_mul]
        calc |Zα ω| * |Zα ω| ≤ 1 * 1 :=
              mul_le_mul (hZα_bdd ω) (hZα_bdd ω) (abs_nonneg _) zero_le_one
          _ = 1 := by norm_num
    have h1 : ∫ ω, (Y2 n ω - 2 * (Y n ω * Zα ω) + Zα ω * Zα ω) ∂P
        = ∫ ω, (Y2 n ω - 2 * (Y n ω * Zα ω)) ∂P + ∫ ω, Zα ω * Zα ω ∂P :=
      integral_add (hY2int.sub hprod_int) hZ2int
    have h2 : ∫ ω, (Y2 n ω - 2 * (Y n ω * Zα ω)) ∂P
        = ∫ ω, Y2 n ω ∂P - ∫ ω, 2 * (Y n ω * Zα ω) ∂P :=
      integral_sub hY2int hprod_int
    have h3 : ∫ ω, 2 * (Y n ω * Zα ω) ∂P = 2 * ∫ ω, Y n ω * Zα ω ∂P :=
      integral_const_mul 2 (fun ω => Y n ω * Zα ω)
    rw [h1, h2, h3]
  have hdecomp_α' : ∀ n, 0 < mass n → ∫ ω, (Y n ω - Zα' ω)^2 ∂P
      = (∫ ω, Y2 n ω ∂P) - 2 * (∫ ω, Y n ω * Zα' ω ∂P)
          + ∫ ω, Zα' ω * Zα' ω ∂P := by
    intro n hn
    have hpt : (fun ω => (Y n ω - Zα' ω)^2)
        = fun ω => Y2 n ω - 2 * (Y n ω * Zα' ω) + Zα' ω * Zα' ω := by
      funext ω
      have hsq := congrFun (hYsq n) ω
      rw [hsq]
      ring
    rw [hpt]
    have hY2int : Integrable (Y2 n) P :=
      integrable_of_abs_le 1 (hY2meas n) (hY2bdd n)
    have hprod_int : Integrable (fun ω => 2 * (Y n ω * Zα' ω)) P := by
      refine integrable_of_abs_le 2 ?_ ?_
      · exact measurable_const.mul ((hYmeas n).mul hZα'_meas)
      · intro ω
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_mul]
        have hprod : |Y n ω| * |Zα' ω| ≤ 1 := by
          calc |Y n ω| * |Zα' ω| ≤ 1 * 1 :=
                mul_le_mul (hYbdd n ω) (hZα'_bdd ω) (abs_nonneg _) zero_le_one
            _ = 1 := by norm_num
        nlinarith
    have hZ2int : Integrable (fun ω => Zα' ω * Zα' ω) P := by
      refine integrable_of_abs_le 1 ?_ ?_
      · exact hZα'_meas.mul hZα'_meas
      · intro ω
        rw [abs_mul]
        calc |Zα' ω| * |Zα' ω| ≤ 1 * 1 :=
              mul_le_mul (hZα'_bdd ω) (hZα'_bdd ω) (abs_nonneg _) zero_le_one
          _ = 1 := by norm_num
    have h1 : ∫ ω, (Y2 n ω - 2 * (Y n ω * Zα' ω) + Zα' ω * Zα' ω) ∂P
        = ∫ ω, (Y2 n ω - 2 * (Y n ω * Zα' ω)) ∂P + ∫ ω, Zα' ω * Zα' ω ∂P :=
      integral_add (hY2int.sub hprod_int) hZ2int
    have h2 : ∫ ω, (Y2 n ω - 2 * (Y n ω * Zα' ω)) ∂P
        = ∫ ω, Y2 n ω ∂P - ∫ ω, 2 * (Y n ω * Zα' ω) ∂P :=
      integral_sub hY2int hprod_int
    have h3 : ∫ ω, 2 * (Y n ω * Zα' ω) ∂P = 2 * ∫ ω, Y n ω * Zα' ω ∂P :=
      integral_const_mul 2 (fun ω => Y n ω * Zα' ω)
    rw [h1, h2, h3]
  have hconvα : Tendsto (fun n => ∫ ω, (Y n ω - Zα ω)^2 ∂P) atTop (𝓝 0) := by
    have hR : Tendsto (fun n => (∫ ω, Y2 n ω ∂P) - 2 * (∫ ω, Y n ω * Zα ω ∂P)
        + ∫ ω, Zα ω * Zα ω ∂P) atTop (𝓝 0) := by
      have h := (hF1α.sub (hF2α.const_mul 2)).add
        (tendsto_const_nhds (x := ∫ ω, Zα ω * Zα ω ∂P))
      have h0 : (∫ ω, Zα ω * Zα ω ∂P) - 2 * (∫ ω, Zα ω * Zα ω ∂P)
          + ∫ ω, Zα ω * Zα ω ∂P = 0 := by ring
      rw [← h0]
      exact h
    refine hR.congr' ?_
    filter_upwards [hpos] with n hn
    exact (hdecomp_α n hn).symm
  have hconvα' : Tendsto (fun n => ∫ ω, (Y n ω - Zα' ω)^2 ∂P) atTop (𝓝 0) := by
    have hR : Tendsto (fun n => (∫ ω, Y2 n ω ∂P) - 2 * (∫ ω, Y n ω * Zα' ω ∂P)
        + ∫ ω, Zα' ω * Zα' ω ∂P) atTop (𝓝 0) := by
      have h := (hF1α'.sub (hF2α'.const_mul 2)).add
        (tendsto_const_nhds (x := ∫ ω, Zα' ω * Zα' ω ∂P))
      have h0 : (∫ ω, Zα' ω * Zα' ω ∂P) - 2 * (∫ ω, Zα' ω * Zα' ω ∂P)
          + ∫ ω, Zα' ω * Zα' ω ∂P = 0 := by ring
      rw [← h0]
      exact h
    refine hR.congr' ?_
    filter_upwards [hpos] with n hn
    exact (hdecomp_α' n hn).symm
  have hsq_int_α : ∀ n, Integrable (fun ω => (Y n ω - Zα ω)^2) P := by
    intro n
    refine integrable_of_abs_le 4 ?_ ?_
    · exact ((hYmeas n).sub hZα_meas).pow_const 2
    · intro ω
      rw [abs_of_nonneg (sq_nonneg _)]
      have h3 : |Y n ω - Zα ω| ≤ 2 := by
        calc |Y n ω - Zα ω| ≤ |Y n ω| + |Zα ω| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (hYbdd n ω) (hZα_bdd ω)
          _ = 2 := by norm_num
      calc (Y n ω - Zα ω)^2 = |Y n ω - Zα ω| ^ 2 := (sq_abs _).symm
        _ ≤ 2 ^ 2 := by gcongr
        _ = 4 := by norm_num
  have hsq_int_α' : ∀ n, Integrable (fun ω => (Y n ω - Zα' ω)^2) P := by
    intro n
    refine integrable_of_abs_le 4 ?_ ?_
    · exact ((hYmeas n).sub hZα'_meas).pow_const 2
    · intro ω
      rw [abs_of_nonneg (sq_nonneg _)]
      have h3 : |Y n ω - Zα' ω| ≤ 2 := by
        calc |Y n ω - Zα' ω| ≤ |Y n ω| + |Zα' ω| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (hYbdd n ω) (hZα'_bdd ω)
          _ = 2 := by norm_num
      calc (Y n ω - Zα' ω)^2 = |Y n ω - Zα' ω| ^ 2 := (sq_abs _).symm
        _ ≤ 2 ^ 2 := by gcongr
        _ = 4 := by norm_num
  have hdiff_int : Integrable (fun ω => (Zα ω - Zα' ω)^2) P := by
    refine integrable_of_abs_le 4 ?_ ?_
    · exact (hZα_meas.sub hZα'_meas).pow_const 2
    · intro ω
      rw [abs_of_nonneg (sq_nonneg _)]
      have h3 : |Zα ω - Zα' ω| ≤ 2 := by
        calc |Zα ω - Zα' ω| ≤ |Zα ω| + |Zα' ω| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add (hZα_bdd ω) (hZα'_bdd ω)
          _ = 2 := by norm_num
      calc (Zα ω - Zα' ω)^2 = |Zα ω - Zα' ω| ^ 2 := (sq_abs _).symm
        _ ≤ 2 ^ 2 := by gcongr
        _ = 4 := by norm_num
  have hle : ∀ n, ∫ ω, (Zα ω - Zα' ω)^2 ∂P ≤
      2 * (∫ ω, (Y n ω - Zα ω)^2 ∂P) + 2 * (∫ ω, (Y n ω - Zα' ω)^2 ∂P) := by
    intro n
    have hpoint : (fun ω => (Zα ω - Zα' ω)^2)
        ≤ fun ω => 2 * (Y n ω - Zα ω)^2 + 2 * (Y n ω - Zα' ω)^2 := by
      intro ω
      nlinarith [sq_nonneg (Zα ω - 2 * Y n ω + Zα' ω)]
    have hRint : Integrable (fun ω => 2 * (Y n ω - Zα ω)^2
        + 2 * (Y n ω - Zα' ω)^2) P :=
      ((hsq_int_α n).const_mul 2).add ((hsq_int_α' n).const_mul 2)
    have hmono := integral_mono hdiff_int hRint hpoint
    rwa [integral_add ((hsq_int_α n).const_mul 2) ((hsq_int_α' n).const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
  have hlimR : Tendsto (fun n => 2 * (∫ ω, (Y n ω - Zα ω)^2 ∂P)
      + 2 * (∫ ω, (Y n ω - Zα' ω)^2 ∂P)) atTop (𝓝 0) := by
    have h := (hconvα.const_mul 2).add (hconvα'.const_mul 2)
    simpa using h
  have hC_le : (∫ ω, (Zα ω - Zα' ω)^2 ∂P) ≤ 0 :=
    ge_of_tendsto hlimR (Filter.Eventually.of_forall hle)
  have hC_zero : (∫ ω, (Zα ω - Zα' ω)^2 ∂P) = 0 :=
    le_antisymm hC_le (integral_nonneg fun ω => sq_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hdiff_int).mp hC_zero
  filter_upwards [hae] with ω hω
  have hexp_eq : Real.exp (-(α ω : ℝ)) = Real.exp (-(((c * α' ω : ℝ≥0) : ℝ))) :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp hω)
  have hneg : -(α ω : ℝ) = -(((c * α' ω : ℝ≥0) : ℝ)) := Real.exp_injective hexp_eq
  have hreal : (α ω : ℝ) = ((c * α' ω : ℝ≥0) : ℝ) := neg_inj.mp hneg
  exact_mod_cast hreal

end Kallenberg.Internal.PointProcesses
