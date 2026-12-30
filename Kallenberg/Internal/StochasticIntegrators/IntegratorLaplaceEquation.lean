/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.StochasticIntegrators.IntegratorGridEvent
public import Kallenberg.Internal.StochasticIntegrators.IntegratorPastExponential
public import Kallenberg.Internal.StochasticIntegrators.RawFiltrationCompensator
public import Kallenberg.Internal.BrownianCalculus.PoissonCompensatorReduction

/-! # The integral equation for the Laplace transform of a point process

Let `ξ` be a simple point process on the half-line with compensator `η`, and let
`U(t) = E exp(-∫_{(0,t]} f dξ)` for a simple function `f`. If `η` is the Lebesgue measure, then
`U(t) + ∫_{(0,t]} (1 - e^{-f(s)}) U(s) ds = 1`. In general the two sides differ by an error that is
small when the process of `η` is close to the identity on a likely event. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticIntegrators

/-! ### The Laplace transform on a bounded interval -/

section Laplace

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : Ω → Measure ℝ≥0} {f : ℝ≥0 → ℝ≥0}

/-- The Laplace transform `E exp(-∫_{(0,t]} f dξ)`, with values in `[0, ∞]`. -/
noncomputable def laplaceIoc (P : Measure Ω) (ξ : Ω → Measure ℝ≥0) (f : ℝ≥0 → ℝ≥0) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ s in Set.Ioc 0 t, (f s : ℝ≥0∞) ∂ξ ω) ∂P

/-- The Laplace transform is at most `1`. -/
lemma laplaceIoc_le_one [IsProbabilityMeasure P] (t : ℝ≥0) : laplaceIoc P ξ f t ≤ 1 :=
  (lintegral_mono fun _ => Kallenberg.Internal.PointProcesses.expNegENN_le_one _).trans (by simp)

/-- The exponential of the integral over `(0, t]` of a simple function is measurable in `(t, ω)`. -/
lemma measurable_expNegENN_setLIntegral_Ioc (hξ : Measurable ξ) (hbf : ∀ ω, (ξ ω).IsBoundedlyFinite)
    (hf : IsSimpleOver intervalSets f) : Measurable fun p : ℝ≥0 × Ω =>
      Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ s in Set.Ioc 0 p.1, (f s : ℝ≥0∞) ∂ξ p.2) :=
  Kallenberg.Internal.BrownianCalculus.continuous_expNegENN.measurable.comp
    (measurable_setLIntegral_Ioc_of_isSimpleOver hξ hbf hf)

/-- The Laplace transform is measurable in the time. -/
lemma measurable_laplaceIoc [IsProbabilityMeasure P] (hξ : Measurable ξ) (hbf : ∀ ω, (ξ ω).IsBoundedlyFinite)
    (hf : IsSimpleOver intervalSets f) : Measurable (laplaceIoc P ξ f) :=
  (measurable_expNegENN_setLIntegral_Ioc hξ hbf hf).lintegral_prod_right'

/-- If `f` vanishes after `T` and `ξ` has almost surely no atom at `0`, then the Laplace transform
on `(0, T]` is the Laplace transform `E exp(-∫ f dξ)`. -/
lemma toReal_laplaceIoc_eq_integral (hξ : Measurable ξ) (hf : Measurable f) {T : ℝ≥0}
    (hT : ∀ s, T < s → f s = 0) (h0 : ∀ᵐ ω ∂P, ξ ω {0} = 0) :
    (laplaceIoc P ξ f T).toReal = ∫ ω, ENNReal.expNeg (∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω) ∂P := by
  have hmeas : Measurable fun ω => ∫⁻ s, (f s : ℝ≥0∞) ∂ξ ω :=
    (Measure.measurable_lintegral hf.coe_nnreal_ennreal).comp hξ
  rw [Kallenberg.Internal.BrownianCalculus.integral_expNeg_eq_toReal hmeas, laplaceIoc]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [h0] with ω hω
  rw [lintegral_eq_setLIntegral_Ioc hω fun s hs => by rw [hT s hs, ENNReal.coe_zero]]

/-- For a random measure `ξ`, the mean over `ξ` of the integral over `(0, t]` in Lebesgue measure of
the integrand `exp(-∫_{(0,s)} f dξ) (1 - e^{-f(s)})` is the integral of `(1 - e^{-f}) U`, where `U`
is the Laplace transform of `ξ`. -/
lemma lintegral_setLIntegral_expDrop_lebesgueNNReal [IsProbabilityMeasure P] (hξ : Measurable ξ)
    (hbf : ∀ ω, (ξ ω).IsBoundedlyFinite) (hf : IsSimpleOver intervalSets f) (t : ℝ≥0) :
    (∫⁻ ω, ∫⁻ s in Set.Ioc 0 t, expDrop f (ξ ω) s ∂lebesgueNNReal ∂P) =
      ∫⁻ s in Set.Ioc 0 t, ENNReal.oneSubExpNeg (f s : ℝ≥0∞) * laplaceIoc P ξ f s ∂lebesgueNNReal := by
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hB := measurable_expNegENN_setLIntegral_Ioc hξ hbf hf
  have hg : Measurable fun s : ℝ≥0 => ENNReal.oneSubExpNeg (f s : ℝ≥0∞) :=
    Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp
      (measurable_of_isSimpleOver_intervalSets hf).coe_nnreal_ennreal
  calc (∫⁻ ω, ∫⁻ s in Set.Ioc 0 t, expDrop f (ξ ω) s ∂lebesgueNNReal ∂P)
      = ∫⁻ ω, ∫⁻ s in Set.Ioc 0 t, ENNReal.oneSubExpNeg (f s : ℝ≥0∞) *
          Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ r in Set.Ioc 0 s, (f r : ℝ≥0∞) ∂ξ ω) ∂lebesgueNNReal ∂P := by
        refine lintegral_congr fun ω => lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [ae_expPast_eq_expNeg_setLIntegral_Ioc (hbf ω) fun r => (f r : ℝ≥0∞)] with s hs
        rw [expDrop, hs, ← Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_expNeg, mul_comm]
    _ = ∫⁻ s in Set.Ioc 0 t, ∫⁻ ω, ENNReal.oneSubExpNeg (f s : ℝ≥0∞) *
          Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ r in Set.Ioc 0 s, (f r : ℝ≥0∞) ∂ξ ω) ∂P ∂lebesgueNNReal :=
        lintegral_lintegral_swap ((hg.comp measurable_snd).mul (hB.comp measurable_swap)).aemeasurable
    _ = ∫⁻ s in Set.Ioc 0 t, ENNReal.oneSubExpNeg (f s : ℝ≥0∞) * laplaceIoc P ξ f s ∂lebesgueNNReal :=
        lintegral_congr fun s => lintegral_const_mul _ (hB.comp (measurable_const.prodMk measurable_id))

/-- The real value of the integral of `(1 - e^{-f}) U` over `(0, t]`. -/
lemma toReal_setLIntegral_oneSubExpNeg_mul_laplaceIoc [IsProbabilityMeasure P] (hξ : Measurable ξ)
    (hbf : ∀ ω, (ξ ω).IsBoundedlyFinite) (hf : IsSimpleOver intervalSets f) (t : ℝ≥0) :
    (∫⁻ s in Set.Ioc 0 t, ENNReal.oneSubExpNeg (f s : ℝ≥0∞) * laplaceIoc P ξ f s ∂lebesgueNNReal).toReal =
      ∫ s in Set.Ioc 0 t, (ENNReal.oneSubExpNeg (f s : ℝ≥0∞)).toReal * (laplaceIoc P ξ f s).toReal
        ∂lebesgueNNReal := by
  have hg : Measurable fun s : ℝ≥0 => ENNReal.oneSubExpNeg (f s : ℝ≥0∞) :=
    Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp
      (measurable_of_isSimpleOver_intervalSets hf).coe_nnreal_ennreal
  simp only [← ENNReal.toReal_mul]
  refine (integral_toReal (hg.mul (measurable_laplaceIoc hξ hbf hf)).aemeasurable
    (ae_of_all _ fun s => ?_)).symm
  exact lt_of_le_of_lt (mul_le_one' (Kallenberg.Internal.PointProcesses.oneSubExpNeg_le_one _) (laplaceIoc_le_one s))
    ENNReal.one_lt_top

end Laplace

/-- Two numbers of `[0, ∞]` whose sum is at distance at most `e < ∞` from `1`, seen as real numbers.
-/
private lemma abs_toReal_add_toReal_sub_one_le {u v e : ℝ≥0∞} (he : e ≠ ∞) (h1 : u + v ≤ 1 + e)
    (h2 : 1 ≤ u + v + e) : |u.toReal + v.toReal - 1| ≤ e.toReal := by
  have huv : u + v ≠ ∞ := ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, he⟩) h1
  obtain ⟨hu, hv⟩ := ENNReal.add_ne_top.1 huv
  have h1' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, he⟩) h1
  have h2' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨huv, he⟩) h2
  rw [ENNReal.toReal_add hu hv, ENNReal.toReal_add ENNReal.one_ne_top he, ENNReal.toReal_one] at h1'
  rw [ENNReal.toReal_add huv he, ENNReal.toReal_add hu hv, ENNReal.toReal_one] at h2'
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### Point processes with a compensator -/

section Compensator

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {ξ η : Ω → Measure ℝ≥0} {f : ℝ≥0 → ℝ≥0}

/-- A predictable function has the same mean integral over `(0, t]` for a random measure and for its
compensator. -/
lemma lintegral_setLIntegral_Ioc_eq_of_isTimeCompensator (h : IsTimeCompensator 𝓕 P ξ η)
    {V : ℝ≥0 → Ω → ℝ≥0∞} (hV : Measurable[𝓕.predictable] (Function.uncurry V)) (t : ℝ≥0) :
    ∫⁻ ω, ∫⁻ s in Set.Ioc 0 t, V s ω ∂ξ ω ∂P = ∫⁻ ω, ∫⁻ s in Set.Ioc 0 t, V s ω ∂η ω ∂P := by
  have hV' : Measurable[𝓕.predictable]
      (Function.uncurry fun s ω => (Set.Ioc 0 t).indicator (fun s => V s ω) s) :=
    hV.indicator (measurableSet_Ioc.preimage (Kallenberg.Internal.Discounted.measurable_fst_predictable 𝓕))
  simpa only [lintegral_indicator measurableSet_Ioc] using lintegral_lintegral_eq_of_isTimeCompensator h hV'

/-- The telescoping identity in the mean:
`U(t) + E ∫_{(0,t]} exp(-∫_{(0,s)} f dξ) (1 - e^{-f(s)}) ξ(ds) = 1`. -/
lemma laplaceIoc_add_lintegral_setLIntegral_expDrop (hξ : Measurable ξ) (hbf : ∀ ω, (ξ ω).IsBoundedlyFinite)
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hf : IsSimpleOver intervalSets f) (t : ℝ≥0) :
    laplaceIoc P ξ f t + ∫⁻ ω, ∫⁻ s in Set.Ioc 0 t, expDrop f (ξ ω) s ∂ξ ω ∂P = 1 := by
  have hmeas : Measurable fun ω =>
      Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ s in Set.Ioc 0 t, (f s : ℝ≥0∞) ∂ξ ω) :=
    (measurable_expNegENN_setLIntegral_Ioc hξ hbf hf).comp (measurable_const.prodMk measurable_id)
  rw [laplaceIoc, ← lintegral_add_left hmeas, lintegral_congr_ae (hsimple.mono fun ω hω =>
    expNegENN_add_setLIntegral_expDrop hω (hbf ω) (measurable_of_isSimpleOver_intervalSets hf) t)]
  simp

/-- If the compensator of `ξ` is the Lebesgue measure, then the Laplace transform `U` of `ξ`
satisfies `U(t) + ∫_{(0,t]} (1 - e^{-f(s)}) U(s) ds = 1`. -/
lemma laplaceIoc_equation_of_lebesgue_compensator (h : IsTimeCompensator 𝓕 P ξ fun _ => lebesgueNNReal)
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hf : IsSimpleOver intervalSets f) (t : ℝ≥0) :
    (laplaceIoc P ξ f t).toReal +
      ∫ s in Set.Ioc 0 t, (ENNReal.oneSubExpNeg (f s : ℝ≥0∞)).toReal * (laplaceIoc P ξ f s).toReal
        ∂lebesgueNNReal = 1 := by
  have hbf := h.source.isBoundedlyFinite
  have hEq : laplaceIoc P ξ f t +
      ∫⁻ s in Set.Ioc 0 t, ENNReal.oneSubExpNeg (f s : ℝ≥0∞) * laplaceIoc P ξ f s ∂lebesgueNNReal = 1 := by
    rw [← lintegral_setLIntegral_expDrop_lebesgueNNReal h.source.measurable hbf hf,
      ← lintegral_setLIntegral_Ioc_eq_of_isTimeCompensator h (V := fun s ω => expDrop f (ξ ω) s)
        (measurable_predictable_expDrop h hf),
      laplaceIoc_add_lintegral_setLIntegral_expDrop h.source.measurable hbf hsimple hf]
  have habs := abs_toReal_add_toReal_sub_one_le (e := 0) ENNReal.zero_ne_top (by rw [hEq, add_zero])
    (by rw [hEq, add_zero])
  rw [toReal_setLIntegral_oneSubExpNeg_mul_laplaceIoc h.source.measurable hbf hf, ENNReal.toReal_zero] at habs
  exact sub_eq_zero.1 (abs_nonpos_iff.1 habs)

/-- The telescoping identity in the mean, for the compensator `η` cut where its process `A` exceeds
the level `K`: the left-hand side of the identity is at most `1`, and it is at least `1` up to the
probability that `A_T > K`. -/
lemma laplaceIoc_add_cut_bounds (h : IsTimeCompensator 𝓕 P ξ η)
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hf : IsSimpleOver intervalSets f) (K : ℝ) {t T : ℝ≥0}
    (htT : t ≤ T) :
    laplaceIoc P ξ f t + (∫⁻ ω, ∫⁻ s in Set.Ioc 0 t,
        expDrop f (ξ ω) s * (if massProcess η s ω ≤ K then 1 else 0) ∂η ω ∂P) ≤ 1 ∧
      1 ≤ laplaceIoc P ξ f t + (∫⁻ ω, ∫⁻ s in Set.Ioc 0 t,
        expDrop f (ξ ω) s * (if massProcess η s ω ≤ K then 1 else 0) ∂η ω ∂P) +
          P {ω | K < massProcess η T ω} := by
  have hbf := h.source.isBoundedlyFinite
  have hA := h.isCompensator.isIncreasingProcess
  have htel := laplaceIoc_add_lintegral_setLIntegral_expDrop h.source.measurable hbf hsimple hf t
  have hcut : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω =>
      if massProcess η p.1 p.2 ≤ K then (1 : ℝ≥0∞) else 0 :=
    measurable_const.indicator (h.isCompensator.isPredictable.measurable measurableSet_Iic)
  rw [← lintegral_setLIntegral_Ioc_eq_of_isTimeCompensator h
    (V := fun s ω => expDrop f (ξ ω) s * (if massProcess η s ω ≤ K then 1 else 0))
    ((measurable_predictable_expDrop h hf).mul hcut)]
  constructor
  · refine (add_le_add le_rfl (lintegral_mono fun ω => lintegral_mono fun s => ?_)).trans htel.le
    exact mul_le_of_le_one_right' (by split_ifs <;> simp)
  · have hset : MeasurableSet {ω | K < massProcess η T ω} :=
      𝓕.le T _ (hA.adapted T measurableSet_Ioi)
    have hpoint : ∀ᵐ ω ∂P, ∫⁻ s in Set.Ioc 0 t, expDrop f (ξ ω) s ∂ξ ω ≤
        (∫⁻ s in Set.Ioc 0 t, expDrop f (ξ ω) s * (if massProcess η s ω ≤ K then 1 else 0) ∂ξ ω) +
          {ω | K < massProcess η T ω}.indicator 1 ω := by
      filter_upwards [hsimple] with ω hω
      by_cases hK : K < massProcess η T ω
      · rw [Set.indicator_of_mem (show ω ∈ {ω | K < massProcess η T ω} from hK)]
        exact le_add_left (le_add_self.trans
          (expNegENN_add_setLIntegral_expDrop hω (hbf ω) (measurable_of_isSimpleOver_intervalSets hf) t).le)
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | K < massProcess η T ω} from hK), add_zero]
        refine (setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_).le
        have hle : massProcess η s ω ≤ K := (hA.mono ω (hs.2.trans htT)).trans (not_lt.1 hK)
        simp [hle]
    have hle := lintegral_mono_ae hpoint
    rw [lintegral_add_right _ (measurable_one.indicator hset), lintegral_indicator_one hset] at hle
    rw [add_assoc]
    exact htel.symm.le.trans (add_le_add le_rfl hle)

/-- If the process `A` of the compensator of `ξ` is at distance at most `ε` from the identity on
`[0, T]` on an event `G`, then the Laplace transform `U` of `ξ` satisfies
`U(t) + ∫_{(0,t]} (1 - e^{-f(s)}) U(s) ds = 1`, for `t ≤ T`, up to the error
`2 ε n + (K + T) P(Gᶜ) + P(A_T > K)`. Here `T + ε ≤ K`, and `n` is the number of terms in a
decomposition of `1 - e^{-f}` into indicators of intervals. -/
lemma laplaceIoc_equation_bounds (h : IsTimeCompensator 𝓕 P ξ η)
    (hsimple : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hf : IsSimpleOver intervalSets f)
    {D : Finset (Set ℝ≥0)} {γ : Set ℝ≥0 → ℝ≥0∞} (hD : ∀ J ∈ D, J ∈ intervalSets)
    (hdecomp : ∀ s, ENNReal.oneSubExpNeg (f s : ℝ≥0∞) = ∑ J ∈ D, J.indicator (fun _ => γ J) s)
    {T : ℝ≥0} {ε : ℝ} (hε : 0 ≤ ε) {K : ℝ} (hK : (T : ℝ) + ε ≤ K) {G : Set Ω} (hGmeas : MeasurableSet G)
    (hG : ∀ ω ∈ G, ∀ s ≤ T, |massProcess η s ω - s| ≤ ε) {t : ℝ≥0} (htT : t ≤ T) :
    |(laplaceIoc P ξ f t).toReal +
      ∫ s in Set.Ioc 0 t, (ENNReal.oneSubExpNeg (f s : ℝ≥0∞)).toReal * (laplaceIoc P ξ f s).toReal
        ∂lebesgueNNReal - 1| ≤
      (D.card * ENNReal.ofReal (2 * ε) + ENNReal.ofReal (K + T) * P Gᶜ + P {ω | K < massProcess η T ω}).toReal := by
  have hbf := h.source.isBoundedlyFinite
  have hA := h.isCompensator.isIncreasingProcess
  have hpath := pathMeasure_massProcess_compensator h
  have hT0 : (0 : ℝ) ≤ T := T.coe_nonneg
  have hcut := laplaceIoc_add_cut_bounds h hsimple hf K htT
  -- The error at `ω`, and the comparison of the integrals for `η` and for the Lebesgue measure.
  let x : Ω → ℝ≥0∞ := fun ω => ∫⁻ s in Set.Ioc 0 t,
    expDrop f (ξ ω) s * (if massProcess η s ω ≤ K then 1 else 0) ∂η ω
  let z : Ω → ℝ≥0∞ := fun ω => ∫⁻ s in Set.Ioc 0 t, expDrop f (ξ ω) s ∂lebesgueNNReal
  let c : ℝ≥0∞ := D.card * ENNReal.ofReal (2 * ε)
  let d : ℝ≥0∞ := ENNReal.ofReal (K + T)
  have hx_le (ω : Ω) : x ω ≤ d := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (show K ≤ K + T by linarith))
    refine le_trans ?_ (pathMeasure_setOf_le_le_ofReal (hA.mono ω) (hA.isRightContinuous ω) (hA.zero ω) T K)
    have hset : MeasurableSet {s : ℝ≥0 | s ∈ Set.Ioc 0 T ∧ massProcess η s ω ≤ K} :=
      measurableSet_Ioc.inter ((hA.mono ω).measurable measurableSet_Iic)
    rw [hpath ω, ← lintegral_indicator_one hset]
    simp only [x]
    rw [← lintegral_indicator measurableSet_Ioc]
    refine lintegral_mono fun s => ?_
    by_cases hs : s ∈ Set.Ioc 0 t
    · by_cases hs' : massProcess η s ω ≤ K
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem
          (show s ∈ {s : ℝ≥0 | s ∈ Set.Ioc 0 T ∧ massProcess η s ω ≤ K} from ⟨⟨hs.1, hs.2.trans htT⟩, hs'⟩)]
        simpa [hs'] using expDrop_le_one f (ξ ω) s
      · simp [hs']
    · simp [hs]
  have hz_le (ω : Ω) : z ω ≤ d := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (show (T : ℝ) ≤ K + T by linarith))
    refine (lintegral_mono fun s => expDrop_le_one f (ξ ω) s).trans ?_
    rw [setLIntegral_const, one_mul, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    simpa [ENNReal.ofReal_coe_nnreal] using htT
  have hx_eq (ω : Ω) (hω : ω ∈ G) : x ω = ∫⁻ s in Set.Ioc 0 t, expDrop f (ξ ω) s ∂η ω := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hsT : (s : ℝ) ≤ T := NNReal.coe_le_coe.2 (hs.2.trans htT)
    have hle : massProcess η s ω ≤ K := by linarith [(abs_le.1 (hG ω hω s (hs.2.trans htT))).2]
    simp [hle]
  have hcompare (ω : Ω) (hω : ω ∈ G) {J : Set ℝ≥0} (hJ : J ∈ intervalSets) (hJT : J ⊆ Set.Iic T) :=
    pathMeasure_compare_lebesgueNNReal (hA.mono ω) (hA.isRightContinuous ω) hε (hG ω hω) hJ hJT
  simp only [hpath] at hcompare
  have hxz : ∀ᵐ ω ∂P, x ω ≤ z ω + (c + Gᶜ.indicator (fun _ => d) ω) := by
    filter_upwards [hsimple] with ω hω
    by_cases hωG : ω ∈ G
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hωG), add_zero, hx_eq ω hωG]
      exact setLIntegral_expDrop_le_add hω (hbf ω) hD hdecomp (fun J hJ hJT => (hcompare ω hωG hJ hJT).1) htT
    · rw [Set.indicator_of_mem (Set.mem_compl hωG)]
      exact (hx_le ω).trans (le_add_self.trans le_add_self)
  have hzx : ∀ᵐ ω ∂P, z ω ≤ x ω + (c + Gᶜ.indicator (fun _ => d) ω) := by
    filter_upwards [hsimple] with ω hω
    by_cases hωG : ω ∈ G
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hωG), add_zero, hx_eq ω hωG]
      exact setLIntegral_expDrop_le_add hω (hbf ω) hD hdecomp (fun J hJ hJT => (hcompare ω hωG hJ hJT).2) htT
    · rw [Set.indicator_of_mem (Set.mem_compl hωG)]
      exact (hz_le ω).trans (le_add_self.trans le_add_self)
  have herr (y : Ω → ℝ≥0∞) :
      ∫⁻ ω, (y ω + (c + Gᶜ.indicator (fun _ => d) ω)) ∂P = ∫⁻ ω, y ω ∂P + (c + d * P Gᶜ) := by
    have hmeas : Measurable fun ω => c + Gᶜ.indicator (fun _ => d) ω :=
      (measurable_const.indicator hGmeas.compl).const_add c
    rw [lintegral_add_right _ hmeas, lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_indicator_const hGmeas.compl]
  have hxz' := (lintegral_mono_ae hxz).trans_eq (herr z)
  have hzx' := (lintegral_mono_ae hzx).trans_eq (herr x)
  -- The two inequalities in `[0, ∞]`.
  rw [← toReal_setLIntegral_oneSubExpNeg_mul_laplaceIoc h.source.measurable hbf hf,
    ← lintegral_setLIntegral_expDrop_lebesgueNNReal h.source.measurable hbf hf]
  refine abs_toReal_add_toReal_sub_one_le ?_ ?_ ?_
  · simp [ENNReal.mul_ne_top]
  · calc laplaceIoc P ξ f t + ∫⁻ ω, z ω ∂P
        ≤ laplaceIoc P ξ f t + (∫⁻ ω, x ω ∂P + (c + d * P Gᶜ)) := add_le_add le_rfl hzx'
      _ = laplaceIoc P ξ f t + ∫⁻ ω, x ω ∂P + (c + d * P Gᶜ) := (add_assoc _ _ _).symm
      _ ≤ 1 + (c + d * P Gᶜ + P {ω | K < massProcess η T ω}) := add_le_add hcut.1 le_self_add
  · calc 1 ≤ laplaceIoc P ξ f t + ∫⁻ ω, x ω ∂P + P {ω | K < massProcess η T ω} := hcut.2
      _ ≤ laplaceIoc P ξ f t + (∫⁻ ω, z ω ∂P + (c + d * P Gᶜ)) + P {ω | K < massProcess η T ω} :=
          add_le_add (add_le_add le_rfl hxz') le_rfl
      _ = laplaceIoc P ξ f t + ∫⁻ ω, z ω ∂P + (c + d * P Gᶜ + P {ω | K < massProcess η T ω}) := by ac_rfl

end Compensator

end Kallenberg.Internal.StochasticIntegrators
