/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
import Kallenberg.Internal.OneDimensionalDiffusions.OrdinaryMotion
import Kallenberg.Internal.OneDimensionalDiffusions.ScaleTransfer
-- `import all` for the private `measurable_continuousPath_eval_EReal`
import all Kallenberg.Internal.OneDimensionalDiffusions.TimeValues
import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Auxiliary results: A bounded recurrent image without equilibrium

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Recurrence`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.OneDimensionalDiffusions

/-- The closure of the embedded open unit interval in the extended line is contained in the embedded
closed unit interval. -/
private lemma closure_coe_Ioo_subset_coe_Icc :
    closure ((↑) '' Set.Ioo (0 : ℝ) 1 : Set EReal) ⊆ (↑) '' Set.Icc (0 : ℝ) 1 := by
  rw [EReal.image_coe_Ioo, EReal.image_coe_Icc]
  exact closure_minimal Set.Ioo_subset_Icc_self isClosed_Icc

/-- A point in the closure of the embedded open unit interval has absolute real value at most one.
-/
private lemma abs_toReal_le_one_of_mem_closure_Ioo {y : EReal}
    (hy : y ∈ closure ((↑) '' Set.Ioo (0 : ℝ) 1 : Set EReal)) : |y.toReal| ≤ 1 := by
  obtain ⟨t, ht, rfl⟩ := closure_coe_Ioo_subset_coe_Icc hy
  rw [EReal.toReal_coe, abs_le]
  exact ⟨by linarith [ht.1], ht.2⟩

/-- A regular diffusion in `(0, 1)` does not have its modulus escape to infinity in probability. -/
private lemma not_tendsto_measure_abs (Q : Kernel EReal (ContinuousPath EReal))
    (hQ : IsRegularDiffusion (Set.Ioo (0 : ℝ) 1) Q) (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∀ r : ℝ, Tendsto (fun t : ℝ≥0 ↦ Q (x : EReal) {ω | |(ω.1 t).toReal| ≤ r}) atTop (𝓝 0) := by
  intro h
  have : IsMarkovKernel Q := hQ.isMarkovKernel
  have hae := hQ.ae_mem_closure x hx
  have hmeas : ∀ t : ℝ≥0, MeasurableSet {ω : ContinuousPath EReal | |(ω.1 t).toReal| ≤ 1} := by
    intro t
    have hcoord : Measurable fun ω : ContinuousPath EReal ↦ (ω.1 t).toReal :=
      measurable_ereal_toReal.comp ((measurable_pi_apply t).comp measurable_subtype_coe)
    have hs : {ω : ContinuousPath EReal | |(ω.1 t).toReal| ≤ 1} =
        (fun ω : ContinuousPath EReal ↦ (ω.1 t).toReal) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
    exact hs ▸ measurableSet_Icc.preimage hcoord
  have hset : ∀ t : ℝ≥0, Q (x : EReal) {ω | |(ω.1 t).toReal| ≤ 1} = 1 := by
    intro t
    have hcompl : Q (x : EReal) {ω | |(ω.1 t).toReal| ≤ 1}ᶜ = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hae)
      intro ω hω hωall
      exact hω (abs_toReal_le_one_of_mem_closure_Ioo (hωall t))
    have hsum := prob_add_prob_compl (μ := Q (x : EReal)) (hmeas t)
    rwa [hcompl, add_zero] at hsum
  have h1 : Tendsto (fun t : ℝ≥0 ↦ Q (x : EReal) {ω | |(ω.1 t).toReal| ≤ 1}) atTop (𝓝 0) := h 1
  have h1' : Tendsto (fun _ : ℝ≥0 ↦ (1 : ℝ≥0∞)) atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa only [hset] using h1
  have heq := tendsto_nhds_unique h1' tendsto_const_nhds
  exact one_ne_zero heq.symm

/-- The time-one marginal of the real Brownian family started at `x` is a standard Gaussian
translated by `x`. -/
private lemma brownian_eval_one_law {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W) (x : ℝ) :
    (W x).map (fun ω : ContinuousPath ℝ ↦ ω.1 1) = (gaussianReal 0 1).map (fun g : ℝ ↦ x + g) := by
  have h := gaussianReal_const_add ((hW x).hasLaw_eval 1) x
  rw [zero_add] at h
  have h' : HasLaw (fun ω : ContinuousPath ℝ ↦ ω.1 1) (gaussianReal x 1) (W x) :=
    h.congr (Eventually.of_forall fun ω ↦ by ring)
  rw [h'.map_eq]
  have hg : (gaussianReal 0 1).map (fun g : ℝ ↦ x + g) = gaussianReal x 1 := by
    rw [gaussianReal_map_const_add, zero_add]
  exact hg.symm

/-- The time-one transition of the transported diffusion, read back through the inverse transport
map, is a Gaussian translation. -/
private lemma one_time_transfer_law {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W)
    {Pb : Kernel EReal (ContinuousPath EReal)}
    (hPbmap : ∀ x : ℝ, (Pb (x : EReal)).map Subtype.val = (W x).map fun ω t ↦ (ω.1 t : EReal))
    {Q : Kernel EReal (ContinuousPath EReal)} {q r : EReal → EReal}
    (hq : Continuous q) (hr : Continuous r)
    (hleft : ∀ x : ℝ, r (q (x : EReal)) = (x : EReal))
    (hQmap : ∀ x : ℝ, (Q (Real.sigmoid x : EReal)).map Subtype.val = (Pb (x : EReal)).map fun w t ↦ q (w.1 t))
    (x : ℝ) :
    (Q (Real.sigmoid x : EReal)).map (fun ω : ContinuousPath EReal ↦ (r (ω.1 1)).toReal) =
      (gaussianReal 0 1).map (fun g : ℝ ↦ x + g) := by
  let gE : (ℝ≥0 → EReal) → ℝ := fun f ↦ (r (f 1)).toReal
  let hE : (ℝ≥0 → EReal) → ℝ := fun f ↦ (r (q (f 1))).toReal
  let gQ : ContinuousPath EReal → (ℝ≥0 → EReal) := fun w ↦ fun t ↦ q (w.1 t)
  let gW : ContinuousPath ℝ → (ℝ≥0 → EReal) := fun ω ↦ fun t ↦ (ω.1 t : EReal)
  have meas_gE : Measurable gE :=
    measurable_ereal_toReal.comp (hr.measurable.comp (measurable_pi_apply (1 : ℝ≥0)))
  have meas_hE : Measurable hE :=
    measurable_ereal_toReal.comp (hr.measurable.comp (hq.measurable.comp (measurable_pi_apply (1 : ℝ≥0))))
  have meas_gQ : Measurable gQ :=
    measurable_pi_iff.2 fun t ↦ hq.measurable.comp ((measurable_pi_apply t).comp measurable_subtype_coe)
  have meas_gW : Measurable gW :=
    measurable_pi_iff.2 fun t ↦ measurable_coe_real_ereal.comp ((measurable_pi_apply t).comp measurable_subtype_coe)
  calc
    (Q (Real.sigmoid x : EReal)).map (fun ω : ContinuousPath EReal ↦ (r (ω.1 1)).toReal)
        = ((Q (Real.sigmoid x : EReal)).map Subtype.val).map gE := by
          rw [show (fun ω : ContinuousPath EReal ↦ (r (ω.1 1)).toReal) = gE ∘ Subtype.val from rfl,
            ← Measure.map_map meas_gE measurable_subtype_coe]
    _ = ((Pb (x : EReal)).map gQ).map gE := by rw [hQmap x]
    _ = (Pb (x : EReal)).map (gE ∘ gQ) := by rw [Measure.map_map meas_gE meas_gQ]
    _ = ((Pb (x : EReal)).map Subtype.val).map hE := by
          rw [show gE ∘ gQ = hE ∘ Subtype.val from rfl, ← Measure.map_map meas_hE measurable_subtype_coe]
    _ = ((W x).map gW).map hE := by rw [hPbmap x]
    _ = (W x).map (hE ∘ gW) := by rw [Measure.map_map meas_hE meas_gW]
    _ = (W x).map (fun ω : ContinuousPath ℝ ↦ ω.1 1) := by
          congr 1
          funext ω
          change (r (q ((ω.1 1 : ℝ) : EReal))).toReal = ω.1 1
          rw [hleft (ω.1 1), EReal.toReal_coe]
    _ = (gaussianReal 0 1).map (fun g : ℝ ↦ x + g) := brownian_eval_one_law hW x

/-- A point of the open unit interval is the sigmoid of the inverse transport image of itself. -/
private lemma eq_sigmoid_toReal_of_mem_Ioo {q r : EReal → EReal}
    (hqp : ∀ x : ℝ, q (x : EReal) = (Real.sigmoid x : EReal))
    (hleft : ∀ x : ℝ, r (q (x : EReal)) = (x : EReal))
    {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 1) :
    y = Real.sigmoid ((r (y : EReal)).toReal) := by
  have hy' : y ∈ Set.range Real.sigmoid := by rwa [Real.range_sigmoid]
  obtain ⟨x, rfl⟩ := hy'
  have hqy : q (x : EReal) = (Real.sigmoid x : EReal) := hqp x
  have hr : r ((Real.sigmoid x : ℝ) : EReal) = (x : EReal) := by
    rw [← hqy]
    exact hleft x
  rw [hr, EReal.toReal_coe]

/-- Any invariant probability law for the transported diffusion gives a probability measure on `ℝ`
which is invariant under convolution with a standard Gaussian. -/
private lemma invariant_mean_gaussian {W : Kernel ℝ (ContinuousPath ℝ)} (hW : IsRealBrownianFamily W)
    {Pb : Kernel EReal (ContinuousPath EReal)}
    (hPbmap : ∀ x : ℝ, (Pb (x : EReal)).map Subtype.val = (W x).map fun ω t ↦ (ω.1 t : EReal))
    {Q : Kernel EReal (ContinuousPath EReal)} {q r : EReal → EReal}
    (hq : Continuous q) (hr : Continuous r)
    (hqp : ∀ x : ℝ, q (x : EReal) = (Real.sigmoid x : EReal))
    (hleft : ∀ x : ℝ, r (q (x : EReal)) = (x : EReal))
    (hQmap : ∀ x : ℝ, (Q (Real.sigmoid x : EReal)).map Subtype.val = (Pb (x : EReal)).map fun w t ↦ q (w.1 t))
    {π : Measure ℝ} (hπ : IsInvariantDiffusionLaw (Set.Ioo (0 : ℝ) 1) Q π) :
    let μ : Measure ℝ := π.map (fun y : ℝ ↦ (r (y : EReal)).toReal)
    μ = μ ∗ gaussianReal 0 1 := by
  intro μ
  let φ : ℝ → ℝ := fun y ↦ (r (y : EReal)).toReal
  have hφ : Measurable φ :=
    measurable_ereal_toReal.comp (hr.measurable.comp continuous_coe_real_ereal.measurable)
  have hφE : Measurable fun e : EReal ↦ (r e).toReal := measurable_ereal_toReal.comp hr.measurable
  have hfQ : Measurable fun ω : ContinuousPath EReal ↦ (r (ω.1 1)).toReal :=
    measurable_ereal_toReal.comp (hr.measurable.comp (TimeValues.measurable_continuousPath_eval_EReal 1))
  have hinv : (π.map fun y : ℝ ↦ (y : EReal)).bind (Q.map fun ω : ContinuousPath EReal ↦ ω.1 1) =
      π.map fun y : ℝ ↦ (y : EReal) := hπ.isInvariantLaw.invariant 1
  have hex : ∀ A : Set EReal, MeasurableSet A →
      ∫⁻ y : ℝ, Q (y : EReal) {ω : ContinuousPath EReal | ω.1 1 ∈ A} ∂π =
        π ((fun y : ℝ ↦ (y : EReal)) ⁻¹' A) := by
    intro A hA
    have hpre : MeasurableSet {ω : ContinuousPath EReal | ω.1 1 ∈ A} :=
      hA.preimage (TimeValues.measurable_continuousPath_eval_EReal 1)
    have hko : ∀ e : EReal, (Q.map fun ω : ContinuousPath EReal ↦ ω.1 1) e A =
        Q e {ω : ContinuousPath EReal | ω.1 1 ∈ A} := by
      intro e
      rw [Kernel.map_apply' _ (TimeValues.measurable_continuousPath_eval_EReal 1) e hA]
      rfl
    calc
      ∫⁻ y : ℝ, Q (y : EReal) {ω : ContinuousPath EReal | ω.1 1 ∈ A} ∂π
          = ∫⁻ e : EReal, (Q.map fun ω : ContinuousPath EReal ↦ ω.1 1) e A
              ∂(π.map fun y : ℝ ↦ (y : EReal)) := by
            have hfun : (fun e : EReal ↦ (Q.map fun ω : ContinuousPath EReal ↦ ω.1 1) e A) =
                (fun e : EReal ↦ Q e {ω : ContinuousPath EReal | ω.1 1 ∈ A}) := funext hko
            rw [hfun]
            exact (lintegral_map (Kernel.measurable_coe Q hpre) measurable_coe_real_ereal).symm
      _ = ((π.map fun y : ℝ ↦ (y : EReal)).bind
            (Q.map fun ω : ContinuousPath EReal ↦ ω.1 1)) A := by
            rw [Measure.bind_apply hA (Kernel.aemeasurable _)]
      _ = (π.map fun y : ℝ ↦ (y : EReal)) A := by rw [hinv]
      _ = π ((fun y : ℝ ↦ (y : EReal)) ⁻¹' A) := by
            rw [Measure.map_apply measurable_coe_real_ereal hA]
  have hae_supp : ∀ᵐ y ∂π, y ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [ae_iff]
    have hset : {y : ℝ | ¬ y ∈ Set.Ioo (0 : ℝ) 1} = (Set.Ioo (0 : ℝ) 1)ᶜ := by
      ext y
      simp
    rw [hset]
    exact hπ.measure_compl
  ext B hB
  let F : ℝ → ℝ≥0∞ := fun y ↦ Q (y : EReal) {ω : ContinuousPath EReal | (r (ω.1 1)).toReal ∈ B}
  let G : ℝ → ℝ≥0∞ := fun y ↦ (gaussianReal 0 1) {g : ℝ | φ y + g ∈ B}
  have hconv : (μ ∗ gaussianReal 0 1) B =
      ∫⁻ x : ℝ, (gaussianReal 0 1) {g : ℝ | x + g ∈ B} ∂μ := by
    let f : ℝ → ℝ≥0∞ := B.indicator (fun _ ↦ 1)
    have hf : Measurable f := measurable_const.indicator hB
    have hinner : ∀ x : ℝ, ∫⁻ g : ℝ, f (x + g) ∂(gaussianReal 0 1) =
        (gaussianReal 0 1) {g : ℝ | x + g ∈ B} := by
      intro x
      have hpre : MeasurableSet {g : ℝ | x + g ∈ B} := hB.preimage (measurable_const_add x)
      rw [← lintegral_indicator_one hpre]
      refine lintegral_congr fun g ↦ ?_
      by_cases h : x + g ∈ B <;> simp [f, Set.indicator, h]
    calc
      (μ ∗ gaussianReal 0 1) B = ∫⁻ z : ℝ, f z ∂(μ ∗ gaussianReal 0 1) :=
        (lintegral_indicator_one hB).symm
      _ = ∫⁻ x : ℝ, ∫⁻ g : ℝ, f (x + g) ∂(gaussianReal 0 1) ∂μ := by
        rw [Measure.lintegral_conv hf]
      _ = ∫⁻ x : ℝ, (gaussianReal 0 1) {g : ℝ | x + g ∈ B} ∂μ := by
        simp_rw [hinner]
  have hGmeas : Measurable fun x : ℝ ↦ (gaussianReal 0 1) {g : ℝ | x + g ∈ B} := by
    let f : ℝ → ℝ≥0∞ := B.indicator (fun _ ↦ 1)
    have hf : Measurable f := measurable_const.indicator hB
    have hpred : Measurable (Function.uncurry fun x g : ℝ ↦ f (x + g)) := by
      exact hf.comp measurable_add
    have h := Measurable.lintegral_prod_right (ν := gaussianReal 0 1) hpred
    have heq : (fun x : ℝ ↦ (gaussianReal 0 1) {g : ℝ | x + g ∈ B}) =
        fun x : ℝ ↦ ∫⁻ g : ℝ, f (x + g) ∂(gaussianReal 0 1) := by
      funext x
      have hpre : MeasurableSet {g : ℝ | x + g ∈ B} := hB.preimage (measurable_const_add x)
      rw [← lintegral_indicator_one hpre]
      refine lintegral_congr fun g ↦ ?_
      by_cases h : x + g ∈ B <;> simp [f, Set.indicator, h]
    rw [heq]
    exact h
  have hFG : F =ᵐ[π] G := by
    filter_upwards [hae_supp] with y hy
    let x : ℝ := (r (y : EReal)).toReal
    have hyx : y = Real.sigmoid x := eq_sigmoid_toReal_of_mem_Ioo hqp hleft hy
    have hrx : r (Real.sigmoid x : EReal) = (x : EReal) := by
      rw [← hqp x]
      exact hleft x
    have hFy : F y = Q (Real.sigmoid x : EReal) {ω : ContinuousPath EReal | (r (ω.1 1)).toReal ∈ B} := by
      simp only [F, hyx]
    have hGy : G y = (gaussianReal 0 1) {g : ℝ | x + g ∈ B} := by
      simp only [G, φ, hyx, hrx, EReal.toReal_coe]
    rw [hFy, hGy]
    have hstep : Q (Real.sigmoid x : EReal) {ω : ContinuousPath EReal | (r (ω.1 1)).toReal ∈ B} =
        ((Q (Real.sigmoid x : EReal)).map (fun ω : ContinuousPath EReal ↦ (r (ω.1 1)).toReal)) B := by
      rw [Measure.map_apply hfQ hB]
      rfl
    rw [hstep, one_time_transfer_law hW hPbmap hq hr hleft hQmap x]
    rw [Measure.map_apply (measurable_const_add x) hB]
    rfl
  have hL : ∫⁻ y : ℝ, F y ∂π = ∫⁻ y : ℝ, G y ∂π := lintegral_congr_ae hFG
  have hG_int : ∫⁻ y : ℝ, G y ∂π =
      ∫⁻ x : ℝ, (gaussianReal 0 1) {g : ℝ | x + g ∈ B} ∂μ := by
    rw [← lintegral_map hGmeas hφ]
  have hA : MeasurableSet ((fun e : EReal ↦ (r e).toReal) ⁻¹' B) := hB.preimage hφE
  have hHb : ∫⁻ y : ℝ, F y ∂π = π (φ ⁻¹' B) := by
    have h := hex ((fun e : EReal ↦ (r e).toReal) ⁻¹' B) hA
    simpa only [F, φ, Set.mem_preimage, Set.preimage_preimage] using h
  have hμB : μ B = π (φ ⁻¹' B) := Measure.map_apply hφ hB
  calc
    μ B = π (φ ⁻¹' B) := hμB
    _ = ∫⁻ y : ℝ, F y ∂π := hHb.symm
    _ = ∫⁻ y : ℝ, G y ∂π := hL
    _ = ∫⁻ x : ℝ, (gaussianReal 0 1) {g : ℝ | x + g ∈ B} ∂μ := hG_int
    _ = (μ ∗ gaussianReal 0 1) B := hconv.symm

/-- A probability measure on `ℝ` invariant under convolution with a standard Gaussian has
characteristic function zero away from the origin, contradicting continuity at `0`. -/
private lemma not_invariant_gaussian_convolution {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : μ = μ ∗ gaussianReal 0 1) : False := by
  have hchar : ∀ t : ℝ, charFun μ t = charFun μ t * Complex.exp (-((t : ℂ) ^ 2) / 2) := by
    intro t
    calc
      charFun μ t = charFun (μ ∗ gaussianReal 0 1) t :=
        congrArg (fun ν : Measure ℝ ↦ charFun ν t) hμ
      _ = charFun μ t * charFun (gaussianReal 0 1) t := charFun_conv t
      _ = charFun μ t * Complex.exp (-((t : ℂ) ^ 2) / 2) := by
        rw [charFun_gaussianReal]
        congr 1
        congr 1
        push_cast
        ring_nf
  have hfactor_ne : ∀ t : ℝ, t ≠ 0 → Complex.exp (-((t : ℂ) ^ 2) / 2) ≠ 1 := by
    intro t ht h
    have hreal : Real.exp (-(t ^ 2) / 2) = 1 := by
      have hcast : Complex.exp (-((t : ℂ) ^ 2) / 2) = (Real.exp (-(t ^ 2) / 2) : ℂ) := by
        have hexp : -((t : ℂ) ^ 2) / 2 = ((-(t ^ 2) / 2 : ℝ) : ℂ) := by
          push_cast
          ring
        rw [hexp, Complex.ofReal_exp]
      rw [hcast] at h
      exact Complex.ofReal_injective h
    have hzero := (Real.exp_eq_one_iff _).1 hreal
    have ht2 : t ^ 2 = 0 := by linarith
    exact ht (sq_eq_zero_iff.1 ht2)
  have hzero : ∀ t : ℝ, t ≠ 0 → charFun μ t = 0 := by
    intro t ht
    have h := hchar t
    have hf := hfactor_ne t ht
    have hmul : charFun μ t * (1 - Complex.exp (-((t : ℂ) ^ 2) / 2)) = 0 := by
      have h2 : charFun μ t * (1 - Complex.exp (-((t : ℂ) ^ 2) / 2)) =
          charFun μ t - charFun μ t * Complex.exp (-((t : ℂ) ^ 2) / 2) := by ring
      rw [h2, ← h, sub_self]
    exact (mul_eq_zero.1 hmul).resolve_right (sub_ne_zero.2 hf.symm)
  have hcont : Tendsto (fun n : ℕ ↦ charFun μ (1 / ((n : ℝ) + 1))) atTop (𝓝 (charFun μ 0)) :=
    (continuous_charFun (μ := μ)).tendsto 0 |>.comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim0 : Tendsto (fun n : ℕ ↦ charFun μ (1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℂ)) := by
    have hseq : (fun n : ℕ ↦ charFun μ (1 / ((n : ℝ) + 1))) = fun _ ↦ (0 : ℂ) := by
      funext n
      apply hzero
      positivity
    rw [hseq]
    exact tendsto_const_nhds
  have hc0 : charFun μ 0 = 0 := tendsto_nhds_unique hcont hlim0
  have hc0_one : charFun μ 0 = 1 := by
    rw [charFun_zero, Measure.real, measure_univ]
    norm_num
  rw [hc0_one] at hc0
  exact one_ne_zero hc0

/-- A counterexample for the reading of [kallenberg2021], Lemma 33.18, in which null recurrence
means `|X_t| → ∞` in probability and the diffusion can be on any scale. The image of Brownian motion
under the logistic function `x ↦ 1 / (1 + e^{-x})` is a regular, recurrent diffusion in `(0, 1)`
with no invariant distribution. From every starting point in `(0, 1)`, its paths stay bounded and
`|X_t|` does not tend to infinity in probability. -/
theorem exists_isRecurrentDiffusion_forall_not_isInvariantDiffusionLaw :
    ∃ P : Kernel EReal (ContinuousPath EReal), IsRegularDiffusion (Set.Ioo 0 1) P ∧ IsRecurrentDiffusion (Set.Ioo 0 1) P ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, ¬ ∀ r : ℝ, Tendsto (fun t : ℝ≥0 ↦ P (x : EReal) {ω | |(ω.1 t).toReal| ≤ r}) atTop (𝓝 0)) ∧
        ∀ π : Measure ℝ, ¬ IsInvariantDiffusionLaw (Set.Ioo 0 1) P π := by
  obtain ⟨W, hW⟩ := Kallenberg.Internal.LocalTime.exists_isRealBrownianFamily
  obtain ⟨Pb, hPbmap, hPbreg, -, hPbrec, -⟩ := exists_isRegularDiffusion_brownian hW
  obtain ⟨q, r, Q, hq, hr, hqp, hleft, hQreg, hQmap, -, hQrec⟩ :=
    ScaleTransfer.transport (p := Real.sigmoid) hPbreg
      continuous_sigmoid.continuousOn ((Real.sigmoid_strictMono).strictMonoOn Set.univ)
  have hsig : Real.sigmoid '' Set.univ = Set.Ioo (0 : ℝ) 1 := by
    rw [Set.image_univ, Real.range_sigmoid]
  have hQreg' : IsRegularDiffusion (Set.Ioo (0 : ℝ) 1) Q := by simpa [hsig] using hQreg
  have hQrec' : IsRecurrentDiffusion (Set.Ioo (0 : ℝ) 1) Q := by
    have h := hQrec hPbrec
    simpa [hsig] using h
  have hno : ∀ π : Measure ℝ, ¬ IsInvariantDiffusionLaw (Set.Ioo (0 : ℝ) 1) Q π := by
    intro π hπ
    have hprobMap : IsProbabilityMeasure (π.map fun y : ℝ ↦ (y : EReal)) :=
      hπ.isInvariantLaw.isProbabilityMeasure
    have : IsProbabilityMeasure π :=
      (Measure.isProbabilityMeasure_map_iff continuous_coe_real_ereal.measurable.aemeasurable).1 hprobMap
    let μ : Measure ℝ := π.map (fun y : ℝ ↦ (r (y : EReal)).toReal)
    have hφmeas : Measurable fun y : ℝ ↦ (r (y : EReal)).toReal :=
      measurable_ereal_toReal.comp (hr.measurable.comp continuous_coe_real_ereal.measurable)
    have : IsProbabilityMeasure μ :=
      (Measure.isProbabilityMeasure_map_iff hφmeas.aemeasurable).2 inferInstance
    have hμ : μ = μ ∗ gaussianReal 0 1 :=
      invariant_mean_gaussian hW hPbmap hq hr
        (fun x ↦ hqp x (Set.mem_univ x))
        (fun x ↦ hleft (subset_closure ⟨x, Set.mem_univ x, rfl⟩))
        (fun x ↦ hQmap x (Set.mem_univ x)) hπ
    exact not_invariant_gaussian_convolution hμ
  exact ⟨Q, hQreg', hQrec', fun x hx ↦ not_tendsto_measure_abs Q hQreg' x hx, hno⟩

end Kallenberg.Internal.OneDimensionalDiffusions
