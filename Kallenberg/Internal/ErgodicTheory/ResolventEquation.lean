/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.HarrisLebesgue
public import Kallenberg.Internal.ErgodicTheory.FlowErgodicAverages
public import Kallenberg.Internal.ErgodicTheory.StrongErgodicityMarkov
public import Kallenberg.Internal.ErgodicTheory.ConstantRatePotentials
public import Kallenberg.Internal.ErgodicTheory.PotentialExponentialBounds

/-! # Auxiliary results: the resolvent equation for rate functions

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.WeightedPotentials`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-! ### Translations of integrals over the half-line -/

/-- The integral over `[0, r + t]` is the integral over `[0, t]` plus the integral over `[0, r]` of
the translated function. The function need not be measurable. -/
theorem setLIntegral_Iic_add (F : ℝ≥0 → ℝ≥0∞) (r t : ℝ≥0) :
    ∫⁻ s in Set.Iic (r + t), F s ∂lebesgueNNReal =
      ∫⁻ s in Set.Iic t, F s ∂lebesgueNNReal + ∫⁻ s in Set.Iic r, F (s + t) ∂lebesgueNNReal := by
  rw [setLIntegral_congr (Iic_ae_eq_Ioc_zero (r + t)), setLIntegral_congr (Iic_ae_eq_Ioc_zero t),
    setLIntegral_congr (Iic_ae_eq_Ioc_zero r), add_comm r t]
  exact setLIntegral_Ioc_zero_add F t r

/-- Tonelli's theorem on the domain `t ≤ u`. -/
private lemma lintegral_mul_lintegral_indicator_Ici {a F : ℝ≥0 → ℝ≥0∞} {c : ℝ≥0 → ℝ≥0 → ℝ≥0∞} (ha : Measurable a)
    (hc : Measurable fun z : ℝ≥0 × ℝ≥0 ↦ c z.1 z.2) (hF : Measurable F) :
    ∫⁻ t, ∫⁻ u, a t * (Set.Ici t).indicator (fun u ↦ c t u * F u) u ∂lebesgueNNReal ∂lebesgueNNReal =
      ∫⁻ u, (∫⁻ t in Set.Iic u, a t * c t u ∂lebesgueNNReal) * F u ∂lebesgueNNReal := by
  have hset : MeasurableSet {z : ℝ≥0 × ℝ≥0 | z.1 ≤ z.2} := measurableSet_le measurable_fst measurable_snd
  have hm : Measurable fun z : ℝ≥0 × ℝ≥0 ↦ a z.1 * (Set.Ici z.1).indicator (fun u ↦ c z.1 u * F u) z.2 := by
    have h : (fun z : ℝ≥0 × ℝ≥0 ↦ a z.1 * (Set.Ici z.1).indicator (fun u ↦ c z.1 u * F u) z.2) =
        fun z ↦ a z.1 * ({z : ℝ≥0 × ℝ≥0 | z.1 ≤ z.2}).indicator (fun z ↦ c z.1 z.2 * F z.2) z := by
      funext z
      simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_ofPred_eq]
    rw [h]
    exact (ha.comp measurable_fst).mul ((hc.mul (hF.comp measurable_snd)).indicator hset)
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun u ↦ ?_
  have hmu : Measurable fun t : ℝ≥0 ↦ a t * c t u := ha.mul (hc.comp (measurable_id.prodMk measurable_const))
  rw [← lintegral_mul_const _ hmu, ← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr fun t ↦ ?_
  by_cases htu : t ≤ u
  · rw [Set.indicator_of_mem (Set.mem_Ici.2 htu), Set.indicator_of_mem (Set.mem_Iic.2 htu), mul_assoc]
  · rw [Set.indicator_of_notMem (fun h ↦ htu (Set.mem_Ici.1 h)), Set.indicator_of_notMem (fun h ↦ htu (Set.mem_Iic.1 h)), mul_zero]

section Markov

variable {S Ω : Type*} [MeasurableSpace S] {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m} {θ : ℝ≥0 → Ω → Ω}
  {P : Kernel S Ω}

/-! ### The Markov property for functions with values in `[0, ∞]` -/

/-- Used for [kallenberg2021], Lemma 26.13: the Markov property at a time `t` for functions with
values in `[0, ∞]`: if `φ` is measurable for `𝓕 t` and `G` is measurable, then
`E_x[φ · G ∘ θ_t] = E_x[φ · E_{X_t} G]`. -/
theorem lintegral_mul_comp_shift (hP : IsMarkovFamily X 𝓕 θ P) (t : ℝ≥0) {φ G : Ω → ℝ≥0∞} (hφ : Measurable[𝓕 t] φ) (hG : Measurable G)
    (x : S) :
    ∫⁻ ω, φ ω * G (θ t ω) ∂P x = ∫⁻ ω, φ ω * ∫⁻ ω', G ω' ∂P (X t ω) ∂P x := by
  have := hP.isMarkovKernel
  have hXt : Measurable (X t) := (hP.adapted t).mono (𝓕.le t) le_rfl
  have hθ : Measurable (θ t) := hP.measurable_shift t
  have hφ' : Measurable φ := hφ.mono (𝓕.le t) le_rfl
  have hG1 : Measurable fun ω ↦ G (θ t ω) := hG.comp hθ
  have hG2 : Measurable fun ω ↦ ∫⁻ ω', G ω' ∂P (X t ω) := (hG.lintegral_kernel (κ := P)).comp hXt
  -- the two sides agree on the events of the past
  have hset : ∀ F, MeasurableSet[𝓕 t] F → ∫⁻ ω in F, G (θ t ω) ∂P x = ∫⁻ ω in F, ∫⁻ ω', G ω' ∂P (X t ω) ∂P x := by
    intro F hF
    have hmap : ((P x).restrict F).map (θ t) = (((P x).restrict F).map (X t)).bind P := by
      ext B hB
      rw [Measure.map_apply hθ hB, Measure.restrict_apply (hθ hB), Measure.bind_apply hB P.aemeasurable,
        lintegral_map (P.measurable_coe hB) hXt, Set.inter_comm]
      exact measure_inter_preimage_shift_eq hXt hθ (fun x ↦ hP.condProb_shift x t) x hF hB
    rw [← lintegral_map hG hθ, hmap, Measure.lintegral_bind P.aemeasurable hG.aemeasurable,
      lintegral_map hG.lintegral_kernel hXt]
  have htrim : ((P x).withDensity fun ω ↦ G (θ t ω)).trim (𝓕.le t) =
      ((P x).withDensity fun ω ↦ ∫⁻ ω', G ω' ∂P (X t ω)).trim (𝓕.le t) := by
    refine @Measure.ext Ω (𝓕 t) _ _ fun F hF ↦ ?_
    rw [trim_measurableSet_eq _ hF, trim_measurableSet_eq _ hF, withDensity_apply _ (𝓕.le t F hF), withDensity_apply _ (𝓕.le t F hF)]
    exact hset F hF
  have h := congrArg (fun ν : @Measure Ω (𝓕 t) ↦ ∫⁻ ω, φ ω ∂ν) htrim
  simp only [lintegral_trim (𝓕.le t) hφ] at h
  rw [lintegral_withDensity_eq_lintegral_mul _ hG1 hφ', lintegral_withDensity_eq_lintegral_mul _ hG2 hφ'] at h
  simpa only [Pi.mul_apply, mul_comm] using h

/-- Used for [kallenberg2021], Lemma 26.13: the Markov property at a time `t` for functions with
values in `[0, ∞]`, under `P_μ = μ.bind P`, for an arbitrary initial measure `μ`:
`E_μ[φ · G ∘ θ_t] = E_μ[φ · E_{X_t} G]`. -/
theorem lintegral_mul_comp_shift_bind (hP : IsMarkovFamily X 𝓕 θ P) (t : ℝ≥0) {φ G : Ω → ℝ≥0∞} (hφ : Measurable[𝓕 t] φ) (hG : Measurable G)
    (μ : Measure S) :
    ∫⁻ ω, φ ω * G (θ t ω) ∂(μ.bind P) = ∫⁻ ω, φ ω * ∫⁻ ω', G ω' ∂P (X t ω) ∂(μ.bind P) := by
  have hXt : Measurable (X t) := (hP.adapted t).mono (𝓕.le t) le_rfl
  have hφ' : Measurable φ := hφ.mono (𝓕.le t) le_rfl
  have h1 : Measurable fun ω ↦ φ ω * G (θ t ω) := hφ'.mul (hG.comp (hP.measurable_shift t))
  have h2 : Measurable fun ω ↦ φ ω * ∫⁻ ω', G ω' ∂P (X t ω) := hφ'.mul ((hG.lintegral_kernel (κ := P)).comp hXt)
  rw [Measure.lintegral_bind P.aemeasurable h1.aemeasurable, Measure.lintegral_bind P.aemeasurable h2.aemeasurable]
  exact lintegral_congr fun x ↦ lintegral_mul_comp_shift hP t hφ hG x

/-! ### The accumulated rate is almost surely determined by the past -/

/-- For an adapted process `X` which is measurable in the pair of the time and the path, and a
bounded measurable `h ≥ 0`, the accumulated rate `∫_0^t h(X_s) ds` is almost surely equal to a
variable which is measurable for `𝓕 t`. The process need not be progressive. -/
theorem exists_measurable_ae_eq_setLIntegral_Iic (hXa : Adapted 𝓕 X) (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) {h : S → ℝ≥0∞}
    (hh : Measurable h) {C : ℝ≥0} (hC : ∀ x, h x ≤ C) (t : ℝ≥0) (Q : Measure Ω) [IsFiniteMeasure Q] :
    ∃ Y : Ω → ℝ≥0∞, Measurable[𝓕 t] Y ∧ (fun ω ↦ ∫⁻ s in Set.Iic t, h (X s ω) ∂lebesgueNNReal) =ᵐ[Q] Y := by
  let ν : Measure ℝ≥0 := lebesgueNNReal.restrict (Set.Iic t)
  have hν : IsFiniteMeasure ν := ⟨by
    simp only [ν, Measure.restrict_apply_univ, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
    exact ENNReal.coe_lt_top⟩
  let a : Ω → ℝ≥0 → ℝ := fun ω s ↦ (h (X s ω)).toReal
  have hhX : Measurable fun p : Ω × ℝ≥0 ↦ h (X p.2 p.1) := hh.comp (hX.comp measurable_swap)
  have ha : Measurable fun p : Ω × ℝ≥0 ↦ a p.1 p.2 := hhX.ennreal_toReal
  have hab : ∀ ω s, ‖a ω s‖ ≤ C := fun ω s ↦ by
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_coe_of_le_coe (hC _)
  let L : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ s, h (X s ω) ∂ν
  have hLm : Measurable L := (measurable_ratePotential_weight hX hh).comp (measurable_const.prodMk measurable_id)
  have hLle : ∀ ω, L ω ≤ ((C * t : ℝ≥0) : ℝ≥0∞) := fun ω ↦ by
    calc L ω ≤ ∫⁻ _, (C : ℝ≥0∞) ∂ν := lintegral_mono fun s ↦ hC _
      _ = ((C * t : ℝ≥0) : ℝ≥0∞) := by
        rw [lintegral_const, Measure.restrict_apply_univ, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic, ENNReal.coe_mul]
  let A : Ω → ℝ := fun ω ↦ (L ω).toReal
  have hAm : Measurable A := hLm.ennreal_toReal
  have hAb : ∀ ω, |A ω| ≤ (C * t : ℝ≥0) := fun ω ↦ by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_coe_of_le_coe (hLle ω)
  have hAint : ∀ ω, A ω = ∫ s, a ω s ∂ν := fun ω ↦
    (integral_toReal (hhX.comp (measurable_const.prodMk measurable_id)).aemeasurable
      (Eventually.of_forall fun s ↦ (hC _).trans_lt ENNReal.coe_lt_top)).symm
  have hAi : Integrable A Q := Integrable.of_bound hAm.aestronglyMeasurable (C * t : ℝ≥0) (Eventually.of_forall hAb)
  let Y : Ω → ℝ := Q[A | 𝓕 t]
  have hYs : StronglyMeasurable[𝓕 t] Y := stronglyMeasurable_condExp
  have hYi : Integrable Y Q := integrable_condExp
  have hYb : ∀ᵐ ω ∂Q, ‖Y ω‖ ≤ (C * t : ℝ≥0) := ae_bdd_abs_condExp_of_ae_bdd_abs (Eventually.of_forall hAb)
  have hZi : Integrable (fun ω ↦ A ω - Y ω) Q := hAi.sub hYi
  -- `A - Y` is orthogonal to the bounded variables of the past
  have horth : ∀ (W : Ω → ℝ) (K : ℝ), StronglyMeasurable[𝓕 t] W → (∀ᵐ ω ∂Q, ‖W ω‖ ≤ K) → ∫ ω, (A ω - Y ω) * W ω ∂Q = 0 := by
    intro W K hW hWb
    have hW' : AEStronglyMeasurable W Q := (hW.mono (𝓕.le t)).aestronglyMeasurable
    have h1 : Integrable (fun ω ↦ A ω * W ω) Q := hAi.mul_bdd hW' hWb
    have h2 : Integrable (fun ω ↦ Y ω * W ω) Q := hYi.mul_bdd hW' hWb
    have h3 : ∫ ω, A ω * W ω ∂Q = ∫ ω, Y ω * W ω ∂Q := by
      calc ∫ ω, A ω * W ω ∂Q = ∫ ω, (Q[A * W | 𝓕 t]) ω ∂Q := (integral_condExp (𝓕.le t)).symm
        _ = ∫ ω, Y ω * W ω ∂Q := integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hW h1 hAi)
    simp only [sub_mul]
    rw [integral_sub h1 h2, h3, sub_self]
  have hZA : ∫ ω, (A ω - Y ω) * A ω ∂Q = 0 := by
    have hint : Integrable (Function.uncurry fun (ω : Ω) (s : ℝ≥0) ↦ (A ω - Y ω) * a ω s) (Q.prod ν) :=
      (hZi.comp_fst ν).mul_bdd (c := C) ha.aestronglyMeasurable (Eventually.of_forall fun p ↦ hab p.1 p.2)
    calc ∫ ω, (A ω - Y ω) * A ω ∂Q = ∫ ω, ∫ s, (A ω - Y ω) * a ω s ∂ν ∂Q := by
          refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
          simp only
          rw [integral_const_mul, ← hAint]
      _ = ∫ s, ∫ ω, (A ω - Y ω) * a ω s ∂Q ∂ν := integral_integral_swap hint
      _ = ∫ s, (0 : ℝ) ∂ν := by
          refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
          have hs' : Measurable[𝓕 t] fun ω ↦ a ω s :=
            (hh.comp ((hXa s).mono (𝓕.mono hs) le_rfl)).ennreal_toReal
          exact horth _ C hs'.stronglyMeasurable (Eventually.of_forall fun ω ↦ hab ω s)
      _ = 0 := integral_zero _ _
  have hZY : ∫ ω, (A ω - Y ω) * Y ω ∂Q = 0 := horth Y _ hYs hYb
  have hAY : A =ᵐ[Q] Y := by
    have hi1 : Integrable (fun ω ↦ (A ω - Y ω) * A ω) Q := hZi.mul_bdd hAm.aestronglyMeasurable (Eventually.of_forall hAb)
    have hi2 : Integrable (fun ω ↦ (A ω - Y ω) * Y ω) Q := hZi.mul_bdd hYi.aestronglyMeasurable hYb
    have hsq : (fun ω ↦ (A ω - Y ω) * (A ω - Y ω)) = fun ω ↦ (A ω - Y ω) * A ω - (A ω - Y ω) * Y ω := by
      funext ω
      ring
    have h0 : ∫ ω, (A ω - Y ω) * (A ω - Y ω) ∂Q = 0 := by
      rw [hsq, integral_sub hi1 hi2, hZA, hZY, sub_zero]
    have hi : Integrable (fun ω ↦ (A ω - Y ω) * (A ω - Y ω)) Q := by
      rw [hsq]
      exact hi1.sub hi2
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω ↦ mul_self_nonneg _) hi).1 h0] with ω hω
    exact sub_eq_zero.1 (mul_self_eq_zero.1 hω)
  refine ⟨fun ω ↦ ENNReal.ofReal (Y ω), hYs.measurable.ennreal_ofReal, ?_⟩
  filter_upwards [hAY] with ω hω
  rw [← hω]
  exact (ENNReal.ofReal_toReal ((hLle ω).trans_lt ENNReal.coe_lt_top).ne).symm

/-! ### The composition of two potentials -/

/-- The potential integral of the shifted path:
`(∫_0^∞ exp(-A_r) f(X_r) dr) ∘ θ_t = ∫_t^∞ exp(-(A_u - A_t)) f(X_u) du`. -/
private lemma lintegral_exp_neg_comp_shift (hP : IsMarkovFamily X 𝓕 θ P) (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) {q f : S → ℝ≥0∞}
    (hq : Measurable q) (hf : Measurable f) {C : ℝ≥0} (hC : ∀ x, q x ≤ C) (t : ℝ≥0) (ω : Ω) :
    ∫⁻ r, EReal.exp (-((∫⁻ s in Set.Iic r, q (X s (θ t ω)) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X r (θ t ω)) ∂lebesgueNNReal =
      ∫⁻ u in Set.Ici t, EReal.exp (-(((∫⁻ s in Set.Iic u, q (X s ω) ∂lebesgueNNReal) -
        ∫⁻ s in Set.Iic t, q (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X u ω) ∂lebesgueNNReal := by
  have hsec : Measurable fun u : ℝ≥0 ↦ (u, ω) := measurable_id.prodMk measurable_const
  have hA : Measurable fun u : ℝ≥0 ↦ ∫⁻ s in Set.Iic u, q (X s ω) ∂lebesgueNNReal := (measurable_ratePotential_weight hX hq).comp hsec
  have hF : Measurable fun u : ℝ≥0 ↦ EReal.exp (-(((∫⁻ s in Set.Iic u, q (X s ω) ∂lebesgueNNReal) -
      ∫⁻ s in Set.Iic t, q (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X u ω) :=
    (Kallenberg.Internal.PointProcesses.expNegENN_antitone.measurable.comp (hA.sub_const _)).mul (hf.comp (hX.comp hsec))
  have hfin : ∫⁻ s in Set.Iic t, q (X s ω) ∂lebesgueNNReal ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := (C : ℝ≥0∞) * t) (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) ?_
    calc ∫⁻ s in Set.Iic t, q (X s ω) ∂lebesgueNNReal ≤ ∫⁻ _ in Set.Iic t, (C : ℝ≥0∞) ∂lebesgueNNReal := lintegral_mono fun s ↦ hC _
      _ = C * t := by rw [setLIntegral_const, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
  rw [← lintegral_lebesgueNNReal_add_right hF t]
  refine lintegral_congr fun r ↦ ?_
  simp only [hP.eval_shift]
  rw [setLIntegral_Iic_add (fun s ↦ q (X s ω)) r t, ENNReal.add_sub_cancel_left hfin]

/-- The composition of two potentials along the paths: for bounded rates `p` and `q`, with
`A = ∫ p(X)` and `B = ∫ q(X)`,
`U_p (g · U_q f)(x) = E_x ∫_0^∞ (∫_0^u exp(-A_t) g(X_t) exp(-(B_u - B_t)) dt) f(X_u) du`. -/
theorem ratePotential_mul_ratePotential (hP : IsMarkovFamily X 𝓕 θ P) (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) {p q g f : S → ℝ≥0∞}
    (hp : Measurable p) (hq : Measurable q) (hg : Measurable g) (hf : Measurable f) {C : ℝ≥0} (hpC : ∀ x, p x ≤ C) (hqC : ∀ x, q x ≤ C)
    (x : S) :
    ratePotential X P p (fun y ↦ g y * ratePotential X P q f y) x =
      ∫⁻ ω, ∫⁻ u, (∫⁻ t in Set.Iic u, EReal.exp (-((∫⁻ s in Set.Iic t, p (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * g (X t ω) *
        EReal.exp (-(((∫⁻ s in Set.Iic u, q (X s ω) ∂lebesgueNNReal) -
          ∫⁻ s in Set.Iic t, q (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) ∂lebesgueNNReal) * f (X u ω) ∂lebesgueNNReal ∂P x := by
  have := hP.isMarkovKernel
  have hXt (t : ℝ≥0) : Measurable (X t) := (hP.adapted t).mono (𝓕.le t) le_rfl
  let A : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω ↦ ∫⁻ s in Set.Iic t, p (X s ω) ∂lebesgueNNReal
  let B : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω ↦ ∫⁻ s in Set.Iic t, q (X s ω) ∂lebesgueNNReal
  let e : ℝ≥0∞ → ℝ≥0∞ := fun a ↦ EReal.exp (-(a : EReal))
  have he : Measurable e := Kallenberg.Internal.PointProcesses.expNegENN_antitone.measurable
  have hA : Measurable fun z : ℝ≥0 × Ω ↦ A z.1 z.2 := measurable_ratePotential_weight hX hp
  have hB : Measurable fun z : ℝ≥0 × Ω ↦ B z.1 z.2 := measurable_ratePotential_weight hX hq
  let G : Ω → ℝ≥0∞ := fun ω ↦ ∫⁻ r, e (B r ω) * f (X r ω) ∂lebesgueNNReal
  have hG : Measurable G := (measurable_ratePotential_integrand hX hq hf).lintegral_prod_left'
  have hV : Measurable fun y ↦ ratePotential X P q f y := measurable_ratePotential hX hq hf
  -- the integrand in the three variables
  let J : ℝ≥0 → Ω → ℝ≥0 → ℝ≥0∞ := fun t ω u ↦ (e (A t ω) * g (X t ω)) * (Set.Ici t).indicator (fun u ↦ e (B u ω - B t ω) * f (X u ω)) u
  have hJ : Measurable fun z : (ℝ≥0 × Ω) × ℝ≥0 ↦ J z.1.1 z.1.2 z.2 := by
    have hu : Measurable fun z : (ℝ≥0 × Ω) × ℝ≥0 ↦ (z.2, z.1.2) := measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    have h1 : Measurable fun z : (ℝ≥0 × Ω) × ℝ≥0 ↦ e (A z.1.1 z.1.2) * g (X z.1.1 z.1.2) :=
      ((he.comp hA).mul (hg.comp hX)).comp measurable_fst
    have h2 : Measurable fun z : (ℝ≥0 × Ω) × ℝ≥0 ↦ e (B z.2 z.1.2 - B z.1.1 z.1.2) * f (X z.2 z.1.2) :=
      (he.comp ((hB.comp hu).sub (hB.comp measurable_fst))).mul ((hf.comp hX).comp hu)
    have hset : MeasurableSet {z : (ℝ≥0 × Ω) × ℝ≥0 | z.1.1 ≤ z.2} := measurableSet_le (measurable_fst.comp measurable_fst) measurable_snd
    have h3 : (fun z : (ℝ≥0 × Ω) × ℝ≥0 ↦ J z.1.1 z.1.2 z.2) = fun z ↦ (e (A z.1.1 z.1.2) * g (X z.1.1 z.1.2)) *
        ({z : (ℝ≥0 × Ω) × ℝ≥0 | z.1.1 ≤ z.2}).indicator (fun z ↦ e (B z.2 z.1.2 - B z.1.1 z.1.2) * f (X z.2 z.1.2)) z := by
      funext z
      simp only [J, Set.indicator_apply, Set.mem_Ici, Set.mem_ofPred_eq]
    rw [h3]
    exact h1.mul (h2.indicator hset)
  -- the Markov property at a fixed time
  have hstep (t : ℝ≥0) : ∫⁻ ω, e (A t ω) * (g (X t ω) * ratePotential X P q f (X t ω)) ∂P x = ∫⁻ ω, ∫⁻ u, J t ω u ∂lebesgueNNReal ∂P x := by
    obtain ⟨Y, hY, hAY⟩ := exists_measurable_ae_eq_setLIntegral_Iic hP.adapted hX hp hpC t (P x)
    have hφ : Measurable[𝓕 t] fun ω ↦ e (Y ω) * g (X t ω) := (he.comp hY).mul (hg.comp (hP.adapted t))
    calc ∫⁻ ω, e (A t ω) * (g (X t ω) * ratePotential X P q f (X t ω)) ∂P x
        = ∫⁻ ω, (e (Y ω) * g (X t ω)) * ∫⁻ ω', G ω' ∂P (X t ω) ∂P x := by
          refine lintegral_congr_ae ?_
          filter_upwards [hAY] with ω hω
          have hω' : A t ω = Y ω := hω
          rw [hω', ← mul_assoc]
          rfl
      _ = ∫⁻ ω, (e (Y ω) * g (X t ω)) * G (θ t ω) ∂P x := (lintegral_mul_comp_shift hP t hφ hG x).symm
      _ = ∫⁻ ω, ∫⁻ u, J t ω u ∂lebesgueNNReal ∂P x := by
          refine lintegral_congr_ae ?_
          filter_upwards [hAY] with ω hω
          have hω' : A t ω = Y ω := hω
          have hsec : Measurable fun u : ℝ≥0 ↦ (u, ω) := measurable_id.prodMk measurable_const
          have hm : Measurable fun u : ℝ≥0 ↦ e (B u ω - B t ω) * f (X u ω) :=
            (he.comp ((hB.comp hsec).sub_const _)).mul (hf.comp (hX.comp hsec))
          have hGθ : G (θ t ω) = ∫⁻ u in Set.Ici t, e (B u ω - B t ω) * f (X u ω) ∂lebesgueNNReal :=
            lintegral_exp_neg_comp_shift hP hX hq hf hqC t ω
          simp only [J]
          rw [lintegral_const_mul _ (hm.indicator measurableSet_Ici), lintegral_indicator measurableSet_Ici, hGθ, hω']
  calc ratePotential X P p (fun y ↦ g y * ratePotential X P q f y) x
      = ∫⁻ ω, ∫⁻ t, e (A t ω) * (g (X t ω) * ratePotential X P q f (X t ω)) ∂lebesgueNNReal ∂P x := rfl
    _ = ∫⁻ t, ∫⁻ ω, e (A t ω) * (g (X t ω) * ratePotential X P q f (X t ω)) ∂P x ∂lebesgueNNReal :=
        lintegral_lintegral_swap ((measurable_ratePotential_integrand hX hp (hg.mul hV)).comp measurable_swap).aemeasurable
    _ = ∫⁻ t, ∫⁻ ω, ∫⁻ u, J t ω u ∂lebesgueNNReal ∂P x ∂lebesgueNNReal := lintegral_congr hstep
    _ = ∫⁻ ω, ∫⁻ t, ∫⁻ u, J t ω u ∂lebesgueNNReal ∂lebesgueNNReal ∂P x :=
        lintegral_lintegral_swap (Measurable.lintegral_prod_right' hJ).aemeasurable
    _ = _ := by
        refine lintegral_congr fun ω ↦ ?_
        have hsec : Measurable fun t : ℝ≥0 ↦ (t, ω) := measurable_id.prodMk measurable_const
        have hBω : Measurable fun t : ℝ≥0 ↦ B t ω := hB.comp hsec
        exact lintegral_mul_lintegral_indicator_Ici ((he.comp (hA.comp hsec)).mul (hg.comp (hX.comp hsec)))
          (he.comp ((hBω.comp measurable_snd).sub (hBω.comp measurable_fst))) (hf.comp (hX.comp hsec))

end Markov

/-! ### The resolvent equation -/

section Resolvent

variable {S Ω : Type*} [MeasurableSpace S] {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m} {θ : ℝ≥0 → Ω → Ω}
  {P : Kernel S Ω} {f h k : S → ℝ≥0∞}

/-- If `exp(-K_u) = exp(-H_u) + I_u` along every path, then
`U_k f = U_h f + E_x ∫_0^∞ I_u f(X_u) du`. -/
private lemma ratePotential_eq_add_of_forall_eq_add (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) (hf : Measurable f) (hh : Measurable h)
    (I : Ω → ℝ≥0 → ℝ≥0∞)
    (hI : ∀ ω u, EReal.exp (-((∫⁻ s in Set.Iic u, k (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) =
      EReal.exp (-((∫⁻ s in Set.Iic u, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) + I ω u) (x : S) :
    ratePotential X P k f x = ratePotential X P h f x + ∫⁻ ω, ∫⁻ u, I ω u * f (X u ω) ∂lebesgueNNReal ∂P x := by
  have hm := measurable_ratePotential_integrand hX hh hf
  simp only [ratePotential]
  rw [← lintegral_add_left hm.lintegral_prod_left']
  refine lintegral_congr fun ω ↦ ?_
  have hmω : Measurable fun u : ℝ≥0 ↦
      EReal.exp (-((∫⁻ s in Set.Iic u, h (X s ω) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) * f (X u ω) :=
    hm.comp (measurable_id.prodMk measurable_const)
  refine Eq.trans ?_ (lintegral_add_left hmω _)
  refine lintegral_congr fun u ↦ ?_
  rw [hI ω u, add_mul]

/-- [kallenberg2021], Lemma 26.13 (resolvent equation): for measurable functions `f ≥ 0` and
`h ≥ k ≥ 0` on `S`, where `h` is bounded,
`U_k f = U_h f + U_h (h - k) U_k f = U_h f + U_k (h - k) U_h f`. Here `U_h (h - k) U_k f` is `U_h`
applied to the product of `h - k` and `U_k f`. The values are in `[0, ∞]`, and `f` can be infinite.
The process is any Markov process which is measurable in the pair of the time and the path. -/
theorem ratePotential_eq_add_ratePotential (hP : IsMarkovFamily X 𝓕 θ P) (hX : Measurable fun p : ℝ≥0 × Ω ↦ X p.1 p.2) (hf : Measurable f)
    (hh : Measurable h) (hk : Measurable k) (hkh : ∀ x, k x ≤ h x) (hb : ∃ C : ℝ≥0, ∀ x, h x ≤ C) (x : S) :
    ratePotential X P k f x = ratePotential X P h f x + ratePotential X P h (fun y ↦ (h y - k y) * ratePotential X P k f y) x ∧
      ratePotential X P k f x = ratePotential X P h f x + ratePotential X P k (fun y ↦ (h y - k y) * ratePotential X P h f y) x := by
  obtain ⟨C, hC⟩ := hb
  have hkC : ∀ x, k x ≤ C := fun x ↦ (hkh x).trans (hC x)
  have hsec (ω : Ω) : Measurable fun t : ℝ≥0 ↦ X t ω := hX.comp (measurable_id.prodMk measurable_const)
  have hd : Measurable fun y ↦ h y - k y := hh.sub hk
  constructor
  · rw [ratePotential_mul_ratePotential hP hX hh hk hd hf hC hkC x]
    exact ratePotential_eq_add_of_forall_eq_add hX hf hh _ (fun ω u ↦ expNeg_add_setLIntegral_mul_expNeg (hh.comp (hsec ω))
      (hk.comp (hsec ω)) (fun t ↦ hC _) (fun t ↦ hkh _) u) x
  · rw [ratePotential_mul_ratePotential hP hX hk hh hd hf hkC hC x]
    exact ratePotential_eq_add_of_forall_eq_add hX hf hh _ (fun ω u ↦ expNeg_add_setLIntegral_mul_exp (hh.comp (hsec ω))
      (hk.comp (hsec ω)) (fun t ↦ hC _) (fun t ↦ hkh _) u) x

end Resolvent

end Kallenberg.Internal.ErgodicTheory
