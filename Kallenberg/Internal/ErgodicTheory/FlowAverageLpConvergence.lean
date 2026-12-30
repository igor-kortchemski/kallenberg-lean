/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.FlowErgodicAverages
public import Kallenberg.Internal.Measure.Integration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Auxiliary results

[kallenberg2021], 25.9: integrable functions of any sign, and convergence in L^p.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.PointwiseErgodicTheorem`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.ErgodicTheory

section Helpers

variable {S : Type*} [MeasurableSpace S]

/-- If a measurable flow preserves a measure `μ` and a measurable set `N` is `μ`-null, then for
`μ`-almost every `x`, the orbit `s ↦ T s x` visits `N` only on a `lebesgueNNReal`-null set of times.
-/
private theorem ae_ae_notMem_of_measurePreserving_flow {T : ℝ≥0 → S → S} (hT : IsMeasurableFlow T)
    {μ : Measure S} [SFinite μ] (hμ : ∀ t, MeasurePreserving (T t) μ μ) {N : Set S} (hNm : MeasurableSet N)
    (hN0 : μ N = 0) :
    ∀ᵐ x ∂μ, ∀ᵐ s ∂lebesgueNNReal, T s x ∉ N := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let P : S → ℝ≥0 → Prop := fun x s ↦ T s x ∉ N
  have hmeas : MeasurableSet {p : S × ℝ≥0 | P p.1 p.2} :=
    (hT.measurable_uncurry hNm).compl
  refine (Measure.ae_ae_comm (μ := μ) (ν := lebesgueNNReal) (p := P) hmeas).2 ?_
  refine Filter.Eventually.of_forall fun s ↦ ?_
  have hpre : μ {x | ¬ P x s} = 0 := by
    have hset : {x | ¬ P x s} = (T s) ⁻¹' N := by
      ext x
      simp [P]
    rw [hset, ← MeasureTheory.Measure.map_apply (hμ s).measurable hNm, (hμ s).map_eq, hN0]
  exact ae_iff.2 hpre

/-- If two functions agree `μ`-almost everywhere, then along the orbits of a measure-preserving
measurable flow they agree for `μ`-almost every starting point and `lebesgueNNReal`-almost every
time. -/
private theorem flow_ae_eq_of_ae_eq {T : ℝ≥0 → S → S} (hT : IsMeasurableFlow T)
    {μ : Measure S} [SFinite μ] (hμ : ∀ t, MeasurePreserving (T t) μ μ) {f g : S → ℝ} (hfg : f =ᵐ[μ] g) :
    ∀ᵐ x ∂μ, ∀ᵐ s ∂lebesgueNNReal, f (T s x) = g (T s x) := by
  have hnull : μ {x | f x ≠ g x} = 0 := ae_iff.1 hfg
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null hnull
  filter_upwards [ae_ae_notMem_of_measurePreserving_flow hT hμ hNm hN0] with x hx
  filter_upwards [hx] with s hs
  by_contra hne
  exact hs (hsub hne)

/-- For a measurable nonnegative function `φ` on a state space with a measure-preserving measurable
flow, the integral over `x` of the time integral of `φ` along the orbit over `(0, t]` equals `t`
times the integral of `φ`. -/
private theorem lintegral_setLIntegral_orbit {T : ℝ≥0 → S → S} (hT : IsMeasurableFlow T)
    {μ : Measure S} [SFinite μ] (hμ : ∀ t, MeasurePreserving (T t) μ μ)
    {φ : S → ℝ≥0∞} (hφ : Measurable φ) (t : ℝ≥0) :
    ∫⁻ x, (∫⁻ s in Set.Ioc 0 t, φ (T s x) ∂lebesgueNNReal) ∂μ
      = (t : ℝ≥0∞) * ∫⁻ x, φ x ∂μ := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let F : S → ℝ≥0 → ℝ≥0∞ := fun x s =>
    (Set.Ioc 0 t).indicator (fun s ↦ φ (T s x)) s
  have hFmeas : Measurable (Function.uncurry F) := by
    have h1 : Measurable fun p : S × ℝ≥0 ↦ φ (T p.2 p.1) := hφ.comp hT.measurable_uncurry
    have h2 : MeasurableSet {p : S × ℝ≥0 | p.2 ∈ Set.Ioc 0 t} :=
      measurable_snd measurableSet_Ioc
    have h3 : Measurable (({p : S × ℝ≥0 | p.2 ∈ Set.Ioc 0 t}).indicator fun p => φ (T p.2 p.1)) :=
      h1.indicator h2
    convert h3 using 1
    ext p
    simp [F, Function.uncurry, Set.indicator]
  have hL : ∫⁻ x, (∫⁻ s in Set.Ioc 0 t, φ (T s x) ∂lebesgueNNReal) ∂μ
      = ∫⁻ x, ∫⁻ s, F x s ∂lebesgueNNReal ∂μ := by
    refine lintegral_congr fun x ↦ ?_
    rw [← lintegral_indicator measurableSet_Ioc]
  have hswap : ∫⁻ x, ∫⁻ s, F x s ∂lebesgueNNReal ∂μ
      = ∫⁻ s, ∫⁻ x, F x s ∂μ ∂lebesgueNNReal :=
    lintegral_lintegral_swap hFmeas.aemeasurable
  rw [hL, hswap]
  have hinner : ∀ s : ℝ≥0, ∫⁻ x, F x s ∂μ
      = (Set.Ioc 0 t).indicator (fun _ ↦ ∫⁻ x, φ x ∂μ) s := by
    intro s
    by_cases hs : s ∈ Set.Ioc 0 t
    · have hFs : (fun x ↦ F x s) = fun x ↦ φ (T s x) := by
        funext x
        simp [F, hs]
      rw [hFs, Set.indicator_of_mem hs]
      rw [← lintegral_map (hf := hφ) (hg := (hμ s).measurable), (hμ s).map_eq]
    · have hFs : (fun x ↦ F x s) = fun _ ↦ 0 := by
        funext x
        simp [F, hs]
      rw [hFs, Set.indicator_of_notMem hs]
      simp
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, lebesgueNNReal_Ioc_zero]
  ring

/-- Almost surely, all the integrals over `(0, t]` along the orbit of a measurable integrable real
function exist. -/
private theorem ae_forall_integrableOn_orbit {T : ℝ≥0 → S → S} (hT : IsMeasurableFlow T)
    {μ : Measure S} [IsProbabilityMeasure μ] (hμ : ∀ t, MeasurePreserving (T t) μ μ)
    {g : S → ℝ} (hg : Measurable g) (hgint : Integrable g μ) :
    ∀ᵐ x ∂μ, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ g (T s x)) (Set.Ioc 0 t) lebesgueNNReal := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hmeas_orbit : ∀ x, Measurable fun s : ℝ≥0 ↦ g (T s x) := fun x ↦
    hg.comp (hT.measurable_uncurry.comp (measurable_const.prodMk measurable_id))
  have hfin_nat : ∀ n : ℕ, ∀ᵐ x ∂μ,
      (∫⁻ s in Set.Ioc 0 (n : ℝ≥0), ‖g (T s x)‖ₑ ∂lebesgueNNReal) < ∞ := by
    intro n
    have hFmeas : Measurable fun x ↦ ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), ‖g (T s x)‖ₑ ∂lebesgueNNReal :=
      IsMeasurableFlow.measurable_setLIntegral hT hg.enorm (n : ℝ≥0)
    have hint : ∫⁻ x, (∫⁻ s in Set.Ioc 0 (n : ℝ≥0), ‖g (T s x)‖ₑ ∂lebesgueNNReal) ∂μ
        = (n : ℝ≥0∞) * ∫⁻ x, ‖g x‖ₑ ∂μ := by
      simpa using lintegral_setLIntegral_orbit hT hμ hg.enorm (n : ℝ≥0)
    have hlt : ∫⁻ x, (∫⁻ s in Set.Ioc 0 (n : ℝ≥0), ‖g (T s x)‖ₑ ∂lebesgueNNReal) ∂μ < ∞ := by
      rw [hint]
      exact ENNReal.mul_lt_top (by simp) hgint.2
    exact ae_lt_top hFmeas hlt.ne
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ,
      (∫⁻ s in Set.Ioc 0 (n : ℝ≥0), ‖g (T s x)‖ₑ ∂lebesgueNNReal) < ∞ :=
    ae_all_iff.2 hfin_nat
  filter_upwards [hall] with x hx t
  obtain ⟨n, htn⟩ := exists_nat_ge t
  have hle : ∫⁻ s in Set.Ioc 0 t, ‖g (T s x)‖ₑ ∂lebesgueNNReal
      ≤ ∫⁻ s in Set.Ioc 0 (n : ℝ≥0), ‖g (T s x)‖ₑ ∂lebesgueNNReal :=
    lintegral_mono_set (Set.Ioc_subset_Ioc_right htn)
  refine ⟨(hmeas_orbit x).aestronglyMeasurable, ?_⟩
  exact hle.trans_lt (hx n)

/-- The orbit integral `x ↦ ∫_0^t f(T_s x) ds` of a measurable real function is strongly measurable.
-/
private theorem stronglyMeasurable_setIntegral_orbit {T : ℝ≥0 → S → S} (hT : IsMeasurableFlow T)
    {f : S → ℝ} (hf : Measurable f) (t : ℝ≥0) :
    StronglyMeasurable fun x ↦ ∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let F : S × ℝ≥0 → ℝ := fun p => (Set.Ioc 0 t).indicator (fun s ↦ f (T s p.1)) p.2
  have hFmeas : Measurable F := by
    have h1 : Measurable fun p : S × ℝ≥0 ↦ f (T p.2 p.1) := hf.comp hT.measurable_uncurry
    have h2 : MeasurableSet {p : S × ℝ≥0 | p.2 ∈ Set.Ioc 0 t} := measurable_snd measurableSet_Ioc
    have h3 : Measurable (({p : S × ℝ≥0 | p.2 ∈ Set.Ioc 0 t}).indicator fun p => f (T p.2 p.1)) :=
      h1.indicator h2
    convert h3 using 1
    ext p
    simp [F, Set.indicator]
  have hF : StronglyMeasurable F := hFmeas.stronglyMeasurable
  have hInt : StronglyMeasurable fun x ↦ ∫ s, F (x, s) ∂lebesgueNNReal :=
    hF.integral_prod_right'
  have hEq : (fun x ↦ ∫ s, F (x, s) ∂lebesgueNNReal)
      = fun x ↦ ∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal := by
    funext x
    exact integral_indicator measurableSet_Ioc (f := fun s => f (T s x))
  rwa [hEq] at hInt

/-- Step for the almost sure convergence in [kallenberg2021], Corollary 25.9, on the space of the
flow: for a measurable integrable real function `g`, almost surely all the integrals over `(0, t]`
along the orbit exist, and the averages converge to the conditional expectation given the jointly
invariant sets. -/
private theorem IsMeasurableFlow.ae_integrableOn_and_tendsto_inv_mul_setIntegral_condExp
    {T : ℝ≥0 → S → S} {μ : Measure S} [IsProbabilityMeasure μ]
    (hT : IsMeasurableFlow T) (hμ : ∀ t, MeasurePreserving (T t) μ μ)
    {g : S → ℝ} (hg : Measurable g) (hgint : Integrable g μ) :
    ∀ᵐ x ∂μ, (∀ t : ℝ≥0, IntegrableOn (fun s ↦ g (T s x)) (Set.Ioc 0 t) lebesgueNNReal) ∧
      Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, g (T s x) ∂lebesgueNNReal) atTop
        (𝓝 (μ[g | MeasurableSpace.jointInvariants T] x)) := by
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  let gpos : S → ℝ := fun x ↦ max (g x) 0
  let gneg : S → ℝ := fun x ↦ max (-g x) 0
  have hgpos_int : Integrable gpos μ := hgint.pos_part
  have hgneg_int : Integrable gneg μ := hgint.neg_part
  have hGpos_meas : Measurable fun x ↦ ENNReal.ofReal (g x) := hg.ennreal_ofReal
  have hGneg_meas : Measurable fun x ↦ ENNReal.ofReal (-g x) := hg.neg.ennreal_ofReal
  have hpos_conv := IsMeasurableFlow.ae_tendsto_inv_mul_setLIntegral_condLExp (μ := μ) hT hμ hGpos_meas
  have hneg_conv := IsMeasurableFlow.ae_tendsto_inv_mul_setLIntegral_condLExp (μ := μ) hT hμ hGneg_meas
  have hGpos_eq : (fun x ↦ ENNReal.ofReal (g x)) = fun x ↦ ENNReal.ofReal (gpos x) := by
    funext x
    by_cases hx : 0 ≤ g x
    · rw [show gpos x = g x from max_eq_left hx]
    · have hx' : g x ≤ 0 := le_of_lt (not_le.mp hx)
      have h1 : gpos x = 0 := max_eq_right hx'
      rw [h1, ENNReal.ofReal_eq_zero.mpr hx']
      simp
  have hGneg_eq : (fun x ↦ ENNReal.ofReal (-g x)) = fun x ↦ ENNReal.ofReal (gneg x) := by
    funext x
    by_cases hx : 0 ≤ -g x
    · rw [show gneg x = -g x from max_eq_left hx]
    · have hx' : -g x ≤ 0 := le_of_lt (not_le.mp hx)
      have h1 : gneg x = 0 := max_eq_right hx'
      rw [h1, ENNReal.ofReal_eq_zero.mpr hx']
      simp
  have hLpos_eq : μ⁻[fun x ↦ ENNReal.ofReal (g x) | (MeasurableSpace.jointInvariants T)] =ᵐ[μ] fun x ↦ ENNReal.ofReal (μ[gpos | (MeasurableSpace.jointInvariants T)] x) := by
    calc μ⁻[fun x ↦ ENNReal.ofReal (g x) | (MeasurableSpace.jointInvariants T)]
        = μ⁻[fun x ↦ ENNReal.ofReal (gpos x) | (MeasurableSpace.jointInvariants T)] := by rw [hGpos_eq]
      _ =ᵐ[μ] fun x ↦ ENNReal.ofReal (μ[gpos | (MeasurableSpace.jointInvariants T)] x) :=
        condLExp_ofReal (MeasurableSpace.jointInvariants T) hgpos_int (Filter.Eventually.of_forall fun x ↦ le_max_right _ _)
  have hLneg_eq : μ⁻[fun x ↦ ENNReal.ofReal (-g x) | (MeasurableSpace.jointInvariants T)] =ᵐ[μ] fun x ↦ ENNReal.ofReal (μ[gneg | (MeasurableSpace.jointInvariants T)] x) := by
    calc μ⁻[fun x ↦ ENNReal.ofReal (-g x) | (MeasurableSpace.jointInvariants T)]
        = μ⁻[fun x ↦ ENNReal.ofReal (gneg x) | (MeasurableSpace.jointInvariants T)] := by rw [hGneg_eq]
      _ =ᵐ[μ] fun x ↦ ENNReal.ofReal (μ[gneg | (MeasurableSpace.jointInvariants T)] x) :=
        condLExp_ofReal (MeasurableSpace.jointInvariants T) hgneg_int (Filter.Eventually.of_forall fun x ↦ le_max_right _ _)
  have hcond_decomp : μ[g | (MeasurableSpace.jointInvariants T)] =ᵐ[μ] μ[gpos | (MeasurableSpace.jointInvariants T)] - μ[gneg | (MeasurableSpace.jointInvariants T)] := by
    have hsub := condExp_sub hgpos_int hgneg_int (MeasurableSpace.jointInvariants T)
    have hg_eq : g = gpos - gneg := by
      funext x
      by_cases hx : 0 ≤ g x
      · have h1 : gpos x = g x := max_eq_left hx
        have h2 : gneg x = 0 := max_eq_right (by linarith : -g x ≤ 0)
        simp [h1, h2]
      · have hx' : g x ≤ 0 := le_of_lt (not_le.mp hx)
        have h1 : gpos x = 0 := max_eq_right hx'
        have h2 : gneg x = -g x := max_eq_left (by linarith : 0 ≤ -g x)
        simp [h1, h2]
    rw [hg_eq]
    exact hsub
  have hpos_nonneg : 0 ≤ᵐ[μ] μ[gpos | (MeasurableSpace.jointInvariants T)] :=
    condExp_nonneg (Filter.Eventually.of_forall fun x ↦ le_max_right _ _)
  have hneg_nonneg : 0 ≤ᵐ[μ] μ[gneg | (MeasurableSpace.jointInvariants T)] :=
    condExp_nonneg (Filter.Eventually.of_forall fun x ↦ le_max_right _ _)
  have hint := ae_forall_integrableOn_orbit hT hμ hg hgint
  filter_upwards [hint, hpos_conv, hneg_conv, hLpos_eq, hLneg_eq, hcond_decomp, hpos_nonneg, hneg_nonneg]
    with x hintx hposx hnegx hLposx hLnegx hcondx hpos_nonnegx hneg_nonnegx
  let A : ℝ≥0 → ℝ≥0∞ := fun t ↦
    ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (g (T s x)) ∂lebesgueNNReal
  let B : ℝ≥0 → ℝ≥0∞ := fun t ↦
    ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (-g (T s x)) ∂lebesgueNNReal
  have hreal_eq : ∀ t : ℝ≥0, t ≠ 0 →
      (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, g (T s x) ∂lebesgueNNReal
        = ENNReal.toReal ((t : ℝ≥0∞)⁻¹ * A t) - ENNReal.toReal ((t : ℝ≥0∞)⁻¹ * B t) := by
    intro t ht
    have hint' : IntegrableOn (fun s ↦ g (T s x)) (Set.Ioc 0 t) lebesgueNNReal := hintx t
    have hpart := integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (μ := lebesgueNNReal.restrict (Set.Ioc 0 t)) (f := fun s ↦ g (T s x)) hint'
    rw [hpart]
    have hA : A t = ∫⁻ s, ENNReal.ofReal (g (T s x)) ∂(lebesgueNNReal.restrict (Set.Ioc 0 t)) := rfl
    have hB : B t = ∫⁻ s, ENNReal.ofReal (-g (T s x)) ∂(lebesgueNNReal.restrict (Set.Ioc 0 t)) := rfl
    rw [hA, hB]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp only [ENNReal.toReal_inv]
    rw [ENNReal.coe_toReal]
    ring
  have hLpos_fin : μ⁻[fun x ↦ ENNReal.ofReal (g x) | (MeasurableSpace.jointInvariants T)] x ≠ ∞ := by
    rw [hLposx]
    exact ENNReal.ofReal_ne_top
  have hLneg_fin : μ⁻[fun x ↦ ENNReal.ofReal (-g x) | (MeasurableSpace.jointInvariants T)] x ≠ ∞ := by
    rw [hLnegx]
    exact ENNReal.ofReal_ne_top
  have hA_real : Tendsto (fun t : ℝ≥0 ↦ ENNReal.toReal ((t : ℝ≥0∞)⁻¹ * A t)) atTop
      (𝓝 (ENNReal.toReal (μ⁻[fun x ↦ ENNReal.ofReal (g x) | (MeasurableSpace.jointInvariants T)] x))) :=
    (ENNReal.tendsto_toReal hLpos_fin).comp hposx
  have hB_real : Tendsto (fun t : ℝ≥0 ↦ ENNReal.toReal ((t : ℝ≥0∞)⁻¹ * B t)) atTop
      (𝓝 (ENNReal.toReal (μ⁻[fun x ↦ ENNReal.ofReal (-g x) | (MeasurableSpace.jointInvariants T)] x))) :=
    (ENNReal.tendsto_toReal hLneg_fin).comp hnegx
  have hdiff := hA_real.sub hB_real
  have hlim_eq : ENNReal.toReal (μ⁻[fun x ↦ ENNReal.ofReal (g x) | (MeasurableSpace.jointInvariants T)] x) -
      ENNReal.toReal (μ⁻[fun x ↦ ENNReal.ofReal (-g x) | (MeasurableSpace.jointInvariants T)] x) = μ[g | (MeasurableSpace.jointInvariants T)] x := by
    rw [hLposx, hLnegx, ENNReal.toReal_ofReal hpos_nonnegx, ENNReal.toReal_ofReal hneg_nonnegx]
    have hcondx' : μ[g | MeasurableSpace.jointInvariants T] x =
        μ[gpos | MeasurableSpace.jointInvariants T] x - μ[gneg | MeasurableSpace.jointInvariants T] x := by
      simpa only [Pi.sub_apply] using hcondx
    exact hcondx'.symm
  have hcongr : (fun t : ℝ≥0 ↦ ENNReal.toReal ((t : ℝ≥0∞)⁻¹ * A t) -
      ENNReal.toReal ((t : ℝ≥0∞)⁻¹ * B t))
      =ᶠ[atTop] fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, g (T s x) ∂lebesgueNNReal := by
    filter_upwards [eventually_ne_atTop (0 : ℝ≥0)] with t ht
    exact (hreal_eq t ht).symm
  rw [hlim_eq] at hdiff
  exact ⟨hintx, hdiff.congr' hcongr⟩

/-- The orbit average `f ↦ (t⁻¹ ∫_0^t f(T_s ·) ds)` is a contraction on `L^p(μ)` for `1 ≤ p < ∞`. -/
private theorem eLpNorm_inv_mul_setIntegral_le {T : ℝ≥0 → S → S} {μ : Measure S} [IsProbabilityMeasure μ]
    (hT : IsMeasurableFlow T) (hμ : ∀ t, MeasurePreserving (T t) μ μ)
    {f : S → ℝ} (hf : Measurable f) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) (t : ℝ≥0) :
    eLpNorm (fun x ↦ (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal) p μ ≤ eLpNorm f p μ := by
  by_cases ht : t = 0
  · subst ht
    have hzero : (fun x : S ↦ ((0 : ℝ≥0) : ℝ)⁻¹ * ∫ s in Set.Ioc 0 0, f (T s x) ∂lebesgueNNReal) = 0 := by
      funext x
      simp
    rw [hzero, eLpNorm_zero]
    exact zero_le
  · have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    let q : ℝ := p.toReal
    have hq1 : 1 ≤ q := by
      change 1 ≤ p.toReal
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono hp' hp
    have hq0 : 0 < q := zero_lt_one.trans_le hq1
    let F : S → ℝ := fun x ↦ ∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal
    have hF_smeas : StronglyMeasurable F := stronglyMeasurable_setIntegral_orbit hT hf t
    have hF_meas : AEStronglyMeasurable F μ := hF_smeas.aestronglyMeasurable
    let h : ℝ≥0 → S → ℝ≥0∞ := fun s x => (Set.Ioc 0 t).indicator (fun s ↦ ‖f (T s x)‖ₑ) s
    have hh_meas : Measurable (Function.uncurry h) := by
      have h1 : Measurable fun p : ℝ≥0 × S => ‖f (T p.1 p.2)‖ₑ :=
        hf.enorm.comp (hT.measurable_uncurry.comp measurable_swap)
      have h2 : MeasurableSet {p : ℝ≥0 × S | p.1 ∈ Set.Ioc 0 t} := measurable_fst measurableSet_Ioc
      have h3 : Measurable (({p : ℝ≥0 × S | p.1 ∈ Set.Ioc 0 t}).indicator
          fun p => ‖f (T p.1 p.2)‖ₑ) := h1.indicator h2
      convert h3 using 1
      ext p
      simp [h, Function.uncurry, Set.indicator]
    have hinner_eq : ∀ x : S, (∫⁻ s in Set.Ioc 0 t, ‖f (T s x)‖ₑ ∂lebesgueNNReal)
        = ∫⁻ s, h s x ∂lebesgueNNReal := by
      intro x
      rw [← lintegral_indicator measurableSet_Ioc]
    have hRHS : ∫⁻ s : ℝ≥0, (∫⁻ x, h s x ^ q ∂μ) ^ (1 / q) ∂lebesgueNNReal
        = (t : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ^ (1 / q) := by
      let C : ℝ≥0∞ := ∫⁻ x, ‖f x‖ₑ ^ q ∂μ
      have hinner_x : ∀ s : ℝ≥0, ∫⁻ x, h s x ^ q ∂μ =
          (Set.Ioc 0 t).indicator (fun _ => C) s := by
        intro s
        by_cases hs : s ∈ Set.Ioc 0 t
        · have hpow : (fun x ↦ h s x ^ q) = fun x ↦ ‖f (T s x)‖ₑ ^ q := by
            funext x
            simp [h, hs]
          rw [hpow]
          have hψ : Measurable fun x : S => ‖f x‖ₑ ^ q := hf.enorm.pow_const q
          have hmap : ∫⁻ x, ‖f (T s x)‖ₑ ^ q ∂μ = ∫⁻ x, ‖f x‖ₑ ^ q ∂μ := by
            rw [← lintegral_map hψ (hμ s).measurable, (hμ s).map_eq]
          rw [hmap, Set.indicator_of_mem hs]
        · have hpow : (fun x ↦ h s x ^ q) = fun _ => (0 : ℝ≥0∞) := by
            funext x
            simp [h, hs, ENNReal.zero_rpow_of_pos hq0]
          rw [hpow, Set.indicator_of_notMem hs]
          simp
      have hpow_indicator : (fun s : ℝ≥0 => ((Set.Ioc 0 t).indicator (fun _ => C) s) ^ (1 / q))
          = (Set.Ioc 0 t).indicator (fun _ => C ^ (1 / q)) := by
        funext s
        by_cases hs : s ∈ Set.Ioc 0 t
        · simp [hs]
        · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs,
            ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq0)]
      simp_rw [hinner_x]
      rw [hpow_indicator, lintegral_indicator measurableSet_Ioc, setLIntegral_const,
        lebesgueNNReal_Ioc_zero, mul_comm]
    have hF_le : eLpNorm F p μ ≤ (t : ℝ≥0∞) * eLpNorm f p μ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' hF_meas]
      have h1 : (∫⁻ x, ‖F x‖ₑ ^ q ∂μ) ≤
          ∫⁻ x, (∫⁻ s in Set.Ioc 0 t, ‖f (T s x)‖ₑ ∂lebesgueNNReal) ^ q ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        have hnorm : ‖F x‖ₑ ≤ ∫⁻ s in Set.Ioc 0 t, ‖f (T s x)‖ₑ ∂lebesgueNNReal := by
          simpa only [F] using enorm_integral_le_lintegral_enorm
            (μ := lebesgueNNReal.restrict (Set.Ioc 0 t)) (fun s ↦ f (T s x))
        exact ENNReal.rpow_le_rpow hnorm hq0.le
      have h2 : (∫⁻ x, (∫⁻ s in Set.Ioc 0 t, ‖f (T s x)‖ₑ ∂lebesgueNNReal) ^ q ∂μ) ^ (1 / q)
          ≤ (t : ℝ≥0∞) * eLpNorm f p μ := by
        have hMink := lintegral_rpow_lintegral_le (μ := lebesgueNNReal) (ν := μ) (g := h) hh_meas hq1
        have hleft : (∫⁻ x, (∫⁻ s in Set.Ioc 0 t, ‖f (T s x)‖ₑ ∂lebesgueNNReal) ^ q ∂μ)
            = ∫⁻ x, (∫⁻ s, h s x ∂lebesgueNNReal) ^ q ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          rw [hinner_eq x]
        rw [hleft]
        calc (∫⁻ x, (∫⁻ s, h s x ∂lebesgueNNReal) ^ q ∂μ) ^ (1 / q)
            ≤ ∫⁻ s : ℝ≥0, (∫⁻ x, h s x ^ q ∂μ) ^ (1 / q) ∂lebesgueNNReal := hMink
          _ = (t : ℝ≥0∞) * (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ^ (1 / q) := hRHS
          _ = (t : ℝ≥0∞) * eLpNorm f p μ := by
              rw [← eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' hf.aestronglyMeasurable]
      calc (∫⁻ x, ‖F x‖ₑ ^ q ∂μ) ^ (1 / q)
          ≤ (∫⁻ x, (∫⁻ s in Set.Ioc 0 t, ‖f (T s x)‖ₑ ∂lebesgueNNReal) ^ q ∂μ) ^ (1 / q) :=
            ENNReal.rpow_le_rpow h1 (one_div_pos.mpr hq0).le
        _ ≤ (t : ℝ≥0∞) * eLpNorm f p μ := h2
    have hsmul : eLpNorm (fun x ↦ (t : ℝ)⁻¹ * F x) p μ = ‖(t : ℝ)⁻¹‖ₑ * eLpNorm F p μ := by
      have hc := eLpNorm_const_smul (t : ℝ)⁻¹ F p μ
      have hfun : ((t : ℝ)⁻¹ • F) = fun x : S => (t : ℝ)⁻¹ * F x := by
        funext x
        simp [Pi.smul_apply, smul_eq_mul]
      rwa [hfun] at hc
    have hnorm : ‖(t : ℝ)⁻¹‖ₑ = (t : ℝ≥0∞)⁻¹ := by
      rw [Real.enorm_eq_ofReal (inv_nonneg.mpr t.coe_nonneg), ← ENNReal.coe_inv ht,
        ← ENNReal.ofReal_coe_nnreal]
      congr 1
    have hcancel : (t : ℝ≥0∞)⁻¹ * (t : ℝ≥0∞) = 1 := by
      refine ENNReal.inv_mul_cancel ?_ ENNReal.coe_ne_top
      exact ENNReal.coe_ne_zero.mpr ht
    change eLpNorm (fun x ↦ (t : ℝ)⁻¹ * F x) p μ ≤ eLpNorm f p μ
    rw [hsmul, hnorm]
    calc (t : ℝ≥0∞)⁻¹ * eLpNorm F p μ
        ≤ (t : ℝ≥0∞)⁻¹ * ((t : ℝ≥0∞) * eLpNorm f p μ) := by gcongr
      _ = ((t : ℝ≥0∞)⁻¹ * (t : ℝ≥0∞)) * eLpNorm f p μ := by rw [mul_assoc]
      _ = eLpNorm f p μ := by rw [hcancel, one_mul]

/-- A uniformly bounded family of real functions is uniformly integrable in `L^p`, for `1 ≤ p < ∞`
and any measure. -/
private theorem unifIntegrable_of_ae_norm_le {μ : Measure S}
    {ι : Type*} {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {f : ι → S → ℝ}
    (hf : ∀ i, AEStronglyMeasurable (f i) μ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ C) : UnifIntegrable f p μ := by
  refine unifIntegrable_of hp hp' hf ?_
  intro ε _
  let C' : ℝ≥0 := ⟨C + 1, by linarith⟩
  refine ⟨C', fun i => ?_⟩
  have hzero : ∀ᵐ x ∂μ, ({x | C' ≤ ‖f i x‖₊}.indicator (f i)) x = 0 := by
    filter_upwards [hb i] with x hx
    have hxlt : ‖f i x‖₊ < C' := by
      have h1 : (‖f i x‖₊ : ℝ) ≤ C := by
        simpa using hx
      have h2 : (‖f i x‖₊ : ℝ) < (C' : ℝ) := by
        change (‖f i x‖₊ : ℝ) < C + 1
        linarith
      exact NNReal.coe_lt_coe.mp h2
    have hnot : x ∉ {y : S | C' ≤ ‖f i y‖₊} := not_le.mpr hxlt
    simp [hnot]
  have heq : eLpNorm ({x | C' ≤ ‖f i x‖₊}.indicator (f i)) p μ = 0 :=
    (eLpNorm_congr_ae hzero).trans eLpNorm_zero
  rw [heq]
  exact zero_le

/-- Step for the convergence in `L^p` in [kallenberg2021], Corollary 25.9, on the space of the flow,
for a bounded measurable function: the orbit averages converge to the conditional expectation in
`L^p` for `1 ≤ p < ∞`. -/
private theorem tendsto_eLpNorm_inv_mul_setIntegral_sub_condExp_of_bounded
    {T : ℝ≥0 → S → S} {μ : Measure S} [IsProbabilityMeasure μ]
    (hT : IsMeasurableFlow T) (hμ : ∀ t, MeasurePreserving (T t) μ μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {f : S → ℝ} (hf : Measurable f) {C : ℝ} (hC : 0 ≤ C) (hfC : ∀ x, |f x| ≤ C) :
    Tendsto (fun t : ℝ≥0 ↦ eLpNorm (fun x ↦ (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal -
      μ[f | MeasurableSpace.jointInvariants T] x) p μ) atTop (𝓝 0) := by
  have hfint : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hfC x)
  have hconv_ae : ∀ᵐ x ∂μ, Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ *
      ∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal) atTop
        (𝓝 (μ[f | MeasurableSpace.jointInvariants T] x)) :=
    (IsMeasurableFlow.ae_integrableOn_and_tendsto_inv_mul_setIntegral_condExp hT hμ hf hfint).mono
      fun x hx => hx.2
  have hG_aes : ∀ t : ℝ≥0, AEStronglyMeasurable (fun x : S =>
      (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal -
        μ[f | MeasurableSpace.jointInvariants T] x) μ := by
    intro t
    have h1 : StronglyMeasurable fun x : S => ∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal :=
      stronglyMeasurable_setIntegral_orbit hT hf t
    have h2 : Measurable fun x : S => (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal :=
      h1.measurable.const_mul _
    have h3 : StronglyMeasurable fun x : S => μ[f | MeasurableSpace.jointInvariants T] x :=
      (stronglyMeasurable_condExp (m := MeasurableSpace.jointInvariants T) (μ := μ) (f := f)).mono
        (jointInvariants_le T)
    exact h2.aestronglyMeasurable.sub h3.aestronglyMeasurable
  have havg_bound : ∀ t : ℝ≥0, ∀ x : S,
      |(t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal| ≤ C := by
    intro t x
    by_cases ht : t = 0
    · subst ht
      simp [hC]
    · have hvol : lebesgueNNReal (Set.Ioc 0 t) < ∞ := by
        rw [lebesgueNNReal_Ioc_zero]
        exact ENNReal.coe_lt_top
      have hnorm := norm_setIntegral_le_of_norm_le_const (μ := lebesgueNNReal) (s := Set.Ioc 0 t)
        (f := fun s => f (T s x)) (C := C) hvol
        (fun s _ => by simpa [Real.norm_eq_abs] using hfC (T s x))
      rw [measureReal_def, lebesgueNNReal_Ioc_zero, ENNReal.coe_toReal] at hnorm
      have h1 : |∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal| ≤ C * (t : ℝ) := by
        simpa [Real.norm_eq_abs] using hnorm
      have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.coe_nonneg (by simpa [eq_comm] using ht)
      have hinv : 0 ≤ (t : ℝ)⁻¹ := inv_nonneg.mpr t.coe_nonneg
      calc |(t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal|
          = (t : ℝ)⁻¹ * |∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal| := by
            rw [abs_mul, abs_of_nonneg hinv]
        _ ≤ (t : ℝ)⁻¹ * (C * (t : ℝ)) := mul_le_mul_of_nonneg_left h1 hinv
        _ = C := by
            rw [mul_comm (C : ℝ) (t : ℝ), ← mul_assoc, inv_mul_cancel₀ htpos.ne', one_mul]
  have hcond_bound : ∀ᵐ x ∂μ, |μ[f | MeasurableSpace.jointInvariants T] x| ≤ C :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (μ := μ) (m := MeasurableSpace.jointInvariants T)
      (R := C) (f := f) (Filter.Eventually.of_forall hfC)
  refine Filter.tendsto_of_seq_tendsto ?_
  intro tseq htend
  let G : ℝ≥0 → S → ℝ := fun t x =>
    (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal -
      μ[f | MeasurableSpace.jointInvariants T] x
  let H : ℕ → S → ℝ := fun n => G (tseq n)
  have hH_aes : ∀ n, AEStronglyMeasurable (H n) μ := fun n => hG_aes (tseq n)
  have hH_bound : ∀ n, ∀ᵐ x ∂μ, ‖H n x‖ ≤ 2 * C := by
    intro n
    filter_upwards [hcond_bound] with x hx
    have h1 := havg_bound (tseq n) x
    have h2 : |H n x| ≤ 2 * C := by
      calc |H n x| ≤ |(tseq n : ℝ)⁻¹ * ∫ s in Set.Ioc 0 (tseq n), f (T s x) ∂lebesgueNNReal| +
            |μ[f | MeasurableSpace.jointInvariants T] x| := abs_sub _ _
        _ ≤ C + C := add_le_add h1 hx
        _ = 2 * C := by ring
    simpa [Real.norm_eq_abs, H] using h2
  have hui : UnifIntegrable H p μ :=
    unifIntegrable_of_ae_norm_le hp hp' hH_aes (by linarith) hH_bound
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => H n x) atTop (𝓝 0) := by
    filter_upwards [hconv_ae] with x hx
    have hcomp := hx.comp htend
    have hsub := hcomp.sub
      (tendsto_const_nhds (x := μ[f | MeasurableSpace.jointInvariants T] x))
    simpa [H, G, sub_self] using hsub
  have hSeq := tendsto_Lp_finite_of_tendsto_ae hp hp' hH_aes MemLp.zero hui hlim
  change Tendsto (fun n => eLpNorm (G (tseq n)) p μ) atTop (𝓝 0)
  simpa [H, G] using hSeq

/-- Truncation of a real function to `[-K, K]`. -/
private def clampSymm (K : ℕ) (a : ℝ) : ℝ := max (min a (K : ℝ)) (-(K : ℝ))

private theorem measurable_clampSymm {f : S → ℝ} (hf : Measurable f) (K : ℕ) :
    Measurable fun x ↦ clampSymm K (f x) := by
  have h1 : Measurable fun x : S => min (f x) (K : ℝ) := hf.min measurable_const
  have h2 : Measurable fun x : S => max (min (f x) (K : ℝ)) (-(K : ℝ)) :=
    h1.max measurable_const
  simpa [clampSymm] using h2

private theorem abs_clampSymm_le (K : ℕ) (a : ℝ) : |clampSymm K a| ≤ (K : ℝ) := by
  have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  rw [clampSymm]
  refine abs_le.mpr ⟨le_max_right _ _, ?_⟩
  exact max_le (min_le_right _ _) (by linarith)

private theorem abs_sub_clampSymm_le (K : ℕ) (a : ℝ) : |a - clampSymm K a| ≤ |a| := by
  have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  by_cases h1 : (K : ℝ) ≤ a
  · have ha0 : 0 ≤ a := le_trans hK h1
    have hg : clampSymm K a = (K : ℝ) := by
      have hmin : min a (K : ℝ) = K := min_eq_right h1
      have hmax : max (K : ℝ) (-(K : ℝ)) = K := max_eq_left (by linarith)
      rw [clampSymm, hmin, hmax]
    rw [hg, abs_of_nonneg (by linarith : 0 ≤ a - K), abs_of_nonneg ha0]
    linarith
  · push Not at h1
    by_cases h2 : a ≤ -(K : ℝ)
    · have ha0 : a ≤ 0 := le_trans h2 (by linarith)
      have hg : clampSymm K a = -(K : ℝ) := by
        have hmin : min a (K : ℝ) = a := min_eq_left (le_trans h2 (by linarith))
        have hmax : max a (-(K : ℝ)) = -(K : ℝ) := max_eq_right h2
        rw [clampSymm, hmin, hmax]
      rw [hg, abs_of_nonpos (by linarith : a - (-(K : ℝ)) ≤ 0), abs_of_nonpos ha0]
      linarith
    · push Not at h2
      have hg : clampSymm K a = a := by
        have hmin : min a (K : ℝ) = a := min_eq_left h1.le
        have hmax : max a (-(K : ℝ)) = a := max_eq_left h2.le
        rw [clampSymm, hmin, hmax]
      rw [hg, sub_self, abs_zero]
      exact abs_nonneg a

private theorem tendsto_clampSymm (a : ℝ) :
    Tendsto (fun K : ℕ => clampSymm K a) atTop (𝓝 a) := by
  have hconst : Tendsto (fun K : ℕ => (K : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ K : ℕ in atTop, |a| ≤ (K : ℝ) :=
    hconst.eventually (eventually_ge_atTop |a|)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with K hK
  have h1 : a ≤ (K : ℝ) := (abs_le.mp hK).2
  have h2 : -(K : ℝ) ≤ a := (abs_le.mp hK).1
  have hg : clampSymm K a = a := by
    have hmin : min a (K : ℝ) = a := min_eq_left h1
    have hmax : max a (-(K : ℝ)) = a := max_eq_left h2
    simp [clampSymm, hmin, hmax]
  exact hg.symm

/-- Step for the convergence in `L^p` in [kallenberg2021], Corollary 25.9, on the space of the flow,
for a measurable `L^p` function: the orbit averages converge to the conditional expectation in `L^p`
for `1 ≤ p < ∞`. -/
private theorem IsMeasurableFlow.tendsto_eLpNorm_inv_mul_setIntegral_sub_condExp_of_measurable
    {T : ℝ≥0 → S → S} {μ : Measure S} [IsProbabilityMeasure μ]
    (hT : IsMeasurableFlow T) (hμ : ∀ t, MeasurePreserving (T t) μ μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {f : S → ℝ} (hf_meas : Measurable f) (hf : MemLp f p μ) :
    Tendsto (fun t : ℝ≥0 ↦ eLpNorm (fun x ↦ (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal -
      μ[f | MeasurableSpace.jointInvariants T] x) p μ) atTop (𝓝 0) := by
  have hf_int : Integrable f μ := hf.integrable hp
  let gK : ℕ → S → ℝ := fun K x => clampSymm K (f x)
  have hgK_meas : ∀ K : ℕ, Measurable (gK K) := fun K => measurable_clampSymm hf_meas K
  have hgK_int : ∀ K : ℕ, Integrable (gK K) μ := fun K =>
    Integrable.of_bound (hgK_meas K).aestronglyMeasurable (K : ℝ)
      (Filter.Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs, gK] using abs_clampSymm_le K (f x))
  have hgK_bound : ∀ K : ℕ, ∀ x : S, |gK K x| ≤ (K : ℝ) := fun K x => abs_clampSymm_le K (f x)
  have hconv_point : ∀ x : S, Tendsto (fun K : ℕ => gK K x) atTop (𝓝 (f x)) :=
    fun x => tendsto_clampSymm (f x)
  have habs_trunc : ∀ K : ℕ, ∀ x : S, |f x - gK K x| ≤ |f x| :=
    fun K x => abs_sub_clampSymm_le K (f x)
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  let q : ℝ := p.toReal
  have hq1 : 1 ≤ q := by
    change 1 ≤ p.toReal
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hp' hp
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have happrox : Tendsto (fun K : ℕ => eLpNorm (fun x => f x - gK K x) p μ) atTop (𝓝 0) := by
    have hmeas_diff : ∀ K : ℕ, Measurable fun x : S => f x - gK K x :=
      fun K => hf_meas.sub (hgK_meas K)
    have hdom_fin : ∫⁻ x, ‖f x‖ₑ ^ q ∂μ < ∞ := by
      have hEq := eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' hf.aestronglyMeasurable
      have hlt : (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ^ (1 / q) < ∞ := by
        rw [← hEq]
        exact hf
      exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hq0)).mp hlt
    have hlim_lin : Tendsto (fun K : ℕ => ∫⁻ x, ‖f x - gK K x‖ₑ ^ q ∂μ) atTop (𝓝 0) := by
      have hF_meas : ∀ K : ℕ, Measurable (fun x : S => ‖f x - gK K x‖ₑ ^ q) :=
        fun K => (hmeas_diff K).enorm.pow_const q
      have hF_bound : ∀ K : ℕ, ∀ᵐ x ∂μ, ‖f x - gK K x‖ₑ ^ q ≤ ‖f x‖ₑ ^ q := by
        intro K
        refine Filter.Eventually.of_forall fun x => ?_
        have h1 : ‖f x - gK K x‖ₑ ≤ ‖f x‖ₑ := by
          rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (habs_trunc K x)
        exact ENNReal.rpow_le_rpow h1 hq0.le
      have hF_lim : ∀ᵐ x ∂μ, Tendsto (fun K : ℕ => ‖f x - gK K x‖ₑ ^ q) atTop (𝓝 0) := by
        refine Filter.Eventually.of_forall fun x => ?_
        have hsub : Tendsto (fun K : ℕ => f x - gK K x) atTop (𝓝 0) := by
          have h := (tendsto_const_nhds (x := f x)).sub (hconv_point x)
          simpa using h
        have hnorm0 : Tendsto (fun K : ℕ => ‖f x - gK K x‖ₑ) atTop (𝓝 0) := by
          simpa using hsub.enorm
        have hpow : Tendsto (fun K : ℕ => ‖f x - gK K x‖ₑ ^ q) atTop (𝓝 ((0 : ℝ≥0∞) ^ q)) :=
          (ENNReal.continuous_rpow_const (y := q)).tendsto 0 |>.comp hnorm0
        simpa [ENNReal.zero_rpow_of_pos hq0] using hpow
      have hconv_lin := tendsto_lintegral_filter_of_dominated_convergence (μ := μ)
        (F := fun K : ℕ => fun x : S => ‖f x - gK K x‖ₑ ^ q)
        (f := fun _ : S => (0 : ℝ≥0∞)) (bound := fun x : S => ‖f x‖ₑ ^ q)
        (Filter.Eventually.of_forall hF_meas) (Filter.Eventually.of_forall hF_bound) hdom_fin.ne hF_lim
      simpa using hconv_lin
    have hEq_norm : ∀ K : ℕ, eLpNorm (fun x => f x - gK K x) p μ =
        (∫⁻ x, ‖f x - gK K x‖ₑ ^ q ∂μ) ^ (1 / q) := by
      intro K
      exact eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp' (hmeas_diff K).aestronglyMeasurable
    have hlim_rpow : Tendsto (fun K : ℕ => (∫⁻ x, ‖f x - gK K x‖ₑ ^ q ∂μ) ^ (1 / q)) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun K : ℕ => (∫⁻ x, ‖f x - gK K x‖ₑ ^ q ∂μ) ^ (1 / q)) atTop
          (𝓝 ((0 : ℝ≥0∞) ^ (1 / q))) :=
        (ENNReal.continuous_rpow_const (y := 1 / q)).tendsto 0 |>.comp hlim_lin
      have hzero : (0 : ℝ≥0∞) ^ (1 / q) = 0 := ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq0)
      rwa [hzero] at hcomp
    exact hlim_rpow.congr' (Filter.Eventually.of_forall fun K => (hEq_norm K).symm)
  have htri : ∀ K : ℕ, ∀ t : ℝ≥0,
      eLpNorm (fun x => (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal -
        μ[f | MeasurableSpace.jointInvariants T] x) p μ
      ≤ 2 * eLpNorm (fun x => f x - gK K x) p μ +
        eLpNorm (fun x => (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, gK K (T s x) ∂lebesgueNNReal -
          μ[gK K | MeasurableSpace.jointInvariants T] x) p μ := by
    intro K t
    have hint_f := ae_forall_integrableOn_orbit hT hμ hf_meas hf_int
    have hint_gK := ae_forall_integrableOn_orbit hT hμ (hgK_meas K) (hgK_int K)
    have hint_diff := ae_forall_integrableOn_orbit hT hμ (hf_meas.sub (hgK_meas K))
      (hf_int.sub (hgK_int K))
    have hcond_add : μ[f | MeasurableSpace.jointInvariants T] =ᵐ[μ]
        μ[gK K | MeasurableSpace.jointInvariants T] +
          μ[f - gK K | MeasurableSpace.jointInvariants T] := by
      have h1 : μ[f | MeasurableSpace.jointInvariants T] =ᵐ[μ]
          μ[fun x => gK K x + (f x - gK K x) | MeasurableSpace.jointInvariants T] := by
        refine condExp_congr_ae ?_
        refine Filter.Eventually.of_forall fun x => ?_
        ring
      have h2 := condExp_add (m := MeasurableSpace.jointInvariants T) (hgK_int K)
        (hf_int.sub (hgK_int K))
      exact h1.trans h2
    have hcond_neg : (μ[gK K | MeasurableSpace.jointInvariants T] -
        μ[f | MeasurableSpace.jointInvariants T]) =ᵐ[μ]
        -μ[f - gK K | MeasurableSpace.jointInvariants T] := by
      filter_upwards [hcond_add] with x hx
      simp only [Pi.sub_apply, Pi.neg_apply]
      have hx' : μ[f | MeasurableSpace.jointInvariants T] x =
          μ[gK K | MeasurableSpace.jointInvariants T] x +
            μ[f - gK K | MeasurableSpace.jointInvariants T] x := by
        simpa only [Pi.add_apply] using hx
      linarith
    have hpoint : ∀ᵐ x ∂μ,
        (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal -
          μ[f | MeasurableSpace.jointInvariants T] x
        = ((t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, (f - gK K) (T s x) ∂lebesgueNNReal) +
          ((t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, gK K (T s x) ∂lebesgueNNReal -
            μ[gK K | MeasurableSpace.jointInvariants T] x) +
          (μ[gK K | MeasurableSpace.jointInvariants T] x -
            μ[f | MeasurableSpace.jointInvariants T] x) := by
      filter_upwards [hint_f, hint_gK, hint_diff] with x hxf hxK hxd
      have hlin : (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal
          = (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, (f - gK K) (T s x) ∂lebesgueNNReal +
            (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, gK K (T s x) ∂lebesgueNNReal := by
        have hfun : (fun s : ℝ≥0 => f (T s x)) =
            fun s => (f - gK K) (T s x) + gK K (T s x) := by
          funext s
          simp [Pi.sub_apply]
        rw [hfun, integral_add (hxd t) (hxK t), mul_add]
      linarith
    let u : S → ℝ := fun x => (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, (f - gK K) (T s x) ∂lebesgueNNReal
    let v : S → ℝ := fun x => (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, gK K (T s x) ∂lebesgueNNReal -
      μ[gK K | MeasurableSpace.jointInvariants T] x
    let w : S → ℝ := fun x => μ[gK K | MeasurableSpace.jointInvariants T] x -
      μ[f | MeasurableSpace.jointInvariants T] x
    have hEq_ae : (fun x => (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal -
        μ[f | MeasurableSpace.jointInvariants T] x) =ᵐ[μ] fun x => (u x + v x) + w x := by
      filter_upwards [hpoint] with x hx
      simpa [u, v, w] using hx
    have hEq_sub : eLpNorm (f - gK K) p μ = eLpNorm (fun x => f x - gK K x) p μ := by
      refine eLpNorm_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp [Pi.sub_apply]
    have hu : eLpNorm u p μ ≤ eLpNorm (fun x => f x - gK K x) p μ := by
      have hcontr := eLpNorm_inv_mul_setIntegral_le hT hμ (hf_meas.sub (hgK_meas K)) hp hp' t
      rw [hEq_sub] at hcontr
      simpa [u] using hcontr
    have hw : eLpNorm w p μ ≤ eLpNorm (fun x => f x - gK K x) p μ := by
      have hw_eq : w =ᵐ[μ] -μ[f - gK K | MeasurableSpace.jointInvariants T] := by
        filter_upwards [hcond_neg] with x hx
        simpa [w] using hx
      rw [eLpNorm_congr_ae hw_eq, eLpNorm_neg]
      have h := eLpNorm_condExp_le_eLpNorm (μ := μ) (m := MeasurableSpace.jointInvariants T)
        (f := f - gK K) hp
      rwa [hEq_sub] at h
    calc eLpNorm (fun x => (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal -
          μ[f | MeasurableSpace.jointInvariants T] x) p μ
        = eLpNorm (fun x => (u x + v x) + w x) p μ := eLpNorm_congr_ae hEq_ae
      _ ≤ eLpNorm (fun x => u x + v x) p μ + eLpNorm w p μ := eLpNorm_add_le hp
      _ ≤ (eLpNorm u p μ + eLpNorm v p μ) + eLpNorm w p μ := add_le_add (eLpNorm_add_le hp) le_rfl
      _ ≤ (eLpNorm (fun x => f x - gK K x) p μ + eLpNorm v p μ) +
            eLpNorm (fun x => f x - gK K x) p μ := add_le_add (add_le_add hu le_rfl) hw
      _ = 2 * eLpNorm (fun x => f x - gK K x) p μ + eLpNorm v p μ := by
          rw [two_mul]
          ac_rfl
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have htwo : ∀ η > 0, ∃ K : ℕ, 2 * eLpNorm (fun x => f x - gK K x) p μ ≤ η := by
    intro η hη
    have hη2 : (0 : ℝ≥0∞) < η / 2 := ENNReal.div_pos hη.ne' (by norm_num)
    have hev := ENNReal.tendsto_nhds_zero.1 happrox (η / 2) hη2
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, ?_⟩
    calc 2 * eLpNorm (fun x => f x - gK N x) p μ
        ≤ 2 * (η / 2) := mul_le_mul' le_rfl (hN N le_rfl)
      _ = η := ENNReal.mul_div_cancel (by norm_num) (by simp)
  obtain ⟨K, hK⟩ := htwo (ε / 2) hε2
  have hbounded := tendsto_eLpNorm_inv_mul_setIntegral_sub_condExp_of_bounded hT hμ hp hp'
    (hgK_meas K) (Nat.cast_nonneg K) (hgK_bound K)
  have hη := ENNReal.tendsto_nhds_zero.1 hbounded (ε / 2) hε2
  filter_upwards [hη] with t ht
  calc eLpNorm (fun x => (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (T s x) ∂lebesgueNNReal -
        μ[f | MeasurableSpace.jointInvariants T] x) p μ
      ≤ 2 * eLpNorm (fun x => f x - gK K x) p μ +
          eLpNorm (fun x => (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, gK K (T s x) ∂lebesgueNNReal -
            μ[gK K | MeasurableSpace.jointInvariants T] x) p μ := htri K t
    _ ≤ ε / 2 + ε / 2 := add_le_add hK ht
    _ = ε := ENNReal.add_halves ε

end Helpers

section Continuous

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type v} [MeasurableSpace S]
  {ξ : Ω → S} {T : ℝ≥0 → S → S}

/-- [kallenberg2021], Corollary 25.9, almost sure convergence for an integrable real function `f`,
of any sign. Almost surely, the integral over `(0, t]` exists for every `t`. -/
theorem ae_integrableOn_and_tendsto_inv_mul_setIntegral_condExp_jointInvariants (hξ : Measurable ξ) (hT : IsMeasurableFlow T)
    (hTξ : ∀ t, MeasurePreserving (T t) (P.map ξ) (P.map ξ)) {f : S → ℝ} (hf : Integrable f (P.map ξ)) :
    ∀ᵐ ω ∂P, (∀ t : ℝ≥0, IntegrableOn (fun s ↦ f (T s (ξ ω))) (Set.Ioc 0 t) lebesgueNNReal) ∧
      Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (T s (ξ ω)) ∂lebesgueNNReal) atTop
        (𝓝 (P[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω)) := by
  have : IsProbabilityMeasure (P.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  let g : S → ℝ := hf.1.mk f
  have hg_smeas : StronglyMeasurable g := hf.1.stronglyMeasurable_mk
  have hg_meas : Measurable g := hg_smeas.measurable
  have hfg : f =ᵐ[P.map ξ] g := hf.1.ae_eq_mk
  have hg_int : Integrable g (P.map ξ) := hf.congr hfg
  have hS := IsMeasurableFlow.ae_integrableOn_and_tendsto_inv_mul_setIntegral_condExp hT hTξ hg_meas hg_int
  have hS_ω := ae_of_ae_map hξ.aemeasurable hS
  have hflow := flow_ae_eq_of_ae_eq hT hTξ hfg
  have hflow_ω := ae_of_ae_map hξ.aemeasurable hflow
  have hcond_comp := condExp_comp_measurePreserving (jointInvariants_le T) (hξ.measurePreserving P) hg_int
  have hfg_ω := ae_of_ae_map hξ.aemeasurable hfg
  have hcond_fg : P[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] =ᵐ[P]
      P[fun ω ↦ g (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] :=
    condExp_congr_ae hfg_ω
  filter_upwards [hS_ω, hflow_ω, hcond_comp, hcond_fg] with ω hω hflowω hcomp hcompfg
  have hint_f : ∀ t : ℝ≥0, IntegrableOn (fun s ↦ f (T s (ξ ω))) (Set.Ioc 0 t) lebesgueNNReal := by
    intro t
    have hfg_restrict : (fun s ↦ g (T s (ξ ω))) =ᵐ[lebesgueNNReal.restrict (Set.Ioc 0 t)]
        fun s ↦ f (T s (ξ ω)) := by
      filter_upwards [ae_restrict_of_ae hflowω] with s hs
      exact hs.symm
    exact (hω.1 t).congr_fun_ae hfg_restrict
  have hint_eq : ∀ t : ℝ≥0, (∫ s in Set.Ioc 0 t, f (T s (ξ ω)) ∂lebesgueNNReal) =
      ∫ s in Set.Ioc 0 t, g (T s (ξ ω)) ∂lebesgueNNReal := by
    intro t
    have hfg_restrict : (fun s ↦ f (T s (ξ ω))) =ᵐ[lebesgueNNReal.restrict (Set.Ioc 0 t)]
        fun s ↦ g (T s (ξ ω)) := by
      filter_upwards [ae_restrict_of_ae hflowω] with s hs
      exact hs
    exact integral_congr_ae hfg_restrict
  have hconv_f : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (T s (ξ ω)) ∂lebesgueNNReal)
      atTop (𝓝 ((P.map ξ)[g | MeasurableSpace.jointInvariants T] (ξ ω))) := by
    refine hω.2.congr' (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [hint_eq t]
  have hcomp' : ((P.map ξ)[g | MeasurableSpace.jointInvariants T] (ξ ω)) =
      P[fun ω ↦ g (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω := by
    simpa [Function.comp_def] using hcomp.symm
  have hcompfg' : P[fun ω ↦ g (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω =
      P[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω := by
    exact hcompfg.symm
  rw [hcomp', hcompfg'] at hconv_f
  exact ⟨hint_f, hconv_f⟩

/-- [kallenberg2021], Corollary 25.9, convergence in `L^p`: if `f` is in `L^p` for the law of `ξ`,
with `1 ≤ p < ∞`, then the averages converge in `L^p`. The function `f` is real, of any sign. -/
theorem tendsto_eLpNorm_inv_mul_setIntegral_sub_condExp_jointInvariants (hξ : Measurable ξ) (hT : IsMeasurableFlow T)
    (hTξ : ∀ t, MeasurePreserving (T t) (P.map ξ) (P.map ξ)) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞) {f : S → ℝ}
    (hf : MemLp f p (P.map ξ)) :
    Tendsto (fun t : ℝ≥0 ↦ eLpNorm (fun ω ↦ (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (T s (ξ ω)) ∂lebesgueNNReal -
      P[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω) p P) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (P.map ξ) :=
    (Measure.isProbabilityMeasure_map_iff hξ.aemeasurable).2 inferInstance
  let g : S → ℝ := hf.aestronglyMeasurable.mk f
  have hg_smeas : StronglyMeasurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hg_meas : Measurable g := hg_smeas.measurable
  have hfg : f =ᵐ[P.map ξ] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg_memLp : MemLp g p (P.map ξ) := hf.ae_eq hfg
  have hg_int : Integrable g (P.map ξ) := hg_memLp.integrable hp
  have hS := IsMeasurableFlow.tendsto_eLpNorm_inv_mul_setIntegral_sub_condExp_of_measurable
    hT hTξ hp hp' hg_meas hg_memLp
  have hflow := flow_ae_eq_of_ae_eq hT hTξ hfg
  have hflow_ω := ae_of_ae_map hξ.aemeasurable hflow
  have hfg_ω := ae_of_ae_map hξ.aemeasurable hfg
  have hcond_comp := condExp_comp_measurePreserving (jointInvariants_le T) (hξ.measurePreserving P) hg_int
  have hcond_fg : P[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] =ᵐ[P]
      P[fun ω ↦ g (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] :=
    condExp_congr_ae hfg_ω
  have hG_aes : ∀ t : ℝ≥0, AEStronglyMeasurable (fun x : S =>
      (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, g (T s x) ∂lebesgueNNReal -
        (P.map ξ)[g | MeasurableSpace.jointInvariants T] x) (P.map ξ) := by
    intro t
    have h1 : Measurable fun x : S =>
        (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, g (T s x) ∂lebesgueNNReal :=
      (stronglyMeasurable_setIntegral_orbit hT hg_meas t).measurable.const_mul _
    have h2 : StronglyMeasurable fun x : S =>
        (P.map ξ)[g | MeasurableSpace.jointInvariants T] x :=
      (stronglyMeasurable_condExp (m := MeasurableSpace.jointInvariants T) (μ := P.map ξ) (f := g)).mono
        (jointInvariants_le T)
    exact h1.aestronglyMeasurable.sub h2.aestronglyMeasurable
  have hEq_t : ∀ t : ℝ≥0,
      eLpNorm (fun ω ↦ (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, f (T s (ξ ω)) ∂lebesgueNNReal -
        P[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω) p P
      = eLpNorm (fun x : S ↦ (t : ℝ)⁻¹ * ∫ s in Set.Ioc 0 t, g (T s x) ∂lebesgueNNReal -
        (P.map ξ)[g | MeasurableSpace.jointInvariants T] x) p (P.map ξ) := by
    intro t
    rw [eLpNorm_map_measure (hG_aes t) hξ.aemeasurable]
    apply eLpNorm_congr_ae
    filter_upwards [hflow_ω, hcond_comp, hcond_fg] with ω hfw hcomp hcompfg
    have hint : (∫ s in Set.Ioc 0 t, g (T s (ξ ω)) ∂lebesgueNNReal) =
        ∫ s in Set.Ioc 0 t, f (T s (ξ ω)) ∂lebesgueNNReal := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae hfw] with s hs
      exact hs.symm
    have hcomp' : ((P.map ξ)[g | MeasurableSpace.jointInvariants T] (ξ ω)) =
        P[fun ω ↦ g (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω := by
      simpa [Function.comp_def] using hcomp.symm
    have hcompfg' : P[fun ω ↦ g (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω =
        P[fun ω ↦ f (ξ ω) | (MeasurableSpace.jointInvariants T).comap ξ] ω := hcompfg.symm
    simp only [Function.comp_apply]
    rw [hint, hcomp', hcompfg']
  exact hS.congr' (Filter.Eventually.of_forall fun t => (hEq_t t).symm)

end Continuous

end Kallenberg.Internal.ErgodicTheory
