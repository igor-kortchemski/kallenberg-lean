/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.SupportingMeasureDensities
public import Kallenberg.Internal.ErgodicTheory.ConservativeFellerMarkov
public import Kallenberg.Internal.ErgodicTheory.ConstantRatePotentials
public import Kallenberg.Internal.ErgodicTheory.ResolventEquation
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Order.Compact

/-! # Auxiliary results: the minorants h and k

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.WeightedPotentials`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.ErgodicTheory

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

/-- Lebesgue measure on the half-line is finite on compact sets. -/
private lemma isFiniteMeasureOnCompacts_lebesgueNNReal : IsFiniteMeasureOnCompacts lebesgueNNReal :=
  IsFiniteMeasureOnCompacts.comap' (μ := (volume : Measure ℝ))
    (f := ((↑) : ℝ≥0 → ℝ)) continuous_subtype_val
    (MeasurableEmbedding.subtype_coe measurableSet_Ici)

attribute [local instance] isFiniteMeasureOnCompacts_lebesgueNNReal

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S]

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S] in
private lemma continuous_max_one_coe :
    Continuous fun z : (S × S) × ℝ≥0 => ((max z.2 1 : ℝ≥0) : ℝ) :=
  continuous_subtype_val.comp (continuous_snd.max continuous_const)

/-- The real truncated kernel density `u_a(x,y) = ∫_{[1,2]} exp(-a t) p_t(x,y) dt`, with `t`
replaced by `max t 1` so that it is continuous in all variables. -/
private noncomputable def truncatedKernel (p : ℝ≥0 → S → S → ℝ≥0) (a : ℝ≥0) (x y : S) : ℝ :=
  ∫ t in Set.Icc (1 : ℝ≥0) 2,
    Real.exp (-(a : ℝ) * ((max t 1 : ℝ≥0) : ℝ)) * (p (max t 1) x y : ℝ) ∂lebesgueNNReal

/-- The `ℝ≥0∞`-valued integrand defining the truncated kernel density. -/
private noncomputable def truncatedIntegrand (p : ℝ≥0 → S → S → ℝ≥0) (a : ℝ≥0) (x y : S)
    (t : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(a : ℝ) * ((max t 1 : ℝ≥0) : ℝ))) * (p (max t 1) x y : ℝ≥0∞)

omit [MeasurableSpace S] [BorelSpace S] in
private lemma continuous_truncatedKernel {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    (a : ℝ≥0) :
    Continuous fun q : S × S ↦ truncatedKernel p a q.1 q.2 := by
  have hg : Continuous fun z : (S × S) × ℝ≥0 ↦
      (z.1.1, z.1.2, (max z.2 1 : ℝ≥0)) := by fun_prop
  have hmem : ∀ z : (S × S) × ℝ≥0, (z.1.1, z.1.2, (max z.2 1 : ℝ≥0)) ∈ {q : S × S × ℝ≥0 | 0 < q.2.2} := by
    intro z
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hpcont : Continuous fun z : (S × S) × ℝ≥0 ↦ p (max z.2 1) z.1.1 z.1.2 := by
    simpa [Function.comp_def] using hp_cont.comp_continuous hg hmem
  have hexp : Continuous fun z : (S × S) × ℝ≥0 ↦
      Real.exp (-(a : ℝ) * ((max z.2 1 : ℝ≥0) : ℝ)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_max_one_coe)
  have hcoe : Continuous fun z : (S × S) × ℝ≥0 ↦ (p (max z.2 1) z.1.1 z.1.2 : ℝ) :=
    continuous_subtype_val.comp hpcont
  exact continuous_parametric_integral_of_continuous (μ := lebesgueNNReal)
    (f := fun q t => Real.exp (-(a : ℝ) * ((max t 1 : ℝ≥0) : ℝ)) * (p (max t 1) q.1 q.2 : ℝ))
    (hexp.mul hcoe) (isCompact_Icc (a := (1 : ℝ≥0)) (b := (2 : ℝ≥0)))

omit [LocallyCompactSpace S] [T2Space S] in
private lemma measurable_truncatedIntegrand {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    (a : ℝ≥0) :
    Measurable fun z : (S × S) × ℝ≥0 ↦ truncatedIntegrand p a z.1.1 z.1.2 z.2 := by
  have hg : Continuous fun z : (S × S) × ℝ≥0 ↦
      (z.1.1, z.1.2, (max z.2 1 : ℝ≥0)) := by fun_prop
  have hmem : ∀ z : (S × S) × ℝ≥0, (z.1.1, z.1.2, (max z.2 1 : ℝ≥0)) ∈ {q : S × S × ℝ≥0 | 0 < q.2.2} := by
    intro z
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hpcont : Continuous fun z : (S × S) × ℝ≥0 ↦ p (max z.2 1) z.1.1 z.1.2 := by
    simpa [Function.comp_def] using hp_cont.comp_continuous hg hmem
  have hcoe : Continuous fun z : (S × S) × ℝ≥0 ↦ (p (max z.2 1) z.1.1 z.1.2 : ℝ≥0∞) :=
    ENNReal.continuous_coe.comp hpcont
  have hexp : Continuous fun z : (S × S) × ℝ≥0 ↦
      ENNReal.ofReal (Real.exp (-(a : ℝ) * ((max z.2 1 : ℝ≥0) : ℝ))) :=
    ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul continuous_max_one_coe))
  exact hexp.measurable.mul hcoe.measurable

omit [LocallyCompactSpace S] [T2Space S] in
private lemma measurable_truncatedIntegrand_fixed {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    (a : ℝ≥0) (x : S) :
    Measurable fun z : S × ℝ≥0 ↦ truncatedIntegrand p a x z.1 z.2 := by
  have hm : Measurable fun z : S × ℝ≥0 => ((x, z.1), z.2) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  convert (measurable_truncatedIntegrand (S := S) hp_cont a).comp hm using 1
  funext z
  rfl

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S] in
private lemma continuous_truncatedKernel_integrand {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2}) (a : ℝ≥0) (x y : S) :
    Continuous fun t : ℝ≥0 ↦ Real.exp (-(a : ℝ) * ((max t 1 : ℝ≥0) : ℝ)) * (p (max t 1) x y : ℝ) := by
  have hg1 : Continuous fun t : ℝ≥0 ↦ (x, y, (max t 1 : ℝ≥0)) := by fun_prop
  have hmem : ∀ t : ℝ≥0, (x, y, (max t 1 : ℝ≥0)) ∈ {q : S × S × ℝ≥0 | 0 < q.2.2} := by
    intro t
    exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hp : Continuous fun t : ℝ≥0 ↦ p (max t 1) x y := by
    simpa [Function.comp_def] using hp_cont.comp_continuous hg1 hmem
  have hmax : Continuous fun t : ℝ≥0 => ((max t 1 : ℝ≥0) : ℝ) := by
    exact continuous_subtype_val.comp (continuous_id.max continuous_const)
  exact (Real.continuous_exp.comp (continuous_const.mul hmax)).mul
    (continuous_subtype_val.comp hp)

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S] in
private lemma ofReal_truncatedKernel_eq_lintegral {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    (a : ℝ≥0) (x y : S) :
    ENNReal.ofReal (truncatedKernel p a x y) =
      ∫⁻ t in Set.Icc (1 : ℝ≥0) 2, truncatedIntegrand p a x y t ∂lebesgueNNReal := by
  let g : ℝ≥0 → ℝ := fun t ↦
    Real.exp (-(a : ℝ) * ((max t 1 : ℝ≥0) : ℝ)) * (p (max t 1) x y : ℝ)
  have hg : Continuous g := continuous_truncatedKernel_integrand hp_cont a x y
  have hg_int : IntegrableOn g (Set.Icc (1 : ℝ≥0) 2) lebesgueNNReal :=
    hg.continuousOn.integrableOn_compact isCompact_Icc
  have hg_nn : 0 ≤ᵐ[lebesgueNNReal.restrict (Set.Icc (1 : ℝ≥0) 2)] g := by
    refine ae_of_all _ fun t => ?_
    exact mul_nonneg (Real.exp_pos _).le (p _ _ _).coe_nonneg
  change ENNReal.ofReal (∫ t in Set.Icc (1 : ℝ≥0) 2, g t ∂lebesgueNNReal) = _
  rw [ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have hmax : max t (1 : ℝ≥0) = t := max_eq_left ht.1
  simp only [g, truncatedIntegrand, hmax]
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_coe_nnreal]

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S] in
private lemma truncatedKernel_pos {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    (hp_pos : ∀ t x y, 0 < t → 0 < p t x y) (a : ℝ≥0) (x y : S) :
    0 < truncatedKernel p a x y := by
  let g : ℝ≥0 → ℝ := fun t ↦
    Real.exp (-(a : ℝ) * ((max t 1 : ℝ≥0) : ℝ)) * (p (max t 1) x y : ℝ)
  have hg : Continuous g := continuous_truncatedKernel_integrand hp_cont a x y
  have hg_int : IntegrableOn g (Set.Icc (1 : ℝ≥0) 2) lebesgueNNReal :=
    hg.continuousOn.integrableOn_compact isCompact_Icc
  have hg_nn : 0 ≤ᵐ[lebesgueNNReal.restrict (Set.Icc (1 : ℝ≥0) 2)] g := by
    refine ae_of_all _ fun t => ?_
    exact mul_nonneg (Real.exp_pos _).le (p _ _ _).coe_nonneg
  have hpos_support : 0 < lebesgueNNReal (Function.support g ∩ Set.Icc (1 : ℝ≥0) 2) := by
    have hIoc_pos : 0 < lebesgueNNReal (Set.Ioc (1 : ℝ≥0) 2) := by
      rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      norm_num
    refine lt_of_lt_of_le hIoc_pos (measure_mono ?_)
    intro t ht
    refine ⟨?_, Set.Ioc_subset_Icc_self ht⟩
    have htpos : 0 < max t (1 : ℝ≥0) := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    exact ne_of_gt (mul_pos (Real.exp_pos _) (by exact_mod_cast hp_pos (max t 1) x y htpos))
  change 0 < ∫ t in Set.Icc (1 : ℝ≥0) 2, g t ∂lebesgueNNReal
  rw [setIntegral_pos_iff_support_of_nonneg_ae hg_nn hg_int]
  exact hpos_support

/-- The potential of a conservative Feller process with constant rate `a` is the resolvent of its
semigroup. -/
theorem ratePotential_const_eq_semigroupResolvent {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)}
    (hP : IsConservativeFellerFamily κ P) (a : ℝ≥0) {F : S → ℝ≥0∞} (hF : Measurable F) :
    ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P (fun _ ↦ (a : ℝ≥0∞)) F = semigroupResolvent κ a F := by
  have hm := isMarkovFamily_of_isConservativeFellerFamily hP
  have := hm.1.isMarkovKernel
  rw [ratePotential_const measurable_eval_and_shift_cadlagPath.1 a hF]
  congr 1
  funext t
  exact (hm.2 t).symm

private lemma ratePotential_const_ge_truncatedKernel {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ : Measure S}
    (hP : IsConservativeFellerFamily κ P) (hρ : HasContinuousPositiveDensity κ ρ)
    {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    (hp_eq : ∀ t x, 0 < t → κ t x = ρ.withDensity fun y ↦ (p t x y : ℝ≥0∞))
    (a : ℝ≥0) {F : S → ℝ≥0∞} (hF : Measurable F) (x : S) :
    ∫⁻ y, ENNReal.ofReal (truncatedKernel p a x y) * F y ∂ρ ≤
      ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P (fun _ ↦ a) F x := by
  have : IsLocallyFiniteMeasure ρ := hρ.isLocallyFiniteMeasure
  rw [ratePotential_const_eq_semigroupResolvent hP a hF]
  let term : S → ℝ≥0 → ℝ≥0∞ := fun y t => truncatedIntegrand p a x y t
  have hterm_meas : Measurable fun z : S × ℝ≥0 => term z.1 z.2 :=
    measurable_truncatedIntegrand_fixed hp_cont a x
  have hterm_meas_t (y : S) : Measurable fun t : ℝ≥0 => term y t := by
    have hm : Measurable fun t : ℝ≥0 => (y, t) := measurable_prodMk_left
    have h := hterm_meas.comp hm
    convert h using 1
    funext t
    rfl
  have h_eq (y : S) : ENNReal.ofReal (truncatedKernel p a x y) =
      ∫⁻ t in Set.Icc (1 : ℝ≥0) 2, term y t ∂lebesgueNNReal :=
    ofReal_truncatedKernel_eq_lintegral hp_cont a x y
  simp_rw [h_eq]
  have hmul (y : S) :
      (∫⁻ t in Set.Icc (1 : ℝ≥0) 2, term y t ∂lebesgueNNReal) * F y =
        ∫⁻ t in Set.Icc (1 : ℝ≥0) 2, term y t * F y ∂lebesgueNNReal := by
    exact (lintegral_mul_const (μ := lebesgueNNReal.restrict (Set.Icc (1 : ℝ≥0) 2)) (F y)
      (hterm_meas_t y)).symm
  simp_rw [hmul]
  have hmeas_prod : Measurable fun z : S × ℝ≥0 => term z.1 z.2 * F z.1 :=
    hterm_meas.mul (hF.comp measurable_fst)
  have hswap := lintegral_lintegral_swap (μ := ρ)
    (ν := lebesgueNNReal.restrict (Set.Icc (1 : ℝ≥0) 2))
    (f := fun y t => term y t * F y) hmeas_prod.aemeasurable
  rw [hswap]
  have hinner (t : ℝ≥0) (ht : t ∈ Set.Icc (1 : ℝ≥0) 2) :
      ∫⁻ y, term y t * F y ∂ρ =
        ENNReal.ofReal (Real.exp (-(a * t : ℝ≥0))) * (κ t).transitionOpENNReal F x := by
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hmax : max t (1 : ℝ≥0) = t := max_eq_left ht.1
    have harg : -((a * t : ℝ≥0) : ℝ) = -(a : ℝ) * (t : ℝ) := by
      push_cast
      ring
    have hterm_point (y : S) : term y t =
        ENNReal.ofReal (Real.exp (-(a : ℝ) * (t : ℝ))) * (p t x y : ℝ≥0∞) := by
      simp only [term, truncatedIntegrand, hmax]
    have hpt := measurable_density_apply_ennreal hp_cont htpos x
    rw [show (fun y : S => term y t * F y) =
        fun y => ENNReal.ofReal (Real.exp (-(a : ℝ) * (t : ℝ))) * ((p t x y : ℝ≥0∞) * F y) by
      funext y
      rw [hterm_point y, mul_assoc]]
    have hprod : Measurable fun y : S => (p t x y : ℝ≥0∞) * F y := hpt.mul hF
    rw [lintegral_const_mul (ENNReal.ofReal (Real.exp (-(a : ℝ) * (t : ℝ))))
      (f := fun y : S => (p t x y : ℝ≥0∞) * F y) hprod]
    rw [show ENNReal.ofReal (Real.exp (-(a : ℝ) * (t : ℝ))) =
        ENNReal.ofReal (Real.exp (-(a * t : ℝ≥0))) by rw [harg]]
    congr 1
    rw [ProbabilityTheory.Kernel.transitionOpENNReal, hp_eq t x htpos,
      lintegral_withDensity_eq_lintegral_mul ρ hpt hF]
    simp only [Pi.mul_apply]
  calc
    ∫⁻ t, ∫⁻ y, term y t * F y ∂ρ ∂(lebesgueNNReal.restrict (Set.Icc (1 : ℝ≥0) 2))
        = ∫⁻ t in Set.Icc (1 : ℝ≥0) 2, ∫⁻ y, term y t * F y ∂ρ ∂lebesgueNNReal := rfl
    _ = ∫⁻ t in Set.Icc (1 : ℝ≥0) 2,
          ENNReal.ofReal (Real.exp (-(a * t : ℝ≥0))) * (κ t).transitionOpENNReal F x ∂lebesgueNNReal := by
        refine setLIntegral_congr_fun measurableSet_Icc fun t ht => hinner t ht
    _ ≤ ∫⁻ t, ENNReal.ofReal (Real.exp (-(a * t : ℝ≥0))) * (κ t).transitionOpENNReal F x ∂lebesgueNNReal :=
        setLIntegral_le_lintegral _ _
private noncomputable def minorantH (p : ℝ≥0 → S → S → ℝ≥0) (ρ : Measure S) (K : Set S) : S → ℝ≥0 :=
  fun x => Real.toNNReal (min 1 (2 * ∫ y in K, truncatedKernel p 4 x y ∂ρ))

private noncomputable def minorantK (p : ℝ≥0 → S → S → ℝ≥0) (K : Set S) : S → ℝ≥0 :=
  fun y => Real.toNNReal (min 1 (sInf ((fun x => truncatedKernel p 2 x y) '' K)))

private lemma continuous_integral_truncatedKernel {κ : ℝ≥0 → Kernel S S} {ρ : Measure S}
    (hρ : HasContinuousPositiveDensity κ ρ) {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    (a : ℝ≥0) {K : Set S} (hK : IsCompact K) :
    Continuous fun x : S => ∫ y in K, truncatedKernel p a x y ∂ρ := by
  have : IsLocallyFiniteMeasure ρ := hρ.isLocallyFiniteMeasure
  have hcont : Continuous fun q : S × S => truncatedKernel p a q.1 q.2 :=
    continuous_truncatedKernel hp_cont a
  exact continuous_parametric_integral_of_continuous (μ := ρ)
    (f := fun x y => truncatedKernel p a x y) hcont hK

private lemma integral_truncatedKernel_pos {κ : ℝ≥0 → Kernel S S} {ρ : Measure S}
    (hρ : HasContinuousPositiveDensity κ ρ) {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    (hp_pos : ∀ t x y, 0 < t → 0 < p t x y) (a : ℝ≥0) {K : Set S} (hK : IsCompact K)
    (hKpos : 0 < ρ K) (x : S) :
    0 < ∫ y in K, truncatedKernel p a x y ∂ρ := by
  have : IsLocallyFiniteMeasure ρ := hρ.isLocallyFiniteMeasure
  have hcont : Continuous fun y : S => truncatedKernel p a x y := by
    have hpair : Continuous fun y : S => (x, y) := continuous_const.prodMk continuous_id
    exact (continuous_truncatedKernel hp_cont a).comp hpair
  have hint : IntegrableOn (fun y : S => truncatedKernel p a x y) K ρ :=
    hcont.continuousOn.integrableOn_compact hK
  have hnn : 0 ≤ᵐ[ρ.restrict K] fun y : S => truncatedKernel p a x y :=
    ae_of_all _ fun y => (truncatedKernel_pos hp_cont hp_pos a x y).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : K ⊆ Function.support (fun y : S => truncatedKernel p a x y) ∩ K := by
    intro y hy
    exact ⟨ne_of_gt (truncatedKernel_pos hp_cont hp_pos a x y), hy⟩
  exact lt_of_lt_of_le hKpos (measure_mono hsub)

omit [MeasurableSpace S] [BorelSpace S] in
private lemma continuous_sInf_truncatedKernel {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    (a : ℝ≥0) {K : Set S} (hK : IsCompact K) :
    Continuous fun y : S => sInf ((fun x => truncatedKernel p a x y) '' K) := by
  have hcont : Continuous fun q : S × S => truncatedKernel p a q.1 q.2 :=
    continuous_truncatedKernel hp_cont a
  have hswap : Continuous fun q : S × S => truncatedKernel p a q.2 q.1 :=
    hcont.comp continuous_swap
  exact hK.continuous_sInf (f := fun y x => truncatedKernel p a x y) hswap
private lemma minorantH_continuous {κ : ℝ≥0 → Kernel S S} {ρ : Measure S}
    (hρ : HasContinuousPositiveDensity κ ρ) {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    {K : Set S} (hK : IsCompact K) :
    Continuous (minorantH p ρ K) := by
  have hI : Continuous fun x : S => ∫ y in K, truncatedKernel p 4 x y ∂ρ :=
    continuous_integral_truncatedKernel hρ hp_cont (4 : ℝ≥0) hK
  have hreal : Continuous fun x : S =>
      min (1 : ℝ) (2 * ∫ y in K, truncatedKernel p 4 x y ∂ρ) :=
    (continuous_const : Continuous fun _ : S => (1 : ℝ)).min (continuous_const.mul hI)
  exact continuous_real_toNNReal.comp hreal

omit [MeasurableSpace S] [BorelSpace S] in
private lemma minorantK_continuous {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    {K : Set S} (hK : IsCompact K) :
    Continuous (minorantK p K) := by
  have hI : Continuous fun y : S => sInf ((fun x => truncatedKernel p 2 x y) '' K) :=
    continuous_sInf_truncatedKernel hp_cont (2 : ℝ≥0) hK
  have hreal : Continuous fun y : S =>
      min (1 : ℝ) (sInf ((fun x => truncatedKernel p 2 x y) '' K)) :=
    (continuous_const : Continuous fun _ : S => (1 : ℝ)).min hI
  exact continuous_real_toNNReal.comp hreal

private lemma minorantH_mem {κ : ℝ≥0 → Kernel S S} {ρ : Measure S}
    (hρ : HasContinuousPositiveDensity κ ρ) {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    (hp_pos : ∀ t x y, 0 < t → 0 < p t x y) {K : Set S} (hK : IsCompact K)
    (hKpos : 0 < ρ K) (x : S) :
    0 < minorantH p ρ K x ∧ minorantH p ρ K x ≤ 1 := by
  have hIpos : 0 < ∫ y in K, truncatedKernel p 4 x y ∂ρ :=
    integral_truncatedKernel_pos hρ hp_cont hp_pos (4 : ℝ≥0) hK hKpos x
  have hminpos : 0 < min (1 : ℝ) (2 * ∫ y in K, truncatedKernel p 4 x y ∂ρ) :=
    lt_min zero_lt_one (mul_pos two_pos hIpos)
  refine ⟨Real.toNNReal_pos.mpr hminpos, ?_⟩
  change Real.toNNReal (min (1 : ℝ) (2 * ∫ y in K, truncatedKernel p 4 x y ∂ρ)) ≤ (1 : ℝ≥0)
  rw [Real.toNNReal_le_iff_le_coe]
  simp

omit [MeasurableSpace S] [BorelSpace S] in
private lemma minorantK_mem {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    (hp_pos : ∀ t x y, 0 < t → 0 < p t x y) {K : Set S} (hK : IsCompact K)
    (hKne : K.Nonempty) (y : S) :
    0 < minorantK p K y ∧ minorantK p K y ≤ 1 := by
  have hcont : Continuous fun x : S => truncatedKernel p 2 x y := by
    have hpair : Continuous fun x : S => (x, y) := continuous_id.prodMk continuous_const
    exact (continuous_truncatedKernel hp_cont 2).comp hpair
  obtain ⟨x0, -, hsInf⟩ := hK.exists_sInf_image_eq hKne hcont.continuousOn
  have hsInf_pos : 0 < sInf ((fun x => truncatedKernel p 2 x y) '' K) := by
    rw [hsInf]
    exact truncatedKernel_pos hp_cont hp_pos 2 x0 y
  have hminpos : 0 < min (1 : ℝ) (sInf ((fun x => truncatedKernel p 2 x y) '' K)) :=
    lt_min zero_lt_one hsInf_pos
  refine ⟨Real.toNNReal_pos.mpr hminpos, ?_⟩
  change Real.toNNReal (min (1 : ℝ) (sInf ((fun x => truncatedKernel p 2 x y) '' K))) ≤ (1 : ℝ≥0)
  rw [Real.toNNReal_le_iff_le_coe]
  simp

omit [MeasurableSpace S] [BorelSpace S] in
private lemma minorantK_le_truncatedKernel {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    {K : Set S} (hK : IsCompact K) {y : S} (hy : y ∈ K) (z : S) :
    (minorantK p K z : ℝ≥0∞) ≤ ENNReal.ofReal (truncatedKernel p 2 y z) := by
  have hcont : Continuous fun x : S => truncatedKernel p 2 x z := by
    have hpair : Continuous fun x : S => (x, z) := continuous_id.prodMk continuous_const
    exact (continuous_truncatedKernel hp_cont 2).comp hpair
  have hle_real : min (1 : ℝ) (sInf ((fun x => truncatedKernel p 2 x z) '' K)) ≤
      truncatedKernel p 2 y z :=
    (min_le_right _ _).trans (csInf_le (hK.image hcont).bddBelow ⟨y, hy, rfl⟩)
  rw [show (minorantK p K z : ℝ≥0∞) =
      ENNReal.ofReal (min (1 : ℝ) (sInf ((fun x => truncatedKernel p 2 x z) '' K))) from
    rfl]
  exact ENNReal.ofReal_le_ofReal hle_real

private lemma minorantH_coe_le_ratePotential_indicator {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ : Measure S}
    (hP : IsConservativeFellerFamily κ P) (hρ : HasContinuousPositiveDensity κ ρ)
    {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    (hp_pos : ∀ t x y, 0 < t → 0 < p t x y)
    (hp_eq : ∀ t x, 0 < t → κ t x = ρ.withDensity fun y ↦ (p t x y : ℝ≥0∞))
    {K : Set S} (hK : IsCompact K) (x : S) :
    (minorantH p ρ K x : ℝ≥0∞) ≤
      2 * ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P (fun _ ↦ (4 : ℝ≥0∞))
            (K.indicator (fun _ ↦ (1 : ℝ≥0∞))) x := by
  classical
  have : IsLocallyFiniteMeasure ρ := hρ.isLocallyFiniteMeasure
  have hcont : Continuous fun y : S => truncatedKernel p 4 x y := by
    have hpair : Continuous fun y : S => (x, y) := continuous_const.prodMk continuous_id
    exact (continuous_truncatedKernel hp_cont 4).comp hpair
  have hint : IntegrableOn (fun y : S => truncatedKernel p 4 x y) K ρ :=
    hcont.continuousOn.integrableOn_compact hK
  rw [show (minorantH p ρ K x : ℝ≥0∞) =
      ENNReal.ofReal (min (1 : ℝ) (2 * ∫ y in K, truncatedKernel p 4 x y ∂ρ)) from
    rfl]
  have hle_min : min (1 : ℝ) (2 * ∫ y in K, truncatedKernel p 4 x y ∂ρ) ≤
      2 * ∫ y in K, truncatedKernel p 4 x y ∂ρ := min_le_right _ _
  refine le_trans (ENNReal.ofReal_le_ofReal hle_min) ?_
  rw [ENNReal.ofReal_mul zero_le_two]
  norm_num
  have hofReal : ENNReal.ofReal (∫ y in K, truncatedKernel p 4 x y ∂ρ) =
      ∫⁻ y in K, ENNReal.ofReal (truncatedKernel p 4 x y) ∂ρ :=
    ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun y => (truncatedKernel_pos hp_cont hp_pos 4 x y).le)
  rw [hofReal]
  have hstep := ratePotential_const_ge_truncatedKernel hP hρ hp_cont hp_eq (4 : ℝ≥0)
    (F := K.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    ((measurable_const : Measurable fun _ : S => (1 : ℝ≥0∞)).indicator hK.measurableSet) x
  have hEq : (∫⁻ y, ENNReal.ofReal (truncatedKernel p 4 x y) *
        K.indicator (fun _ ↦ (1 : ℝ≥0∞)) y ∂ρ) =
      ∫⁻ y in K, ENNReal.ofReal (truncatedKernel p 4 x y) ∂ρ := by
    rw [← lintegral_indicator hK.measurableSet]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ K <;> simp [Set.indicator, hy]
  have hAB : (∫⁻ y in K, ENNReal.ofReal (truncatedKernel p 4 x y) ∂ρ) ≤
      ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P (fun _ ↦ (4 : ℝ≥0∞))
        (K.indicator (fun _ ↦ (1 : ℝ≥0∞))) x := by
    rw [hEq] at hstep
    exact hstep
  exact mul_le_mul_right hAB 2

private lemma minorant_le_ratePotential_two {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ : Measure S}
    (hP : IsConservativeFellerFamily κ P) (hρ : HasContinuousPositiveDensity κ ρ)
    {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    (hp_pos : ∀ t x y, 0 < t → 0 < p t x y)
    (hp_eq : ∀ t x, 0 < t → κ t x = ρ.withDensity fun y ↦ (p t x y : ℝ≥0∞))
    {K : Set S} (hK : IsCompact K)
    {f : S → ℝ≥0∞} (hf : Measurable f) (x : S) :
    (∫⁻ y, (minorantK p K y : ℝ≥0∞) * f y ∂ρ) * (minorantH p ρ K x : ℝ≥0∞) ≤
      ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P (fun _ ↦ (2 : ℝ≥0∞)) f x := by
  classical
  let X : ℝ≥0 → CadlagPath S → S := fun t ω => ω.1 t
  have hX : Measurable fun q : ℝ≥0 × CadlagPath S => X q.1 q.2 :=
    measurable_eval_and_shift_cadlagPath.1
  have hM : IsMarkovFamily X (Filtration.pathRightCont IsCadlag) CadlagPath.shift P :=
    (isMarkovFamily_of_isConservativeFellerFamily hP).1
  let c : ℝ≥0∞ := ∫⁻ y, (minorantK p K y : ℝ≥0∞) * f y ∂ρ
  have hKy : ∀ y ∈ K, c ≤ ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f y := by
    intro y hy
    have hstep := ratePotential_const_ge_truncatedKernel hP hρ hp_cont hp_eq (2 : ℝ≥0) (F := f) hf y
    have hmono : c ≤ ∫⁻ z, ENNReal.ofReal (truncatedKernel p 2 y z) * f z ∂ρ := by
      refine lintegral_mono fun z => ?_
      exact mul_le_mul_left (minorantK_le_truncatedKernel hp_cont hK hy z) (f z)
    exact hmono.trans hstep
  have hU2_meas : Measurable (ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f) :=
    measurable_ratePotential hX (measurable_const : Measurable fun _ : S => (2 : ℝ≥0∞)) hf
  have hU2x : ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f x =
      ratePotential X P (fun _ ↦ (4 : ℝ≥0∞)) f x +
        ratePotential X P (fun _ ↦ (4 : ℝ≥0∞))
          (fun y => ((4 : ℝ≥0∞) - 2) * ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f y) x :=
    (ratePotential_eq_add_ratePotential hM hX hf
      (measurable_const : Measurable fun _ : S => (4 : ℝ≥0∞))
      (measurable_const : Measurable fun _ : S => (2 : ℝ≥0∞))
      (fun _ => by norm_num) ⟨4, fun _ => by norm_num⟩ x).1
  have hconst : ratePotential X P (fun _ ↦ (4 : ℝ≥0∞))
        (fun y => ((4 : ℝ≥0∞) - 2) * ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f y) x =
      2 * ratePotential X P (fun _ ↦ (4 : ℝ≥0∞))
        (ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f) x := by
    rw [show ((4 : ℝ≥0∞) - 2) = (2 : ℝ≥0∞) by norm_cast]
    exact ratePotential_const_mul hX (measurable_const : Measurable fun _ : S => (4 : ℝ≥0∞))
      (2 : ℝ≥0∞) hU2_meas x
  let ind : S → ℝ≥0∞ := K.indicator (fun _ ↦ (1 : ℝ≥0∞))
  have hind_meas : Measurable ind :=
    (measurable_const : Measurable fun _ : S => (1 : ℝ≥0∞)).indicator hK.measurableSet
  have hpoint : ∀ y : S, c * ind y ≤ ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f y := by
    intro y
    by_cases hy : y ∈ K
    · simp only [ind, Set.indicator_of_mem hy, mul_one]
      exact hKy y hy
    · simp [ind, Set.indicator_of_notMem hy]
  have hmono4 : ratePotential X P (fun _ ↦ (4 : ℝ≥0∞)) (fun y => c * ind y) x ≤
      ratePotential X P (fun _ ↦ (4 : ℝ≥0∞))
        (ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f) x :=
    ratePotential_mono (X := X) (P := P) (h := fun _ ↦ (4 : ℝ≥0∞)) hpoint x
  have hconst4 : ratePotential X P (fun _ ↦ (4 : ℝ≥0∞)) (fun y => c * ind y) x =
      c * ratePotential X P (fun _ ↦ (4 : ℝ≥0∞)) ind x :=
    ratePotential_const_mul hX (measurable_const : Measurable fun _ : S => (4 : ℝ≥0∞)) c hind_meas x
  have hcU4 : c * ratePotential X P (fun _ ↦ (4 : ℝ≥0∞)) ind x ≤
      ratePotential X P (fun _ ↦ (4 : ℝ≥0∞))
        (ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f) x := by
    rw [← hconst4]
    exact hmono4
  have hHle : (minorantH p ρ K x : ℝ≥0∞) ≤
      2 * ratePotential X P (fun _ ↦ (4 : ℝ≥0∞)) ind x :=
    minorantH_coe_le_ratePotential_indicator hP hρ hp_cont hp_pos hp_eq hK x
  calc
    c * (minorantH p ρ K x : ℝ≥0∞)
        ≤ c * (2 * ratePotential X P (fun _ ↦ (4 : ℝ≥0∞)) ind x) :=
          mul_le_mul_right hHle c
    _ = 2 * (c * ratePotential X P (fun _ ↦ (4 : ℝ≥0∞)) ind x) := by rw [mul_left_comm]
    _ ≤ 2 * ratePotential X P (fun _ ↦ (4 : ℝ≥0∞))
          (ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f) x :=
          mul_le_mul_right hcU4 2
    _ = ratePotential X P (fun _ ↦ (4 : ℝ≥0∞))
          (fun y => ((4 : ℝ≥0∞) - 2) * ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f y) x := hconst.symm
    _ ≤ ratePotential X P (fun _ ↦ (4 : ℝ≥0∞)) f x +
          ratePotential X P (fun _ ↦ (4 : ℝ≥0∞))
            (fun y => ((4 : ℝ≥0∞) - 2) * ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f y) x :=
          le_add_self
    _ = ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f x := hU2x.symm

private lemma minorant_le_ratePotential {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ : Measure S}
    (hP : IsConservativeFellerFamily κ P) (hρ : HasContinuousPositiveDensity κ ρ)
    {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    (hp_pos : ∀ t x y, 0 < t → 0 < p t x y)
    (hp_eq : ∀ t x, 0 < t → κ t x = ρ.withDensity fun y ↦ (p t x y : ℝ≥0∞))
    {K : Set S} (hK : IsCompact K) (hρKpos : 0 < ρ K)
    {f : S → ℝ≥0∞} (hf : Measurable f) (x : S) :
    (∫⁻ y, (minorantK p K y : ℝ≥0∞) * f y ∂ρ) *
      ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P
        (fun y => (minorantH p ρ K y : ℝ≥0∞))
        (fun y => (minorantH p ρ K y : ℝ≥0∞)) x ≤
      ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P
        (fun y => (minorantH p ρ K y : ℝ≥0∞)) f x := by
  classical
  let X : ℝ≥0 → CadlagPath S → S := fun t ω => ω.1 t
  have hX : Measurable fun q : ℝ≥0 × CadlagPath S => X q.1 q.2 :=
    measurable_eval_and_shift_cadlagPath.1
  have hM : IsMarkovFamily X (Filtration.pathRightCont IsCadlag) CadlagPath.shift P :=
    (isMarkovFamily_of_isConservativeFellerFamily hP).1
  let H : S → ℝ≥0∞ := fun y => (minorantH p ρ K y : ℝ≥0∞)
  have hHcont : Continuous (minorantH p ρ K) := minorantH_continuous hρ hp_cont hK
  have hHmeas : Measurable H := (ENNReal.continuous_coe.comp hHcont).measurable
  have hHmem := minorantH_mem hρ hp_cont hp_pos hK hρKpos
  have hHle1 : ∀ y, H y ≤ 1 := by
    intro y
    have hy : minorantH p ρ K y ≤ 1 := (hHmem y).2
    simpa [H] using (ENNReal.coe_le_coe.mpr hy)
  have hHsub : ∀ y, (1 : ℝ≥0∞) ≤ 2 - H y := by
    intro y
    have hHne : H y ≠ ∞ := by
      exact ne_top_of_le_ne_top (by norm_num : (1 : ℝ≥0∞) ≠ ∞) (hHle1 y)
    refine ENNReal.le_sub_of_add_le_left hHne ?_
    calc
      H y + 1 ≤ 1 + 1 := add_le_add (hHle1 y) le_rfl
      _ = 2 := by norm_num
  have hres := (ratePotential_eq_add_ratePotential (X := X) (P := P) hM hX hf
    (measurable_const : Measurable fun _ : S => (2 : ℝ≥0∞)) hHmeas
    (fun y => (hHle1 y).trans (by norm_num)) ⟨2, fun _ => by norm_num⟩ x).2
  have hU2_le : ∀ y, ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f y ≤
      ((2 : ℝ≥0∞) - H y) * ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f y := by
    intro y
    calc
      ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f y
          = 1 * ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f y := by rw [one_mul]
      _ ≤ ((2 : ℝ≥0∞) - H y) * ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f y :=
            mul_le_mul_left (hHsub y) _
  have hU_H_U2_le : ratePotential X P H (ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f) x ≤
      ratePotential X P H f x := by
    have hmono := ratePotential_mono (X := X) (P := P) (h := H) hU2_le x
    calc
      ratePotential X P H (ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f) x
          ≤ ratePotential X P H
              (fun y => ((2 : ℝ≥0∞) - H y) * ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f y) x :=
            hmono
      _ ≤ ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f x +
            ratePotential X P H
              (fun y => ((2 : ℝ≥0∞) - H y) * ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f y) x :=
            le_add_self
      _ = ratePotential X P H f x := hres.symm
  let c : ℝ≥0∞ := ∫⁻ y, (minorantK p K y : ℝ≥0∞) * f y ∂ρ
  have hpoint : ∀ y : S, c * H y ≤ ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f y := by
    intro y
    exact minorant_le_ratePotential_two hP hρ hp_cont hp_pos hp_eq hK hf y
  have hmonoH : ratePotential X P H (fun y => c * H y) x ≤
      ratePotential X P H (ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f) x :=
    ratePotential_mono (X := X) (P := P) (h := H) hpoint x
  have hconstH : ratePotential X P H (fun y => c * H y) x =
      c * ratePotential X P H H x :=
    ratePotential_const_mul hX hHmeas c hHmeas x
  calc
    c * ratePotential X P H H x
        = ratePotential X P H (fun y => c * H y) x := hconstH.symm
    _ ≤ ratePotential X P H (ratePotential X P (fun _ ↦ (2 : ℝ≥0∞)) f) x := hmonoH
    _ ≤ ratePotential X P H f x := hU_H_U2_le
/-- [kallenberg2021], Lemma 26.15: for a regular Feller process there are continuous functions
`h, k : S → (0, 1]` with the lower bounds (i) `U_2 f(x) ≥ ρ(k f) h(x)` and (ii)
`U_h f(x) ≥ ρ(k f) U_h h(x)`, for all measurable `f ≥ 0`. -/
theorem exists_isPotentialMinorant {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ : Measure S}
    (hP : IsConservativeFellerFamily κ P) (hρ : HasContinuousPositiveDensity κ ρ) :
    ∃ h k : S → ℝ≥0, IsPotentialMinorant P ρ h k := by
  by_cases hS : Nonempty S
  · classical
    obtain ⟨x0⟩ := hS
    obtain ⟨p, hp_cont, hp_pos, hp_eq⟩ := hρ.exists_density
    obtain ⟨K, hK, hKmem⟩ := exists_compact_mem_nhds x0
    have hKne : K.Nonempty := ⟨x0, mem_of_mem_nhds hKmem⟩
    have hρKpos : 0 < ρ K := by
      have hopen : ρ.IsOpenPosMeasure :=
        isOpenPosMeasure_of_hasContinuousPositiveDensity hP.isFellerTransitionSemigroup hρ
      obtain ⟨U, hUK, hUopen, hx0U⟩ := mem_nhds_iff.mp hKmem
      have hUne : 0 < ρ U := pos_iff_ne_zero.mpr (hopen.open_pos U hUopen ⟨x0, hx0U⟩)
      exact lt_of_lt_of_le hUne (measure_mono hUK)
    refine ⟨minorantH p ρ K, minorantK p K, ?_⟩
    refine ⟨minorantH_continuous hρ hp_cont hK,
      minorantK_continuous hp_cont hK,
      minorantH_mem hρ hp_cont hp_pos hK hρKpos,
      minorantK_mem hp_cont hp_pos hK hKne, ?_, ?_⟩
    · intro f hf x
      exact minorant_le_ratePotential_two hP hρ hp_cont hp_pos hp_eq hK hf x
    · intro f hf x
      exact minorant_le_ratePotential hP hρ hp_cont hp_pos hp_eq hK hρKpos hf x
  · have hEmpty : IsEmpty S := not_nonempty_iff.mp hS
    refine ⟨fun _ => 1, fun _ => 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact continuous_const
    · exact continuous_const
    · intro x; exact (hEmpty.false x).elim
    · intro x; exact (hEmpty.false x).elim
    · intro f hf x; exact (hEmpty.false x).elim
    · intro f hf x; exact (hEmpty.false x).elim

end Kallenberg.Internal.ErgodicTheory
