/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.PathMeasureCalculus
public import Kallenberg.Internal.Feller.PathMeasurability

/-! # Auxiliary results: The functional of a bounded density

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.AdditiveFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.LocalTime

section Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)]

/-- A right-continuous process with values in a metric space, measurable at each time, is jointly
measurable up to each fixed time, with respect to the σ-field at that time. -/
private lemma measurable_uncurry_of_isRightContinuous {Ω E : Type*} {m : MeasurableSpace Ω} [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {f : ℝ≥0 → Ω → E} {t : ℝ≥0} (hm : ∀ s ≤ t, Measurable (f s))
    (hrc : ∀ ω, IsRightContinuous fun s ↦ f s ω) :
    Measurable fun p : Set.Iic t × Ω ↦ f p.1 p.2 := by
  have hr (ω : Ω) : IsRightContinuous fun s ↦ f (min s t) ω := fun s ↦ by
    have h1 : ContinuousWithinAt (fun s ↦ f s ω) (Set.Ici (min s t)) (min s t) :=
      continuousWithinAt_Ioi_iff_Ici.1 (hrc ω _)
    exact ContinuousWithinAt.comp (g := fun s ↦ f s ω) (f := fun s ↦ min s t) h1
      (continuous_id.min continuous_const).continuousWithinAt fun r hr ↦
        min_le_min_right t (Set.mem_Ioi.1 hr).le
  have h := Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous
    (Y := fun s (p : Set.Iic t × Ω) ↦ f (min s t) p.2)
    (fun s ↦ (hm _ (min_le_right s t)).comp measurable_snd)
    (fun p ↦ hr p.2) (ρ := fun p ↦ (p.1 : ℝ≥0))
    (measurable_subtype_coe.comp measurable_fst)
  convert h using 2 with p
  exact congrArg (f · p.2) (min_eq_left (show (p.1 : ℝ≥0) ≤ t from p.1.2)).symm

/-- The canonical process is progressive for the Feller filtration. -/
private lemma isProgressive_eval :
    IsProgressive (fellerFiltration S) fun t (x : FellerPath S) ↦ x.1 t := by
  have hPol : PolishSpace (OnePoint S) := Kallenberg.Internal.Feller.polishSpace_onePoint S
  let _ : MetricSpace (OnePoint S) := TopologicalSpace.metrizableSpaceMetric (OnePoint S)
  exact fun t ↦ measurable_uncurry_of_isRightContinuous (m := fellerFiltration S t)
    (fun s hs ↦ (Kallenberg.Internal.Feller.adapted_eval s).mono ((fellerFiltration S).mono hs) le_rfl)
    fun x ↦ x.2.isCadlag.isRightContinuous

/-- The evaluation at a fixed time is measurable in the time for a fixed path. -/
private lemma measurable_eval_fixed_path (ω : FellerPath S) :
    Measurable fun s : ℝ≥0 ↦ ω.1 s :=
  (Kallenberg.Internal.Feller.measurable_eval_and_fellerShift (S := S)).1.comp
    (measurable_id.prodMk measurable_const)

/-- A measurable function on `S` composed with a fixed path is measurable in time. -/
private lemma measurable_path_nnreal {f : OnePoint S → ℝ≥0} (hf : Measurable f) (ω : FellerPath S) :
    Measurable fun s : ℝ≥0 ↦ f (ω.1 s) :=
  hf.comp (measurable_eval_fixed_path ω)

/-- [kallenberg2021], before Lemma 29.19, formula (12): for a bounded measurable nonnegative density
`f`, the integral `t ↦ ∫_0^t f(ω_s) ds` satisfies the exact additivity
`A_{s+t}(ω) = A_s(ω) + A_t(ω.shift s)` for every path `ω`. -/
theorem setIntegral_shift_eq {f : OnePoint S → ℝ≥0} (hf : Measurable f) (hb : ∃ C, ∀ x, f x ≤ C)
    (s t : ℝ≥0) (ω : FellerPath S) :
    ∫ u in Set.Iic (s + t), (f (ω.1 u) : ℝ) ∂lebesgueNNReal =
      ∫ u in Set.Iic s, (f (ω.1 u) : ℝ) ∂lebesgueNNReal +
        ∫ u in Set.Iic t, (f ((ω.shift s).1 u) : ℝ) ∂lebesgueNNReal := by
  let y : ℝ≥0 → ℝ := fun u ↦ (f (ω.1 u) : ℝ)
  have hy : Measurable y := (hf.coe_nnreal_real).comp (measurable_eval_fixed_path ω)
  obtain ⟨C, hC⟩ := hb
  have hbdd : ∀ u : ℝ≥0, |y u| ≤ (C : ℝ) := fun u ↦ by
    dsimp only [y]
    rw [abs_of_nonneg (NNReal.coe_nonneg (f (ω.1 u)))]
    exact_mod_cast hC (ω.1 u)
  have hst : s ≤ s + t := by simp
  have hsub := Kallenberg.Internal.Feller.setIntegral_Iic_sub_setIntegral_Iic (y := y) hy (C := (C : ℝ)) hbdd hst
  rw [show s + t - s = t by exact add_tsub_cancel_left s t] at hsub
  have hshift : (∫ u in Set.Iic t, y (s + u) ∂lebesgueNNReal) =
      ∫ u in Set.Iic t, (f ((ω.shift s).1 u) : ℝ) ∂lebesgueNNReal := by
    refine setIntegral_congr_fun measurableSet_Iic fun u _ ↦ ?_
    dsimp only [y]
    rw [add_comm s u, ← Kallenberg.Internal.Feller.fellerShift_apply (x := ω) (s := s) (t := u)]
  rw [hshift] at hsub
  have h := (sub_eq_iff_eq_add).1 hsub
  simpa [add_comm] using h

/-- The integral functional of a bounded measurable density is adapted to the Feller filtration. -/
private lemma measurable_setIntegral_Iic_eval {f : OnePoint S → ℝ≥0} (hf : Measurable f) (t : ℝ≥0) :
    Measurable[fellerFiltration S t] fun ω : FellerPath S ↦
      ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal := by
  classical
  let _ : MeasurableSpace (FellerPath S) := fellerFiltration S t
  have hprog := isProgressive_eval (S := S) t
  have hmin : Measurable fun p : ℝ≥0 × FellerPath S ↦ min p.1 t :=
    measurable_fst.min measurable_const
  have he : Measurable fun p : ℝ≥0 × FellerPath S ↦
      ((⟨min p.1 t, Set.mem_Iic.mpr (min_le_right p.1 t)⟩ : Set.Iic t), p.2) :=
    (hmin.subtype_mk).prodMk measurable_snd
  have hcomp : Measurable fun p : ℝ≥0 × FellerPath S ↦
      (f (p.2.1 (min p.1 t)) : ℝ≥0∞) :=
    hf.coe_nnreal_ennreal.comp (hprog.comp he)
  have : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Iic t)) :=
    Kallenberg.Internal.Feller.isFiniteMeasure_restrict_Iic_lebesgueNNReal t
  have hlin : Measurable fun ω : FellerPath S ↦
      ∫⁻ s in Set.Iic t, (f (ω.1 (min s t)) : ℝ≥0∞) ∂lebesgueNNReal :=
    hcomp.lintegral_prod_left'
  have hlin' : Measurable fun ω : FellerPath S ↦
      ∫⁻ s in Set.Iic t, (f (ω.1 s) : ℝ≥0∞) ∂lebesgueNNReal := by
    have hEq : (fun ω : FellerPath S ↦ ∫⁻ s in Set.Iic t, (f (ω.1 (min s t)) : ℝ≥0∞) ∂lebesgueNNReal) =
        fun ω : FellerPath S ↦ ∫⁻ s in Set.Iic t, (f (ω.1 s) : ℝ≥0∞) ∂lebesgueNNReal := by
      funext ω
      exact setLIntegral_congr_fun measurableSet_Iic fun s hs ↦ by
        rw [min_eq_left (Set.mem_Iic.1 hs)]
    rw [← hEq]
    exact hlin
  have htoReal : Measurable fun ω : FellerPath S ↦
      (∫⁻ s in Set.Iic t, (f (ω.1 s) : ℝ≥0∞) ∂lebesgueNNReal).toReal :=
    hlin'.ennreal_toReal
  have hEq : (fun ω : FellerPath S ↦
      ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) =
      fun ω : FellerPath S ↦
        (∫⁻ s in Set.Iic t, (f (ω.1 s) : ℝ≥0∞) ∂lebesgueNNReal).toReal := by
    funext ω
    have hmeas : AEMeasurable (fun s : ℝ≥0 ↦ (f (ω.1 s) : ℝ≥0∞))
        (lebesgueNNReal.restrict (Set.Iic t)) :=
      (((hf.coe_nnreal_ennreal).comp (measurable_eval_fixed_path ω))).aemeasurable
    have hfin : ∀ᵐ s ∂(lebesgueNNReal.restrict (Set.Iic t)), (f (ω.1 s) : ℝ≥0∞) < ∞ :=
      ae_of_all _ fun s ↦ ENNReal.coe_lt_top
    have h := integral_toReal (μ := lebesgueNNReal.restrict (Set.Iic t)) hmeas hfin
    simpa [ENNReal.coe_toReal] using h
  rw [hEq]
  exact htoReal

/-- [kallenberg2021], before Lemma 29.19, formula (12): the integral functional is constant after
the terminal time when `f(∞) = 0`. -/
private lemma path_setIntegral_eq_of_terminalTime_le {f : OnePoint S → ℝ≥0} (hf : Measurable f)
    (hb : ∃ C, ∀ x, f x ≤ C) (h0 : f OnePoint.infty = 0) (ω : FellerPath S)
    {s t : ℝ≥0} (hs : terminalTime ω.1 ≤ s) (hst : s ≤ t) :
    ∫ u in Set.Iic t, (f (ω.1 u) : ℝ) ∂lebesgueNNReal =
      ∫ u in Set.Iic s, (f (ω.1 u) : ℝ) ∂lebesgueNNReal := by
  let y : ℝ≥0 → ℝ := fun u ↦ (f (ω.1 u) : ℝ)
  have hy : Measurable y := (hf.coe_nnreal_real).comp (measurable_eval_fixed_path ω)
  obtain ⟨C, hC⟩ := hb
  have hbdd : ∀ u : ℝ≥0, |y u| ≤ (C : ℝ) := fun u ↦ by
    dsimp only [y]
    rw [abs_of_nonneg (NNReal.coe_nonneg (f (ω.1 u)))]
    exact_mod_cast hC (ω.1 u)
  have hsub := Kallenberg.Internal.Feller.setIntegral_Iic_sub_setIntegral_Iic (y := y) hy (C := (C : ℝ)) hbdd hst
  have hzero : (∫ u in Set.Iic (t - s), y (s + u) ∂lebesgueNNReal) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ ?_
    dsimp only [y]
    have hsu : s ≤ s + u := by simp
    have hle : terminalTime ω.1 ≤ s + u := hs.trans (WithTop.coe_le_coe.mpr hsu)
    have hinf : ω.1 (s + u) = OnePoint.infty :=
      (Kallenberg.Internal.Feller.eq_infty_iff_terminalTime_le ω (s + u)).1.mpr hle
    rw [hinf, h0]
    simp
  rw [hzero] at hsub
  exact sub_eq_zero.mp hsub

/-- [kallenberg2021], before Lemma 29.19, formula (12): for a bounded, measurable, nonnegative `f`
on `S`, vanishing at `∞`, the process `A_t = ∫_0^t f(X_s) ds` is a perfect continuous additive
functional of the canonical Feller process. -/
theorem isPerfectAdditiveFunctional_setIntegral {Q : Kernel (OnePoint S) (FellerPath S)}
    {f : OnePoint S → ℝ≥0} (hf : Measurable f) (hb : ∃ C, ∀ x, f x ≤ C) (h0 : f OnePoint.infty = 0) :
    IsPerfectAdditiveFunctional Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1)
      (fun t ω ↦ ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) := by
  refine ⟨{ adapted := fun t ↦ measurable_setIntegral_Iic_eval hf t
            ae_zero := fun x ↦ ae_of_all _ fun ω ↦ pathMeasure_setIntegral_zero _
            ae_monotone := fun x ↦ ae_of_all _ fun ω ↦
              pathMeasure_setIntegral_monotone (measurable_path_nnreal hf ω)
                (hb.imp fun C hC s ↦ hC (ω.1 s))
            ae_continuous := fun x ↦ ae_of_all _ fun ω ↦
              pathMeasure_setIntegral_continuous (measurable_path_nnreal hf ω)
                (hb.imp fun C hC s ↦ hC (ω.1 s))
            ae_eq_of_lifetime_le := fun x ↦ ae_of_all _ fun ω s t hs hst ↦
              path_setIntegral_eq_of_terminalTime_le hf hb h0 ω hs hst
            ae_add := fun x s ↦ ae_of_all _ fun ω t _ ↦ setIntegral_shift_eq hf hb s t ω }, ?_⟩
  intro x
  exact ae_of_all _ fun ω s t _ ↦ setIntegral_shift_eq hf hb s t ω

/-- The discount factor `t ↦ exp(-α t)` is measurable on `ℝ≥0`. -/
private lemma measurable_exp_discount (α : ℝ≥0) :
    Measurable fun t : ℝ≥0 ↦ ENNReal.ofReal (Real.exp (-(α * t))) := by
  refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
  exact (NNReal.continuous_coe.measurable.comp (measurable_const.mul measurable_id)).neg

/-- [kallenberg2021], before Lemma 29.19, formula (12): the `α`-potential of the integral
functional of a bounded measurable density `f` is
`U^α f(x) = ∫_0^∞ e^{-α t} E_x f(X_t) dt`. -/
private lemma additivePotential_setIntegral_eq {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
    {Q : Kernel (OnePoint S) (FellerPath S)} (hQ : IsFellerFamily T Q)
    {f : OnePoint S → ℝ≥0} (hf : Measurable f) (hb : ∃ C, ∀ x, f x ≤ C)
    (α : ℝ≥0) (x : OnePoint S) :
    additivePotential Q (fun t ω ↦ ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) α x =
      ∫⁻ t, ENNReal.ofReal (Real.exp (-(α * t))) * ∫⁻ ω, f (ω.1 t) ∂Q x ∂lebesgueNNReal := by
  have hQk : IsMarkovKernel Q := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  unfold additivePotential
  have hinner (ω : FellerPath S) :
      (∫⁻ t, ENNReal.ofReal (Real.exp (-(α * t))) ∂pathMeasure (fun t ↦
          ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal)) =
        ∫⁻ t, ENNReal.ofReal (Real.exp (-(α * t))) * (f (ω.1 t) : ℝ≥0∞) ∂lebesgueNNReal := by
    have hy : Measurable fun s : ℝ≥0 ↦ f (ω.1 s) := measurable_path_nnreal hf ω
    have hbω : ∃ C, ∀ s : ℝ≥0, f (ω.1 s) ≤ C := hb.imp fun C hC s ↦ hC (ω.1 s)
    rw [pathMeasure_setIntegral_eq_withDensity hy hbω]
    have hden : Measurable fun s : ℝ≥0 ↦ (f (ω.1 s) : ℝ≥0∞) :=
      hf.coe_nnreal_ennreal.comp (measurable_eval_fixed_path ω)
    rw [lintegral_withDensity_eq_lintegral_mul lebesgueNNReal hden (measurable_exp_discount α)]
    simp only [Pi.mul_apply, mul_comm]
  calc
    ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (Real.exp (-(α * t))) ∂pathMeasure (fun t ↦
        ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) ∂Q x
        = ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (Real.exp (-(α * t))) * (f (ω.1 t) : ℝ≥0∞)
            ∂lebesgueNNReal ∂Q x := by
          congr with ω
          exact hinner ω
    _ = ∫⁻ t, ∫⁻ ω, ENNReal.ofReal (Real.exp (-(α * t))) * (f (ω.1 t) : ℝ≥0∞)
            ∂Q x ∂lebesgueNNReal := by
          refine lintegral_lintegral_swap (μ := Q x) (ν := lebesgueNNReal) ?_
          have hK : Measurable fun p : FellerPath S × ℝ≥0 ↦
              ENNReal.ofReal (Real.exp (-(α * p.2))) :=
            (measurable_exp_discount α).comp measurable_snd
          have hval : Measurable fun p : FellerPath S × ℝ≥0 ↦ (f (p.1.1 p.2) : ℝ≥0∞) :=
            hf.coe_nnreal_ennreal.comp
              ((Kallenberg.Internal.Feller.measurable_eval_and_fellerShift (S := S)).1.comp measurable_swap)
          exact (hK.mul hval).aemeasurable
    _ = ∫⁻ t, ENNReal.ofReal (Real.exp (-(α * t))) * ∫⁻ ω, f (ω.1 t) ∂Q x
            ∂lebesgueNNReal := by
          congr with t
          exact lintegral_const_mul _ (hf.coe_nnreal_ennreal.comp
            (Kallenberg.Internal.Feller.measurable_fellerPath_eval t))

/-- [kallenberg2021], before Lemma 29.19, formula (12): for a bounded, measurable `f ≥ 0` on `S`,
the process `A_t = ∫_0^t f(X_s) ds` is a perfect continuous additive functional, and its
`α`-potential is `U^α f(x) = ∫_0^∞ e^{-α t} E_x f(X_t) dt`. Here `f` is defined on `S ∪ {∞}`, with
`f(∞) = 0`. -/
theorem isPerfectAdditiveFunctional_integral_and_additivePotential_eq
    {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)} {Q : Kernel (OnePoint S) (FellerPath S)}
    (hQ : IsFellerFamily T Q) {f : OnePoint S → ℝ≥0}
    (hf : Measurable f) (hb : ∃ C, ∀ x, f x ≤ C) (h0 : f OnePoint.infty = 0) :
    IsPerfectAdditiveFunctional Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1)
        (fun t ω ↦ ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) ∧
      ∀ (α : ℝ≥0) x, additivePotential Q (fun t ω ↦ ∫ s in Set.Iic t, (f (ω.1 s) : ℝ) ∂lebesgueNNReal) α x =
        ∫⁻ t, ENNReal.ofReal (Real.exp (-(α * t))) * ∫⁻ ω, f (ω.1 t) ∂Q x ∂lebesgueNNReal := by
  exact ⟨isPerfectAdditiveFunctional_setIntegral hf hb h0, fun α x ↦ additivePotential_setIntegral_eq hQ hf hb α x⟩

end Feller

end Kallenberg.Internal.LocalTime
