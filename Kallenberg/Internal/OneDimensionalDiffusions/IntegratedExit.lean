/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.StateContinuity
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Kallenberg.Internal.Martingale.OptionalTimes
import Kallenberg.Internal.JumpProcess.Points
import Kallenberg.Internal.Feller.CharacteristicOperatorFormula
import Kallenberg.Internal.StochasticEquations.SolutionTimeIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.ContinuousMap.Compact

/-! # Auxiliary results: Integrated transition identity at exit

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Speed`: the mean of
a continuous function of the state, integrated in time over `[0, t]`, its increment between the
start and an optional time with a finite mean, and its derivative in `t`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions

open StateContinuity

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

/-- The mean of the function `f` of the state, under the law of the paths started at `x`, integrated
in time over `[0, t]`. -/
noncomputable def IntegratedExit.U (P : Kernel EReal (ContinuousPath EReal)) (f : C(EReal, ℝ)) (t : ℝ≥0) (x : EReal) : ℝ :=
  ∫ s in Set.Iic t, obs P f s x ∂lebesgueNNReal

namespace IntegratedExit

/-! ### Integrals in time along one path -/

/-- Lebesgue measure on `[0, t]` is finite. -/
private lemma isFiniteMeasure_Iic (t : ℝ≥0) : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Iic t)) :=
  isFiniteMeasure_restrict.2 (by rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]; exact ENNReal.coe_ne_top)

/-- The integral over `[0, t]` is the integral over `(0, t]`. -/
private lemma setIntegral_Iic (h : ℝ≥0 → ℝ) (t : ℝ≥0) :
    ∫ s in Set.Iic t, h s ∂lebesgueNNReal = ∫ s in Set.Ioc 0 t, h s ∂lebesgueNNReal := by
  have : NullSingletonClass lebesgueNNReal := ⟨Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton⟩
  have h1 : Set.Iic t = Set.Icc 0 t := Set.ext fun s ↦ ⟨fun hs ↦ ⟨zero_le, hs⟩, fun hs ↦ hs.2⟩
  rw [h1]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

/-- The integral over the times before `a` is the integral over `(0, a]`. -/
private lemma setIntegral_coe_lt (h : ℝ≥0 → ℝ) (a : ℝ≥0) :
    ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < a}, h s ∂lebesgueNNReal = ∫ s in Set.Ioc 0 a, h s ∂lebesgueNNReal := by
  have : NullSingletonClass lebesgueNNReal := ⟨Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton⟩
  have h1 : {s : ℝ≥0 | (s : WithTop ℝ≥0) < a} = Set.Ico 0 a :=
    Set.ext fun s ↦ WithTop.coe_lt_coe.trans ⟨fun hs ↦ ⟨zero_le, hs⟩, fun hs ↦ hs.2⟩
  rw [h1]
  exact setIntegral_congr_set Ico_ae_eq_Ioc

/-- Additivity in time: moving the window `[0, t]` by `a` changes the integral by that of the
increments over the times before `a`. -/
private lemma setIntegral_window {h : ℝ≥0 → ℝ} (hh : Continuous h) (a t : ℝ≥0) :
    ∫ s in Set.Iic t, h (s + a) ∂lebesgueNNReal - ∫ s in Set.Iic t, h s ∂lebesgueNNReal =
      ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < a}, (h (t + s) - h s) ∂lebesgueNNReal := by
  have := Kallenberg.Internal.StochasticEquations.isFiniteMeasureOnCompacts_lebesgueNNReal
  have hi {k : ℝ≥0 → ℝ} (hk : Continuous k) (b c : ℝ≥0) : IntegrableOn k (Set.Ioc b c) lebesgueNNReal :=
    (hk.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hu (b c : ℝ≥0) : ∫ s in Set.Ioc 0 (b + c), h s ∂lebesgueNNReal =
      ∫ s in Set.Ioc 0 b, h s ∂lebesgueNNReal + ∫ s in Set.Ioc 0 c, h (b + s) ∂lebesgueNNReal := by
    have h1 := Kallenberg.Internal.StochasticEquations.integral_lebesgueNNReal_Ioc_add h b 0 c
    rw [add_zero] at h1
    rw [← h1, ← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hi hh _ _) (hi hh _ _),
      Set.Ioc_union_Ioc_eq_Ioc zero_le le_self_add]
  have hs : Continuous fun s ↦ h (t + s) := hh.comp (continuous_const.add continuous_id)
  rw [setIntegral_Iic, setIntegral_Iic, setIntegral_coe_lt, integral_sub (hi hs 0 a) (hi hh 0 a)]
  have h1 := hu a t
  have h2 := hu t a
  rw [add_comm t a] at h2
  simp only [add_comm _ a]
  linarith

/-! ### Measurability and Fubini -/

/-- A continuous function of the state is jointly measurable in the time and in the path. -/
private lemma measurable_joint (f : C(EReal, ℝ)) : Measurable fun z : ℝ≥0 × ContinuousPath EReal ↦ f (z.2.1 z.1) :=
  f.continuous.measurable.comp TimeValues.joint

/-- The mean at a fixed time is a measurable function of the starting point. -/
private lemma measurable_obs [IsMarkovKernel P] (f : C(EReal, ℝ)) (t : ℝ≥0) : Measurable (obs P f t) :=
  (((measurable_joint f).comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.integral_kernel (κ := P)).measurable

/-- The mean at a fixed time is bounded by the norm of the function. -/
private lemma norm_obs_le [IsMarkovKernel P] (f : C(EReal, ℝ)) (t : ℝ≥0) (x : EReal) : ‖obs P f t x‖ ≤ ‖f‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := P x) (f := fun w : ContinuousPath EReal ↦ f (w.1 t))
    (ae_of_all _ fun w ↦ f.norm_coe_le_norm _)
  rwa [probReal_univ, mul_one] at h

/-- The integrated mean is the mean of the integral along the path. -/
private lemma U_eq [IsMarkovKernel P] (f : C(EReal, ℝ)) (t : ℝ≥0) (x : EReal) :
    U P f t x = ∫ w, ∫ s in Set.Iic t, f (w.1 s) ∂lebesgueNNReal ∂P x := by
  have := isFiniteMeasure_Iic t
  exact integral_integral_swap (f := fun (s : ℝ≥0) (w : ContinuousPath EReal) ↦ f (w.1 s))
    (Integrable.of_bound (measurable_joint f).aestronglyMeasurable ‖f‖ (ae_of_all _ fun z ↦ f.norm_coe_le_norm _))

/-- The set of the pairs of a path and of a time before the optional time is measurable. -/
private lemma measurableSet_before {τ : ContinuousPath EReal → WithTop ℝ≥0} (ht : IsStoppingTime (Filtration.pathRightCont Continuous) τ) :
    MeasurableSet {z : ContinuousPath EReal × ℝ≥0 | (z.2 : WithTop ℝ≥0) < τ z.1} :=
  measurableSet_lt (WithTop.continuous_coe.measurable.comp measurable_snd) (ht.measurable'.comp measurable_fst)

/-- An optional time with a finite mean is almost surely finite. -/
private lemma ae_ne_top (x : EReal) {τ : ContinuousPath EReal → WithTop ℝ≥0} (ht : IsStoppingTime (Filtration.pathRightCont Continuous) τ)
    (hf : (∫⁻ w, timeToENNReal (τ w) ∂P x) < ∞) : ∀ᵐ w ∂P x, τ w ≠ ⊤ := by
  have := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hm : Measurable fun w ↦ timeToENNReal (τ w) := by
    simp only [← Kallenberg.Internal.Feller.lebesgueNNReal_coe_lt]
    exact measurable_measure_prodMk_left (ν := lebesgueNNReal) (measurableSet_before ht)
  filter_upwards [ae_lt_top hm hf.ne] with w hw htop
  rw [htop] at hw
  exact lt_irrefl _ hw

/-- Fubini up to an optional time with a finite mean, for a bounded function of the time and of the
path. -/
private lemma integral_before [IsMarkovKernel P] (x : EReal) {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (ht : IsStoppingTime (Filtration.pathRightCont Continuous) τ) (hf : (∫⁻ w, timeToENNReal (τ w) ∂P x) < ∞)
    {k : ContinuousPath EReal → ℝ≥0 → ℝ} (hk : Measurable (Function.uncurry k)) {C : ℝ} (hC : ∀ w s, ‖k w s‖ ≤ C) :
    ∫ w, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w}, k w s ∂lebesgueNNReal ∂P x =
      ∫ s, ∫ w in {w | (s : WithTop ℝ≥0) < τ w}, k w s ∂P x ∂lebesgueNNReal := by
  have := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hD := measurableSet_before ht
  have hfin : ((P x).prod lebesgueNNReal) {z : ContinuousPath EReal × ℝ≥0 | (z.2 : WithTop ℝ≥0) < τ z.1} < ∞ := by
    rw [Measure.prod_apply hD]
    refine lt_of_eq_of_lt (lintegral_congr fun w ↦ ?_) hf
    exact Kallenberg.Internal.Feller.lebesgueNNReal_coe_lt (τ w)
  have hint : Integrable ({z : ContinuousPath EReal × ℝ≥0 | (z.2 : WithTop ℝ≥0) < τ z.1}.indicator (Function.uncurry k))
      ((P x).prod lebesgueNNReal) := by
    refine (integrable_indicator_iff hD).2 ?_
    have : IsFiniteMeasure (((P x).prod lebesgueNNReal).restrict {z : ContinuousPath EReal × ℝ≥0 | (z.2 : WithTop ℝ≥0) < τ z.1}) :=
      isFiniteMeasure_restrict.2 hfin.ne
    exact Integrable.of_bound hk.aestronglyMeasurable C (ae_of_all _ fun z ↦ hC z.1 z.2)
  have h := integral_integral_swap (f := fun (w : ContinuousPath EReal) (s : ℝ≥0) ↦
    {z : ContinuousPath EReal × ℝ≥0 | (z.2 : WithTop ℝ≥0) < τ z.1}.indicator (Function.uncurry k) (w, s)) hint
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun w ↦ ?_)) (h.trans (integral_congr_ae (ae_of_all _ fun s ↦ ?_)))
  · exact (integral_indicator (Kallenberg.Internal.Feller.measurableSet_coe_lt (τ w))).symm
  · exact integral_indicator (measurable_prodMk_right hD)

/-! ### Restart for real functions -/

/-- The restart formula for a bounded real function of the path. -/
private lemma restart_real (h : IsDiffusion I P) (x : EReal) {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) {F : Set (ContinuousPath EReal)}
    (hm : MeasurableSet[hτ.ambientSpace] F) (hf : ∀ w ∈ F, τ w ≠ ⊤) {g : ContinuousPath EReal → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : ∀ w, ‖g w‖ ≤ C) :
    ∫ w in F, g (w.shift ((τ w).untopD 0)) ∂P x = ∫ w in F, ∫ v, g v ∂P (w.1 ((τ w).untopD 0)) ∂P x := by
  have := h.isMarkovKernel
  have hV : Measurable fun w : ContinuousPath EReal ↦ w.1 ((τ w).untopD 0) :=
    (TimeValues.past hτ).mono (fun _ hB ↦ hB.1) le_rfl
  have hθ : Measurable fun w : ContinuousPath EReal ↦ w.shift ((τ w).untopD 0) :=
    TimeValues.shift.comp ((hτ.measurable'.untopD 0).prodMk measurable_id)
  have key : ((P x).restrict F).map (fun w ↦ w.shift ((τ w).untopD 0)) =
      (P.comap (fun w : ContinuousPath EReal ↦ w.1 ((τ w).untopD 0)) hV) ∘ₘ ((P x).restrict F) := by
    refine Measure.ext fun A hA ↦ ?_
    have h1 := Restart.restart h x hτ hm hf (measurable_one.indicator hA)
    rw [← lintegral_map (measurable_one.indicator hA) hθ, lintegral_indicator_one hA] at h1
    rw [h1, Measure.bind_apply hA (Kernel.aemeasurable _)]
    exact lintegral_congr fun w ↦ lintegral_indicator_one hA
  have hi : Integrable g (((P x).restrict F).map (fun w ↦ w.shift ((τ w).untopD 0))) := by
    have := Measure.isFiniteMeasure_map ((P x).restrict F) (fun w ↦ w.shift ((τ w).untopD 0))
    exact Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hC)
  rw [← integral_map hθ.aemeasurable hg.aestronglyMeasurable]
  rw [key, Measure.comp_eq_comp_const_apply] at hi ⊢
  rw [Kernel.integral_comp hi]
  rfl

/-- Restart at a fixed time, on the event that the optional time has not yet come: this event
belongs to the past. -/
private lemma restart_before (h : IsDiffusion I P) (f : C(EReal, ℝ)) (t : ℝ≥0) (x : EReal) {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (ht : IsStoppingTime (Filtration.pathRightCont Continuous) τ) (s : ℝ≥0) :
    ∫ w in {w | (s : WithTop ℝ≥0) < τ w}, f (w.1 (t + s)) ∂P x = ∫ w in {w | (s : WithTop ℝ≥0) < τ w}, obs P f t (w.1 s) ∂P x := by
  obtain ⟨hs, he⟩ := Kallenberg.Internal.Martingale.ambientSpace_const (Filtration.pathRightCont (S := EReal) Continuous) s
  have hF : MeasurableSet[hs.ambientSpace] {w | (s : WithTop ℝ≥0) < τ w} := by
    rw [he]
    have h1 : {w | (s : WithTop ℝ≥0) < τ w} = {w | τ w ≤ s}ᶜ := Set.ext fun w ↦ (not_le (a := τ w) (b := s)).symm
    rw [h1]
    exact (ht s).compl
  exact restart_real h x hs hF (fun _ _ ↦ WithTop.coe_ne_top) (g := fun w ↦ f (w.1 t))
    ((measurable_joint f).comp (measurable_const.prodMk measurable_id)) fun w ↦ f.norm_coe_le_norm _

/-! ### The increment of the integrated mean -/

/-- For a regular diffusion and an optional time `τ` with a finite mean, the increment of the
integrated mean between the start and the state at the time `τ` is the mean of the integral, over
the times before `τ`, of the increment of the function under the transition of duration `t`. -/
theorem identity (hp : IsRegularDiffusion I P) (f : C(EReal, ℝ)) (t : ℝ≥0) (x : EReal) {τ : ContinuousPath EReal → WithTop ℝ≥0}
    (ht : IsStoppingTime (Filtration.pathRightCont Continuous) τ) (hf : (∫⁻ w, timeToENNReal (τ w) ∂P x) < ∞) :
    (∫ w, U P f t (w.1 ((τ w).untopD 0)) ∂P x) - U P f t x =
      ∫ w, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w}, (obs P f t (w.1 s) - f (w.1 s)) ∂lebesgueNNReal ∂P x := by
  have hd := hp.toIsDiffusion
  have := hd.isMarkovKernel
  have := isFiniteMeasure_Iic t
  have hne := ae_ne_top x ht hf
  -- the integral along the path, over `[0, t]`
  have hG : Measurable fun w : ContinuousPath EReal ↦ ∫ s in Set.Iic t, f (w.1 s) ∂lebesgueNNReal :=
    ((measurable_joint f).stronglyMeasurable.integral_prod_left' (μ := lebesgueNNReal.restrict (Set.Iic t))).measurable
  have hGC (w : ContinuousPath EReal) : ‖∫ s in Set.Iic t, f (w.1 s) ∂lebesgueNNReal‖ ≤
      ‖f‖ * (lebesgueNNReal.restrict (Set.Iic t)).real Set.univ :=
    norm_integral_le_of_norm_le_const (ae_of_all _ fun s ↦ f.norm_coe_le_norm _)
  have hθ : Measurable fun w : ContinuousPath EReal ↦ w.shift ((τ w).untopD 0) :=
    TimeValues.shift.comp ((ht.measurable'.untopD 0).prodMk measurable_id)
  -- restart at the time `τ`
  have h1 : ∫ w, U P f t (w.1 ((τ w).untopD 0)) ∂P x =
      ∫ w, ∫ s in Set.Iic t, f ((w.shift ((τ w).untopD 0)).1 s) ∂lebesgueNNReal ∂P x := by
    have h2 := restart_real hd x ht (F := {w | τ w ≠ ⊤})
      (Kallenberg.Internal.Martingale.measurable_ambientSpace ht (measurableSet_singleton ⊤).compl) (fun _ hw ↦ hw) hG hGC
    rw [Measure.restrict_eq_self_of_ae_mem (s := {w | τ w ≠ ⊤}) hne] at h2
    simp only [U_eq]
    exact h2.symm
  have hGi : Integrable (fun w ↦ ∫ s in Set.Iic t, f ((w.shift ((τ w).untopD 0)).1 s) ∂lebesgueNNReal) (P x) :=
    Integrable.of_bound (hG.comp hθ).aestronglyMeasurable _ (ae_of_all _ fun w ↦ hGC _)
  rw [h1, U_eq, ← integral_sub hGi (Integrable.of_bound hG.aestronglyMeasurable _ (ae_of_all _ hGC))]
  -- additivity in time along the path
  have h3 : ∫ w, (∫ s in Set.Iic t, f ((w.shift ((τ w).untopD 0)).1 s) ∂lebesgueNNReal - ∫ s in Set.Iic t, f (w.1 s) ∂lebesgueNNReal) ∂P x =
      ∫ w, ∫ s in {s : ℝ≥0 | (s : WithTop ℝ≥0) < τ w}, (f (w.1 (t + s)) - f (w.1 s)) ∂lebesgueNNReal ∂P x := by
    refine integral_congr_ae ?_
    filter_upwards [hne] with w hw
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 hw
    rw [← ha, WithTop.untopD_coe]
    exact setIntegral_window (f.continuous.comp w.2) a t
  -- the two Fubini interchanges, and restart at the fixed times
  have hm0 : Measurable fun z : ContinuousPath EReal × ℝ≥0 ↦ f (z.1.1 z.2) := (measurable_joint f).comp measurable_swap
  have hm1 : Measurable fun z : ContinuousPath EReal × ℝ≥0 ↦ f (z.1.1 (t + z.2)) :=
    (measurable_joint f).comp ((measurable_const.add measurable_snd).prodMk measurable_fst)
  have hm2 : Measurable fun z : ContinuousPath EReal × ℝ≥0 ↦ obs P f t (z.1.1 z.2) :=
    (measurable_obs f t).comp (TimeValues.joint.comp measurable_swap)
  rw [h3, integral_before x ht hf (k := fun w s ↦ f (w.1 (t + s)) - f (w.1 s)) (hm1.sub hm0)
      (fun w s ↦ norm_sub_le_of_le (f.norm_coe_le_norm _) (f.norm_coe_le_norm _)),
    integral_before x ht hf (k := fun w s ↦ obs P f t (w.1 s) - f (w.1 s)) (hm2.sub hm0)
      (fun w s ↦ norm_sub_le_of_le (norm_obs_le f t _) (f.norm_coe_le_norm _))]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  have hi {k : ContinuousPath EReal × ℝ≥0 → ℝ} (hk : Measurable k) (hkC : ∀ z, ‖k z‖ ≤ ‖f‖) :
      Integrable (fun w ↦ k (w, s)) ((P x).restrict {w | (s : WithTop ℝ≥0) < τ w}) :=
    Integrable.of_bound (hk.comp measurable_prodMk_right).aestronglyMeasurable ‖f‖ (ae_of_all _ fun w ↦ hkC _)
  have i0 := hi hm0 fun z ↦ f.norm_coe_le_norm _
  have i1 := hi hm1 fun z ↦ f.norm_coe_le_norm _
  have i2 := hi hm2 fun z ↦ norm_obs_le f t _
  exact (integral_sub i1 i0).trans ((congrArg (· - _) (restart_before hd f t x ht s)).trans (integral_sub i2 i0).symm)

/-! ### The derivative in time -/

/-- The mean of a continuous function of the state is continuous in the time. -/
private lemma continuous_obs [IsMarkovKernel P] (f : C(EReal, ℝ)) (x : EReal) : Continuous fun s : ℝ≥0 ↦ obs P f s x :=
  continuous_of_dominated (F := fun (s : ℝ≥0) (w : ContinuousPath EReal) ↦ f (w.1 s)) (bound := fun _ ↦ ‖f‖)
    (fun _ ↦ ((measurable_joint f).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    (fun _ ↦ ae_of_all _ fun _ ↦ f.norm_coe_le_norm _) (integrable_const _) (ae_of_all _ fun w ↦ f.continuous.comp w.2)

/-- For a Markov kernel, the integrated mean has the derivative `obs P f t x` at every time `t > 0`.
-/
theorem derivative (P : Kernel EReal (ContinuousPath EReal)) [IsMarkovKernel P] (f : C(EReal, ℝ)) (x : EReal) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ ↦ U P f r.toNNReal x) (obs P f t.toNNReal x) t := by
  have hc : Continuous fun r : ℝ ↦ obs P f r.toNNReal x := (continuous_obs f x).comp continuous_real_toNNReal
  refine (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with r hr
  rw [U, setIntegral_Iic, Kallenberg.Internal.BrownianCalculus.integral_Ioc_lebesgueNNReal, Real.coe_toNNReal r (le_of_lt hr)]

end IntegratedExit
end Internal.OneDimensionalDiffusions
end Kallenberg
