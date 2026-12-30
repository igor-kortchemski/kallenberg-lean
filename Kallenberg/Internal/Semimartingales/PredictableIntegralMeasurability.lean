/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.IntegralFoundations
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Kallenberg.Internal.Semimartingales.LeftLimitProcesses
public import Kallenberg.Internal.Semimartingales.PathIntegrals
public import Kallenberg.Internal.Semimartingales.PathVariation
public import Kallenberg.Internal.Semimartingales.Predictability

/-! # Increasing processes; right-continuous predictable processes; measurability of Stieltjes integrals

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.PredictableProcesses`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

section ProcessChecks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

section KernelIntegral

/-- A measurable family of pointwise finite measures yields a measurable Bochner integral, with the
convention that the integral of a nonintegrable function is `0`. -/
private lemma measurable_integral_of_finite_kernel {κ : Ω → Measure ℝ≥0} {t : ℝ≥0}
    (hκ : Measurable[𝓕 t] κ) (hfin : ∀ ω, IsFiniteMeasure (κ ω))
    {f : Ω → ℝ≥0 → ℝ}
    (hf : Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0)] (Function.uncurry f)) :
    Measurable[𝓕 t] fun ω ↦ ∫ s, f ω s ∂κ ω := by
  classical
  let _ : MeasurableSpace Ω := 𝓕 t
  let s : ℕ → SimpleFunc (Ω × ℝ≥0) ℝ :=
    SimpleFunc.approxOn (Function.uncurry f) hf (Set.range (Function.uncurry f) ∪ {0}) 0 (by simp)
  let s' : ℕ → Ω → SimpleFunc ℝ≥0 ℝ := fun n ω => (s n).comp (Prod.mk ω) measurable_prodMk_left
  have hnorm : Measurable fun ω ↦ ∫⁻ θ, ‖f ω θ‖ₑ ∂κ ω := by
    have hfun : Measurable (Function.uncurry fun ω θ => ‖f ω θ‖ₑ) := hf.enorm
    exact measurable_lintegral_of_forall_isFiniteMeasure hκ hfin hfun
  have hIntSet : MeasurableSet {ω | Integrable (f ω) (κ ω)} := by
    have h1 : {ω | Integrable (f ω) (κ ω)} =
        {ω | ∫⁻ θ, ‖f ω θ‖ₑ ∂κ ω < ∞} := by
      ext ω
      simp only [Integrable, HasFiniteIntegral, hf.of_uncurry_left.aestronglyMeasurable, true_and,
        Set.mem_ofPred_eq]
    rw [h1]
    exact measurableSet_lt hnorm measurable_const
  let K : Kernel Ω ℝ≥0 := ⟨κ, hκ⟩
  have hKfin : ∀ ω, IsFiniteMeasure (K ω) := hfin
  have hSmeas : ∀ n, Measurable fun ω ↦ (s' n ω).integral (κ ω) := by
    intro n
    have hsub : ∀ ω, ((s' n ω).range.filter fun c => c ≠ 0) ⊆ (s n).range := by
      intro ω
      exact Finset.Subset.trans (Finset.filter_subset _ _) (SimpleFunc.range_comp_subset_range _ _)
    simp only [SimpleFunc.integral_eq_sum_of_subset (hsub _)]
    refine Finset.measurable_sum _ fun c _ => ?_
    refine (Measurable.ennreal_toReal ?_).smul_const c
    simp only [s', SimpleFunc.coe_comp, Set.preimage_comp]
    change Measurable fun ω => K ω (Prod.mk ω ⁻¹' ((s n) ⁻¹' {c}))
    exact Kernel.measurable_kernel_prodMk_left_of_finite (κ := K) ((s n).measurableSet_fiber c) hKfin
  let f' : ℕ → Ω → ℝ := fun n =>
    {ω | Integrable (f ω) (κ ω)}.indicator fun ω => (s' n ω).integral (κ ω)
  have hf' : ∀ n, Measurable (f' n) := fun n => (hSmeas n).indicator hIntSet
  have h2f' : Tendsto f' atTop (𝓝 fun ω ↦ ∫ θ, f ω θ ∂κ ω) := by
    rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : Integrable (f ω) (κ ω)
    · have hge : ∀ n, Integrable (s' n ω) (κ ω) := by
        intro n
        refine (hω.norm.add hω.norm).mono' (s' n ω).aestronglyMeasurable ?_
        filter_upwards with θ
        simp_rw [s', SimpleFunc.coe_comp]
        exact SimpleFunc.norm_approxOn_zero_le hf (by simp) (ω, θ) n
      simp only [f', Set.mem_ofPred_eq, hω, Set.indicator_of_mem,
        SimpleFunc.integral_eq_integral _ (hge _)]
      refine tendsto_integral_of_dominated_convergence
        (fun θ => ‖f ω θ‖ + ‖f ω θ‖) (fun n => (s' n ω).aestronglyMeasurable)
        (hω.norm.add hω.norm) ?_ ?_
      · intro n
        refine Filter.Eventually.of_forall fun θ => ?_
        simp only [s', SimpleFunc.coe_comp, Function.comp_apply]
        exact SimpleFunc.norm_approxOn_zero_le hf (by simp) (ω, θ) n
      · refine Filter.Eventually.of_forall fun θ => ?_
        simpa only [s, s', SimpleFunc.coe_comp, Function.comp_apply, Function.uncurry_apply_pair] using
          SimpleFunc.tendsto_approxOn hf (s := Set.range (Function.uncurry f) ∪ {0}) (y₀ := 0)
            (by simp) (subset_closure (by simp)) (x := (ω, θ))
    · simp [f', Set.mem_ofPred_eq, hω, integral_undef]
  exact measurable_of_tendsto_metrizable hf' h2f'

end KernelIntegral

section PathKernel

/-- A process adapted to `𝓕` whose paths are nondecreasing and right-continuous has a path measure
which, on `(0, t]`, is a measurable function of `ω` for `𝓕 t`. -/
private lemma measurable_pathMeasure_restrict_Ioc {A : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} (hA : Adapted 𝓕 A)
    (hmono : ∀ ω, Monotone fun s => A s ω) (hrc : ∀ ω, IsRightContinuous fun s => A s ω) :
    Measurable[𝓕 t] fun ω => (pathMeasure fun s => A s ω).restrict (Set.Ioc 0 t) := by
  classical
  have hgen : (inferInstance : MeasurableSpace ℝ≥0) =
      MeasurableSpace.generateFrom {S : Set ℝ≥0 | ∃ l u, l < u ∧ Set.Ioc l u = S} :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc ℝ≥0)
  have hpi : IsPiSystem {S : Set ℝ≥0 | ∃ l u, l < u ∧ Set.Ioc l u = S} :=
    isPiSystem_Ioc (f := id) (g := id)
  have hAmeas (s : ℝ≥0) (hs : s ≤ t) : Measurable[𝓕 t] (fun ω => A s ω) :=
    (hA s).mono (𝓕.mono hs) le_rfl
  have huniv : Measurable[𝓕 t] fun ω =>
      (pathMeasure fun s => A s ω).restrict (Set.Ioc 0 t) Set.univ := by
    have hEq : (fun ω => (pathMeasure fun s => A s ω).restrict (Set.Ioc 0 t) Set.univ) =
        fun ω => ENNReal.ofReal (A t ω - A 0 ω) := by
      funext ω
      rw [Measure.restrict_apply_univ, (Kallenberg.Internal.Compensator.pathMeasure_spec (hmono ω) (hrc ω)).1 0 t]
    rw [hEq]
    exact ((hAmeas t le_rfl).sub (hAmeas 0 zero_le)).ennreal_ofReal
  refine Measure.measurable_of_measurable_coe (mβ := 𝓕 t)
    (fun ω => (pathMeasure fun s => A s ω).restrict (Set.Ioc 0 t)) ?_
  intro s hs
  induction s, hs using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp only [measure_empty]; exact measurable_const
  | basic s hs =>
    obtain ⟨l, u, hlu, rfl⟩ := hs
    have hEq : ∀ ω, (pathMeasure fun s => A s ω).restrict (Set.Ioc 0 t) (Set.Ioc l u) =
        ENNReal.ofReal (A (min u t) ω - A (min l t) ω) := by
      intro ω
      rw [Measure.restrict_apply measurableSet_Ioc]
      have hinter : Set.Ioc l u ∩ Set.Ioc 0 t = Set.Ioc l (min u t) := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_Ioc]
        constructor
        · rintro ⟨⟨hlx, hxu⟩, ⟨h0x, hxt⟩⟩
          exact ⟨hlx, le_min hxu hxt⟩
        · rintro ⟨hlx, hxmin⟩
          exact ⟨⟨hlx, hxmin.trans (min_le_left _ _)⟩,
            ⟨lt_of_le_of_lt (zero_le : (0 : ℝ≥0) ≤ l) hlx, hxmin.trans (min_le_right _ _)⟩⟩
      rw [hinter, (Kallenberg.Internal.Compensator.pathMeasure_spec (hmono ω) (hrc ω)).1 l (min u t)]
      by_cases hlt : l ≤ t
      · rw [min_eq_left hlt]
      · have htl : t < l := lt_of_not_ge hlt
        have humin : min u t = t := min_eq_right (htl.le.trans hlu.le)
        have hlmin : min l t = t := min_eq_right htl.le
        rw [humin, hlmin, sub_self, ENNReal.ofReal_zero,
          ENNReal.ofReal_eq_zero.2 (sub_nonpos.2 (hmono ω htl.le))]
    have hmeas : Measurable[𝓕 t] fun ω =>
        ENNReal.ofReal (A (min u t) ω - A (min l t) ω) :=
      ((hAmeas (min u t) (min_le_right _ _)).sub (hAmeas (min l t) (min_le_right _ _))).ennreal_ofReal
    have hEq' : (fun ω => (pathMeasure fun s => A s ω).restrict (Set.Ioc 0 t) (Set.Ioc l u)) =
        fun ω => ENNReal.ofReal (A (min u t) ω - A (min l t) ω) := funext hEq
    rw [hEq']
    exact hmeas
  | compl s hsm ihs =>
    have hEq : (fun ω => (pathMeasure fun s => A s ω).restrict (Set.Ioc 0 t) sᶜ) =
        fun ω => (pathMeasure fun s => A s ω).restrict (Set.Ioc 0 t) Set.univ -
          (pathMeasure fun s => A s ω).restrict (Set.Ioc 0 t) s := by
      funext ω
      have hfin : (pathMeasure fun s => A s ω).restrict (Set.Ioc 0 t) s ≠ ∞ := by
        rw [Measure.restrict_apply hsm]
        refine ne_top_of_le_ne_top ?_ (measure_mono (Set.inter_subset_right : _ ⊆ Set.Ioc 0 t))
        rw [(Kallenberg.Internal.Compensator.pathMeasure_spec (hmono ω) (hrc ω)).1 0 t]
        exact ENNReal.ofReal_ne_top
      rw [measure_compl hsm hfin]
    rw [hEq]
    exact huniv.sub ihs
  | iUnion f hfd hfm ihf =>
    have hEq : (fun ω => (pathMeasure fun s => A s ω).restrict (Set.Ioc 0 t) (⋃ i, f i)) =
        fun ω => ∑' i, (pathMeasure fun s => A s ω).restrict (Set.Ioc 0 t) (f i) := by
      funext ω
      rw [measure_iUnion hfd hfm]
    rw [hEq]
    have hsum : (fun ω => ∑' i, (pathMeasure fun s => A s ω).restrict (Set.Ioc 0 t) (f i)) =
        fun ω => ⨆ n : ℕ, ∑ i ∈ Finset.range n,
          (pathMeasure fun s => A s ω).restrict (Set.Ioc 0 t) (f i) := by
      funext ω
      exact ENNReal.tsum_eq_iSup_nat
    rw [hsum]
    refine Measurable.iSup fun n => ?_
    exact Finset.measurable_sum _ fun i _ => ihf i

/-- The restriction to `[0, t]` of a strongly progressive real process, extended by `0` after `t`,
is product-measurable for `𝓕 t ⊗ 𝓑(ℝ≥0)`. -/
private lemma measurable_progressive_restrict_Iic_real {V : ℝ≥0 → Ω → ℝ}
    (hV : IsStronglyProgressive 𝓕 V) (t : ℝ≥0) :
    Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0)]
      fun p : Ω × ℝ≥0 => if p.2 ≤ t then V p.2 p.1 else 0 := by
  classical
  have hs : MeasurableSet[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0)]
      {p : Ω × ℝ≥0 | p.2 ≤ t} :=
    measurableSet_le measurable_snd measurable_const
  have hVt : Measurable[(Subtype.instMeasurableSpace).prod (𝓕 t)]
      fun q : Set.Iic t × Ω => V q.1 q.2 := (hV t).measurable
  have he : Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0),
      (Subtype.instMeasurableSpace).prod (𝓕 t)]
      fun p : Ω × ℝ≥0 => ((⟨min p.2 t, min_le_right _ _⟩ : Set.Iic t), p.1) := by
    refine Measurable.prodMk ?_ measurable_fst
    have hmin : Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0),
        (inferInstance : MeasurableSpace ℝ≥0)] fun p : Ω × ℝ≥0 => min p.2 t :=
      measurable_snd.min measurable_const
    exact Measurable.subtype_mk (p := fun x : ℝ≥0 => x ≤ t) hmin
  have hv : Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0)]
      fun p : Ω × ℝ≥0 => V (min p.2 t) p.1 := hVt.comp he
  have hite : Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0)]
      ({p : Ω × ℝ≥0 | p.2 ≤ t}.indicator fun p : Ω × ℝ≥0 => V (min p.2 t) p.1) :=
    hv.indicator hs
  have hEq : ({p : Ω × ℝ≥0 | p.2 ≤ t}.indicator fun p : Ω × ℝ≥0 => V (min p.2 t) p.1) =
      fun p : Ω × ℝ≥0 => if p.2 ≤ t then V p.2 p.1 else 0 := by
    funext p
    by_cases hp : p.2 ≤ t
    · simp only [Set.indicator_of_mem (show p ∈ {p : Ω × ℝ≥0 | p.2 ≤ t} from hp), hp,
        ite_true, min_eq_left]
    · simp only [Set.indicator_of_notMem (show p ∉ {p : Ω × ℝ≥0 | p.2 ≤ t} from hp), hp, ite_false]
  rw [← hEq]
  exact hite

/-- For a strongly progressive nonnegative process `V` and an adapted nondecreasing right-continuous
process `A`, the increasing integral `t ↦ ∫⁻ s in (0, t], V_s dA_s` is adapted. -/
theorem adapted_increasingIntegral_of_isCadlag {A : ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → ℝ≥0∞}
    (hA : Adapted 𝓕 A) (hmono : ∀ ω, Monotone fun t => A t ω)
    (hrc : ∀ ω, IsRightContinuous fun t => A t ω) (hV : IsStronglyProgressive 𝓕 V) :
    Adapted 𝓕 fun t ω => increasingIntegral V A t ω := by
  intro t
  let κ : Ω → Measure ℝ≥0 := fun ω => (pathMeasure fun s => A s ω).restrict (Set.Ioc 0 t)
  have hκ : Measurable[𝓕 t] κ := measurable_pathMeasure_restrict_Ioc hA hmono hrc
  have hfin : ∀ ω, IsFiniteMeasure (κ ω) := by
    intro ω
    refine ⟨?_⟩
    change (pathMeasure fun s => A s ω).restrict (Set.Ioc 0 t) Set.univ < ∞
    rw [Measure.restrict_apply_univ, (Kallenberg.Internal.Compensator.pathMeasure_spec (hmono ω) (hrc ω)).1 0 t]
    exact ENNReal.ofReal_lt_top
  let f : Ω → ℝ≥0 → ℝ≥0∞ := fun ω s => if s ≤ t then V s ω else 0
  have hf : Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0)] (Function.uncurry f) := by
    -- The nonnegative case of `measurable_progressive_restrict_Iic_real`, proved the same way.
    classical
    have hs : MeasurableSet[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0)]
        {p : Ω × ℝ≥0 | p.2 ≤ t} :=
      measurableSet_le measurable_snd measurable_const
    have hVt : Measurable[(Subtype.instMeasurableSpace).prod (𝓕 t)]
        fun q : Set.Iic t × Ω => V q.1 q.2 := (hV t).measurable
    have he : Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0),
        (Subtype.instMeasurableSpace).prod (𝓕 t)]
        fun p : Ω × ℝ≥0 => ((⟨min p.2 t, min_le_right _ _⟩ : Set.Iic t), p.1) := by
      refine Measurable.prodMk ?_ measurable_fst
      have hmin : Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0),
          (inferInstance : MeasurableSpace ℝ≥0)] fun p : Ω × ℝ≥0 => min p.2 t :=
        measurable_snd.min measurable_const
      exact Measurable.subtype_mk (p := fun x : ℝ≥0 => x ≤ t) hmin
    have hv : Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0)]
        fun p : Ω × ℝ≥0 => V (min p.2 t) p.1 := hVt.comp he
    have hite : Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0)]
        ({p : Ω × ℝ≥0 | p.2 ≤ t}.indicator fun p : Ω × ℝ≥0 => V (min p.2 t) p.1) :=
      hv.indicator hs
    have hEq : ({p : Ω × ℝ≥0 | p.2 ≤ t}.indicator fun p : Ω × ℝ≥0 => V (min p.2 t) p.1) =
        Function.uncurry f := by
      funext p
      by_cases hp : p.2 ≤ t
      · rw [Set.indicator_of_mem (show p ∈ {p : Ω × ℝ≥0 | p.2 ≤ t} from hp)]
        rw [show Function.uncurry f p = if p.2 ≤ t then V p.2 p.1 else 0 from rfl]
        simp only [hp, ite_true, min_eq_left]
      · rw [Set.indicator_of_notMem (show p ∉ {p : Ω × ℝ≥0 | p.2 ≤ t} from hp)]
        rw [show Function.uncurry f p = if p.2 ≤ t then V p.2 p.1 else 0 from rfl]
        simp only [hp, ite_false]
    rw [← hEq]
    exact hite
  have hmeasint : Measurable[𝓕 t] fun ω => ∫⁻ s, f ω s ∂κ ω := by
    let _ : MeasurableSpace Ω := 𝓕 t
    exact measurable_lintegral_of_forall_isFiniteMeasure hκ hfin hf
  have hEq : (fun ω => ∫⁻ s, f ω s ∂κ ω) = fun ω => increasingIntegral V A t ω := by
    funext ω
    rw [increasingIntegral]
    change (∫⁻ s, f ω s ∂κ ω) = ∫⁻ s, V s ω ∂κ ω
    have hae : (fun s => V s ω) =ᵐ[κ ω] fun s => f ω s := by
      change ∀ᵐ s ∂κ ω, V s ω = f ω s
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with s hs
      simp [f, hs.2]
    exact (lintegral_congr_ae hae).symm
  simpa only [hEq] using hmeasint

/-- For an adapted process `A` with right-continuous paths of locally finite variation and a
strongly progressive process `V`, the Stieltjes integral `V · A` is adapted, with no integrability
assumption. -/
theorem adapted_finiteVariationIntegral_of_isCadlag {A V : ℝ≥0 → Ω → ℝ}
    (hA : Adapted 𝓕 A) (hrc : ∀ ω, IsRightContinuous fun t => A t ω)
    (hAv : ∀ ω, LocallyBoundedVariationOn (fun t => A t ω) Set.univ)
    (hV : IsStronglyProgressive 𝓕 V) :
    Adapted 𝓕 (finiteVariationIntegral V A) := by
  classical
  let p : ℝ≥0 → Ω → ℝ := fun t ω =>
    (pathVariation (fun s => A s ω) t + (A t ω - A 0 ω)) / 2
  let q : ℝ≥0 → Ω → ℝ := fun t ω =>
    (pathVariation (fun s => A s ω) t - (A t ω - A 0 ω)) / 2
  have hpmono : ∀ ω, Monotone fun t => p t ω := fun ω =>
    monotone_pathVariation_posPart (hAv ω)
  have hqmono : ∀ ω, Monotone fun t => q t ω := fun ω =>
    monotone_pathVariation_negPart (hAv ω)
  have hprc : ∀ ω, IsRightContinuous fun t => p t ω := fun ω => by
    have hvar := Kallenberg.Internal.StochasticCalculus.isRightContinuous_pathVariation (hAv ω) (hrc ω)
    have hnum : IsRightContinuous fun t => pathVariation (fun s => A s ω) t + (A t ω - A 0 ω) :=
      hvar.add ((hrc ω).sub (IsRightContinuous.const))
    exact hnum.continuous_comp (g := fun x : ℝ => x / 2) (continuous_id.div_const 2)
  have hqrc : ∀ ω, IsRightContinuous fun t => q t ω := fun ω => by
    have hvar := Kallenberg.Internal.StochasticCalculus.isRightContinuous_pathVariation (hAv ω) (hrc ω)
    have hnum : IsRightContinuous fun t => pathVariation (fun s => A s ω) t - (A t ω - A 0 ω) :=
      hvar.sub ((hrc ω).sub (IsRightContinuous.const))
    exact hnum.continuous_comp (g := fun x : ℝ => x / 2) (continuous_id.div_const 2)
  have hp0 : ∀ ω, p 0 ω = 0 := by
    intro ω
    simp only [p, Kallenberg.Internal.StochasticCalculus.pathVariation_zero, sub_self, add_zero, zero_div]
  have hq0 : ∀ ω, q 0 ω = 0 := by
    intro ω
    simp only [q, Kallenberg.Internal.StochasticCalculus.pathVariation_zero, sub_self, zero_div]
  have hpad : Adapted 𝓕 p := by
    have hvar : Adapted 𝓕 fun t ω => pathVariation (fun s => A s ω) t :=
      Kallenberg.Internal.StochasticCalculus.adapted_pathVariation hA hrc
    have hA0 : Adapted 𝓕 fun _ ω => A 0 ω := fun t =>
      (hA 0).mono (𝓕.mono zero_le) le_rfl
    exact (hvar.add (hA.sub hA0)).div (adapted_const 𝓕 (2 : ℝ))
  have hqad : Adapted 𝓕 q := by
    have hvar : Adapted 𝓕 fun t ω => pathVariation (fun s => A s ω) t :=
      Kallenberg.Internal.StochasticCalculus.adapted_pathVariation hA hrc
    have hA0 : Adapted 𝓕 fun _ ω => A 0 ω := fun t =>
      (hA 0).mono (𝓕.mono zero_le) le_rfl
    exact (hvar.sub (hA.sub hA0)).div (adapted_const 𝓕 (2 : ℝ))
  intro t
  let κp : Ω → Measure ℝ≥0 := fun ω => (pathMeasure fun s => p s ω).restrict (Set.Ioc 0 t)
  let κq : Ω → Measure ℝ≥0 := fun ω => (pathMeasure fun s => q s ω).restrict (Set.Ioc 0 t)
  have hκp : Measurable[𝓕 t] κp := measurable_pathMeasure_restrict_Ioc hpad hpmono hprc
  have hκq : Measurable[𝓕 t] κq := measurable_pathMeasure_restrict_Ioc hqad hqmono hqrc
  have hfinp : ∀ ω, IsFiniteMeasure (κp ω) := by
    intro ω
    refine ⟨?_⟩
    change (pathMeasure fun s => p s ω).restrict (Set.Ioc 0 t) Set.univ < ∞
    rw [Measure.restrict_apply_univ,
      (Kallenberg.Internal.Compensator.pathMeasure_spec (hpmono ω) (hprc ω)).1 0 t, hp0 ω, sub_zero]
    exact ENNReal.ofReal_lt_top
  have hfinq : ∀ ω, IsFiniteMeasure (κq ω) := by
    intro ω
    refine ⟨?_⟩
    change (pathMeasure fun s => q s ω).restrict (Set.Ioc 0 t) Set.univ < ∞
    rw [Measure.restrict_apply_univ,
      (Kallenberg.Internal.Compensator.pathMeasure_spec (hqmono ω) (hqrc ω)).1 0 t, hq0 ω, sub_zero]
    exact ENNReal.ofReal_lt_top
  let f : Ω → ℝ≥0 → ℝ := fun ω s => if s ≤ t then V s ω else 0
  have hf : Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0)] (Function.uncurry f) :=
    measurable_progressive_restrict_Iic_real hV t
  have hintp_raw : Measurable[𝓕 t] fun ω => ∫ s, f ω s ∂κp ω :=
    measurable_integral_of_finite_kernel hκp hfinp hf
  have hintq_raw : Measurable[𝓕 t] fun ω => ∫ s, f ω s ∂κq ω :=
    measurable_integral_of_finite_kernel hκq hfinq hf
  have hEqp : (fun ω => ∫ s, f ω s ∂κp ω) =
      fun ω => ∫ s in Set.Ioc 0 t, V s ω ∂pathMeasure fun s => p s ω := by
    funext ω
    change (∫ s, f ω s ∂κp ω) = ∫ s, V s ω ∂κp ω
    have hae : (fun s => V s ω) =ᵐ[κp ω] fun s => f ω s := by
      change ∀ᵐ s ∂κp ω, V s ω = f ω s
      rw [show κp ω = (pathMeasure fun s => p s ω).restrict (Set.Ioc 0 t) from rfl,
        ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with s hs
      simp [f, hs.2]
    exact (integral_congr_ae hae).symm
  have hEqq : (fun ω => ∫ s, f ω s ∂κq ω) =
      fun ω => ∫ s in Set.Ioc 0 t, V s ω ∂pathMeasure fun s => q s ω := by
    funext ω
    change (∫ s, f ω s ∂κq ω) = ∫ s, V s ω ∂κq ω
    have hae : (fun s => V s ω) =ᵐ[κq ω] fun s => f ω s := by
      change ∀ᵐ s ∂κq ω, V s ω = f ω s
      rw [show κq ω = (pathMeasure fun s => q s ω).restrict (Set.Ioc 0 t) from rfl,
        ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with s hs
      simp [f, hs.2]
    exact (integral_congr_ae hae).symm
  have hintp : Measurable[𝓕 t] fun ω =>
      ∫ s in Set.Ioc 0 t, V s ω ∂pathMeasure fun s => p s ω := by
    simpa only [hEqp] using hintp_raw
  have hintq : Measurable[𝓕 t] fun ω =>
      ∫ s in Set.Ioc 0 t, V s ω ∂pathMeasure fun s => q s ω := by
    simpa only [hEqq] using hintq_raw
  have hformula : finiteVariationIntegral V A t = fun ω =>
      (∫ s in Set.Ioc 0 t, V s ω ∂pathMeasure fun s => p s ω) -
        ∫ s in Set.Ioc 0 t, V s ω ∂pathMeasure fun s => q s ω := by
    funext ω
    simp only [finiteVariationIntegral, pathIntegral, p, q]
  rw [hformula]
  exact hintp.sub hintq

/-- The left grid point preceding `t` with mesh `1/(n+1)`. -/
private noncomputable def leftGrid (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ((Nat.ceil (((n : ℝ≥0) + 1) * t) - 1 : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1)

private lemma leftGrid_zero (n : ℕ) : leftGrid n 0 = 0 := by
  simp [leftGrid]

private lemma leftGrid_le (n : ℕ) (t : ℝ≥0) : leftGrid n t ≤ t := by
  by_cases ht : t = 0
  · subst t
    simp [leftGrid_zero]
  · let m : ℝ≥0 := (n : ℝ≥0) + 1
    let k : ℕ := Nat.ceil (m * t) - 1
    have hm : 0 < m := by positivity
    have hmt : 0 < m * t := mul_pos hm (lt_of_le_of_ne zero_le (Ne.symm ht))
    have hceil : 0 < Nat.ceil (m * t) := Nat.ceil_pos.mpr hmt
    have hk : Nat.ceil (m * t) = k + 1 := by
      dsimp [k]
      omega
    have hI := (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mp hk
    have hdiv : ((k : ℕ) : ℝ≥0) / m < t := by
      rw [div_lt_iff₀ hm]
      simpa [mul_comm] using hI.1
    simpa [leftGrid, m, k] using hdiv.le

private lemma leftGrid_lt (n : ℕ) (t : ℝ≥0) (ht : 0 < t) : leftGrid n t < t := by
  let m : ℝ≥0 := (n : ℝ≥0) + 1
  let k : ℕ := Nat.ceil (m * t) - 1
  have hm : 0 < m := by positivity
  have hmt : 0 < m * t := mul_pos hm ht
  have hceil : 0 < Nat.ceil (m * t) := Nat.ceil_pos.mpr hmt
  have hk : Nat.ceil (m * t) = k + 1 := by
    dsimp [k]
    omega
  have hI := (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mp hk
  have hdiv : ((k : ℕ) : ℝ≥0) / m < t := by
    rw [div_lt_iff₀ hm]
    simpa [mul_comm] using hI.1
  simpa [leftGrid, m, k] using hdiv

private lemma leftGrid_Ioc (n : ℕ) {k : ℕ} {t : ℝ≥0}
    (h1 : ((k : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1) < t)
    (h2 : t ≤ (((k + 1 : ℕ) : ℝ≥0)) / ((n : ℝ≥0) + 1)) :
    leftGrid n t = ((k : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1) := by
  let m : ℝ≥0 := (n : ℝ≥0) + 1
  have hm : 0 < m := by positivity
  have hI1 : ((k : ℕ) : ℝ≥0) < m * t := by
    have h := (div_lt_iff₀ hm).mp h1
    simpa [mul_comm] using h
  have hI2 : m * t ≤ (((k + 1 : ℕ) : ℝ≥0)) := by
    have h := (le_div_iff₀ hm).mp h2
    simpa [mul_comm] using h
  have hceil : Nat.ceil (m * t) = k + 1 :=
    (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mpr ⟨hI1, hI2⟩
  simp [leftGrid, m, hceil]

private lemma leftGrid_tendsto (t : ℝ≥0) :
    Tendsto (fun n : ℕ => leftGrid n t) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe]
  have hle (n : ℕ) : (leftGrid n t : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast leftGrid_le n t
  have hlow (n : ℕ) : (t : ℝ) - 1 / ((n : ℝ) + 1) ≤ (leftGrid n t : ℝ) := by
    by_cases ht : t = 0
    · subst t
      simp [leftGrid_zero]
      positivity
    · let m : ℝ≥0 := (n : ℝ≥0) + 1
      let k : ℕ := Nat.ceil (m * t) - 1
      have hm : 0 < m := by positivity
      have hmt : 0 < m * t := mul_pos hm (lt_of_le_of_ne zero_le (Ne.symm ht))
      have hceil : 0 < Nat.ceil (m * t) := Nat.ceil_pos.mpr hmt
      have hk : Nat.ceil (m * t) = k + 1 := by
        dsimp [k]
        omega
      have hI := (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mp hk
      have hdiv1 : ((k : ℕ) : ℝ≥0) / m < t := by
        rw [div_lt_iff₀ hm]
        simpa [mul_comm] using hI.1
      have hdiv : t ≤ ((k + 1 : ℕ) : ℝ≥0) / m := by
        rw [le_div_iff₀ hm]
        simpa [mul_comm] using hI.2
      have hgrid : leftGrid n t = ((k : ℕ) : ℝ≥0) / m :=
        leftGrid_Ioc n hdiv1 hdiv
      have hdiv_n : t ≤ ((k + 1 : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1) := by
        simpa [m] using hdiv
      have hdivr : (t : ℝ) ≤
          ((((k + 1 : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.mpr hdiv_n
      simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one] at hdivr
      have hcoew : (t : ℝ) ≤ (((k : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) := by
        simpa [Nat.cast_add] using hdivr
      have hgrid' : (leftGrid n t : ℝ) = ((k : ℕ) : ℝ) / ((n : ℝ) + 1) := by
        rw [hgrid]
        simp [m]
      rw [hgrid']
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hcalc : (((k : ℕ) : ℝ) / ((n : ℝ) + 1)) = (((k : ℕ) : ℝ) + 1) / ((n : ℝ) + 1) -
          1 / ((n : ℝ) + 1) := by
        field_simp
        ring
      rw [hcalc]
      linarith
  have hlim : Tendsto (fun n : ℕ => (t : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (t : ℝ)) := by
    have hzero : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using (tendsto_const_nhds (x := (t : ℝ))).sub hzero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds hlow hle

private lemma tendsto_leftLim_of_isCadlag {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) :
    Tendsto (fun n : ℕ => x (leftGrid n t)) atTop (𝓝 (Function.leftLim x t)) := by
  by_cases ht : t = 0
  · subst t
    have hlim : Tendsto (fun n : ℕ => x (leftGrid n 0)) atTop (𝓝 (x 0)) := by
      simp only [leftGrid_zero]
      exact tendsto_const_nhds
    have hleft : Function.leftLim x 0 = x 0 :=
      leftLim_eq_of_isBot (f := x) (a := 0) (fun b => (zero_le : (0 : ℝ≥0) ≤ b))
    rwa [hleft]
  · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
    have hlim : Tendsto (fun n : ℕ => leftGrid n t) atTop (𝓝 t) := leftGrid_tendsto t
    have hlt : ∀ n : ℕ, leftGrid n t < t := fun n => leftGrid_lt n t htpos
    have hwithin : Tendsto (fun n : ℕ => leftGrid n t) atTop (𝓝[<] t) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, Filter.Eventually.of_forall hlt⟩
    exact (hx.tendsto_nhdsLT_leftLim t).comp hwithin

/-- For a predictable process with càdlàg paths, the left-limit process is measurable for the
predictable σ-field. -/
private lemma measurable_leftLim_of_isStronglyPredictable {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStronglyPredictable 𝓕 X) (hcad : ∀ ω, IsCadlag fun t => X t ω) :
    Measurable[𝓕.predictable] (Function.uncurry fun t ω => Function.leftLim (fun s => X s ω) t) := by
  let v : ℕ → ℝ≥0 → Ω → ℝ := fun n s ω => X (leftGrid n s) ω
  have hvmeas (n : ℕ) : Measurable[𝓕.predictable] (Function.uncurry (v n)) := by
    intro B hB
    let mm : ℝ≥0 := (n : ℝ≥0) + 1
    have hmm : 0 < mm := by positivity
    have hXa : StronglyAdapted 𝓕 X := hX.stronglyAdapted
    have hpre : Function.uncurry (v n) ⁻¹' B =
        (({0} : Set ℝ≥0) ×ˢ (X 0 ⁻¹' B)) ∪
          ⋃ k : ℕ, Set.Ioc (((k : ℕ) : ℝ≥0) / mm) ((((k + 1 : ℕ) : ℝ≥0)) / mm) ×ˢ
            (X (((k : ℕ) : ℝ≥0) / mm) ⁻¹' B) := by
      ext p
      rcases p with ⟨s, ω⟩
      simp only [Function.uncurry_apply_pair, Set.mem_preimage, Set.mem_union, Set.mem_prod,
        Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_Ioc]
      constructor
      · intro hmem
        by_cases hs : s = 0
        · subst s
          left
          simpa [v, leftGrid_zero] using hmem
        · right
          have hspos : 0 < s := lt_of_le_of_ne zero_le (Ne.symm hs)
          let k : ℕ := Nat.ceil (mm * s) - 1
          have hmts : 0 < mm * s := mul_pos hmm hspos
          have hceil : 0 < Nat.ceil (mm * s) := Nat.ceil_pos.mpr hmts
          have hk : Nat.ceil (mm * s) = k + 1 := by
            dsimp [k]
            omega
          have hI := (Nat.ceil_eq_iff (Nat.succ_ne_zero k)).mp hk
          have hdiv1 : ((k : ℕ) : ℝ≥0) / mm < s := by
            rw [div_lt_iff₀ hmm]
            simpa [mul_comm] using hI.1
          have hdiv2 : s ≤ (((k + 1 : ℕ) : ℝ≥0)) / mm := by
            rw [le_div_iff₀ hmm]
            simpa [mul_comm] using hI.2
          refine ⟨k, ⟨hdiv1, hdiv2⟩, ?_⟩
          have hgrid : leftGrid n s = ((k : ℕ) : ℝ≥0) / mm :=
            leftGrid_Ioc n hdiv1 hdiv2
          simpa [v, hgrid] using hmem
      · rintro (⟨rfl, hmem⟩ | ⟨k, ⟨h1, h2⟩, hmem⟩)
        · have hgrid : leftGrid n 0 = 0 := leftGrid_zero n
          simpa [v, hgrid] using hmem
        · have hgrid : leftGrid n s = ((k : ℕ) : ℝ≥0) / mm :=
            leftGrid_Ioc n h1 h2
          simpa [v, hgrid] using hmem
    rw [hpre]
    refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun k => ?_)
    · simpa using measurableSet_predictable_singleton_bot_prod (𝓕 := 𝓕)
        (s := X 0 ⁻¹' B) (by simpa using (hXa 0).measurable hB)
    · have hmk0 : MeasurableSet[𝓕 (((k : ℕ) : ℝ≥0) / mm)]
          (X (((k : ℕ) : ℝ≥0) / mm) ⁻¹' B) := (hXa _).measurable hB
      exact measurableSet_predictable_Ioc_prod (𝓕 := 𝓕)
        (((k : ℕ) : ℝ≥0) / mm) ((((k + 1 : ℕ) : ℝ≥0)) / mm) hmk0
  have hlim : Tendsto (fun n => Function.uncurry (v n)) atTop
      (𝓝 (Function.uncurry fun t ω => Function.leftLim (fun s => X s ω) t)) := by
    rw [tendsto_pi_nhds]
    rintro ⟨s, ω⟩
    exact tendsto_leftLim_of_isCadlag (hcad ω) s
  exact @measurable_of_tendsto_metrizable (ℝ≥0 × Ω) ℝ 𝓕.predictable _ _ _ _
    (fun n => Function.uncurry (v n))
    (Function.uncurry fun t ω => Function.leftLim (fun s => X s ω) t)
    (fun n => hvmeas n) hlim

/-- For a predictable càdlàg process, the left-limit process is strongly predictable. -/
private lemma isStronglyPredictable_leftLim_of_isStronglyPredictable {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStronglyPredictable 𝓕 X) (hcad : ∀ ω, IsCadlag fun t => X t ω) :
    IsStronglyPredictable 𝓕 (leftLimProcess X) := by
  change StronglyMeasurable[𝓕.predictable] (Function.uncurry fun t ω => Function.leftLim (fun s => X s ω) t)
  exact (measurable_leftLim_of_isStronglyPredictable hX hcad).stronglyMeasurable

/-- Setting a process equal to the zero path on a set yields a process. -/
private noncomputable def zeroOnProcess (N : Set Ω) (X : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := by
  classical
  exact fun t ω => if ω ∈ N then 0 else X t ω

private lemma zeroOnProcess_adapted {N : Set Ω} {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hN : MeasurableSet[𝓕 0] N) : Adapted 𝓕 (zeroOnProcess N X) := by
  classical
  intro t
  have hNt : MeasurableSet[𝓕 t] N := (𝓕.mono zero_le) N hN
  exact Measurable.ite hNt measurable_const (hX t)

private lemma zeroOnProcess_isCadlag {N : Set Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ ω, ω ∉ N → IsCadlag fun t => X t ω) :
    ∀ ω, IsCadlag fun t => zeroOnProcess N X t ω := by
  classical
  intro ω
  by_cases hω : ω ∈ N
  · have hfun : (fun t => zeroOnProcess N X t ω) = fun _ : ℝ≥0 => (0 : ℝ) := by
      funext t
      simp [zeroOnProcess, hω]
    rw [hfun]
    exact continuous_const.isCadlag
  · have hfun : (fun t => zeroOnProcess N X t ω) = fun t => X t ω := by
      funext t
      simp [zeroOnProcess, hω]
    rw [hfun]
    exact hX ω hω

private lemma zeroOnProcess_locallyBoundedVariation {N : Set Ω} {X : ℝ≥0 → Ω → ℝ}
    (hX : ∀ ω, ω ∉ N → LocallyBoundedVariationOn (fun t => X t ω) Set.univ) :
    ∀ ω, LocallyBoundedVariationOn (fun t => zeroOnProcess N X t ω) Set.univ := by
  classical
  intro ω
  by_cases hω : ω ∈ N
  · have hfun : (fun t => zeroOnProcess N X t ω) = fun _ : ℝ≥0 => (0 : ℝ) := by
      funext t
      simp [zeroOnProcess, hω]
    rw [hfun]
    exact Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_zero
  · have hfun : (fun t => zeroOnProcess N X t ω) = fun t => X t ω := by
      funext t
      simp [zeroOnProcess, hω]
    rw [hfun]
    exact hX ω hω

private lemma zeroOnProcess_indistinguishable {N : Set Ω} (hN : P N = 0) (X : ℝ≥0 → Ω → ℝ) :
    Indistinguishable P X (zeroOnProcess N X) := by
  classical
  have hmem : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hN
  filter_upwards [hmem] with ω hω t
  simp [zeroOnProcess, hω]

/-- For a complete filtration, an adapted process that is almost surely càdlàg and of locally finite
variation is indistinguishable from an adapted process with these properties for every `ω`. -/
theorem exists_isCadlag_indistinguishable_of_ae (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ}
    (hA : Adapted 𝓕 A) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t => A t ω)
    (hvar : HasLocallyFiniteVariation P A) :
    ∃ A' : ℝ≥0 → Ω → ℝ, Adapted 𝓕 A' ∧ (∀ ω, IsCadlag fun t => A' t ω) ∧
      (∀ ω, LocallyBoundedVariationOn (fun t => A' t ω) Set.univ) ∧ Indistinguishable P A A' := by
  have hrc : ∀ᵐ ω ∂P, IsRightContinuous fun t => A t ω :=
    hcad.mono fun ω hω => hω.isRightContinuous
  obtain ⟨Y, hYad, hYrc, hAY⟩ :=
    (Kallenberg.Internal.Compensator.exists_isRightContinuous_indistinguishable h𝓕 hA hrc).1
  have hYcad : ∀ᵐ ω ∂P, IsCadlag fun t => Y t ω := by
    filter_upwards [hcad, hAY] with ω hω hAYω
    have hfun : (fun t => Y t ω) = fun t => A t ω := funext fun t => (hAYω t).symm
    rwa [hfun]
  have hYvar : ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t => Y t ω) Set.univ := by
    filter_upwards [hvar, hAY] with ω hω hAYω
    have hfun : (fun t => Y t ω) = fun t => A t ω := funext fun t => (hAYω t).symm
    rwa [hfun]
  let N : Set Ω := {ω | ¬ (IsCadlag (fun t => Y t ω) ∧
    LocallyBoundedVariationOn (fun t => Y t ω) Set.univ)}
  have hN0 : P N = 0 := by
    change P {ω | ¬ (IsCadlag (fun t => Y t ω) ∧
      LocallyBoundedVariationOn (fun t => Y t ω) Set.univ)} = 0
    exact ae_iff.1 (hYcad.and hYvar)
  have hNmeas : MeasurableSet[𝓕 0] N := h𝓕.measurableSet_of_null 0 N hN0
  refine ⟨zeroOnProcess N Y, zeroOnProcess_adapted hYad hNmeas, ?_, ?_, ?_⟩
  · refine zeroOnProcess_isCadlag fun ω hω => ?_
    have hgood : IsCadlag (fun t => Y t ω) ∧
        LocallyBoundedVariationOn (fun t => Y t ω) Set.univ := by
      by_contra hbad
      have hmem : ω ∈ N := by
        simpa only [N, Set.mem_ofPred_eq] using hbad
      exact hω hmem
    exact hgood.1
  · refine zeroOnProcess_locallyBoundedVariation fun ω hω => ?_
    have hgood : IsCadlag (fun t => Y t ω) ∧
        LocallyBoundedVariationOn (fun t => Y t ω) Set.univ := by
      by_contra hbad
      have hmem : ω ∈ N := by
        simpa only [N, Set.mem_ofPred_eq] using hbad
      exact hω hmem
    exact hgood.2
  · exact hAY.trans (zeroOnProcess_indistinguishable hN0 Y)

end PathKernel

/-- Check of `HasLocallyIntegrableVariation`: for an increasing process it is the local
integrability of Chapter 10. -/
theorem hasLocallyIntegrableVariation_iff_of_isIncreasingProcess {A : ℝ≥0 → Ω → ℝ}
    (hA : IsIncreasingProcess 𝓕 A) :
    HasLocallyIntegrableVariation 𝓕 P A ↔ HasLocallyIntegrableLimit 𝓕 P A := by
  have hvariation : ∀ (τ : ℕ → Ω → WithTop ℝ≥0) (n : ℕ),
      (fun ω => eVariationOn (fun t => stoppedProcess A (τ n) t ω) Set.univ) =
        terminalValue (stoppedProcess A (τ n)) := by
    intro τ n
    funext ω
    rw [terminalValue]
    refine eVariationOn_univ_eq_iSup_of_monotone ?_ ?_
    · exact Kallenberg.Internal.StochasticCalculus.monotone_stoppedProcess (hA.mono ω)
    · rw [Kallenberg.Internal.StochasticCalculus.stoppedProcess_zero_time, hA.zero ω]
  constructor
  · intro h
    obtain ⟨τ, hτ, hint⟩ := h.exists_localizing
    refine ⟨τ, hτ, fun n => ?_⟩
    change ∫⁻ ω, terminalValue (stoppedProcess A (τ n)) ω ∂P < ∞
    rw [← hvariation τ n]
    exact hint n
  · intro h
    refine ⟨?_, ?_⟩
    · filter_upwards with ω
      exact Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_of_monotone (hA.mono ω)
    · obtain ⟨τ, hτ, hint⟩ := h
      refine ⟨τ, hτ, fun n => ?_⟩
      rw [hvariation τ n]
      exact hint n

variable [IsProbabilityMeasure P]

variable [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Check of `IsPredictableProcess`: a process with right-continuous paths for every `ω` which is
indistinguishable from a predictable process is measurable for the predictable σ-field. -/
theorem isPredictableProcess_iff_of_isRightContinuous (h𝓕 : 𝓕.IsCompleteFor P) {V : ℝ≥0 → Ω → ℝ}
    (hrc : ∀ ω, IsRightContinuous fun t ↦ V t ω) :
    IsPredictableProcess 𝓕 P V ↔ IsStronglyPredictable 𝓕 V := by
  constructor
  · rintro ⟨V', hV', hind⟩
    exact Kallenberg.Internal.Compensator.isStronglyPredictable_of_indistinguishable h𝓕 hV' hind hrc
  · intro hV
    exact ⟨V, hV, Indistinguishable.refl P V⟩

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A predictable process with an integrable Stieltjes integrand yields a predictable
finite-variation integral. -/
theorem isPredictableProcess_finiteVariationIntegral (h𝓕 : 𝓕.IsCompleteFor P)
    {A V : ℝ≥0 → Ω → ℝ}
    (hAcad : ∀ᵐ ω ∂P, IsCadlag fun t => A t ω)
    (hAv : HasLocallyFiniteVariation P A)
    (hA : IsPredictableProcess 𝓕 P A) (hV : IsPredictableProcess 𝓕 P V)
    (hVint : ∀ᵐ ω ∂P, ∀ t, ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ
      ∂pathVariationMeasure (fun s => A s ω) < ∞) :
    IsPredictableProcess 𝓕 P (finiteVariationIntegral V A) := by
  obtain ⟨Ap, hAppred, hAAp⟩ := hA
  obtain ⟨Vp, hVppred, hVVp⟩ := hV
  have hApad : Adapted 𝓕 Ap := fun t => (hAppred.stronglyAdapted t).measurable
  have hApcad : ∀ᵐ ω ∂P, IsCadlag fun t => Ap t ω := by
    filter_upwards [hAcad, hAAp] with ω hcad hEq
    have hfun : (fun t => Ap t ω) = fun t => A t ω := funext fun t => (hEq t).symm
    rwa [hfun]
  have hApvar : HasLocallyFiniteVariation P Ap := by
    filter_upwards [hAv, hAAp] with ω hvar hEq
    have hfun : (fun t => Ap t ω) = fun t => A t ω := funext fun t => (hEq t).symm
    rwa [hfun]
  obtain ⟨A', hA'ad, hA'cad, hA'var, hAA'⟩ :=
    exists_isCadlag_indistinguishable_of_ae h𝓕 hApad hApcad hApvar
  have hA'rc : ∀ ω, IsRightContinuous fun t => A' t ω := fun ω =>
    (hA'cad ω).isRightContinuous
  have hA'pred : IsStronglyPredictable 𝓕 A' :=
    Kallenberg.Internal.Compensator.isStronglyPredictable_of_indistinguishable h𝓕 hAppred hAA'.symm hA'rc
  have hVpprog : IsStronglyProgressive 𝓕 Vp := hVppred.isStronglyProgressive
  have hVpsec : ∀ ω, Measurable fun s : ℝ≥0 => Vp s ω := fun ω =>
    Kallenberg.Internal.StochasticCalculus.measurable_section_of_isStronglyProgressive hVpprog ω
  let I' : ℝ≥0 → Ω → ℝ := finiteVariationIntegral Vp A'
  have hI'ad : Adapted 𝓕 I' :=
    adapted_finiteVariationIntegral_of_isCadlag hA'ad hA'rc hA'var hVpprog
  have hAAind : Indistinguishable P A A' := hAAp.trans hAA'
  have hPM : ∀ᵐ ω ∂P, pathVariationMeasure (fun s => A' s ω) =
      pathVariationMeasure (fun s => A s ω) := by
    filter_upwards [(Kallenberg.Internal.StochasticCalculus.pathMeasure_congr_of_indistinguishable hAAind).2.1]
      with ω hω
    exact hω.symm
  have hVpint : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun s => Vp s ω) (Set.Ioc 0 t)
      (pathVariationMeasure (fun s => A' s ω)) := by
    filter_upwards [hVint, hVVp, hPM] with ω hω hVeq hPMω
    intro t
    have hlin : ∫⁻ s in Set.Ioc 0 t, ‖Vp s ω‖ₑ
        ∂pathVariationMeasure (fun s => A' s ω) < ∞ := by
      rw [hPMω]
      refine lt_of_le_of_lt (le_of_eq ?_) (hω t)
      exact lintegral_congr fun s => by rw [hVeq s]
    exact Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top (hVpsec ω) hlin
  have hI'cad : ∀ᵐ ω ∂P, IsCadlag fun t => I' t ω := by
    filter_upwards [hVpint] with ω hω
    have hrcI : IsRightContinuous fun t => I' t ω :=
      Kallenberg.Internal.StochasticCalculus.isRightContinuous_pathIntegral (hA'var ω) (hA'rc ω) hω
    have hvarI : LocallyBoundedVariationOn (fun t => I' t ω) Set.univ :=
      Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_pathIntegral
        (hA'var ω) (hA'rc ω) hω
    exact isCadlag_of_isRightContinuous_of_locallyBoundedVariationOn hvarI hrcI
  have hI'var : HasLocallyFiniteVariation P I' := by
    filter_upwards [hVpint] with ω hω
    exact Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_pathIntegral
      (hA'var ω) (hA'rc ω) hω
  obtain ⟨I'', hI''ad, hI''cad, -, hI'I''⟩ :=
    exists_isCadlag_indistinguishable_of_ae h𝓕 hI'ad hI'cad hI'var
  have hI''left_pred : IsStronglyPredictable 𝓕 (leftLimProcess I'') :=
    isStronglyPredictable_leftLimProcess hI''ad.stronglyAdapted hI''cad
  have hIleft_ind : Indistinguishable P (leftLimProcess I') (leftLimProcess I'') := by
    filter_upwards [hI'I''] with ω hω
    intro t
    have hfun : (fun s => I' s ω) = fun s => I'' s ω := funext hω
    simp only [leftLimProcess]
    rw [hfun]
  have hIleft_pred : IsPredictableProcess 𝓕 P (leftLimProcess I') :=
    ⟨leftLimProcess I'', hI''left_pred, hIleft_ind⟩
  have hA'left_pred : IsStronglyPredictable 𝓕 (leftLimProcess A') :=
    isStronglyPredictable_leftLim_of_isStronglyPredictable hA'pred hA'cad
  have hA'jump_pred : IsStronglyPredictable 𝓕
      (fun t ω => pathJump (fun s => A' s ω) t) := by
    simpa only [pathJump, leftLimProcess] using Kallenberg.Internal.Compensator.isStronglyPredictable_sub hA'pred hA'left_pred
  have hprod : IsStronglyPredictable 𝓕
      (fun t ω => Vp t ω * pathJump (fun s => A' s ω) t) :=
    isStronglyPredictable_mul hVppred hA'jump_pred
  have hI'jump_ind : Indistinguishable P
      (fun t ω => pathJump (fun s => I' s ω) t)
      (fun t ω => Vp t ω * pathJump (fun s => A' s ω) t) := by
    filter_upwards [hVpint] with ω hω t
    exact pathJump_pathIntegral (hA'var ω) (hA'rc ω) (hω t)
  have hI'pred : IsPredictableProcess 𝓕 P I' := by
    refine ⟨fun t ω => leftLimProcess I'' t ω +
      Vp t ω * pathJump (fun s => A' s ω) t, ?_, ?_⟩
    · exact isStronglyPredictable_add hI''left_pred hprod
    · filter_upwards [hI'I'', hIleft_ind, hI'jump_ind] with ω hIeq hLeq hJeq t
      calc
        I' t ω = leftLimProcess I' t ω + pathJump (fun s => I' s ω) t := by
          simp only [pathJump, leftLimProcess]
          ring
        _ = leftLimProcess I'' t ω + Vp t ω * pathJump (fun s => A' s ω) t := by
          rw [hLeq t, hJeq t]
  have hIA_ind : Indistinguishable P (finiteVariationIntegral V A) I' := by
    filter_upwards [hVVp, hAAind] with ω hVeq hAeq
    intro t
    have hVfun : (fun s => V s ω) = fun s => Vp s ω := funext hVeq
    have hAfun : (fun s => A s ω) = fun s => A' s ω := funext hAeq
    simp only [I', finiteVariationIntegral]
    rw [hVfun, hAfun]
  obtain ⟨W, hWpred, hI'W⟩ := hI'pred
  exact ⟨W, hWpred, hIA_ind.trans hI'W⟩

end ProcessChecks

end Kallenberg.Internal.Semimartingales
