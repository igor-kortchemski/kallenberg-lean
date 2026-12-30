/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.TerminalCompensator
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.ComplexExponentialMartingale
public import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.StochasticCalculus.QuadraticVariation
public import Kallenberg.StochasticCalculus.PathsAndSteps
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.Internal.BrownianCalculus.MartingaleMaps

/-! # Auxiliary results

Existence of the terminal integrals; compensators under a change of measure with a continuous
density.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Reduction`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

open Kallenberg.Internal.StochasticCalculus

section Compensator

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

private lemma pathMeasure_Ioc_inter_le_top {A : ℝ≥0 → ℝ} (hA_mono : Monotone A)
    (hA_rc : IsRightContinuous A) (t : ℝ≥0) (τ : WithTop ℝ≥0) :
    pathMeasure A (Set.Ioc 0 t ∩ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ τ}) =
      ENNReal.ofReal (A ((min (t : WithTop ℝ≥0) τ).untopA) - A 0) := by
  cases τ with
  | top =>
    have hEq : Set.Ioc 0 t ∩ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)} =
        Set.Ioc 0 t := by
      ext s
      constructor
      · rintro ⟨h1, _⟩
        exact h1
      · intro h
        exact ⟨h, show (s : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0) from le_top⟩
    rw [hEq]
    have hmin : min (t : WithTop ℝ≥0) (⊤ : WithTop ℝ≥0) = (t : WithTop ℝ≥0) := min_eq_left le_top
    rw [hmin, WithTop.untopA_coe_nnreal]
    exact pathMeasure_Ioc hA_mono hA_rc 0 t
  | coe r =>
    have hEq : Set.Ioc 0 t ∩ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)} =
        Set.Ioc 0 (min t r) := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_ofPred_eq, WithTop.coe_le_coe]
      constructor
      · rintro ⟨⟨h0, ht⟩, hr⟩
        exact ⟨h0, le_min ht hr⟩
      · rintro ⟨h0, hmin⟩
        exact ⟨⟨h0, hmin.trans (min_le_left _ _)⟩, hmin.trans (min_le_right _ _)⟩
    rw [hEq, pathMeasure_Ioc hA_mono hA_rc 0 (min t r)]
    have hmin : min (t : WithTop ℝ≥0) (r : WithTop ℝ≥0) = ((min t r : ℝ≥0) : WithTop ℝ≥0) := by
      rw [WithTop.coe_min]
    rw [hmin, WithTop.untopA_coe_nnreal]

private lemma tendsto_min_nat_atTop (r : ℝ≥0∞) :
    Tendsto (fun n : ℕ => min r (n : ℝ≥0∞)) atTop (𝓝 r) := by
  rcases eq_top_or_lt_top r with rfl | hr
  · have hEq : (fun n : ℕ => min (⊤ : ℝ≥0∞) (n : ℝ≥0∞)) = fun n : ℕ => (n : ℝ≥0∞) := by
      funext n
      simp
    rw [hEq]
    exact ENNReal.tendsto_nat_nhds_top
  · obtain ⟨n0, hn0⟩ := ENNReal.exists_nat_gt hr.ne
    have heq : (fun _ : ℕ => r) =ᶠ[atTop] fun n : ℕ => min r (n : ℝ≥0∞) := by
      filter_upwards [eventually_ge_atTop n0] with n hn
      exact (min_eq_left (le_of_lt (lt_of_lt_of_le hn0 (by exact_mod_cast hn)))).symm
    exact tendsto_const_nhds.congr' heq

/-! ### Adaptedness of path integrals (copied from C18VarInt) -/

section KernelAux

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- For a pointwise finite kernel from `(Ω, m)` to `ℝ≥0` and a jointly measurable nonnegative
function, the integral against the kernel is measurable. This is the pointwise finite version of
`Measurable.lintegral_kernel_prod_right`. -/
private lemma measurable_lintegral_of_finite_kernel
    {κ : Ω → Measure ℝ≥0} (hκ : Measurable κ) (hfin : ∀ ω, IsFiniteMeasure (κ ω))
    {f : Ω → ℝ≥0 → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable fun ω ↦ ∫⁻ s, f ω s ∂κ ω := by
  let K : Kernel Ω ℝ≥0 := ⟨κ, hκ⟩
  have hKfin : ∀ ω, IsFiniteMeasure (K ω) := hfin
  have hind : ∀ {t : Set (Ω × ℝ≥0)}, MeasurableSet t →
      Measurable fun ω ↦ K ω (Prod.mk ω ⁻¹' t) :=
    fun ht => Kernel.measurable_kernel_prodMk_left_of_finite ht hKfin
  have hconst (t : Set (Ω × ℝ≥0)) (ht : MeasurableSet t) (c : ℝ≥0∞) :
      Measurable fun ω ↦ ∫⁻ s, t.indicator (Function.const (Ω × ℝ≥0) c) (ω, s) ∂K ω := by
    unfold Function.const
    simp_rw [lintegral_indicator_const_comp measurable_prodMk_left ht _]
    exact (hind ht).const_mul c
  let F : ℕ → SimpleFunc (Ω × ℝ≥0) ℝ≥0∞ := SimpleFunc.eapprox (Function.uncurry f)
  have hF : ∀ p, ⨆ n, F n p = Function.uncurry f p := SimpleFunc.iSup_eapprox_apply hf
  have hrew : (fun ω ↦ ∫⁻ s, Function.uncurry f (ω, s) ∂K ω) =
      fun ω ↦ ⨆ n, ∫⁻ s, F n (ω, s) ∂K ω := by
    funext ω
    calc
      ∫⁻ s, Function.uncurry f (ω, s) ∂K ω = ∫⁻ s, ⨆ n, F n (ω, s) ∂K ω := by
        refine lintegral_congr fun s => ?_
        exact (hF (ω, s)).symm
      _ = ⨆ n, ∫⁻ s, F n (ω, s) ∂K ω := by
        rw [lintegral_iSup]
        · exact fun n => (F n).measurable.comp measurable_prodMk_left
        · exact fun i j hij s => SimpleFunc.monotone_eapprox (Function.uncurry f) hij _
  change Measurable fun ω ↦ ∫⁻ s, Function.uncurry f (ω, s) ∂K ω
  rw [hrew]
  refine Measurable.iSup fun n => ?_
  refine SimpleFunc.induction
    (motive := fun g => Measurable (fun ω : Ω => ∫⁻ s : ℝ≥0, g (ω, s) ∂K ω)) ?_ ?_ (F n)
  · intro c t ht
    simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
      SimpleFunc.coe_zero, Set.piecewise_eq_indicator]
    exact hconst t ht c
  · intro g₁ g₂ _ hm₁ hm₂
    simp only [SimpleFunc.coe_add, Pi.add_apply]
    have h_add :
      (fun ω => ∫⁻ s, g₁ (ω, s) + g₂ (ω, s) ∂K ω) =
        (fun ω => ∫⁻ s, g₁ (ω, s) ∂K ω) + fun ω => ∫⁻ s, g₂ (ω, s) ∂K ω := by
      ext1 ω
      rw [Pi.add_apply, lintegral_add_left (by fun_prop)]
    rw [h_add]
    exact Measurable.add hm₁ hm₂

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- A process adapted to `𝓕` whose paths are nondecreasing and right-continuous has a path measure
which, on `(0, t]`, is a measurable function of `ω` for `𝓕 t`. -/
private lemma measurable_pathMeasure_restrict_Ioc {A : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} (hA : Adapted 𝓕 A)
    (hmono : ∀ ω, Monotone fun s ↦ A s ω) (hrc : ∀ ω, IsRightContinuous fun s ↦ A s ω) :
    Measurable[𝓕 t] fun ω ↦ (pathMeasure fun s ↦ A s ω).restrict (Set.Ioc 0 t) := by
  classical
  have hgen : (inferInstance : MeasurableSpace ℝ≥0) =
      MeasurableSpace.generateFrom {S : Set ℝ≥0 | ∃ l u, l < u ∧ Set.Ioc l u = S} :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ioc ℝ≥0)
  have hpi : IsPiSystem {S : Set ℝ≥0 | ∃ l u, l < u ∧ Set.Ioc l u = S} :=
    isPiSystem_Ioc (f := id) (g := id)
  have hAmeas (s : ℝ≥0) (hs : s ≤ t) : Measurable[𝓕 t] (fun ω ↦ A s ω) :=
    (hA s).mono (𝓕.mono hs) le_rfl
  have huniv : Measurable[𝓕 t] fun ω ↦ (pathMeasure fun s ↦ A s ω).restrict (Set.Ioc 0 t) Set.univ := by
    have hEq : (fun ω ↦ (pathMeasure fun s ↦ A s ω).restrict (Set.Ioc 0 t) Set.univ) =
        fun ω ↦ ENNReal.ofReal (A t ω - A 0 ω) := by
      funext ω
      rw [Measure.restrict_apply_univ, (Kallenberg.Internal.Compensator.pathMeasure_spec (hmono ω) (hrc ω)).1 0 t]
    rw [hEq]
    exact ((hAmeas t le_rfl).sub (hAmeas 0 zero_le)).ennreal_ofReal
  refine Measure.measurable_of_measurable_coe (mβ := 𝓕 t)
    (fun ω ↦ (pathMeasure fun s ↦ A s ω).restrict (Set.Ioc 0 t)) ?_
  intro s hs
  induction s, hs using MeasurableSpace.induction_on_inter hgen hpi with
  | empty => simp only [measure_empty]; exact measurable_const
  | basic s hs =>
    obtain ⟨l, u, hlu, rfl⟩ := hs
    have hEq : ∀ ω, (pathMeasure fun s ↦ A s ω).restrict (Set.Ioc 0 t) (Set.Ioc l u) =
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
    have hmeas : Measurable[𝓕 t] fun ω ↦ ENNReal.ofReal (A (min u t) ω - A (min l t) ω) :=
      ((hAmeas (min u t) (min_le_right _ _)).sub (hAmeas (min l t) (min_le_right _ _))).ennreal_ofReal
    have hEq' : (fun ω ↦ (pathMeasure fun s ↦ A s ω).restrict (Set.Ioc 0 t) (Set.Ioc l u)) =
        fun ω ↦ ENNReal.ofReal (A (min u t) ω - A (min l t) ω) := funext hEq
    rw [hEq']
    exact hmeas
  | compl s hsm ihs =>
    have hEq : (fun ω ↦ (pathMeasure fun s ↦ A s ω).restrict (Set.Ioc 0 t) sᶜ) =
        fun ω ↦ (pathMeasure fun s ↦ A s ω).restrict (Set.Ioc 0 t) Set.univ -
          (pathMeasure fun s ↦ A s ω).restrict (Set.Ioc 0 t) s := by
      funext ω
      have hfin : (pathMeasure fun s ↦ A s ω).restrict (Set.Ioc 0 t) s ≠ ∞ := by
        rw [Measure.restrict_apply hsm]
        refine ne_top_of_le_ne_top ?_ (measure_mono (Set.inter_subset_right : _ ⊆ Set.Ioc 0 t))
        rw [(Kallenberg.Internal.Compensator.pathMeasure_spec (hmono ω) (hrc ω)).1 0 t]
        exact ENNReal.ofReal_ne_top
      rw [measure_compl hsm hfin]
    rw [hEq]
    exact huniv.sub ihs
  | iUnion f hfd hfm ihf =>
    have hEq : (fun ω ↦ (pathMeasure fun s ↦ A s ω).restrict (Set.Ioc 0 t) (⋃ i, f i)) =
        fun ω ↦ ∑' i, (pathMeasure fun s ↦ A s ω).restrict (Set.Ioc 0 t) (f i) := by
      funext ω
      rw [measure_iUnion hfd hfm]
    rw [hEq]
    have hsum : (fun ω ↦ ∑' i, (pathMeasure fun s ↦ A s ω).restrict (Set.Ioc 0 t) (f i)) =
        fun ω ↦ ⨆ n : ℕ, ∑ i ∈ Finset.range n,
          (pathMeasure fun s ↦ A s ω).restrict (Set.Ioc 0 t) (f i) := by
      funext ω
      exact ENNReal.tsum_eq_iSup_nat
    rw [hsum]
    refine Measurable.iSup fun n => ?_
    exact Finset.measurable_sum _ fun i _ => ihf i

/-- The restriction to `[0, t]` of a strongly progressive process, extended by `0` after `t`, is
product-measurable for `𝓕 t ⊗ 𝓑(ℝ≥0)`. -/
private lemma measurable_progressive_restrict_Iic {V : ℝ≥0 → Ω → ℝ≥0∞}
    (hV : IsStronglyProgressive 𝓕 V) (t : ℝ≥0) :
    Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0)]
      fun p : Ω × ℝ≥0 ↦ if p.2 ≤ t then V p.2 p.1 else 0 := by
  classical
  have hs : MeasurableSet[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0)]
      {p : Ω × ℝ≥0 | p.2 ≤ t} :=
    measurableSet_le measurable_snd measurable_const
  have hVt : Measurable[(Subtype.instMeasurableSpace).prod (𝓕 t)]
      fun q : Set.Iic t × Ω ↦ V q.1 q.2 := (hV t).measurable
  have he : Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0),
      (Subtype.instMeasurableSpace).prod (𝓕 t)]
      fun p : Ω × ℝ≥0 ↦ ((⟨min p.2 t, min_le_right _ _⟩ : Set.Iic t), p.1) := by
    refine Measurable.prodMk ?_ measurable_fst
    have hmin : Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0),
        (inferInstance : MeasurableSpace ℝ≥0)] fun p : Ω × ℝ≥0 ↦ min p.2 t :=
      measurable_snd.min measurable_const
    exact Measurable.subtype_mk (p := fun x : ℝ≥0 ↦ x ≤ t) hmin
  have hv : Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0)]
      fun p : Ω × ℝ≥0 ↦ V (min p.2 t) p.1 :=
    hVt.comp he
  have hite : Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0)]
      ({p : Ω × ℝ≥0 | p.2 ≤ t}.indicator fun p : Ω × ℝ≥0 ↦ V (min p.2 t) p.1) :=
    hv.indicator hs
  have hEq : ({p : Ω × ℝ≥0 | p.2 ≤ t}.indicator fun p : Ω × ℝ≥0 ↦ V (min p.2 t) p.1) =
      fun p : Ω × ℝ≥0 ↦ if p.2 ≤ t then V p.2 p.1 else 0 := by
    funext p
    by_cases hp : p.2 ≤ t
    · simp only [Set.indicator_of_mem (show p ∈ {p : Ω × ℝ≥0 | p.2 ≤ t} from hp), hp,
        ite_true, min_eq_left]
    · simp only [Set.indicator_of_notMem (show p ∉ {p : Ω × ℝ≥0 | p.2 ≤ t} from hp), hp,
        ite_false]
  rw [← hEq]
  exact hite

/-- For a strongly progressive process `V ≥ 0` and an adapted nondecreasing right-continuous process
`A`, the increasing integral `t ↦ ∫⁻ s in (0, t], V_s dA_s` is adapted. -/
private lemma adapted_increasingIntegral_of_forall {A : ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → ℝ≥0∞}
    (hA : Adapted 𝓕 A) (hmono : ∀ ω, Monotone fun t ↦ A t ω)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ A t ω) (hV : IsStronglyProgressive 𝓕 V) :
    Adapted 𝓕 fun t ω ↦ increasingIntegral V A t ω := by
  intro t
  change Measurable[𝓕 t] fun ω ↦ increasingIntegral V A t ω
  let κ : Ω → Measure ℝ≥0 := fun ω ↦ (pathMeasure fun s ↦ A s ω).restrict (Set.Ioc 0 t)
  have hκ : Measurable[𝓕 t] κ := measurable_pathMeasure_restrict_Ioc hA hmono hrc
  have hfin : ∀ ω, IsFiniteMeasure (κ ω) := by
    intro ω
    refine ⟨?_⟩
    change (pathMeasure fun s ↦ A s ω).restrict (Set.Ioc 0 t) Set.univ < ∞
    rw [Measure.restrict_apply_univ, (Kallenberg.Internal.Compensator.pathMeasure_spec (hmono ω) (hrc ω)).1 0 t]
    exact ENNReal.ofReal_lt_top
  let f : Ω → ℝ≥0 → ℝ≥0∞ := fun ω s ↦ if s ≤ t then V s ω else 0
  have hf : Measurable[(𝓕 t).prod (inferInstance : MeasurableSpace ℝ≥0)] (Function.uncurry f) :=
    measurable_progressive_restrict_Iic hV t
  have hmeasint : Measurable[𝓕 t] fun ω ↦ ∫⁻ s, f ω s ∂κ ω :=
    @measurable_lintegral_of_finite_kernel Ω (𝓕 t) κ hκ hfin f hf
  have hEq : (fun ω ↦ ∫⁻ s, f ω s ∂κ ω) = fun ω ↦ increasingIntegral V A t ω := by
    funext ω
    rw [increasingIntegral]
    refine (lintegral_congr_ae ?_).symm
    change ∀ᵐ s ∂κ ω, V s ω = f ω s
    rw [ae_iff]
    have hsub : {s : ℝ≥0 | ¬ V s ω = f ω s} ⊆ (Set.Ioc 0 t)ᶜ := by
      intro s hs
      simp only [Set.mem_ofPred_eq, f] at hs
      by_cases hst : s ≤ t
      · simp only [hst, ite_true] at hs
        exact (hs trivial).elim
      · simp only [Set.mem_compl_iff, Set.mem_Ioc]
        exact fun h => hst h.2
    have hzero : κ ω (Set.Ioc 0 t)ᶜ = 0 := by
      simp only [κ, Measure.restrict_apply (measurableSet_Ioc.compl), Set.compl_inter_self,
        measure_empty]
    exact measure_mono_null hsub hzero
  rw [← hEq]
  exact hmeasint

end KernelAux

omit [𝓕.IsRightContinuous] in
private lemma lintegral_stieltjesLIntegral_localized_eq_density
    {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y 𝓕 P)
    (hYcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω)
    {C : ℝ} (hC : 0 ≤ C)
    (hYbd : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Y t ω ∧ Y t ω ≤ C)
    {Yinf : Ω → ℝ} (hYlim : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => Y t ω) atTop (𝓝 (Yinf ω)))
    {Q : Measure Ω} (hQ : Q = P.withDensity (fun ω ↦ ENNReal.ofReal (Yinf ω)))
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsIncreasingProcess 𝓕 Z)
    {σn : Ω → WithTop ℝ≥0}
    (hZint : HasIntegrableLimit P (stoppedProcess Z σn))
    {W : ℝ≥0 → Ω → ℝ≥0∞} (hW_meas : Measurable[𝓕.predictable] (Function.uncurry W))
    {N : ℝ≥0} (hW_le : ∀ s ω, W s ω ≤ (N : ℝ≥0∞))
    (hW_supp : ∀ (s : ℝ≥0) (ω : Ω), ¬ (s : WithTop ℝ≥0) ≤ σn ω → W s ω = 0) :
    Measurable (stieltjesLIntegral W Z) ∧
      ∫⁻ ω, stieltjesLIntegral W Z ω ∂Q =
        ∫⁻ ω, stieltjesLIntegral (fun s ω => ENNReal.ofReal (Y s ω) * W s ω) Z ω ∂P := by
  classical
  let R : ℝ≥0 → Ω → ℝ := fun t ω => (increasingIntegral W Z t ω).toReal
  have hW_prod : Measurable (Function.uncurry W) :=
    hW_meas.mono (predictable_le_product 𝓕) le_rfl
  have hW_sec (ω : Ω) : Measurable fun s : ℝ≥0 => W s ω :=
    hW_prod.comp (measurable_id.prodMk measurable_const)
  have hRfin_t : ∀ t ω, increasingIntegral W Z t ω < ⊤ := by
    intro t ω
    have hμfin : pathMeasure (fun s => Z s ω) (Set.Ioc 0 t) ≠ ⊤ := by
      rw [pathMeasure_Ioc (hZ.mono ω) (hZ.isRightContinuous ω), hZ.zero ω, sub_zero]
      exact ENNReal.ofReal_ne_top
    have hbound : increasingIntegral W Z t ω ≤ (N : ℝ≥0∞) * pathMeasure (fun s => Z s ω) (Set.Ioc 0 t) := by
      unfold increasingIntegral
      calc
        ∫⁻ s in Set.Ioc 0 t, W s ω ∂pathMeasure (fun s => Z s ω)
            ≤ ∫⁻ _ : ℝ≥0 in Set.Ioc 0 t, (N : ℝ≥0∞) ∂pathMeasure (fun s => Z s ω) :=
              setLIntegral_mono' measurableSet_Ioc (fun s _ => hW_le s ω)
        _ = (N : ℝ≥0∞) * pathMeasure (fun s => Z s ω) (Set.Ioc 0 t) := by
              rw [setLIntegral_const, mul_comm]
    exact lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.coe_lt_top hμfin.lt_top)
  have hR_adapted : Adapted 𝓕 R := by
    have hWprog : IsStronglyProgressive 𝓕 W :=
      (show IsStronglyPredictable 𝓕 W from hW_meas.stronglyMeasurable).isStronglyProgressive
    have hAd : Adapted 𝓕 fun t ω => increasingIntegral W Z t ω :=
      adapted_increasingIntegral_of_forall hZ.adapted hZ.mono hZ.isRightContinuous hWprog
    exact fun t => (hAd t).ennreal_toReal
  have hRproc : IsIncreasingProcess 𝓕 R := by
    refine ⟨hR_adapted, ?_, ?_, ?_⟩
    · intro ω
      simp [R, increasingIntegral]
    · intro ω s t hst
      have hμfin : pathMeasure (fun u => Z u ω) (Set.Ioc 0 t) ≠ ⊤ := by
        rw [pathMeasure_Ioc (hZ.mono ω) (hZ.isRightContinuous ω), hZ.zero ω, sub_zero]
        exact ENNReal.ofReal_ne_top
      have hmono_int : increasingIntegral W Z s ω ≤ increasingIntegral W Z t ω := by
        unfold increasingIntegral
        exact lintegral_mono_set (Set.Ioc_subset_Ioc_right hst)
      exact ENNReal.toReal_mono (hRfin_t t ω).ne hmono_int
    · intro ω t0
      let ν : Measure ℝ≥0 := (pathMeasure fun s => Z s ω).withDensity (fun s => W s ω)
      have hνapply (t : ℝ≥0) : ν (Set.Ioc 0 t) = increasingIntegral W Z t ω := by
        rw [withDensity_apply _ measurableSet_Ioc]
        rfl
      have hνfin : ν (Set.Ioc 0 (t0 + 1)) ≠ ⊤ := by
        rw [hνapply]
        exact (hRfin_t (t0 + 1) ω).ne
      have hνlim := tendsto_measure_Ioc_nhdsGT (μ := ν) (t0 := t0) hνfin
      have hlim : Tendsto (fun t : ℝ≥0 => increasingIntegral W Z t ω) (𝓝[>] t0)
          (𝓝 (increasingIntegral W Z t0 ω)) := by
        simpa only [hνapply] using hνlim
      exact (ENNReal.tendsto_toReal (hRfin_t t0 ω).ne).comp hlim
  have hRint : HasIntegrableLimit P R := by
    have hbound_tv : ∀ ω, terminalValue R ω ≤ (N : ℝ≥0∞) * terminalValue (stoppedProcess Z σn) ω := by
      intro ω
      have hset : MeasurableSet {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ σn ω} := by
        cases h : σn ω with
        | top =>
          have hEq : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (⊤ : WithTop ℝ≥0)} = Set.univ := by
            ext s
            simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
            exact le_top
          rw [hEq]
          exact MeasurableSet.univ
        | coe r =>
          have hEq : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)} = Set.Iic r := by
            ext s
            simp only [Set.mem_ofPred_eq, Set.mem_Iic, WithTop.coe_le_coe]
          rw [hEq]
          exact measurableSet_Iic
      unfold terminalValue
      refine iSup_le fun t => ?_
      have hlin_const : (∫⁻ s in Set.Ioc 0 t,
          (if (s : WithTop ℝ≥0) ≤ σn ω then (N : ℝ≥0∞) else 0)
            ∂pathMeasure (fun s => Z s ω)) =
          (N : ℝ≥0∞) * pathMeasure (fun s => Z s ω) (Set.Ioc 0 t ∩ {s | (s : WithTop ℝ≥0) ≤ σn ω}) := by
        calc
          ∫⁻ s in Set.Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ σn ω then (N : ℝ≥0∞) else 0)
              ∂pathMeasure (fun s => Z s ω)
              = ∫⁻ s, (Set.Ioc 0 t).indicator
                  (fun s => if (s : WithTop ℝ≥0) ≤ σn ω then (N : ℝ≥0∞) else 0) s
                  ∂pathMeasure (fun s => Z s ω) :=
                (lintegral_indicator measurableSet_Ioc _).symm
          _ = ∫⁻ s, (Set.Ioc 0 t ∩ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ σn ω}).indicator
                  (fun _ => (N : ℝ≥0∞)) s ∂pathMeasure (fun s => Z s ω) := by
                refine lintegral_congr fun s => ?_
                by_cases h1 : s ∈ Set.Ioc 0 t
                · rw [Set.indicator_of_mem h1]
                  by_cases h2 : (s : WithTop ℝ≥0) ≤ σn ω
                  · rw [Set.indicator_of_mem (show s ∈ Set.Ioc 0 t ∩
                        {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ σn ω} from ⟨h1, h2⟩)]
                    simp only [h2, ite_true]
                  · rw [Set.indicator_of_notMem (show s ∉ Set.Ioc 0 t ∩
                        {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ σn ω} from fun h => h2 h.2)]
                    simp only [h2, ite_false]
                · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem
                    (show s ∉ Set.Ioc 0 t ∩ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ σn ω} from fun h => h1 h.1)]
          _ = (N : ℝ≥0∞) * pathMeasure (fun s => Z s ω)
                  (Set.Ioc 0 t ∩ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ σn ω}) :=
                lintegral_indicator_const (measurableSet_Ioc.inter hset) (N : ℝ≥0∞)
      have hpathIoc := pathMeasure_Ioc_inter_le_top (hZ.mono ω) (hZ.isRightContinuous ω) t (σn ω)
      have hstop : stoppedProcess Z σn t ω = Z ((min (t : WithTop ℝ≥0) (σn ω)).untopA) ω := rfl
      rw [show ENNReal.ofReal (R t ω) = increasingIntegral W Z t ω from
        ENNReal.ofReal_toReal (hRfin_t t ω).ne]
      calc
        increasingIntegral W Z t ω
            ≤ ∫⁻ s in Set.Ioc 0 t, (if (s : WithTop ℝ≥0) ≤ σn ω then (N : ℝ≥0∞) else 0)
                ∂pathMeasure (fun s => Z s ω) := by
              unfold increasingIntegral
              refine setLIntegral_mono' measurableSet_Ioc ?_
              intro s _
              by_cases hle : (s : WithTop ℝ≥0) ≤ σn ω
              · rw [ite_eq_left hle]
                exact hW_le s ω
              · rw [ite_eq_right hle, hW_supp s ω hle]
        _ = (N : ℝ≥0∞) * pathMeasure (fun s => Z s ω)
                (Set.Ioc 0 t ∩ {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ σn ω}) := hlin_const
        _ = (N : ℝ≥0∞) * ENNReal.ofReal
                (Z ((min (t : WithTop ℝ≥0) (σn ω)).untopA) ω - Z 0 ω) := by
              rw [hpathIoc]
        _ = (N : ℝ≥0∞) * ENNReal.ofReal (stoppedProcess Z σn t ω) := by
              rw [hZ.zero ω, sub_zero]
              rfl
        _ ≤ (N : ℝ≥0∞) * terminalValue (stoppedProcess Z σn) ω :=
              mul_le_mul_of_nonneg_left
                (le_iSup (fun u : ℝ≥0 => ENNReal.ofReal (stoppedProcess Z σn u ω)) t) zero_le
    unfold HasIntegrableLimit
    calc
      ∫⁻ ω, terminalValue R ω ∂P
          ≤ ∫⁻ ω, (N : ℝ≥0∞) * terminalValue (stoppedProcess Z σn) ω ∂P :=
            lintegral_mono hbound_tv
      _ = (N : ℝ≥0∞) * ∫⁻ ω, terminalValue (stoppedProcess Z σn) ω ∂P := by
            rw [lintegral_const_mul' (N : ℝ≥0∞) _ ENNReal.coe_ne_top]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hZint
  have hW_sec (ω : Ω) : Measurable fun s : ℝ≥0 => W s ω :=
    hW_prod.comp (measurable_id.prodMk measurable_const)
  have hR_meas : ∀ t, Measurable (R t) := fun t => (hR_adapted t).mono (𝓕.le t) le_rfl
  have hRterm_meas : Measurable (terminalValue R) :=
    measurable_terminalValue hRproc.mono hR_meas
  have hterm_eq (ω : Ω) : terminalValue R ω = stieltjesLIntegral W Z ω := by
    have hR_eq (t : ℝ≥0) : ENNReal.ofReal (R t ω) = increasingIntegral W Z t ω :=
      ENNReal.ofReal_toReal (hRfin_t t ω).ne
    have htv : terminalValue R ω = ⨆ t : ℝ≥0, increasingIntegral W Z t ω := by
      simp only [terminalValue]
      exact iSup_congr fun t => hR_eq t
    rw [htv]
    have hA_mono : Monotone fun s => Z s ω := hZ.mono ω
    have hA_rc : IsRightContinuous fun s => Z s ω := hZ.isRightContinuous ω
    let v : ℝ≥0 → ℝ := fun s => (W s ω).toReal
    have hv_meas : Measurable v := (hW_sec ω).ennreal_toReal
    have hv_nn : ∀ s, 0 ≤ v s := fun s => ENNReal.toReal_nonneg
    have hv_bdd : ∀ s, v s ≤ (N : ℝ) := fun s =>
      ENNReal.toReal_mono ENNReal.coe_ne_top (hW_le s ω)
    have hv_ofReal (s : ℝ≥0) : ENNReal.ofReal (v s) = W s ω :=
      ENNReal.ofReal_toReal (lt_of_le_of_lt (hW_le s ω) ENNReal.coe_lt_top).ne
    have hfin_v : ∀ t : ℝ≥0, IntegrableOn v (Set.Ioc 0 t) (pathMeasure fun s => Z s ω) := by
      intro t
      have hμfin : (pathMeasure fun s => Z s ω) (Set.Ioc 0 t) < ⊤ := by
        rw [pathMeasure_Ioc hA_mono hA_rc, hZ.zero ω, sub_zero]
        exact ENNReal.ofReal_lt_top
      refine IntegrableOn.of_bound hμfin hv_meas.aestronglyMeasurable (N : ℝ) ?_
      filter_upwards with s
      rw [Real.norm_eq_abs, abs_of_nonneg (hv_nn s)]
      exact hv_bdd s
    have hW_ofReal : stieltjesLIntegral W Z ω =
        ∫⁻ s, ENNReal.ofReal (v s) ∂pathMeasure (fun s => Z s ω) := by
      unfold stieltjesLIntegral
      exact lintegral_congr fun s => (hv_ofReal s).symm
    rw [hW_ofReal, stieltjesLIntegral_path_eq_iSup_pathIntegral hA_mono hA_rc hv_nn hv_meas hfin_v]
    refine iSup_congr fun t => ?_
    have hAvar : LocallyBoundedVariationOn (fun s => Z s ω) Set.univ :=
      locallyBoundedVariationOn_of_monotone hA_mono
    have hspec := pathIntegral_spec hAvar hA_rc
    have hpathVar : pathVariationMeasure (fun s => Z s ω) = pathMeasure (fun s => Z s ω) :=
      (hspec.2.2.2 hA_mono).1
    have hfin_var : IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure fun s => Z s ω) := by
      have h := hfin_v t
      rwa [hpathVar]
    have hpath_eq : pathIntegral v (fun s => Z s ω) t =
        ∫ s in Set.Ioc 0 t, v s ∂pathMeasure (fun s => Z s ω) :=
      (hspec.2.2.2 hA_mono).2 v t
    rw [hpath_eq]
    have hconv : ENNReal.ofReal (∫ s in Set.Ioc 0 t, v s ∂pathMeasure (fun s => Z s ω)) =
        ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (v s) ∂pathMeasure (fun s => Z s ω) :=
      ofReal_integral_eq_lintegral_ofReal (hfin_v t)
        (ae_restrict_of_ae (Eventually.of_forall hv_nn))
    rw [hconv]
    unfold increasingIntegral
    exact setLIntegral_congr_fun measurableSet_Ioc (fun s _ => (hv_ofReal s).symm)
  have hYinf_meas : AEMeasurable (fun ω => ENNReal.ofReal (Yinf ω)) P := by
    have hlim_nat : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => Y (n : ℝ≥0) ω) atTop (𝓝 (Yinf ω)) := by
      filter_upwards [hYlim] with ω hlim
      exact hlim.comp tendsto_natCast_atTop_atTop
    have hYinf_aemeas : AEMeasurable Yinf P :=
      (aemeasurable_of_tendsto_metrizable_ae'
        (fun n => ((hY.stronglyAdapted n).mono (𝓕.le n)).measurable.aemeasurable) hlim_nat)
    exact hYinf_aemeas.ennreal_ofReal
  have hg_meas : Measurable (stieltjesLIntegral W Z) := by
    have hfun : stieltjesLIntegral W Z = terminalValue R :=
      funext fun ω => (hterm_eq ω).symm
    rw [hfun]
    exact hRterm_meas
  have hQ_lin : ∫⁻ ω, stieltjesLIntegral W Z ω ∂Q =
      ∫⁻ ω, ENNReal.ofReal (Yinf ω) * stieltjesLIntegral W Z ω ∂P := by
    rw [hQ]
    exact lintegral_withDensity_eq_lintegral_mul₀ hYinf_meas hg_meas.aemeasurable
  refine ⟨hg_meas, ?_⟩
  calc
    ∫⁻ ω, stieltjesLIntegral W Z ω ∂Q
        = ∫⁻ ω, ENNReal.ofReal (Yinf ω) * stieltjesLIntegral W Z ω ∂P := hQ_lin
    _ = ∫⁻ ω, ENNReal.ofReal (Yinf ω) * terminalValue R ω ∂P := by
          rw [show stieltjesLIntegral W Z = terminalValue R from funext fun ω => (hterm_eq ω).symm]
    _ = ∫⁻ ω, stieltjesLIntegral (fun s ω => ENNReal.ofReal (Y s ω)) R ω ∂P :=
          lintegral_mul_terminalValue_eq_stieltjesLIntegral hY hC hYcont hYbd hYlim hRproc hRint
    _ = ∫⁻ ω, stieltjesLIntegral (fun s ω => ENNReal.ofReal (Y s ω) * W s ω) Z ω ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hYlim, hYbd, hYcont] with ω hYlimω hYbdω hYcontω
          let v : ℝ≥0 → ℝ := fun s => (W s ω).toReal
          have hv_meas : Measurable v := (hW_sec ω).ennreal_toReal
          have hv_nn : ∀ s, 0 ≤ v s := fun s => ENNReal.toReal_nonneg
          have hv_bdd : ∀ s, v s ≤ (N : ℝ) := fun s =>
            ENNReal.toReal_mono ENNReal.coe_ne_top (hW_le s ω)
          have hv_ofReal (s : ℝ≥0) : ENNReal.ofReal (v s) = W s ω :=
            ENNReal.ofReal_toReal (lt_of_le_of_lt (hW_le s ω) ENNReal.coe_lt_top).ne
          have hYmeasω : Measurable fun s => Y s ω := hYcontω.measurable
          have hYnnω : ∀ s, 0 ≤ Y s ω := fun s => (hYbdω s).1
          have hYbddω : ∀ s, Y s ω ≤ C := fun s => (hYbdω s).2
          have hpath := stieltjesLIntegral_toReal_eq_mul (hZ.mono ω) (hZ.isRightContinuous ω)
            hv_nn hYnnω hv_meas hYmeasω hv_bdd hYbddω
          have hR_eq_fun : (fun t : ℝ≥0 => (∫⁻ u in Set.Ioc 0 t,
                ENNReal.ofReal (v u) ∂pathMeasure fun s => Z s ω).toReal) =
              fun t => R t ω := by
            funext t
            simp only [R, increasingIntegral, hv_ofReal]
          rw [hR_eq_fun] at hpath
          have hRHS : (∫⁻ s, ENNReal.ofReal (Y s ω * v s) ∂pathMeasure fun s => Z s ω) =
              ∫⁻ s, ENNReal.ofReal (Y s ω) * ENNReal.ofReal (v s)
                ∂pathMeasure fun s => Z s ω := by
            refine lintegral_congr fun s => ?_
            exact ENNReal.ofReal_mul (hYnnω s)
          rw [hRHS] at hpath
          have hW_congr : (∫⁻ s, ENNReal.ofReal (Y s ω) * ENNReal.ofReal (v s)
                ∂pathMeasure fun s => Z s ω) =
              ∫⁻ s, ENNReal.ofReal (Y s ω) * W s ω ∂pathMeasure fun s => Z s ω := by
            refine lintegral_congr fun s => ?_
            rw [hv_ofReal s]
          rw [hW_congr] at hpath
          exact hpath

omit [𝓕.IsRightContinuous] in
private lemma lintegral_stieltjesLIntegral_eq_of_density
    {Y : ℝ≥0 → Ω → ℝ} (hY : Martingale Y 𝓕 P) (hYpred : IsStronglyPredictable 𝓕 Y)
    (hYcont : ∀ᵐ ω ∂P, Continuous fun t ↦ Y t ω)
    {C : ℝ} (hC : 0 ≤ C)
    (hYbd_all : ∀ t ω, 0 ≤ Y t ω ∧ Y t ω ≤ C)
    {Yinf : Ω → ℝ} (hYlim : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => Y t ω) atTop (𝓝 (Yinf ω)))
    {Q : Measure Ω} (hQ : Q = P.withDensity (fun ω ↦ ENNReal.ofReal (Yinf ω)))
    {Z : ℝ≥0 → Ω → ℝ} (hZ : IsIncreasingProcess 𝓕 Z)
    {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsLocalizingSequence 𝓕 σ P)
    (hZint : ∀ n, HasIntegrableLimit P (stoppedProcess Z (σ n)))
    {V : ℝ≥0 → Ω → ℝ≥0∞} (hV : Measurable[𝓕.predictable] (Function.uncurry V)) :
    ∫⁻ ω, stieltjesLIntegral V Z ω ∂Q =
      ∫⁻ ω, stieltjesLIntegral (fun s ω => ENNReal.ofReal (Y s ω) * V s ω) Z ω ∂P := by
  classical
  let W : ℕ → ℝ≥0 → Ω → ℝ≥0∞ := fun n s ω =>
    if (s : WithTop ℝ≥0) ≤ σ n ω then min (V s ω) (n : ℝ≥0∞) else 0
  have hW_meas : ∀ n, Measurable[𝓕.predictable] (Function.uncurry (W n)) := by
    intro n
    let pset : Set (ℝ≥0 × Ω) := {p | (p.1 : WithTop ℝ≥0) ≤ σ n p.2}
    have hpset : MeasurableSet[𝓕.predictable] pset :=
      measurableSet_predictable_le_time (hσ.isStoppingTime n)
    have hmin : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω =>
        min (Function.uncurry V p) (n : ℝ≥0∞) := hV.min measurable_const
    have hite : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω =>
        if p ∈ pset then min (Function.uncurry V p) (n : ℝ≥0∞) else (0 : ℝ≥0∞) :=
      Measurable.ite hpset hmin measurable_const
    convert hite using 1
    funext p
    rfl
  have hW_le : ∀ (n : ℕ) (s : ℝ≥0) (ω : Ω), W n s ω ≤ (n : ℝ≥0∞) := by
    intro n s ω
    by_cases h : (s : WithTop ℝ≥0) ≤ σ n ω
    · dsimp only [W]
      rw [ite_eq_left h]
      exact min_le_right _ _
    · dsimp only [W]
      rw [ite_eq_right h]
      exact zero_le
  have hW_supp : ∀ (n : ℕ) (s : ℝ≥0) (ω : Ω),
      ¬ (s : WithTop ℝ≥0) ≤ σ n ω → W n s ω = 0 := by
    intro n s ω h
    dsimp only [W]
    exact ite_eq_right h
  have hW_prod : ∀ n, Measurable (Function.uncurry (W n)) := fun n =>
    (hW_meas n).mono (predictable_le_product 𝓕) le_rfl
  have hW_sec : ∀ n (ω : Ω), Measurable fun s : ℝ≥0 => W n s ω := fun n ω =>
    (hW_prod n).comp (measurable_id.prodMk measurable_const)
  have hY_sec : ∀ ω : Ω, Measurable fun s : ℝ≥0 => Y s ω := fun ω =>
    (hYpred.measurable.mono (predictable_le_product 𝓕) le_rfl).comp
      (measurable_id.prodMk measurable_const)
  have hloc : ∀ n : ℕ, Measurable (stieltjesLIntegral (W n) Z) ∧
      ∫⁻ ω, stieltjesLIntegral (W n) Z ω ∂Q =
        ∫⁻ ω, stieltjesLIntegral (fun s ω => ENNReal.ofReal (Y s ω) * W n s ω) Z ω ∂P :=
    fun n => lintegral_stieltjesLIntegral_localized_eq_density hY hYcont hC
      (Eventually.of_forall fun ω t => hYbd_all t ω) hYlim hQ hZ
      (hZint n) (hW_meas n) (hW_le n) (hW_supp n)
  have hσgood : ∀ᵐ ω ∂P,
      Tendsto (fun n => σ n ω) atTop (𝓝 ⊤) ∧ Monotone fun n => σ n ω :=
    hσ.tendsto_top.and hσ.mono
  have hW_tendsto : ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      Tendsto (fun n : ℕ => W n s ω) atTop (𝓝 (V s ω)) := by
    filter_upwards [hσgood] with ω hσgoodω s
    have hge : ∀ᶠ n : ℕ in atTop, (s : WithTop ℝ≥0) ≤ σ n ω := by
      filter_upwards [hσgoodω.1.eventually
        (Ioi_mem_nhds (show (s : WithTop ℝ≥0) < ⊤ from WithTop.coe_lt_top s))] with n hn
      exact le_of_lt hn
    have heq : (fun n : ℕ => min (V s ω) (n : ℝ≥0∞)) =ᶠ[atTop] fun n : ℕ => W n s ω := by
      filter_upwards [hge] with n hn
      dsimp only [W]
      rw [ite_eq_left hn]
    exact (tendsto_min_nat_atTop (V s ω)).congr' heq
  have hW_mono : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, Monotone fun n : ℕ => W n s ω := by
    filter_upwards [hσgood] with ω hσgoodω s m n hmn
    by_cases hm : (s : WithTop ℝ≥0) ≤ σ m ω
    · have hn : (s : WithTop ℝ≥0) ≤ σ n ω := hm.trans (hσgoodω.2 hmn)
      dsimp only [W]
      rw [ite_eq_left hm, ite_eq_left hn]
      exact min_le_min le_rfl (by exact_mod_cast hmn)
    · dsimp only [W]
      rw [ite_eq_right hm]
      exact zero_le
  have hsup : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (⨆ n : ℕ, W n s ω) = V s ω := by
    filter_upwards [hW_mono, hW_tendsto] with ω hmonoω htendω s
    exact tendsto_nhds_unique (tendsto_atTop_iSup (hmonoω s)) (htendω s)
  have hP_ae_V : (fun ω => stieltjesLIntegral V Z ω) =ᵐ[P]
      fun ω => ⨆ n : ℕ, stieltjesLIntegral (W n) Z ω := by
    filter_upwards [hW_mono, hsup] with ω hmonoω hsupω
    unfold stieltjesLIntegral
    rw [show (fun s : ℝ≥0 => V s ω) = fun s : ℝ≥0 => ⨆ n : ℕ, W n s ω from
      funext fun s => (hsupω s).symm]
    exact lintegral_iSup (fun n => hW_sec n ω) (fun m n hmn s => hmonoω s hmn)
  have hP_ae_WY : (fun ω => stieltjesLIntegral (fun s ω => ENNReal.ofReal (Y s ω) * V s ω) Z ω)
      =ᵐ[P] fun ω => ⨆ n : ℕ,
        stieltjesLIntegral (fun s ω => ENNReal.ofReal (Y s ω) * W n s ω) Z ω := by
    filter_upwards [hsup, hW_mono] with ω hsupω hmonoω
    have hsupY : ∀ s : ℝ≥0, ENNReal.ofReal (Y s ω) * V s ω =
        ⨆ n : ℕ, ENNReal.ofReal (Y s ω) * W n s ω := by
      intro s
      rw [← hsupω s, ENNReal.mul_iSup]
    unfold stieltjesLIntegral
    rw [show (fun s : ℝ≥0 => ENNReal.ofReal (Y s ω) * V s ω) =
        fun s : ℝ≥0 => ⨆ n : ℕ, ENNReal.ofReal (Y s ω) * W n s ω from funext hsupY]
    refine lintegral_iSup (fun n => (hY_sec ω).ennreal_ofReal.mul (hW_sec n ω)) ?_
    exact fun m n hmn s =>
      mul_le_mul (le_refl _) (hmonoω s hmn) zero_le zero_le
  have hQ_ae_V : (fun ω => stieltjesLIntegral V Z ω) =ᵐ[Q]
      fun ω => ⨆ n : ℕ, stieltjesLIntegral (W n) Z ω := by
    rw [hQ]
    exact (withDensity_absolutelyContinuous P _).ae_le hP_ae_V
  have hQ_mono_ae : ∀ᵐ ω ∂Q, Monotone fun n : ℕ => stieltjesLIntegral (W n) Z ω := by
    rw [hQ]
    refine (withDensity_absolutelyContinuous P _).ae_le ?_
    filter_upwards [hW_mono] with ω hmonoω
    intro m n hmn
    exact lintegral_mono fun s => hmonoω s hmn
  have hQ_int_V : ∫⁻ ω, stieltjesLIntegral V Z ω ∂Q =
      ⨆ n : ℕ, ∫⁻ ω, stieltjesLIntegral (W n) Z ω ∂Q := by
    rw [lintegral_congr_ae hQ_ae_V]
    refine lintegral_iSup_ae (fun n => (hloc n).1) ?_
    intro n
    filter_upwards [hQ_mono_ae] with ω hmonoω
    exact hmonoω (Nat.le_succ n)
  let Cnn : ℝ≥0 := ⟨C, hC⟩
  let WY : ℕ → ℝ≥0 → Ω → ℝ≥0∞ := fun n s ω =>
    ENNReal.ofReal (Y s ω) * W n s ω
  have hWY_meas : ∀ n, Measurable[𝓕.predictable] (Function.uncurry (WY n)) := by
    intro n
    have h1 : Measurable[𝓕.predictable] (Function.uncurry (W n)) := hW_meas n
    have h2 : Measurable[𝓕.predictable] (Function.uncurry Y) := hYpred.measurable
    have hmul : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω =>
        ENNReal.ofReal (Y p.1 p.2) * W n p.1 p.2 :=
      h2.ennreal_ofReal.mul h1
    convert hmul using 1
    funext p
    rfl
  have hWY_le : ∀ (n : ℕ) (s : ℝ≥0) (ω : Ω), WY n s ω ≤ ((Cnn * (n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
    intro n s ω
    have hYle : ENNReal.ofReal (Y s ω) ≤ (Cnn : ℝ≥0∞) := by
      rw [show (Cnn : ℝ≥0∞) = ENNReal.ofReal C from (ENNReal.ofReal_coe_nnreal).symm]
      exact ENNReal.ofReal_le_ofReal (hYbd_all s ω).2
    calc
      WY n s ω = ENNReal.ofReal (Y s ω) * W n s ω := rfl
      _ ≤ (Cnn : ℝ≥0∞) * (n : ℝ≥0∞) :=
            mul_le_mul hYle (hW_le n s ω) zero_le zero_le
      _ = ((Cnn * (n : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
            simp [ENNReal.coe_mul]
  have hWY_supp : ∀ (n : ℕ) (s : ℝ≥0) (ω : Ω),
      ¬ (s : WithTop ℝ≥0) ≤ σ n ω → WY n s ω = 0 := by
    intro n s ω h
    simp [WY, hW_supp n s ω h]
  have hWY_meas_int : ∀ n : ℕ, Measurable (stieltjesLIntegral (WY n) Z) := fun n =>
    (lintegral_stieltjesLIntegral_localized_eq_density hY hYcont hC
      (Eventually.of_forall fun ω t => hYbd_all t ω) hYlim hQ hZ
      (hZint n) (hWY_meas n) (hWY_le n) (hWY_supp n)).1
  have hP_int_WY : ∫⁻ ω, stieltjesLIntegral (fun s ω => ENNReal.ofReal (Y s ω) * V s ω) Z ω ∂P =
      ⨆ n : ℕ, ∫⁻ ω, stieltjesLIntegral (fun s ω => ENNReal.ofReal (Y s ω) * W n s ω) Z ω ∂P := by
    rw [lintegral_congr_ae hP_ae_WY]
    refine lintegral_iSup_ae (fun n => hWY_meas_int n) ?_
    intro n
    filter_upwards [hW_mono] with ω hmonoω
    exact lintegral_mono fun s =>
      mul_le_mul (le_refl _) (hmonoω s (Nat.le_succ n)) zero_le zero_le
  calc
    ∫⁻ ω, stieltjesLIntegral V Z ω ∂Q
        = ⨆ n : ℕ, ∫⁻ ω, stieltjesLIntegral (W n) Z ω ∂Q := hQ_int_V
    _ = ⨆ n : ℕ, ∫⁻ ω, stieltjesLIntegral (fun s ω => ENNReal.ofReal (Y s ω) * W n s ω) Z ω ∂P :=
          iSup_congr fun n => (hloc n).2
    _ = ∫⁻ ω, stieltjesLIntegral (fun s ω => ENNReal.ofReal (Y s ω) * V s ω) Z ω ∂P :=
          hP_int_WY.symm

private lemma isAdaptedMeasure_of_isCompensatorMeasure {Ω K : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace K] [Bornology K]
    {ξ η : Ω → Measure (ℝ≥0 × K)} (hcomp : IsCompensatorMeasure 𝓕 P ξ η) :
    IsAdaptedMeasure 𝓕 ξ := by
  intro B hB hb
  have hc := hcomp.isCompensator B hB hb
  have hXA : Adapted 𝓕 (fun t ω => markProcess ξ B t ω - markProcess η B t ω) :=
    hc.isLocalMartingale.stronglyAdapted.adapted
  have hA : Adapted 𝓕 (markProcess η B) := hc.isIncreasingProcess.adapted
  exact fun t => by
    have h := (hXA.add hA) t
    convert h using 1
    funext ω
    simp only [Pi.add_apply]
    ring

private lemma hasLocallyIntegrableLimit_of_density_le {Ω : Type*} {m : MeasurableSpace Ω}
    {P Q : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {D : Ω → ℝ} {C' : ℝ} (hQ : Q = P.withDensity (fun ω => ENNReal.ofReal (D ω)))
    (hD_meas : AEMeasurable D P) (hDle : ∀ᵐ ω ∂P, D ω ≤ C')
    {A : ℝ≥0 → Ω → ℝ} (hint : HasLocallyIntegrableLimit 𝓕 P A) :
    HasLocallyIntegrableLimit 𝓕 Q A := by
  obtain ⟨σ, hσ, hσint⟩ := hint
  let Dm := hD_meas.mk D
  have hDm_meas : Measurable Dm := hD_meas.measurable_mk
  have hDeq : D =ᵐ[P] Dm := hD_meas.ae_eq_mk
  have hQm : Q = P.withDensity (fun ω => ENNReal.ofReal (Dm ω)) := by
    rw [hQ]
    refine withDensity_congr_ae ?_
    filter_upwards [hDeq] with ω hω
    rw [hω]
  have hQac : Q ≪ P := by rw [hQ]; exact withDensity_absolutelyContinuous P _
  have hσQ : IsLocalizingSequence 𝓕 σ Q :=
    { isStoppingTime := hσ.isStoppingTime
      tendsto_top := hQac.ae_le hσ.tendsto_top
      mono := hQac.ae_le hσ.mono }
  refine ⟨σ, hσQ, fun n => ?_⟩
  have hle : ∫⁻ ω, terminalValue (stoppedProcess A (σ n)) ω ∂Q ≤
      (ENNReal.ofReal C') * ∫⁻ ω, terminalValue (stoppedProcess A (σ n)) ω ∂P := by
    rw [hQm]
    calc
      ∫⁻ ω, terminalValue (stoppedProcess A (σ n)) ω
            ∂P.withDensity (fun ω => ENNReal.ofReal (Dm ω))
          ≤ ∫⁻ ω, ENNReal.ofReal (Dm ω) * terminalValue (stoppedProcess A (σ n)) ω ∂P :=
            lintegral_withDensity_le_lintegral_mul P hDm_meas.ennreal_ofReal _
      _ ≤ ∫⁻ ω, ENNReal.ofReal C' * terminalValue (stoppedProcess A (σ n)) ω ∂P := by
            refine lintegral_mono_ae ?_
            filter_upwards [hDle, hDeq] with ω hleω hEqω
            rw [← hEqω]
            exact mul_le_mul (ENNReal.ofReal_le_ofReal hleω) le_rfl zero_le zero_le
      _ = ENNReal.ofReal C' * ∫⁻ ω, terminalValue (stoppedProcess A (σ n)) ω ∂P := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hσint n))

private lemma isCompensatorMeasure_withDensity_aux
    {Ω K : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] [MeasurableSpace K] [Bornology K] [LocalizedSpace K]
    (h𝓕 : 𝓕.IsCompleteFor P) {D : ℝ≥0 → Ω → ℝ} (hD : Martingale D 𝓕 P)
    {c C : ℝ} (hc : 0 < c) (hDlower : ∀ᵐ ω ∂P, ∀ t, c ≤ D t ω)
    (hDupper : ∀ᵐ ω ∂P, ∀ t, D t ω ≤ C)
    (hDcont : ∀ᵐ ω ∂P, Continuous fun t ↦ D t ω)
    {Dinf : Ω → ℝ} (hDlim : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => D t ω) atTop (𝓝 (Dinf ω)))
    (hDint : ∫ ω, Dinf ω ∂P = 1)
    (hQ : Q = P.withDensity (fun ω => ENNReal.ofReal (Dinf ω)))
    {ξ η : Ω → Measure (ℝ≥0 × K)} (hint : IsLocallyIntegrableMeasure 𝓕 P ξ)
    (hcomp : IsCompensatorMeasure 𝓕 P ξ η) :
    IsCompensatorMeasure 𝓕 Q ξ η := by
  classical
  let C' : ℝ := max C 1
  have hC'0 : 0 ≤ C' := le_trans zero_le_one (le_max_right C 1)
  have hDinf_meas : AEMeasurable Dinf P := by
    have hlim_nat : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => D (n : ℝ≥0) ω) atTop (𝓝 (Dinf ω)) := by
      filter_upwards [hDlim] with ω hlim
      exact hlim.comp tendsto_natCast_atTop_atTop
    exact (aemeasurable_of_tendsto_metrizable_ae'
      (fun n => ((hD.stronglyAdapted n).mono (𝓕.le n)).measurable.aemeasurable) hlim_nat)
  have hDinf_ge_c : ∀ᵐ ω ∂P, c ≤ Dinf ω := by
    filter_upwards [hDlower, hDlim] with ω hlow hlim
    exact ge_of_tendsto hlim (eventually_atTop.2 ⟨0, fun t _ => hlow t⟩)
  have hDinf_nn : ∀ᵐ ω ∂P, 0 ≤ Dinf ω := by
    filter_upwards [hDinf_ge_c] with ω hω
    linarith [hc]
  have hDinf_leC : ∀ᵐ ω ∂P, Dinf ω ≤ C' := by
    filter_upwards [hDupper, hDlim] with ω hup hlim
    exact (le_of_tendsto hlim (eventually_atTop.2 ⟨0, fun t _ => hup t⟩)).trans (le_max_left C 1)
  have hDinf_int : Integrable Dinf P := by
    refine Integrable.of_bound hDinf_meas.aestronglyMeasurable C' ?_
    filter_upwards [hDinf_nn, hDinf_leC] with ω h0 hle
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hle
  -- predictable continuous version of D
  let N : Set Ω :=
    {ω | ¬ Continuous (fun t => D t ω)} ∪
    {ω | ¬ (∀ t, c ≤ D t ω)} ∪
    {ω | ¬ (∀ t, D t ω ≤ C)} ∪
    {ω | ¬ Tendsto (fun t => D t ω) atTop (𝓝 (Dinf ω))}
  have hNnull : P N = 0 := by
    dsimp [N]
    exact measure_union_null (measure_union_null (measure_union_null
      (ae_iff.mp hDcont) (ae_iff.mp hDlower)) (ae_iff.mp hDupper)) (ae_iff.mp hDlim)
  have hN0 : MeasurableSet[𝓕 0] N := h𝓕.measurableSet_of_null 0 N hNnull
  have hNae : ∀ᵐ ω ∂P, ω ∉ N := by
    rw [ae_iff]; simpa using hNnull
  have hgood_of_not (ω : Ω) (hω : ω ∉ N) :
      Continuous (fun t => D t ω) ∧ (∀ t, c ≤ D t ω) ∧ (∀ t, D t ω ≤ C) ∧
        Tendsto (fun t => D t ω) atTop (𝓝 (Dinf ω)) := by
    have h := hω
    simp only [N, Set.mem_union, not_or, Set.mem_ofPred_eq, not_not] at h
    tauto
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else D t ω
  let Yinf : Ω → ℝ := fun ω => if ω ∈ N then 0 else Dinf ω
  have hYcont_all : ∀ ω, Continuous fun t => Y t ω := by
    intro ω
    by_cases hω : ω ∈ N
    · have hconst : (fun t : ℝ≥0 => Y t ω) = fun _ => (0 : ℝ) := by
        funext t; simp [Y, hω]
      rw [hconst]; exact continuous_const
    · have hgood := hgood_of_not ω hω
      have hEq : (fun t : ℝ≥0 => Y t ω) = fun t => D t ω := by
        funext t; simp [Y, hω]
      rw [hEq]; exact hgood.1
  have hYbd_all : ∀ t ω, 0 ≤ Y t ω ∧ Y t ω ≤ C' := by
    intro t ω
    by_cases hω : ω ∈ N
    · simp [Y, hω, hC'0]
    · have hgood := hgood_of_not ω hω
      simp only [Y, hω, ite_false]
      exact ⟨le_of_lt (lt_of_lt_of_le hc (hgood.2.1 t)),
        (hgood.2.2.1 t).trans (le_max_left C 1)⟩
  have hYlim_all : ∀ ω, Tendsto (fun t : ℝ≥0 => Y t ω) atTop (𝓝 (Yinf ω)) := by
    intro ω
    by_cases hω : ω ∈ N
    · have hEq : (fun t : ℝ≥0 => Y t ω) = fun _ => (0 : ℝ) := by
        funext t; simp [Y, hω]
      rw [hEq]; simp [Yinf, hω]
    · have hgood := hgood_of_not ω hω
      simpa [Y, Yinf, hω] using hgood.2.2.2
  have hYad : StronglyAdapted 𝓕 Y := by
    intro t
    have hNt : MeasurableSet[𝓕 t] N := 𝓕.mono zero_le N hN0
    change StronglyMeasurable[𝓕 t] fun ω => if ω ∈ N then (0 : ℝ) else D t ω
    exact StronglyMeasurable.ite hNt stronglyMeasurable_const (hD.stronglyAdapted t)
  have hY : Martingale Y 𝓕 P :=
    hD.congr hYad (fun t => by
      filter_upwards [hNae] with ω hω
      simp [Y, hω])
  have hYpred : IsStronglyPredictable 𝓕 Y :=
    isStronglyPredictable_of_isLeftContinuous hYad (fun ω => (hYcont_all ω).isLeftContinuous)
  have hYinf_eq_Dinf : ∀ᵐ ω ∂P, Yinf ω = Dinf ω := by
    filter_upwards [hNae] with ω hω
    simp [Yinf, hω]
  have hQY : Q = P.withDensity (fun ω => ENNReal.ofReal (Yinf ω)) := by
    rw [hQ]
    refine withDensity_congr_ae ?_
    filter_upwards [hYinf_eq_Dinf] with ω hω
    rw [hω]
  have hYcont_ae : ∀ᵐ ω ∂P, Continuous fun t => Y t ω := Eventually.of_forall hYcont_all
  have hYlim_ae : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => Y t ω) atTop (𝓝 (Yinf ω)) :=
    Eventually.of_forall hYlim_all
  have hQprob : IsProbabilityMeasure Q := by
    refine ⟨?_⟩
    rw [hQ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hDinf_int hDinf_nn, hDint]
    simp
  have hPnull_iff_Qnull : ∀ A : Set Ω, Q A = 0 ↔ P A = 0 := by
    intro A
    constructor
    · intro hQA
      rw [hQ, withDensity_apply' _ A] at hQA
      have hge : ∀ᵐ ω ∂P, ω ∈ A → ENNReal.ofReal c ≤ ENNReal.ofReal (Dinf ω) := by
        filter_upwards [hDinf_ge_c] with ω hω _
        exact ENNReal.ofReal_le_ofReal hω
      have hle : ENNReal.ofReal c * P A ≤ ∫⁻ ω in A, ENNReal.ofReal (Dinf ω) ∂P := by
        rw [← setLIntegral_const A (ENNReal.ofReal c) (μ := P)]
        exact setLIntegral_mono_ae hDinf_meas.ennreal_ofReal.restrict hge
      rw [hQA] at hle
      have hmul0 : ENNReal.ofReal c * P A = 0 := le_antisymm hle zero_le
      have hcpos : ENNReal.ofReal c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hc)
      exact (mul_eq_zero.mp hmul0).resolve_left hcpos
    · intro hPA
      rw [hQ]
      exact withDensity_absolutelyContinuous P _ hPA
  have h𝓕Q : 𝓕.IsCompleteFor Q :=
    { isComplete := ⟨fun A hA => h𝓕.isComplete.out' A ((hPnull_iff_Qnull A).mp hA)⟩,
      measurableSet_of_null := fun t A hA =>
        h𝓕.measurableSet_of_null t A ((hPnull_iff_Qnull A).mp hA) }
  have hadapted : IsAdaptedMeasure 𝓕 ξ :=
    isAdaptedMeasure_of_isCompensatorMeasure hcomp
  refine ⟨hcomp.source, hcomp.isMarkedRandomMeasure, ?_⟩
  intro B hB hb
  let X := markProcess ξ B
  let A := markProcess η B
  have hcompB := hcomp.isCompensator B hB hb
  have hX : IsIncreasingProcess 𝓕 X :=
    Kallenberg.isIncreasingProcess_markProcess hcomp.source hadapted hB hb
  have hXintP : HasLocallyIntegrableLimit 𝓕 P X := hint B hB hb
  have hA := hcompB.isIncreasingProcess
  have hAintP := hcompB.hasLocallyIntegrableLimit
  have hXintQ : HasLocallyIntegrableLimit 𝓕 Q X :=
    hasLocallyIntegrableLimit_of_density_le hQ hDinf_meas hDinf_leC hXintP
  have hAintQ : HasLocallyIntegrableLimit 𝓕 Q A :=
    hasLocallyIntegrableLimit_of_density_le hQ hDinf_meas hDinf_leC hAintP
  have hiff := Kallenberg.isCompensator_iff_lintegral_eq (𝓕 := 𝓕) (P := Q) h𝓕Q
    hX hXintQ hA hAintQ hcompB.isPredictable
  refine hiff.mpr fun V hV => ?_
  have hXintP' := hXintP
  have hAintP' := hAintP
  obtain ⟨σX, hσX, hσXint⟩ := hXintP'
  obtain ⟨σA, hσA, hσAint⟩ := hAintP'
  have hWX : ∫⁻ ω, stieltjesLIntegral V X ω ∂Q =
      ∫⁻ ω, stieltjesLIntegral (fun s ω => ENNReal.ofReal (Y s ω) * V s ω) X ω ∂P :=
    lintegral_stieltjesLIntegral_eq_of_density hY hYpred hYcont_ae hC'0 hYbd_all hYlim_ae hQY
      hX hσX hσXint hV
  have hWA : ∫⁻ ω, stieltjesLIntegral V A ω ∂Q =
      ∫⁻ ω, stieltjesLIntegral (fun s ω => ENNReal.ofReal (Y s ω) * V s ω) A ω ∂P :=
    lintegral_stieltjesLIntegral_eq_of_density hY hYpred hYcont_ae hC'0 hYbd_all hYlim_ae hQY
      hA hσA hσAint hV
  have hWpred : Measurable[𝓕.predictable]
      (Function.uncurry fun s ω => ENNReal.ofReal (Y s ω) * V s ω) :=
    hYpred.measurable.ennreal_ofReal.mul hV
  have hP_eq : ∫⁻ ω, stieltjesLIntegral (fun s ω => ENNReal.ofReal (Y s ω) * V s ω) X ω ∂P =
      ∫⁻ ω, stieltjesLIntegral (fun s ω => ENNReal.ofReal (Y s ω) * V s ω) A ω ∂P :=
    (Kallenberg.isCompensator_iff_lintegral_eq (𝓕 := 𝓕) (P := P) h𝓕
      hX hXintP hA hAintP hcompB.isPredictable).mp hcompB _ hWpred
  exact hWX.trans (hP_eq.trans hWA.symm)

/-- [kallenberg2021], the change of measure with a bounded continuous density preserves compensators
of marked random measures: if `ξ` is an adapted locally integrable random measure on `(0, ∞) × K`,
`Q = D_∞ · P` for a bounded continuous positive martingale `D`, and `η` is a compensator of `ξ` for
`P`, then `η` is also a compensator of `ξ` for `Q`. -/
theorem isCompensatorMeasure_withDensity_of_continuous
    {Ω K : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] [MeasurableSpace K] [Bornology K] [LocalizedSpace K]
    (h𝓕 : 𝓕.IsCompleteFor P) {D : ℝ≥0 → Ω → ℝ} (hD : Martingale D 𝓕 P)
    {c C : ℝ} (hc : 0 < c) (hDlower : ∀ᵐ ω ∂P, ∀ t, c ≤ D t ω)
    (hDupper : ∀ᵐ ω ∂P, ∀ t, D t ω ≤ C)
    (hDcont : ∀ᵐ ω ∂P, Continuous fun t ↦ D t ω)
    {Dinf : Ω → ℝ} (hDlim : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 => D t ω) atTop (𝓝 (Dinf ω)))
    (hDint : ∫ ω, Dinf ω ∂P = 1)
    (hQ : Q = P.withDensity (fun ω => ENNReal.ofReal (Dinf ω)))
    {ξ η : Ω → Measure (ℝ≥0 × K)} (hint : IsLocallyIntegrableMeasure 𝓕 P ξ)
    (hcomp : IsCompensatorMeasure 𝓕 P ξ η) :
    IsCompensatorMeasure 𝓕 Q ξ η :=
  isCompensatorMeasure_withDensity_aux h𝓕 hD hc hDlower hDupper hDcont hDlim hDint hQ hint hcomp

end Compensator

end Kallenberg.Internal.BrownianCalculus
