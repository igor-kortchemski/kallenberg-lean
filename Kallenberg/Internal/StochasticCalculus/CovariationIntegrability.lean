/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.CovariationCauchySchwarz
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Auxiliary results

Integrability for the covariation; regularity and adaptedness of Stieltjes integrals.

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.MartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] pathIntegral_zero_time

/-! ### Integrability of the covariation for an integrand of `L(M)` -/

section CovariationIntegrand

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], proof of Theorem 18.11: the Stieltjes integral `V · [M, N]` exists. Almost
surely, for every `t`, `∫_0^t |V| |d[M, N]| < ∞`, so the Stieltjes integrals in the definition have
no arbitrary value. -/
theorem isVariationIntegrand_covariation (h𝓕 : 𝓕.IsCompleteFor P) {M N V C : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hV : IsMartingaleIntegrand 𝓕 P M V) (hC : IsCovariation 𝓕 P M N C) : IsVariationIntegrand 𝓕 P C V := by
  refine ⟨hV.isStronglyProgressive, ?_⟩
  have hQ : IsCovariation 𝓕 P M M (covariation 𝓕 P M M) := (isCovariation_covariation h𝓕 hM hM).1
  have hR : IsCovariation 𝓕 P N N (covariation 𝓕 P N N) := (isCovariation_covariation h𝓕 hN hN).1
  have hVmeas : Measurable (Function.uncurry V) := IsStronglyProgressive.measurable_uncurry hV.isStronglyProgressive
  have hRmono : ∀ᵐ ω ∂P, Monotone fun t ↦ covariation 𝓕 P N N t ω :=
    (isCovariation_self_monotone h𝓕 hN).1 _ hR
  filter_upwards [ae_forall_lintegral_enorm_mul_le h𝓕 hM hN hC hQ hR, hV.lt_top, hR.continuous,
    hRmono, hR.zero] with ω hcauchy hVlt hRcont hRmonoω hRzero
  intro t
  have hVsec : Measurable fun s : ℝ≥0 ↦ V s ω :=
    hVmeas.comp (measurable_id.prodMk measurable_const)
  have h := hcauchy (fun s ↦ V s ω) (fun _ ↦ (1 : ℝ)) hVsec measurable_const t
  have hLHS : ∫⁻ s in Set.Ioc 0 t, ‖V s ω * (1 : ℝ)‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω) =
      ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω) := by
    simp
  have hRint : ∫⁻ s in Set.Ioc 0 t, ‖(1 : ℝ)‖ₑ ^ 2 ∂pathMeasure (fun s ↦ covariation 𝓕 P N N s ω) =
      ENNReal.ofReal (covariation 𝓕 P N N t ω) := by
    simp only [enorm_one, one_pow]
    rw [setLIntegral_one, (Kallenberg.Internal.Compensator.pathMeasure_spec hRmonoω hRcont.isRightContinuous).1 0 t,
      hRzero, sub_zero]
  rw [hLHS, hRint] at h
  refine lt_of_le_of_lt h ?_
  have hlt1 : (∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2 ∂pathMeasure fun s ↦ covariation 𝓕 P M M s ω) < ∞ := by
    simpa [increasingIntegral] using hVlt t
  have hlt2 : ENNReal.ofReal (covariation 𝓕 P N N t ω) < ∞ := ENNReal.ofReal_lt_top
  have hprod : (∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2 ∂pathMeasure fun s ↦ covariation 𝓕 P M M s ω) *
      ENNReal.ofReal (covariation 𝓕 P N N t ω) < ∞ :=
    ENNReal.mul_lt_top hlt1 hlt2
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (ne_of_lt hprod)

end CovariationIntegrand

/-! ### Adaptedness of path integrals -/

section KernelIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω}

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

end KernelIntegral

section PathKernel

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

end PathKernel

section AdaptedIncreasingIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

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

end AdaptedIncreasingIntegral

section ContinuityIncreasingIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The section at `ω` of a strongly progressive nonnegative process is measurable up to any fixed
time `b`, extended by `0` after `b`. -/
private lemma measurable_section_of_stronglyProgressive {V : ℝ≥0 → Ω → ℝ≥0∞}
    (hV : IsStronglyProgressive 𝓕 V) (ω : Ω) (b : ℝ≥0) :
    Measurable fun s : ℝ≥0 ↦ if s ≤ b then V s ω else 0 := by
  have h := measurable_progressive_restrict_Iic hV b
  have hm : Measurable[(inferInstance : MeasurableSpace ℝ≥0),
      (𝓕 b).prod (inferInstance : MeasurableSpace ℝ≥0)] fun s : ℝ≥0 ↦ (ω, s) :=
    measurable_const.prodMk measurable_id
  exact h.comp hm

/-- For a continuous nondecreasing path `A` and a measurable nonnegative function `V`, finite on
every `(0, t]`, the increasing integral `t ↦ ∫⁻ s in (0, t], V_s dA_s` is continuous at `t`. -/
private lemma continuousAt_increasingIntegral {A : ℝ≥0 → ℝ} {V : ℝ≥0 → ℝ≥0∞} {t : ℝ≥0}
    (hAm : Monotone A) (hAc : Continuous A)
    (hVmeas : Measurable fun s : ℝ≥0 ↦ if s ≤ t + 1 then V s else 0)
    (hfin : ∀ s, ∫⁻ r in Set.Ioc 0 s, V r ∂pathMeasure A < ∞) :
    ContinuousAt (fun s ↦ ∫⁻ r in Set.Ioc 0 s, V r ∂pathMeasure A) t := by
  classical
  let μ := pathMeasure A
  let F : ℝ≥0 → ℝ≥0∞ := fun s ↦ ∫⁻ r in Set.Ioc 0 s, V r ∂μ
  let N : ℝ≥0 := t + 1
  let W : ℝ≥0 → ℝ≥0∞ := fun s ↦ if s ≤ N then V s else 0
  let ν : Measure ℝ≥0 := μ.withDensity W
  have hμatom : ∀ s : ℝ≥0, μ {s} = 0 :=
    (continuous_iff_pathMeasure_singleton hAm hAc.isRightContinuous).1 hAc
  have hν_eq : ∀ s : ℝ≥0, s ≤ N → ν (Set.Ioc 0 s) = F s := by
    intro s hs
    rw [withDensity_apply _ measurableSet_Ioc]
    change ∫⁻ r in Set.Ioc 0 s, W r ∂μ = ∫⁻ r in Set.Ioc 0 s, V r ∂μ
    refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have hrN : r ≤ N := (Set.mem_Ioc.mp hr).2.trans hs
    simp only [W, hrN, ite_true]
  have hνt : ν {t} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton t)]
    exact setLIntegral_measure_zero {t} W (hμatom t)
  have hFmono : Monotone F := by
    intro s t' hst
    exact lintegral_mono_set (Set.Ioc_subset_Ioc_right hst)
  have hFt : F t = ν (Set.Ioc 0 t) := (hν_eq t (by dsimp [N]; exact le_add_of_nonneg_right zero_le)).symm
  have hright : Tendsto F (𝓝[>] t) (𝓝 (F t)) := by
    have hbi := tendsto_measure_biInter_gt (μ := ν) (s := fun r : ℝ≥0 ↦ Set.Ioc 0 r) (a := t)
      (fun r _ => measurableSet_Ioc.nullMeasurableSet)
      (fun i j _ hij => Set.Ioc_subset_Ioc_right hij)
      ⟨N, lt_add_one t, by
        rw [hν_eq N le_rfl]
        exact ne_of_lt (hfin N)⟩
    have hinter : (⋂ r > t, Set.Ioc (0 : ℝ≥0) r) = Set.Ioc 0 t := by
      ext x
      simp only [Set.mem_iInter, Set.mem_Ioc]
      exact ⟨fun hx => ⟨(hx N (lt_add_one t)).1,
          le_of_forall_gt_imp_ge_of_dense fun r hr => (hx r hr).2⟩,
        fun ⟨h0, hle⟩ r hr => ⟨h0, hle.trans hr.le⟩⟩
    have hrightν : Tendsto (fun r => ν (Set.Ioc 0 r)) (𝓝[>] t) (𝓝 (ν (Set.Ioc 0 t))) := by
      simpa only [Function.comp_def, hinter] using hbi
    have hev : F =ᶠ[𝓝[>] t] fun r => ν (Set.Ioc 0 r) := by
      have hNmem : Set.Iic N ∈ 𝓝 t :=
        Filter.mem_of_superset (Iio_mem_nhds (lt_add_one t)) (fun x hx => le_of_lt hx)
      filter_upwards [mem_nhdsWithin_of_mem_nhds hNmem] with r hr
      exact (hν_eq r hr).symm
    have h := hrightν.congr' (f₁ := fun r => ν (Set.Ioc 0 r)) (f₂ := F) hev.symm
    simpa only [hFt] using h
  have hleft : Tendsto F (𝓝[<] t) (𝓝 (F t)) := by
    by_cases ht0 : t = 0
    · subst ht0
      have hempty : Set.Iio (0 : ℝ≥0) = ∅ := by
        ext x
        simp only [Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
        exact not_lt.mpr (zero_le : (0 : ℝ≥0) ≤ x)
      rw [nhdsWithin, hempty, principal_empty, inf_bot_eq]
      exact tendsto_bot
    · have htpos : (0 : ℝ≥0) < t := pos_iff_ne_zero.mpr ht0
      let S : Set ℚ≥0 := {q : ℚ≥0 | (q : ℝ≥0) < t}
      have hbiUnion : Set.Ioo (0 : ℝ≥0) t = ⋃ q ∈ S, Set.Ioc 0 (q : ℝ≥0) := by
        ext x
        simp only [Set.mem_Ioo, Set.mem_iUnion]
        constructor
        · rintro ⟨hx0, hxt⟩
          obtain ⟨q, hxq, hqt⟩ := exists_rat_btwn (show (x : ℝ) < (t : ℝ) from by exact_mod_cast hxt)
          have hqpos : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (NNReal.coe_nonneg x) hxq
          have hqnonneg : (0 : ℚ) ≤ q := by exact_mod_cast hqpos.le
          let q' : ℚ≥0 := ⟨q, hqnonneg⟩
          refine ⟨q', ?_, ?_⟩
          · change (q' : ℝ≥0) < t
            exact_mod_cast hqt
          · rw [Set.mem_Ioc]
            exact ⟨hx0, by exact_mod_cast hxq.le⟩
        · rintro ⟨q, hqt, hx⟩
          exact ⟨(Set.mem_Ioc.mp hx).1, (Set.mem_Ioc.mp hx).2.trans_lt hqt⟩
      have hcount : S.Countable := Set.to_countable _
      have hcoe_max : ∀ q1 q2 : ℚ≥0,
          ((max q1 q2 : ℚ≥0) : ℝ≥0) = max (q1 : ℝ≥0) (q2 : ℝ≥0) := by
        intro q1 q2
        rcases le_total q1 q2 with h | h
        · rw [max_eq_right h, max_eq_right (by exact_mod_cast h)]
        · rw [max_eq_left h, max_eq_left (by exact_mod_cast h)]
      have hdir : DirectedOn (fun q1 q2 : ℚ≥0 =>
          Set.Ioc (0 : ℝ≥0) (q1 : ℝ≥0) ⊆ Set.Ioc (0 : ℝ≥0) (q2 : ℝ≥0)) S := by
        intro q1 hq1 q2 hq2
        refine ⟨max q1 q2, ?_, ?_, ?_⟩
        · change ((max q1 q2 : ℚ≥0) : ℝ≥0) < t
          rw [hcoe_max q1 q2]
          exact max_lt hq1 hq2
        · intro x hx
          rw [Set.mem_Ioc] at hx ⊢
          rw [hcoe_max q1 q2]
          exact ⟨hx.1, hx.2.trans (le_max_left _ _)⟩
        · intro x hx
          rw [Set.mem_Ioc] at hx ⊢
          rw [hcoe_max q1 q2]
          exact ⟨hx.1, hx.2.trans (le_max_right _ _)⟩
      have hνIoo : ν (Set.Ioo 0 t) =
          ⨆ q : S, ν (Set.Ioc 0 (q.1 : ℝ≥0)) := by
        rw [hbiUnion]
        have h := measure_biUnion_eq_iSup (μ := ν) (s := fun q : ℚ≥0 => Set.Ioc (0 : ℝ≥0) (q : ℝ≥0))
          hcount hdir
        simpa only [iSup_subtype] using h
      have hIoo_eq : ν (Set.Ioo (0 : ℝ≥0) t) = ν (Set.Ioc 0 t) := by
        have hdisj : Disjoint (Set.Ioo (0 : ℝ≥0) t) {t} := by
          rw [Set.disjoint_left]
          intro x hx hxt
          exact hx.2.ne hxt
        have hunion : Set.Ioo (0 : ℝ≥0) t ∪ {t} = Set.Ioc 0 t := by
          ext x
          simp only [Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_Ioc]
          constructor
          · rintro (⟨h0, ht⟩ | rfl)
            · exact ⟨h0, ht.le⟩
            · exact ⟨htpos, le_rfl⟩
          · rintro ⟨h0, hle⟩
            rcases hle.lt_or_eq with hlt | heq
            · exact Or.inl ⟨h0, hlt⟩
            · exact Or.inr heq
        calc
          ν (Set.Ioo (0 : ℝ≥0) t) = ν (Set.Ioo (0 : ℝ≥0) t) + ν {t} := by rw [hνt, add_zero]
          _ = ν (Set.Ioo (0 : ℝ≥0) t ∪ {t}) := (measure_union hdisj (measurableSet_singleton t)).symm
          _ = ν (Set.Ioc 0 t) := by rw [hunion]
      have hFt_sup : F t = ⨆ q : S, F (q.1 : ℝ≥0) := by
        rw [hFt, ← hIoo_eq, hνIoo]
        refine iSup_congr fun q => ?_
        exact hν_eq (q.1 : ℝ≥0) (le_trans (le_of_lt q.2) (by dsimp [N]; exact le_add_of_nonneg_right zero_le))
      refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
      · rw [hFt_sup] at hb
        obtain ⟨q, hq⟩ := lt_iSup_iff.1 hb
        filter_upwards [Ioo_mem_nhdsLT q.2] with s hs
        exact hq.trans_le (hFmono hs.1.le)
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact (hFmono hs.le).trans_lt hb
  exact continuousAt_iff_continuous_left'_right'.2 ⟨hleft, hright⟩

end ContinuityIncreasingIntegral

section PublicIncreasingIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- [kallenberg2021], proof of Theorem 18.11: the increasing integral of a nonnegative strongly
progressive process against an adapted process whose paths are almost surely nondecreasing and
continuous is adapted; it is almost surely continuous in its upper time bound wherever it is finite.
-/
theorem adapted_increasingIntegral_and_continuous_of_lt_top (h𝓕 : 𝓕.IsCompleteFor P) {A : ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → ℝ≥0∞}
    (hA : Adapted 𝓕 A) (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ A t ω)
    (hAc : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω) (hV : IsStronglyProgressive 𝓕 V) :
    Adapted 𝓕 (fun t ω ↦ increasingIntegral V A t ω) ∧
      ∀ᵐ ω ∂P, (∀ t, increasingIntegral V A t ω < ∞) →
        Continuous fun t ↦ increasingIntegral V A t ω := by
  obtain ⟨A', hA'strong, hA'reg, hA'ind⟩ :=
    exists_continuous_indistinguishable_of_ae (p := fun x : ℝ≥0 → ℝ ↦ Monotone x)
      h𝓕 hA.stronglyAdapted hAc monotone_const hmono
  have hA'adapt : Adapted 𝓕 A' := fun t ↦ (hA'strong t).measurable
  have hmono' : ∀ ω, Monotone fun t ↦ A' t ω := fun ω ↦ (hA'reg ω).2
  have hcont' : ∀ ω, Continuous fun t ↦ A' t ω := fun ω ↦ (hA'reg ω).1
  have hrc' : ∀ ω, IsRightContinuous fun t ↦ A' t ω := fun ω ↦ (hcont' ω).isRightContinuous
  have hAd' : Adapted 𝓕 fun t ω ↦ increasingIntegral V A' t ω :=
    adapted_increasingIntegral_of_forall hA'adapt hmono' hrc' hV
  have hAd : Adapted 𝓕 fun t ω ↦ increasingIntegral V A t ω := by
    intro t
    have h_ae : (fun ω ↦ increasingIntegral V A t ω) =ᵐ[P]
        (fun ω ↦ increasingIntegral V A' t ω) := by
      filter_upwards [hA'ind] with ω hω
      simp only [increasingIntegral]
      rw [show (fun s ↦ A s ω) = fun s ↦ A' s ω from funext hω]
    have hstrong : StronglyMeasurable[𝓕 t] (fun ω ↦ increasingIntegral V A t ω) :=
      stronglyMeasurable_of_ae_eq h𝓕 ((hAd' t).stronglyMeasurable) h_ae.symm
    exact hstrong.measurable
  refine ⟨hAd, ?_⟩
  filter_upwards [hA'ind] with ω hω
  intro hfin
  have hfin' : ∀ t, increasingIntegral V A' t ω < ∞ := by
    intro t
    rw [show increasingIntegral V A' t ω = increasingIntegral V A t ω from by
      simp only [increasingIntegral]
      rw [show (fun s ↦ A' s ω) = fun s ↦ A s ω from funext (fun s => (hω s).symm)]]
    exact hfin t
  have hcont : ∀ t : ℝ≥0, ContinuousAt (fun s ↦ increasingIntegral V A' s ω) t := by
    intro t
    refine continuousAt_increasingIntegral (A := fun s ↦ A' s ω) (V := fun s ↦ V s ω)
      (t := t) (hmono' ω) (hcont' ω) ?_ ?_
    · exact measurable_section_of_stronglyProgressive hV ω (t + 1)
    · intro s
      exact hfin' s
  have hcontAll : Continuous fun s ↦ increasingIntegral V A' s ω :=
    continuous_iff_continuousAt.2 hcont
  refine hcontAll.congr fun s => ?_
  simp only [increasingIntegral]
  rw [show (fun r ↦ A' r ω) = fun r ↦ A r ω from funext (fun r => (hω r).symm)]

end PublicIncreasingIntegral

section FiniteVariationIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- If `x` has locally bounded variation, the path `( |x|_t + (x_t - x_0) ) / 2` is nondecreasing.
-/
private lemma monotone_posPart_of_locallyBoundedVariation {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) :
    Monotone fun r ↦ (pathVariation x r + (x r - x 0)) / 2 := by
  intro s t hst
  have h1 : |x t - x s| ≤ pathVariation x t - pathVariation x s := abs_sub_le_pathVariation_sub hx hst
  have h2 : -(x t - x s) ≤ |x t - x s| := neg_le_abs _
  have h3 : pathVariation x s ≤ pathVariation x t := monotone_pathVariation hx hst
  have h4 : 0 ≤ pathVariation x t - pathVariation x s + (x t - x s) := by
    have := h2.trans h1
    linarith
  linarith

/-- If `x` has locally bounded variation, the path `( |x|_t - (x_t - x_0) ) / 2` is nondecreasing.
-/
private lemma monotone_negPart_of_locallyBoundedVariation {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) :
    Monotone fun r ↦ (pathVariation x r - (x r - x 0)) / 2 := by
  intro s t hst
  have h1 : |x t - x s| ≤ pathVariation x t - pathVariation x s := abs_sub_le_pathVariation_sub hx hst
  have h2 : x t - x s ≤ |x t - x s| := le_abs_self _
  have h3 : pathVariation x s ≤ pathVariation x t := monotone_pathVariation hx hst
  have h4 : 0 ≤ pathVariation x t - pathVariation x s - (x t - x s) := by
    have := h2.trans h1
    linarith
  linarith

/-- If `x` has locally bounded variation and continuous paths, its positive variation part is
continuous. -/
private lemma continuous_posPart_of_locallyBoundedVariation {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hc : Continuous x) :
    Continuous fun r ↦ (pathVariation x r + (x r - x 0)) / 2 :=
  ((continuous_pathVariation hx hc).add (hc.sub continuous_const)).div_const 2

/-- If `x` has locally bounded variation and continuous paths, its negative variation part is
continuous. -/
private lemma continuous_negPart_of_locallyBoundedVariation {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hc : Continuous x) :
    Continuous fun r ↦ (pathVariation x r - (x r - x 0)) / 2 :=
  ((continuous_pathVariation hx hc).sub (hc.sub continuous_const)).div_const 2

/-- The positive variation part of an adapted right-continuous process is adapted. -/
private lemma adapted_posPart {A : ℝ≥0 → Ω → ℝ} (hA : Adapted 𝓕 A)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ A t ω) :
    Adapted 𝓕 fun t ω ↦ (pathVariation (fun s ↦ A s ω) t + (A t ω - A 0 ω)) / 2 := by
  have hvar : Adapted 𝓕 fun t ω ↦ pathVariation (fun s ↦ A s ω) t :=
    adapted_pathVariation hA hrc
  have hA0 : Adapted 𝓕 fun _ ω ↦ A 0 ω :=
    fun t ↦ (hA 0).mono (𝓕.mono zero_le) le_rfl
  exact (hvar.add (hA.sub hA0)).div (adapted_const 𝓕 (2 : ℝ))

/-- The negative variation part of an adapted right-continuous process is adapted. -/
private lemma adapted_negPart {A : ℝ≥0 → Ω → ℝ} (hA : Adapted 𝓕 A)
    (hrc : ∀ ω, IsRightContinuous fun t ↦ A t ω) :
    Adapted 𝓕 fun t ω ↦ (pathVariation (fun s ↦ A s ω) t - (A t ω - A 0 ω)) / 2 := by
  have hvar : Adapted 𝓕 fun t ω ↦ pathVariation (fun s ↦ A s ω) t :=
    adapted_pathVariation hA hrc
  have hA0 : Adapted 𝓕 fun _ ω ↦ A 0 ω :=
    fun t ↦ (hA 0).mono (𝓕.mono zero_le) le_rfl
  exact (hvar.sub (hA.sub hA0)).div (adapted_const 𝓕 (2 : ℝ))

/-- If `V` is integrable for the total variation measure of `x` on `(0, t]`, it is integrable for
the measures of the positive and negative variation parts of `x`. -/
private lemma integrableOn_pathMeasure_posPart_of_lintegral {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    {V : ℝ≥0 → ℝ} (hVmeas : Measurable V) {t : ℝ≥0}
    (hfin : ∫⁻ s in Set.Ioc 0 t, ‖V s‖ₑ ∂pathVariationMeasure x < ∞) :
    IntegrableOn V (Set.Ioc 0 t) (pathMeasure fun r ↦ (pathVariation x r + (x r - x 0)) / 2) ∧
      IntegrableOn V (Set.Ioc 0 t) (pathMeasure fun r ↦ (pathVariation x r - (x r - x 0)) / 2) := by
  have hsum := pathMeasure_posPart_add_negPart hx hrc
  have hp_le : pathMeasure (fun r ↦ (pathVariation x r + (x r - x 0)) / 2) ≤ pathVariationMeasure x := by
    rw [← hsum]
    exact Measure.le_add_right le_rfl
  have hq_le : pathMeasure (fun r ↦ (pathVariation x r - (x r - x 0)) / 2) ≤ pathVariationMeasure x := by
    rw [← hsum]
    exact Measure.le_add_left le_rfl
  have hfin_p : ∫⁻ s in Set.Ioc 0 t, ‖V s‖ₑ
      ∂pathMeasure (fun r ↦ (pathVariation x r + (x r - x 0)) / 2) < ∞ :=
    lt_of_le_of_lt (lintegral_mono' (Measure.restrict_mono_measure hp_le (Set.Ioc 0 t)) le_rfl) hfin
  have hfin_q : ∫⁻ s in Set.Ioc 0 t, ‖V s‖ₑ
      ∂pathMeasure (fun r ↦ (pathVariation x r - (x r - x 0)) / 2) < ∞ :=
    lt_of_le_of_lt (lintegral_mono' (Measure.restrict_mono_measure hq_le (Set.Ioc 0 t)) le_rfl) hfin
  exact ⟨integrableOn_of_lintegral_lt_top hVmeas hfin_p,
    integrableOn_of_lintegral_lt_top hVmeas hfin_q⟩

end FiniteVariationIntegral

section FiniteVariationAdapted

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- For an adapted process `A` with continuous paths of locally bounded variation and `V ∈ L(A)`,
the Stieltjes integral `V · A` is adapted, almost surely continuous, `0` at `0` and of locally
finite variation. -/
private lemma adapted_finiteVariationIntegral_of_forall (h𝓕 : 𝓕.IsCompleteFor P)
    {A : ℝ≥0 → Ω → ℝ} {V : ℝ≥0 → Ω → ℝ}
    (hA : Adapted 𝓕 A) (hAc : ∀ ω, Continuous fun t ↦ A t ω)
    (hAv : ∀ ω, LocallyBoundedVariationOn (fun t ↦ A t ω) Set.univ)
    (hV : IsVariationIntegrand 𝓕 P A V) :
    Adapted 𝓕 (finiteVariationIntegral V A) ∧
      (∀ᵐ ω ∂P, Continuous fun t ↦ finiteVariationIntegral V A t ω) ∧
      (∀ᵐ ω ∂P, finiteVariationIntegral V A 0 ω = 0) ∧
        HasLocallyFiniteVariation P (finiteVariationIntegral V A) := by
  classical
  let p : ℝ≥0 → Ω → ℝ := fun t ω ↦ (pathVariation (fun s ↦ A s ω) t + (A t ω - A 0 ω)) / 2
  let q : ℝ≥0 → Ω → ℝ := fun t ω ↦ (pathVariation (fun s ↦ A s ω) t - (A t ω - A 0 ω)) / 2
  have hp_mono : ∀ ω, Monotone fun t ↦ p t ω := fun ω =>
    monotone_posPart_of_locallyBoundedVariation (hAv ω)
  have hq_mono : ∀ ω, Monotone fun t ↦ q t ω := fun ω =>
    monotone_negPart_of_locallyBoundedVariation (hAv ω)
  have hp_cont : ∀ ω, Continuous fun t ↦ p t ω := fun ω =>
    continuous_posPart_of_locallyBoundedVariation (hAv ω) (hAc ω)
  have hq_cont : ∀ ω, Continuous fun t ↦ q t ω := fun ω =>
    continuous_negPart_of_locallyBoundedVariation (hAv ω) (hAc ω)
  have hp_rc : ∀ ω, IsRightContinuous fun t ↦ p t ω := fun ω => (hp_cont ω).isRightContinuous
  have hq_rc : ∀ ω, IsRightContinuous fun t ↦ q t ω := fun ω => (hq_cont ω).isRightContinuous
  have hp_ad : Adapted 𝓕 p := adapted_posPart hA (fun ω => (hAc ω).isRightContinuous)
  have hq_ad : Adapted 𝓕 q := adapted_negPart hA (fun ω => (hAc ω).isRightContinuous)
  have hVpos : IsStronglyProgressive 𝓕 (fun s ω ↦ ENNReal.ofReal (V s ω)) := fun t =>
    ENNReal.continuous_ofReal.comp_stronglyMeasurable (hV.isStronglyProgressive t)
  have hVneg : IsStronglyProgressive 𝓕 (fun s ω ↦ ENNReal.ofReal (- V s ω)) := fun t =>
    (ENNReal.continuous_ofReal.comp continuous_neg).comp_stronglyMeasurable (hV.isStronglyProgressive t)
  have hVsec_all : ∀ ω, Measurable fun s : ℝ≥0 ↦ V s ω := fun ω =>
    measurable_section_of_isStronglyProgressive hV.isStronglyProgressive ω
  have h_meas_int (B : ℝ≥0 → Ω → ℝ) (hB : Adapted 𝓕 B)
      (hBmono : ∀ ω, Monotone fun t ↦ B t ω) (hBrc : ∀ ω, IsRightContinuous fun t ↦ B t ω)
      (hBle : ∀ ω, pathMeasure (fun r ↦ B r ω) ≤ pathVariationMeasure (fun r ↦ A r ω))
      (t : ℝ≥0) :
      Measurable[𝓕 t] fun ω ↦ ∫ s in Set.Ioc 0 t, V s ω ∂pathMeasure (fun r ↦ B r ω) := by
    let H : Ω → ℝ := fun ω ↦
      (increasingIntegral (fun s ω ↦ ENNReal.ofReal (V s ω)) B t ω).toReal -
        (increasingIntegral (fun s ω ↦ ENNReal.ofReal (-V s ω)) B t ω).toReal
    have hHmeas : Measurable[𝓕 t] H :=
      ((adapted_increasingIntegral_of_forall hB hBmono hBrc hVpos t).ennreal_toReal).sub
        ((adapted_increasingIntegral_of_forall hB hBmono hBrc hVneg t).ennreal_toReal)
    have hHae : H =ᵐ[P] fun ω ↦ ∫ s in Set.Ioc 0 t, V s ω ∂pathMeasure (fun r ↦ B r ω) := by
      filter_upwards [hV.lt_top] with ω hω
      have hfinB : ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathMeasure (fun r ↦ B r ω) < ∞ :=
        lt_of_le_of_lt
          (lintegral_mono' (Measure.restrict_mono_measure (hBle ω) (Set.Ioc 0 t)) le_rfl) (hω t)
      have hint : IntegrableOn (fun s : ℝ≥0 ↦ V s ω) (Set.Ioc 0 t) (pathMeasure (fun r ↦ B r ω)) :=
        integrableOn_of_lintegral_lt_top (hVsec_all ω) hfinB
      have hEq := integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint
      change H ω = ∫ s in Set.Ioc 0 t, V s ω ∂pathMeasure (fun r ↦ B r ω)
      exact hEq.symm
    exact (stronglyMeasurable_of_ae_eq h𝓕 hHmeas.stronglyMeasurable hHae).measurable
  have hp_le : ∀ ω, pathMeasure (fun r ↦ p r ω) ≤ pathVariationMeasure (fun r ↦ A r ω) := by
    intro ω
    have hsum := pathMeasure_posPart_add_negPart (hAv ω) (hAc ω).isRightContinuous
    rw [← hsum]
    exact Measure.le_add_right le_rfl
  have hq_le : ∀ ω, pathMeasure (fun r ↦ q r ω) ≤ pathVariationMeasure (fun r ↦ A r ω) := by
    intro ω
    have hsum := pathMeasure_posPart_add_negPart (hAv ω) (hAc ω).isRightContinuous
    rw [← hsum]
    exact Measure.le_add_left le_rfl
  have hp_meas : ∀ t : ℝ≥0,
      Measurable[𝓕 t] fun ω ↦ ∫ s in Set.Ioc 0 t, V s ω ∂pathMeasure (fun r ↦ p r ω) :=
    fun t => h_meas_int p hp_ad hp_mono hp_rc hp_le t
  have hq_meas : ∀ t : ℝ≥0,
      Measurable[𝓕 t] fun ω ↦ ∫ s in Set.Ioc 0 t, V s ω ∂pathMeasure (fun r ↦ q r ω) :=
    fun t => h_meas_int q hq_ad hq_mono hq_rc hq_le t
  have hAd : Adapted 𝓕 (finiteVariationIntegral V A) := by
    intro t
    let G : Ω → ℝ := fun ω ↦
      (∫ s in Set.Ioc 0 t, V s ω ∂pathMeasure (fun r ↦ p r ω)) -
        ∫ s in Set.Ioc 0 t, V s ω ∂pathMeasure (fun r ↦ q r ω)
    have hGmeas : Measurable[𝓕 t] G := (hp_meas t).sub (hq_meas t)
    have hGae : G =ᵐ[P] fun ω ↦ finiteVariationIntegral V A t ω := by
      filter_upwards [hV.lt_top] with ω hω
      have hint := integrableOn_pathMeasure_posPart_of_lintegral (hAv ω)
        (hAc ω).isRightContinuous (hVsec_all ω) (hω t)
      have hxy : ∀ s : ℝ≥0, A s ω - A 0 ω = p s ω - q s ω := by
        intro s
        simp only [p, q]
        ring
      have hsub := pathIntegral_eq_sub (hAv ω) (hAc ω).isRightContinuous
        (hp_mono ω) (hp_rc ω) (hq_mono ω) (hq_rc ω) hxy (v := fun s ↦ V s ω) (t := t)
        hint.1 hint.2
      simpa [G, finiteVariationIntegral] using hsub.symm
    exact (stronglyMeasurable_of_ae_eq h𝓕 hGmeas.stronglyMeasurable hGae).measurable
  have hcont_ae : ∀ᵐ ω ∂P, Continuous fun t ↦ finiteVariationIntegral V A t ω := by
    filter_upwards [hV.lt_top] with ω hω
    have hInt : ∀ t, IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
        (pathVariationMeasure (fun r ↦ A r ω)) :=
      fun t => integrableOn_of_lintegral_lt_top (hVsec_all ω) (hω t)
    simpa [finiteVariationIntegral] using continuous_pathIntegral (hAv ω) (hAc ω) hInt
  have hzero_ae : ∀ᵐ ω ∂P, finiteVariationIntegral V A 0 ω = 0 := by
    filter_upwards with ω
    simp only [finiteVariationIntegral]
    exact pathIntegral_zero_time (fun s ↦ V s ω) (fun r ↦ A r ω)
  have hvar_ae : HasLocallyFiniteVariation P (finiteVariationIntegral V A) := by
    filter_upwards [hV.lt_top] with ω hω
    have hInt : ∀ t, IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
        (pathVariationMeasure (fun r ↦ A r ω)) :=
      fun t => integrableOn_of_lintegral_lt_top (hVsec_all ω) (hω t) 
    simpa [finiteVariationIntegral] using
      locallyBoundedVariationOn_pathIntegral (hAv ω) (hAc ω).isRightContinuous hInt
  exact ⟨hAd, hcont_ae, hzero_ae, hvar_ae⟩

end FiniteVariationAdapted

section PublicFiniteVariationIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- [kallenberg2021], proof of Theorem 18.11: for an integrand `V` of `L(A)` and an adapted process
`A` whose paths are almost surely continuous and of locally finite variation, the Stieltjes integral
`V · A` is adapted, almost surely continuous, `0` at `0` and of locally finite variation. -/
theorem finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation (h𝓕 : 𝓕.IsCompleteFor P) {A V : ℝ≥0 → Ω → ℝ}
    (hA : Adapted 𝓕 A) (hAc : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω)
    (hAv : HasLocallyFiniteVariation P A) (hV : IsVariationIntegrand 𝓕 P A V) :
    Adapted 𝓕 (finiteVariationIntegral V A) ∧
      (∀ᵐ ω ∂P, Continuous fun t ↦ finiteVariationIntegral V A t ω) ∧
      (∀ᵐ ω ∂P, finiteVariationIntegral V A 0 ω = 0) ∧
        HasLocallyFiniteVariation P (finiteVariationIntegral V A) := by
  have h0 : LocallyBoundedVariationOn (fun _ : ℝ≥0 ↦ (0 : ℝ)) Set.univ :=
    locallyBoundedVariationOn_of_abs_sub_le (x := fun _ : ℝ≥0 ↦ (0 : ℝ)) (g := fun _ : ℝ≥0 ↦ (0 : ℝ))
      (fun s t _ => by simp)
  obtain ⟨A', hA'strong, hA'reg, hA'ind⟩ :=
    exists_continuous_indistinguishable_of_ae (p := fun x : ℝ≥0 → ℝ ↦ LocallyBoundedVariationOn x Set.univ)
      h𝓕 hA.stronglyAdapted hAc h0 hAv
  have hA'adapt : Adapted 𝓕 A' := fun t ↦ (hA'strong t).measurable
  have hV' : IsVariationIntegrand 𝓕 P A' V := by
    refine ⟨hV.isStronglyProgressive, ?_⟩
    filter_upwards [hV.lt_top, (pathMeasure_congr_of_indistinguishable hA'ind).2.1] with ω hω hvar
    intro t
    rw [← hvar]
    exact hω t
  have hcore := adapted_finiteVariationIntegral_of_forall h𝓕 hA'adapt
    (fun ω ↦ (hA'reg ω).1) (fun ω ↦ (hA'reg ω).2) hV'
  obtain ⟨hAd', hcont', hzero', hvar'⟩ := hcore
  have hInd : Indistinguishable P (finiteVariationIntegral V A) (finiteVariationIntegral V A') :=
    (pathMeasure_congr_of_indistinguishable hA'ind).2.2 V
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (stronglyAdapted_of_indistinguishable h𝓕 hAd'.stronglyAdapted hInd.symm).adapted
  · filter_upwards [hcont', hInd] with ω hc hval
    exact hc.congr fun t => (hval t).symm
  · filter_upwards [hzero', hInd] with ω h0ω hval
    rw [hval 0]
    exact h0ω
  · filter_upwards [hvar', hInd] with ω hv hval
    rw [show (fun t ↦ finiteVariationIntegral V A t ω) =
        fun t ↦ finiteVariationIntegral V A' t ω from funext hval]
    exact hv

end PublicFiniteVariationIntegral

section ParamProgressive

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- For a parameter-progressive process `V` and a kernel `κ` from `(Ω, 𝓕 t)` to `ℝ≥0`, the
parameterized integral `(s, ω) ↦ ∫⁻ r in (0, t], ‖V s r ω‖ₑ dκ(ω)` is measurable for `𝓢 ⊗ 𝓕 t`. -/
theorem measurable_param_lintegral {S : Type*} [MeasurableSpace S] {t : ℝ≥0}
    {κ : Kernel[𝓕 t] Ω ℝ≥0} [IsSFiniteKernel κ]
    {V : S → ℝ≥0 → Ω → ℝ} (hV : IsParamProgressive 𝓕 V) :
    Measurable[(inferInstance : MeasurableSpace S).prod (𝓕 t)]
      fun p : S × Ω ↦ ∫⁻ r in Set.Ioc 0 t, ‖V p.1 r p.2‖ₑ ∂κ p.2 := by
  classical
  let f : S × Ω → ℝ≥0 → ℝ≥0∞ := fun p r =>
    (Set.Ioc 0 t).indicator (fun r : ℝ≥0 ↦ ‖V p.1 r p.2‖ₑ) r
  have hf : Measurable[((inferInstance : MeasurableSpace S).prod (𝓕 t)).prod
      (inferInstance : MeasurableSpace ℝ≥0)] (Function.uncurry f) := by
    let e : (S × Ω) × ℝ≥0 → (S × Set.Iic t) × Ω := fun q ↦
      ((q.1.1, ⟨min q.2 t, min_le_right _ _⟩), q.1.2)
    have he : Measurable[((inferInstance : MeasurableSpace S).prod (𝓕 t)).prod
        (inferInstance : MeasurableSpace ℝ≥0),
        ((inferInstance : MeasurableSpace S).prod (Subtype.instMeasurableSpace)).prod (𝓕 t)] e := by
      refine Measurable.prodMk ?_ ?_
      · refine Measurable.prodMk ?_ ?_
        · exact measurable_fst.comp measurable_fst
        · have hmin : Measurable[((inferInstance : MeasurableSpace S).prod (𝓕 t)).prod
              (inferInstance : MeasurableSpace ℝ≥0), (inferInstance : MeasurableSpace ℝ≥0)]
              fun q : (S × Ω) × ℝ≥0 ↦ min q.2 t :=
            (measurable_snd).min measurable_const
          exact Measurable.subtype_mk (p := fun x : ℝ≥0 ↦ x ≤ t) hmin
      · exact measurable_snd.comp measurable_fst
    have hv : Measurable[((inferInstance : MeasurableSpace S).prod (𝓕 t)).prod
        (inferInstance : MeasurableSpace ℝ≥0)]
        fun q : (S × Ω) × ℝ≥0 ↦ ‖V q.1.1 (min q.2 t) q.1.2‖ₑ :=
      continuous_enorm.measurable.comp ((hV t).comp he)
    have hset : MeasurableSet[((inferInstance : MeasurableSpace S).prod (𝓕 t)).prod
        (inferInstance : MeasurableSpace ℝ≥0)]
        {q : (S × Ω) × ℝ≥0 | q.2 ∈ Set.Ioc 0 t} :=
      measurableSet_Ioc.preimage measurable_snd
    have hg := hv.indicator hset
    have hEq : (fun q : (S × Ω) × ℝ≥0 ↦
        ({q : (S × Ω) × ℝ≥0 | q.2 ∈ Set.Ioc 0 t}.indicator
          (fun q : (S × Ω) × ℝ≥0 ↦ ‖V q.1.1 (min q.2 t) q.1.2‖ₑ) q)) =
        Function.uncurry f := by
      funext q
      have hqeta : q = (q.1, q.2) := rfl
      rw [hqeta, Function.uncurry_apply_pair]
      dsimp only [f]
      by_cases hq : q.2 ∈ Set.Ioc 0 t
      · have hle : q.2 ≤ t := (Set.mem_Ioc.mp hq).2
        have hq' : q ∈ {q : (S × Ω) × ℝ≥0 | q.2 ∈ Set.Ioc 0 t} := hq
        rw [Set.indicator_of_mem hq', Set.indicator_of_mem hq]
        rw [min_eq_left hle]
      · have hq' : q ∉ {q : (S × Ω) × ℝ≥0 | q.2 ∈ Set.Ioc 0 t} := hq
        rw [Set.indicator_of_notMem hq', Set.indicator_of_notMem hq]
    rw [← hEq]
    exact hg
  have hl : (fun p : S × Ω ↦ ∫⁻ r, f p r ∂(Kernel.prodMkLeft S κ) p) =
      fun p : S × Ω ↦ ∫⁻ r in Set.Ioc 0 t, ‖V p.1 r p.2‖ₑ ∂κ p.2 := by
    funext p
    simp only [Kernel.prodMkLeft_apply, f]
    rw [lintegral_indicator measurableSet_Ioc]
  rw [← hl]
  exact Measurable.lintegral_kernel_prod_right (κ := Kernel.prodMkLeft S κ) hf

/-- A version of `measurable_param_lintegral` for a kernel supported on `(0, t]`: the integral over
all of `ℝ≥0` is measurable for `𝓢 ⊗ 𝓕 t`. -/
theorem measurable_param_lintegral_of_support {S : Type*} [MeasurableSpace S] {t : ℝ≥0}
    {κ : Kernel[𝓕 t] Ω ℝ≥0} [IsSFiniteKernel κ]
    {V : S → ℝ≥0 → Ω → ℝ} (hV : IsParamProgressive 𝓕 V)
    (hκsupp : ∀ ω, κ ω (Set.Ioc 0 t)ᶜ = 0) :
    Measurable[(inferInstance : MeasurableSpace S).prod (𝓕 t)]
      fun p : S × Ω ↦ ∫⁻ r, ‖V p.1 r p.2‖ₑ ∂κ p.2 := by
  have hEq : (fun p : S × Ω ↦ ∫⁻ r, ‖V p.1 r p.2‖ₑ ∂κ p.2) =
      fun p : S × Ω ↦ ∫⁻ r in Set.Ioc 0 t, ‖V p.1 r p.2‖ₑ ∂κ p.2 := by
    funext p
    have hae : ∀ᵐ r ∂κ p.2, r ∈ Set.Ioc 0 t := by
      rw [ae_iff, show {a : ℝ≥0 | ¬ a ∈ Set.Ioc 0 t} = (Set.Ioc 0 t)ᶜ from rfl]
      exact hκsupp p.2
    change ∫⁻ r, ‖V p.1 r p.2‖ₑ ∂κ p.2 =
      ∫⁻ r, ‖V p.1 r p.2‖ₑ ∂(κ p.2).restrict (Set.Ioc 0 t)
    rw [Measure.restrict_eq_self_of_ae_mem hae]
  rw [hEq]
  exact measurable_param_lintegral hV

end ParamProgressive

end Kallenberg.Internal.StochasticCalculus
