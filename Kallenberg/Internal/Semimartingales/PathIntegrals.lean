/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.StochasticCalculus.Paths
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus

/-! # Integrals along paths of locally finite variation

Facts on `pathIntegral v x t`, the integral of `v` over `(0, t]` for the signed measure of a path
`x` of locally finite variation, and on the two increasing parts of `x`: jumps, integrands with a
countable support, integrability of bounded integrands. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-! ### The increasing parts of a path -/

/-- The positive part `(V + (x - x 0)) / 2` of a path of locally finite variation `V` is
nondecreasing. -/
theorem monotone_pathVariation_posPart {x : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ) :
    Monotone (fun r ↦ (pathVariation x r + (x r - x 0)) / 2) := by
  intro s t hst
  have h := (abs_le.1 (Kallenberg.Internal.StochasticCalculus.abs_sub_le_pathVariation_sub hx hst)).1
  dsimp only
  linarith

/-- The negative part `(V - (x - x 0)) / 2` of a path of locally finite variation `V` is
nondecreasing. -/
theorem monotone_pathVariation_negPart {x : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ) :
    Monotone (fun r ↦ (pathVariation x r - (x r - x 0)) / 2) := by
  intro s t hst
  have h := (abs_le.1 (Kallenberg.Internal.StochasticCalculus.abs_sub_le_pathVariation_sub hx hst)).2
  dsimp only
  linarith

/-- The positive part of a right-continuous path of locally finite variation is right-continuous. -/
theorem isRightContinuous_pathVariation_posPart {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) :
    IsRightContinuous (fun r ↦ (pathVariation x r + (x r - x 0)) / 2) := by
  have hv := Kallenberg.Internal.StochasticCalculus.isRightContinuous_pathVariation hx hrc
  exact ((hv.add (hrc.sub IsRightContinuous.const)).div IsRightContinuous.const
    (fun _ ↦ by norm_num))

/-- The negative part of a right-continuous path of locally finite variation is right-continuous. -/
theorem isRightContinuous_pathVariation_negPart {x : ℝ≥0 → ℝ}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) :
    IsRightContinuous (fun r ↦ (pathVariation x r - (x r - x 0)) / 2) := by
  have hv := Kallenberg.Internal.StochasticCalculus.isRightContinuous_pathVariation hx hrc
  exact ((hv.sub (hrc.sub IsRightContinuous.const)).div IsRightContinuous.const
    (fun _ ↦ by norm_num))

/-! ### Congruence, bounded integrands -/

/-- Two paths that are equal at each time have the same variation. -/
theorem pathVariation_congr {x y : ℝ≥0 → ℝ} (h : ∀ s, x s = y s) :
    pathVariation x = pathVariation y := by
  funext t
  simp only [pathVariation]
  rw [eVariationOn.eq_of_eqOn (s := Set.Icc 0 t) fun s _ => h s]

/-- The pathwise integral depends only on the values of the integrator. -/
theorem pathIntegral_congr_integrator {v x y : ℝ≥0 → ℝ} (h : ∀ s, x s = y s) (t : ℝ≥0) :
    pathIntegral v x t = pathIntegral v y t := by
  have hv : pathVariation x = pathVariation y := pathVariation_congr h
  have hplus : (fun r : ℝ≥0 => (pathVariation x r + (x r - x 0)) / 2) =
      fun r => (pathVariation y r + (y r - y 0)) / 2 := by
    funext r
    rw [congrFun hv r, h r, h 0]
  have hneg : (fun r : ℝ≥0 => (pathVariation x r - (x r - x 0)) / 2) =
      fun r => (pathVariation y r - (y r - y 0)) / 2 := by
    funext r
    rw [congrFun hv r, h r, h 0]
  simp only [pathIntegral, hplus, hneg]

/-- The integral of `1` is the increment of the path. -/
theorem pathIntegral_one {x : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x) (t : ℝ≥0) :
    pathIntegral (fun _ ↦ 1) x t = x t - x 0 := by
  have h := pathIntegral_indicator_Ioc hx hrc (a := ((0 : ℝ≥0) : WithTop ℝ≥0)) (b := ⊤) le_top t
  rw [untopA_min_top, untopA_min_coe, min_eq_right zero_le] at h
  rw [← h]
  refine pathIntegral_congr x fun s hs _ ↦ ?_
  rw [Set.indicator_of_mem]
  exact ⟨WithTop.coe_lt_coe.2 hs, le_top⟩

/-- A Borel function that is bounded on `(0, t]` is integrable on `(0, t]` for `|dx|`. -/
theorem integrableOn_pathVariationMeasure_of_bound {x v : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ)
    (hrc : IsRightContinuous x) (hv : Measurable v) {t : ℝ≥0} {C : ℝ} (hC : ∀ s, 0 < s → s ≤ t → |v s| ≤ C) :
    IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x) := by
  refine integrableOn_of_lintegral_lt_top hv (lt_of_le_of_lt
    (setLIntegral_mono' (g := fun _ ↦ ENNReal.ofReal C) measurableSet_Ioc fun s hs ↦ ?_) ?_)
  · rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hC s hs.1 hs.2)
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (pathVariationMeasure_Ioc_lt_top hx hrc t)

/-! ### Measurable families of measures -/

/-- For a pointwise finite kernel from `(Ω, m)` to `ℝ≥0` and a jointly measurable nonnegative
function, the Lebesgue integral against the kernel is measurable. -/
theorem measurable_lintegral_of_forall_isFiniteMeasure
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
  have hF : ∀ p : Ω × ℝ≥0, ⨆ n, F n p = Function.uncurry f p :=
    fun p => SimpleFunc.iSup_eapprox_apply hf p
  have hrew : (fun ω ↦ ∫⁻ s, Function.uncurry f (ω, s) ∂K ω) =
      fun ω ↦ ∫⁻ s, ⨆ n, F n (ω, s) ∂K ω := by
    funext ω
    refine lintegral_congr fun s => ?_
    exact (hF (ω, s)).symm
  have hrew2 : (fun ω ↦ ∫⁻ s, ⨆ n, F n (ω, s) ∂K ω) =
      fun ω ↦ ⨆ n, ∫⁻ s, F n (ω, s) ∂K ω := by
    funext ω
    rw [lintegral_iSup]
    · exact fun n => (F n).measurable.comp measurable_prodMk_left
    · exact fun i j hij s => SimpleFunc.monotone_eapprox (Function.uncurry f) hij _
  change Measurable fun ω ↦ ∫⁻ s, Function.uncurry f (ω, s) ∂K ω
  rw [hrew, hrew2]
  refine Measurable.iSup fun n => ?_
  refine SimpleFunc.induction
    (motive := fun g => Measurable (fun ω : Ω => ∫⁻ s : ℝ≥0, g (ω, s) ∂K ω)) ?_ ?_ (F n)
  · intro c t ht
    simpa [SimpleFunc.coe_piecewise, SimpleFunc.coe_const, SimpleFunc.coe_zero,
      Set.piecewise_eq_indicator] using hconst t ht c
  · intro g₁ g₂ _ hm₁ hm₂
    simp only [SimpleFunc.coe_add, Pi.add_apply]
    have h_add :
      (fun ω => ∫⁻ s, g₁ (ω, s) + g₂ (ω, s) ∂K ω) =
        (fun ω => ∫⁻ s, g₁ (ω, s) ∂K ω) + fun ω => ∫⁻ s, g₂ (ω, s) ∂K ω := by
      ext1 ω
      rw [Pi.add_apply, lintegral_add_left (by fun_prop)]
    rw [h_add]
    exact Measurable.add hm₁ hm₂

/-! ### Jumps of an integral -/

/-- The left limit at `t` of `r ↦ ∫_{(0, r]} v dμ` is the integral over the open interval `(0, t)`.
-/
theorem tendsto_setIntegral_Ioc_nhdsLT {μ : Measure ℝ≥0} {v : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hv : IntegrableOn v (Set.Ioc 0 t) μ) :
    Tendsto (fun r ↦ ∫ s in Set.Ioc 0 r, v s ∂μ) (𝓝[<] t)
      (𝓝 (∫ s in Set.Ioo 0 t, v s ∂μ)) := by
  obtain ⟨f, hf_meas, hfv⟩ := hv.aemeasurable
  have hv_glob : ∀ᵐ s ∂μ, s ∈ Set.Ioc 0 t → v s = f s :=
    (ae_restrict_iff' measurableSet_Ioc).1 hfv
  have hvf : IntegrableOn f (Set.Ioc 0 t) μ := hv.congr_fun_ae hfv
  let F : ℝ≥0 → ℝ := fun r ↦ ∫ s in Set.Ioc 0 r, f s ∂μ
  have hF_meas : ∀ᶠ r in 𝓝[<] t,
      AEStronglyMeasurable ((Set.Ioc 0 r).indicator fun s ↦ f s) μ :=
    Filter.Eventually.of_forall fun r =>
      (hf_meas.indicator measurableSet_Ioc).aestronglyMeasurable
  have hbound : ∀ᶠ r in 𝓝[<] t, ∀ᵐ s ∂μ,
      ‖(Set.Ioc 0 r).indicator (fun s ↦ f s) s‖ ≤
        (Set.Ioc 0 t).indicator (fun s ↦ ‖f s‖) s := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hsub : Set.Ioc 0 r ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_right hr.le
    exact Filter.Eventually.of_forall fun s => by
      by_cases hs : s ∈ Set.Ioc 0 r
      · have hst : s ∈ Set.Ioc 0 t := hsub hs
        simp [Set.indicator_of_mem hs, Set.indicator_of_mem hst]
      · rw [Set.indicator_of_notMem hs]
        have hb : 0 ≤ (Set.Ioc 0 t).indicator (fun s ↦ ‖f s‖) s := by
          by_cases hst : s ∈ Set.Ioc 0 t
          · rw [Set.indicator_of_mem hst]
            exact norm_nonneg _
          · rw [Set.indicator_of_notMem hst]
        simpa only [norm_zero] using hb
  have hvf_norm : IntegrableOn (fun s ↦ ‖f s‖) (Set.Ioc 0 t) μ := hvf.norm
  have hbound_int : Integrable ((Set.Ioc 0 t).indicator fun s ↦ ‖f s‖) μ :=
    hvf_norm.integrable_indicator measurableSet_Ioc
  have hlim_ae : ∀ᵐ s ∂μ, Tendsto
      (fun r : ℝ≥0 ↦ (Set.Ioc 0 r).indicator (fun s ↦ f s) s) (𝓝[<] t)
      (𝓝 ((Set.Ioo 0 t).indicator (fun s ↦ f s) s)) := by
    refine Filter.Eventually.of_forall fun s => ?_
    by_cases hs : s ∈ Set.Ioo 0 t
    · have hmem : ∀ᶠ r in 𝓝[<] t, s ∈ Set.Ioc 0 r := by
        filter_upwards [Ioo_mem_nhdsLT hs.2] with r hr
        exact ⟨hs.1, hr.1.le⟩
      have hev : (fun r : ℝ≥0 ↦ (Set.Ioc 0 r).indicator (fun s ↦ f s) s) =ᶠ[𝓝[<] t]
          fun _ ↦ f s := by
        filter_upwards [hmem] with r hr
        exact Set.indicator_of_mem hr _
      have hrhs : (Set.Ioo 0 t).indicator (fun s ↦ f s) s = f s :=
        Set.indicator_of_mem hs _
      rw [hrhs]
      exact (tendsto_const_nhds (x := f s)).congr' hev.symm
    · have hnot : ∀ᶠ r in 𝓝[<] t, s ∉ Set.Ioc 0 r := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        intro hsr
        exact hs ⟨hsr.1, lt_of_le_of_lt hsr.2 hr⟩
      have hev : (fun r : ℝ≥0 ↦ (Set.Ioc 0 r).indicator (fun s ↦ f s) s) =ᶠ[𝓝[<] t]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hnot] with r hr
        exact Set.indicator_of_notMem hr _
      have hrhs : (Set.Ioo 0 t).indicator (fun s ↦ f s) s = 0 :=
        Set.indicator_of_notMem hs _
      rw [hrhs]
      exact (tendsto_const_nhds (x := (0 : ℝ))).congr' hev.symm
  have hconv := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    ((Set.Ioc 0 t).indicator fun s ↦ ‖f s‖) hF_meas hbound hbound_int hlim_ae
  have hEq_lim : ∀ r : ℝ≥0,
      ∫ s, (Set.Ioc 0 r).indicator (fun s ↦ f s) s ∂μ = F r := by
    intro r
    rw [integral_indicator measurableSet_Ioc]
  have hEq_val : ∫ s, (Set.Ioo 0 t).indicator (fun s ↦ f s) s ∂μ =
      ∫ s in Set.Ioo 0 t, f s ∂μ := integral_indicator measurableSet_Ioo
  rw [hEq_val] at hconv
  have hconv_f : Tendsto F (𝓝[<] t) (𝓝 (∫ s in Set.Ioo 0 t, f s ∂μ)) := by
    exact hconv.congr fun r ↦ hEq_lim r
  have hv_Ioo_eq : ∫ s in Set.Ioo 0 t, v s ∂μ = ∫ s in Set.Ioo 0 t, f s ∂μ := by
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hv_glob] with s hs hst
    exact hs ⟨hst.1, hst.2.le⟩
  have hEq_r : ∀ r ≤ t, ∫ s in Set.Ioc 0 r, v s ∂μ = F r := by
    intro r hr
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hv_glob] with s hs hsr
    exact hs ⟨hsr.1, hsr.2.trans hr⟩
  rw [hv_Ioo_eq]
  refine hconv_f.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (hEq_r r hr.le).symm

/-- The jump at `t` of the integral of `v` with respect to a nondecreasing right-continuous path `a`
is `v t * Δa t`. -/
theorem pathJump_setIntegral_of_monotone {a v : ℝ≥0 → ℝ} {t : ℝ≥0}
    (ha : Monotone a) (hac : IsRightContinuous a)
    (hv : IntegrableOn v (Set.Ioc 0 t) (pathMeasure a)) :
    pathJump (fun r ↦ ∫ s in Set.Ioc 0 r, v s ∂pathMeasure a) t = v t * pathJump a t := by
  by_cases ht0 : t = 0
  · subst t
    let G : ℝ≥0 → ℝ := fun r ↦ ∫ s in Set.Ioc 0 r, v s ∂pathMeasure a
    have hleft : Function.leftLim G 0 = G 0 :=
      leftLim_eq_of_isBot (f := G) (a := 0) (fun b => zero_le)
    change pathJump G 0 = v 0 * pathJump a 0
    rw [pathJump, hleft, sub_self, Kallenberg.Internal.Compensator.pathJump_zero, mul_zero]
  · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht0)
    let μ := pathMeasure a
    let F : ℝ≥0 → ℝ := fun r ↦ ∫ s in Set.Ioc 0 r, v s ∂μ
    have hvμ : IntegrableOn v (Set.Ioc 0 t) μ := by simpa only [μ] using hv
    have hF_left_lim : Tendsto F (𝓝[<] t) (𝓝 (∫ s in Set.Ioo 0 t, v s ∂μ)) :=
      tendsto_setIntegral_Ioc_nhdsLT hvμ
    have hF_left : Function.leftLim F t = ∫ s in Set.Ioo 0 t, v s ∂μ :=
      leftLim_eq_of_tendsto (h := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩) hF_left_lim
    have hIoc_eq : Set.Ioc 0 t = Set.Ioo 0 t ∪ {t} := by
      ext s
      simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h0, hle⟩
        rcases hle.lt_or_eq with hlt | heq
        · exact Or.inl ⟨h0, hlt⟩
        · exact Or.inr heq
      · rintro (⟨h0, hlt⟩ | rfl)
        · exact ⟨h0, hlt.le⟩
        · exact ⟨htpos, le_rfl⟩
    have hdisj : Disjoint (Set.Ioo 0 t) ({t} : Set ℝ≥0) := by
      rw [Set.disjoint_left]
      intro s hs hst
      exact hs.2.ne hst
    have hfs : IntegrableOn v (Set.Ioo 0 t) μ :=
      IntegrableOn.mono_set hvμ (by intro s hs; exact ⟨hs.1, hs.2.le⟩)
    have hft : IntegrableOn v ({t} : Set ℝ≥0) μ :=
      IntegrableOn.mono_set hvμ (by
        intro s hs
        rw [Set.mem_singleton_iff] at hs
        subst s
        exact ⟨htpos, le_rfl⟩)
    have hInt_union : ∫ s in Set.Ioc 0 t, v s ∂μ =
        (∫ s in Set.Ioo 0 t, v s ∂μ) + ∫ s in {t}, v s ∂μ := by
      rw [hIoc_eq, setIntegral_union hdisj (measurableSet_singleton t) hfs hft]
    have hsing : ∫ s in {t}, v s ∂μ = v t * pathJump a t := by
      rw [integral_singleton]
      have hμ : μ {t} = ENNReal.ofReal (pathJump a t) :=
        (Kallenberg.Internal.Compensator.pathMeasure_spec ha hac).2.1 t
      have hnonneg : 0 ≤ pathJump a t := pathJump_nonneg_of_monotone ha t
      rw [Measure.real, hμ, ENNReal.toReal_ofReal hnonneg, smul_eq_mul, mul_comm]
    have hF_t : F t = (∫ s in Set.Ioo 0 t, v s ∂μ) + v t * pathJump a t := by
      dsimp [F]
      rw [hInt_union, hsing]
    change F t - Function.leftLim F t = v t * pathJump a t
    rw [hF_left, hF_t]
    ring

/-- Step for [kallenberg2021], Theorem 20.4 (iv): the jump of a Stieltjes integral is the integrand
times the jump of its integrator, for a right-continuous integrator of locally finite variation and
an integrable integrand. -/
theorem pathJump_pathIntegral {v x : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hx : LocallyBoundedVariationOn x Set.univ) (hrc : IsRightContinuous x)
    (hv : IntegrableOn v (Set.Ioc 0 t) (pathVariationMeasure x)) :
    pathJump (fun s ↦ pathIntegral v x s) t = v t * pathJump x t := by
  by_cases ht0 : t = 0
  · subst t
    rw [Kallenberg.Internal.Compensator.pathJump_zero, Kallenberg.Internal.Compensator.pathJump_zero, mul_zero]
  · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht0)
    let p : ℝ≥0 → ℝ := fun r ↦ (pathVariation x r + (x r - x 0)) / 2
    let q : ℝ≥0 → ℝ := fun r ↦ (pathVariation x r - (x r - x 0)) / 2
    have hp_mono : Monotone p := monotone_pathVariation_posPart hx
    have hq_mono : Monotone q := monotone_pathVariation_negPart hx
    have hp_rc : IsRightContinuous p := isRightContinuous_pathVariation_posPart hx hrc
    have hq_rc : IsRightContinuous q := isRightContinuous_pathVariation_negPart hx hrc
    have hsum : pathMeasure p + pathMeasure q = pathVariationMeasure x :=
      Kallenberg.Internal.StochasticCalculus.pathMeasure_posPart_add_negPart hx hrc
    have hv_p : IntegrableOn v (Set.Ioc 0 t) (pathMeasure p) :=
      hv.mono_measure (by rw [← hsum]; exact Measure.le_add_right le_rfl)
    have hv_q : IntegrableOn v (Set.Ioc 0 t) (pathMeasure q) :=
      hv.mono_measure (by rw [← hsum]; exact Measure.le_add_left le_rfl)
    let A : ℝ≥0 → ℝ := fun r ↦ ∫ s in Set.Ioc 0 r, v s ∂pathMeasure p
    let B : ℝ≥0 → ℝ := fun r ↦ ∫ s in Set.Ioc 0 r, v s ∂pathMeasure q
    have hA_lim : Tendsto A (𝓝[<] t) (𝓝 (∫ s in Set.Ioo 0 t, v s ∂pathMeasure p)) :=
      tendsto_setIntegral_Ioc_nhdsLT hv_p
    have hB_lim : Tendsto B (𝓝[<] t) (𝓝 (∫ s in Set.Ioo 0 t, v s ∂pathMeasure q)) :=
      tendsto_setIntegral_Ioc_nhdsLT hv_q
    have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, htpos⟩
    have hA_left : Function.leftLim A t = ∫ s in Set.Ioo 0 t, v s ∂pathMeasure p :=
      leftLim_eq_of_tendsto (h := hne) hA_lim
    have hB_left : Function.leftLim B t = ∫ s in Set.Ioo 0 t, v s ∂pathMeasure q :=
      leftLim_eq_of_tendsto (h := hne) hB_lim
    have hA_tendsto : Tendsto A (𝓝[<] t) (𝓝 (Function.leftLim A t)) := by
      rw [hA_left]; exact hA_lim
    have hB_tendsto : Tendsto B (𝓝[<] t) (𝓝 (Function.leftLim B t)) := by
      rw [hB_left]; exact hB_lim
    have hJpA : pathJump A t = v t * pathJump p t :=
      pathJump_setIntegral_of_monotone hp_mono hp_rc hv_p
    have hJqB : pathJump B t = v t * pathJump q t :=
      pathJump_setIntegral_of_monotone hq_mono hq_rc hv_q
    have hJsub : pathJump (fun r ↦ A r - B r) t = pathJump A t - pathJump B t :=
      pathJump_sub_of_tendsto_leftLim htpos hA_tendsto hB_tendsto
    have hx_eq : ∀ r, x r = x 0 + p r - q r := by
      intro r; simp only [p, q]; ring
    have hJx : pathJump x t = pathJump p t - pathJump q t :=
      pathJump_sub_eq_of_monotone hx_eq hp_mono hq_mono t
    have hpathInt : (fun s ↦ pathIntegral v x s) = fun r ↦ A r - B r := rfl
    rw [hpathInt, hJsub, hJpA, hJqB, hJx]
    ring

/-! ### Integrands with a countable support -/

/-- An integrand that vanishes outside a countable set of times has integral `0` along a continuous
path of locally bounded variation. -/
theorem pathIntegral_eq_zero_of_countable_support {x v : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hx : LocallyBoundedVariationOn x Set.univ) (hc : Continuous x)
    (hS : Set.Countable {s : ℝ≥0 | v s ≠ 0}) :
    pathIntegral v x t = 0 := by
  let μ : Measure ℝ≥0 := pathVariationMeasure x
  have hsing : ∀ s : ℝ≥0, μ {s} = 0 := fun s ↦ pathVariationMeasure_singleton hx hc s
  have hSμ : μ {s : ℝ≥0 | v s ≠ 0} = 0 := by
    rw [← Set.biUnion_of_singleton {s : ℝ≥0 | v s ≠ 0}]
    exact (measure_biUnion_null_iff hS).2 fun s _ ↦ hsing s
  have hμr : (μ.restrict (Set.Ioc 0 t)) {s : ℝ≥0 | ¬ v s = 0} = 0 := by
    have hle : (μ.restrict (Set.Ioc 0 t)) {s : ℝ≥0 | ¬ v s = 0} ≤ μ {s : ℝ≥0 | v s ≠ 0} := by
      simpa only [ne_eq] using
        (Measure.restrict_le_self (μ := μ) (s := Set.Ioc 0 t)) {s : ℝ≥0 | ¬ v s = 0}
    exact le_antisymm (hle.trans_eq hSμ) zero_le
  have hae : v =ᵐ[(pathVariationMeasure x).restrict (Set.Ioc 0 t)] 0 := by
    change ∀ᵐ s ∂(pathVariationMeasure x).restrict (Set.Ioc 0 t), v s = 0
    rw [ae_iff]
    exact hμr
  have hzero : pathIntegral v x t = pathIntegral (fun _ ↦ (0 : ℝ)) x t :=
    pathIntegral_congr_ae hx hc.isRightContinuous hae
  rw [hzero]
  simp [pathIntegral]

/-- The integral with respect to a constant path is `0`. -/
theorem pathIntegral_const_integrator (v : ℝ≥0 → ℝ) (c : ℝ) (t : ℝ≥0) : pathIntegral v (fun _ ↦ c) t = 0 := by
  simp [pathIntegral, pathVariation_const, pathMeasure_const]

/-! ### Purely atomic measures -/

/-- The sum of two purely atomic measures is purely atomic. -/
theorem isPurelyAtomic_add {E : Type*} [MeasurableSpace E] {μ ν : Measure E} (hμ : μ.IsPurelyAtomic) (hν : ν.IsPurelyAtomic) :
    (μ + ν).IsPurelyAtomic := by
  have h1 : μ (Measure.atoms (μ + ν))ᶜ = 0 := measure_mono_null
    (Set.compl_subset_compl.2 fun x (hx : 0 < μ {x}) ↦ show 0 < (μ + ν) {x} by
      rw [Measure.add_apply]; exact lt_of_lt_of_le hx le_self_add) hμ
  have h2 : ν (Measure.atoms (μ + ν))ᶜ = 0 := measure_mono_null
    (Set.compl_subset_compl.2 fun x (hx : 0 < ν {x}) ↦ show 0 < (μ + ν) {x} by
      rw [Measure.add_apply]; exact lt_of_lt_of_le hx le_add_self) hν
  rw [Measure.IsPurelyAtomic, Measure.add_apply, h1, h2, add_zero]

end Kallenberg.Internal.Semimartingales
