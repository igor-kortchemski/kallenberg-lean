/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.SubadditiveLpConvergence

/-! # Auxiliary results: supporting measures: examples, uniqueness, support; continuity of T_t F

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SupportingMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty Real

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S] {κ : ℝ≥0 → Kernel S S} {ρ : Measure S}

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S] in
/-- A density `p` which is jointly continuous at positive times is continuous in the end point, for
every time `t > 0` and every starting point. -/
theorem continuous_density_apply {p : ℝ≥0 → S → S → ℝ≥0}
    (hp : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    {t : ℝ≥0} (ht : 0 < t) (x : S) : Continuous (fun y : S ↦ p t x y) := by
  have hmaps : ∀ y : S, (x, y, t) ∈ {q : S × S × ℝ≥0 | 0 < q.2.2} := fun _ ↦ ht
  exact hp.comp_continuous
    (continuous_const.prodMk (continuous_id.prodMk continuous_const)) hmaps

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- A density `p` which is jointly continuous at positive times, with real values, is measurable in
the end point. -/
private lemma measurable_density_apply {p : ℝ≥0 → S → S → ℝ≥0}
    (hp : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    {t : ℝ≥0} (ht : 0 < t) (x : S) : Measurable (fun y : S ↦ (p t x y : ℝ)) :=
  (continuous_subtype_val.comp (continuous_density_apply hp ht x)).measurable

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- A density `p` which is jointly continuous at positive times, with values in `[0, ∞]`, is
measurable in the end point. -/
theorem measurable_density_apply_ennreal {p : ℝ≥0 → S → S → ℝ≥0}
    (hp : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    {t : ℝ≥0} (ht : 0 < t) (x : S) : Measurable (fun y : S ↦ (p t x y : ℝ≥0∞)) := by
  have hcont : Continuous (fun y : S ↦ (p t x y : ℝ≥0∞)) := by
    simpa [Function.comp_def] using ENNReal.continuous_coe.comp (continuous_density_apply hp ht x)
  exact hcont.measurable

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
private lemma integrable_density_apply {κ : ℝ≥0 → Kernel S S} {ρ : Measure S}
    {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    (hp_eq : ∀ t x, 0 < t → κ t x = ρ.withDensity fun y ↦ (p t x y : ℝ≥0∞))
    (hprob : ∀ t, IsMarkovKernel (κ t)) {t : ℝ≥0} (ht : 0 < t) (x : S) :
    Integrable (fun y : S ↦ (p t x y : ℝ)) ρ := by
  have hmeas := measurable_density_apply hp_cont ht x
  have hnn : 0 ≤ᵐ[ρ] (fun y : S ↦ (p t x y : ℝ)) :=
    Eventually.of_forall fun y ↦ (p t x y).coe_nonneg
  refine ⟨hmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnn).2 ?_⟩
  have hlin : ∫⁻ y, ENNReal.ofReal (p t x y : ℝ) ∂ρ = (κ t x) Set.univ := by
    have hfun : (fun y : S ↦ ENNReal.ofReal (p t x y : ℝ)) = fun y ↦ (p t x y : ℝ≥0∞) := by
      funext y
      exact ENNReal.ofReal_coe_nnreal
    rw [hfun, hp_eq t x ht, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [hlin]
  have hmarkov : IsMarkovKernel (κ t) := hprob t
  have hprobx : IsProbabilityMeasure (κ t x) := inferInstance
  rw [measure_univ]
  exact ENNReal.one_lt_top

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
private lemma integral_density_apply_eq_one {κ : ℝ≥0 → Kernel S S} {ρ : Measure S}
    {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    (hp_eq : ∀ t x, 0 < t → κ t x = ρ.withDensity fun y ↦ (p t x y : ℝ≥0∞))
    (hprob : ∀ t, IsMarkovKernel (κ t)) {t : ℝ≥0} (ht : 0 < t) (x : S) :
    ∫ y, (p t x y : ℝ) ∂ρ = 1 := by
  have hInt := integrable_density_apply hp_cont hp_eq hprob ht x
  have hlin : ∫⁻ y, (p t x y : ℝ≥0∞) ∂ρ = 1 := by
    have h1 : (ρ.withDensity fun y ↦ (p t x y : ℝ≥0∞)) Set.univ = 1 := by
      rw [← hp_eq t x ht]
      have hmarkov : IsMarkovKernel (κ t) := hprob t
      have hprobx : IsProbabilityMeasure (κ t x) := inferInstance
      exact measure_univ
    rw [← h1, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h1 : ENNReal.ofReal (∫ y, (p t x y : ℝ) ∂ρ) = 1 := by
    rw [← hlin]
    exact (lintegral_coe_eq_integral (p t x) hInt).symm
  rw [← ENNReal.ofReal_one] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun y ↦ (p t x y).coe_nonneg) zero_le_one).1 h1

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
/-- Used for [kallenberg2021], Theorem 26.12: for a supporting measure `ρ` of `κ`, the kernel
`κ t x` and `ρ` have the same null sets for every `t > 0` and `x`. -/
theorem kernel_ac_and_ac {κ : ℝ≥0 → Kernel S S} {ρ : Measure S} (hρ : HasContinuousPositiveDensity κ ρ)
    {t : ℝ≥0} (ht : 0 < t) (x : S) : κ t x ≪ ρ ∧ ρ ≪ κ t x := by
  obtain ⟨p, hp_cont, hp_pos, hp_eq⟩ := hρ.exists_density
  have hmeas := measurable_density_apply_ennreal hp_cont ht x
  constructor
  · rw [hp_eq t x ht]
    exact withDensity_absolutelyContinuous ρ _
  · rw [hp_eq t x ht]
    refine withDensity_absolutelyContinuous' hmeas.aemeasurable ?_
    filter_upwards with y
    exact ENNReal.coe_ne_zero.mpr (hp_pos t x y ht).ne'

/-- Check of `HasContinuousPositiveDensity`: the semigroup of Brownian motion in `ℝ` has Lebesgue
measure as a supporting measure. The semigroup of the process which never moves has none, if there
are two points or more. -/
theorem hasContinuousPositiveDensity_gaussian_and_not_id :
    (∀ κ : ℝ≥0 → Kernel ℝ ℝ, (∀ t x, κ t x = gaussianReal x t) → HasContinuousPositiveDensity κ volume) ∧
      (Nontrivial S → ¬ HasContinuousPositiveDensity (fun _ ↦ (Kernel.id : Kernel S S)) ρ) := by
  constructor
  · intro κ hκ
    refine ⟨inferInstance, ⟨fun t x y ↦ (gaussianPDFReal x t y).toNNReal, ?_, ?_, ?_⟩⟩
    · intro q0 hq0
      have hq0pos : (0 : ℝ) < (q0.2.2 : ℝ) := NNReal.coe_pos.mpr hq0
      have hsqrt : √(2 * Real.pi * (q0.2.2 : ℝ)) ≠ 0 := by
        apply Real.sqrt_ne_zero'.mpr
        positivity
      have hden2 : (2 : ℝ) * (q0.2.2 : ℝ) ≠ 0 := by positivity
      have hq1 : ContinuousAt (fun q : ℝ × ℝ × ℝ≥0 ↦ q.1) q0 := continuous_fst.continuousAt
      have hq21 : ContinuousAt (fun q : ℝ × ℝ × ℝ≥0 ↦ q.2.1) q0 :=
        (continuous_fst.comp continuous_snd).continuousAt
      have hq22 : ContinuousAt (fun q : ℝ × ℝ × ℝ≥0 ↦ (q.2.2 : ℝ)) q0 :=
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).continuousAt
      have hnum : ContinuousAt (fun q : ℝ × ℝ × ℝ≥0 ↦ -(q.2.1 - q.1) ^ 2) q0 :=
        (hq21.sub hq1).pow 2 |>.neg
      have hquot : ContinuousAt
          (fun q : ℝ × ℝ × ℝ≥0 ↦ -(q.2.1 - q.1) ^ 2 / (2 * (q.2.2 : ℝ))) q0 :=
        ContinuousAt.div hnum (continuousAt_const.mul hq22) hden2
      have hexp : ContinuousAt
          (fun q : ℝ × ℝ × ℝ≥0 ↦ Real.exp (-(q.2.1 - q.1) ^ 2 / (2 * (q.2.2 : ℝ)))) q0 :=
        Real.continuous_exp.continuousAt.comp hquot
      have hsqrtcont : ContinuousAt (fun q : ℝ × ℝ × ℝ≥0 ↦ √(2 * Real.pi * (q.2.2 : ℝ))) q0 :=
        ContinuousAt.sqrt (continuousAt_const.mul hq22)
      have hinv : ContinuousAt
          (fun q : ℝ × ℝ × ℝ≥0 ↦ (√(2 * Real.pi * (q.2.2 : ℝ)))⁻¹) q0 :=
        ContinuousAt.inv₀ hsqrtcont hsqrt
      have hcont_real : ContinuousAt
          (fun q : ℝ × ℝ × ℝ≥0 ↦ gaussianPDFReal q.1 q.2.2 q.2.1) q0 := by
        simp only [gaussianPDFReal_def]
        exact hinv.mul hexp
      exact (continuous_real_toNNReal.continuousAt.comp hcont_real).continuousWithinAt
    · intro t x y ht
      exact Real.toNNReal_pos.mpr (gaussianPDFReal_pos x t y ht.ne')
    · intro t x ht
      rw [hκ t x, gaussianReal_of_var_ne_zero x ht.ne']
      rfl
  · intro hNontriv h
    let _ := (inferInstance : LocallyCompactSpace S)
    let _ := (inferInstance : SecondCountableTopology S)
    let _ := (inferInstance : T2Space S)
    obtain ⟨x, y, hxy⟩ := exists_pair_ne S
    have hx := kernel_ac_and_ac h zero_lt_one x
    have hy := kernel_ac_and_ac h zero_lt_one y
    have hρx_ne : ρ {x} ≠ 0 := by
      intro h0
      have h1 := hx.1 h0
      simp [Kernel.id_apply] at h1
    have hρx_zero : ρ {x} = 0 := by
      apply hy.2
      simp [Kernel.id_apply, hxy.symm]
    exact hρx_ne hρx_zero

/-- [kallenberg2021], before Theorem 26.12: the supporting measure is unique up to equivalence. -/
theorem absolutelyContinuous_of_hasContinuousPositiveDensity {κ : ℝ≥0 → Kernel S S} {ρ : Measure S}
    {ρ' : Measure S} (hρ : HasContinuousPositiveDensity κ ρ)
    (hρ' : HasContinuousPositiveDensity κ ρ') : ρ ≪ ρ' ∧ ρ' ≪ ρ := by
  by_cases hS : Nonempty S
  · let _ := (inferInstance : LocallyCompactSpace S)
    let _ := (inferInstance : SecondCountableTopology S)
    let _ := (inferInstance : T2Space S)
    obtain ⟨x⟩ := hS
    have hρ1 : ρ ≪ κ 1 x := (kernel_ac_and_ac hρ zero_lt_one x).2
    have hκ1 : κ 1 x ≪ ρ' := (kernel_ac_and_ac hρ' zero_lt_one x).1
    have hρ'1 : ρ' ≪ κ 1 x := (kernel_ac_and_ac hρ' zero_lt_one x).2
    have hκ2 : κ 1 x ≪ ρ := (kernel_ac_and_ac hρ zero_lt_one x).1
    exact ⟨hρ1.trans hκ1, hρ'1.trans hκ2⟩
  · have hEmpty : IsEmpty S := not_nonempty_iff.mp hS
    rw [Measure.eq_zero_of_isEmpty ρ, Measure.eq_zero_of_isEmpty ρ']
    exact ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩

/-- [kallenberg2021], before Theorem 26.12: for a Feller process, the support of the supporting
measure is `S`: every nonempty open set has positive measure. -/
theorem isOpenPosMeasure_of_hasContinuousPositiveDensity {κ : ℝ≥0 → Kernel S S} {ρ : Measure S}
    (hκ : IsFellerTransitionSemigroup κ) (hρ : HasContinuousPositiveDensity κ ρ) :
    ρ.IsOpenPosMeasure := by
  let _ := (inferInstance : SecondCountableTopology S)
  obtain ⟨T, hT, hTκ⟩ := hκ.exists_isFellerSemigroup
  refine ⟨fun U hU hne h0 => ?_⟩
  obtain ⟨x, hxU⟩ := hne
  obtain ⟨f, hfx, hf0, hfcomp, -⟩ :=
    exists_continuous_one_zero_of_isCompact (s := {x}) (t := Uᶜ)
      isCompact_singleton hU.isClosed_compl (by simp [hxU])
  let F : C₀(S, ℝ) :=
    { toFun := f
      continuous_toFun := f.continuous
      zero_at_infty' := hfcomp.is_zero_at_infty }
  have hFx : F x = 1 := by simpa [F] using hfx (Set.mem_singleton x)
  have hF0 : ∀ y ∈ Uᶜ, F y = 0 := by intro y hy; simpa [F] using hf0 hy
  have hsupp : Function.support (F : S → ℝ) ⊆ U := by
    intro y hy
    by_contra hyU
    exact hy (hF0 y hyU)
  have hκU : ∀ t : ℝ≥0, 0 < t → κ t x U = 0 := by
    intro t ht
    exact (kernel_ac_and_ac hρ ht x).1 h0
  have hTF0 : ∀ t : ℝ≥0, 0 < t → T t F x = 0 := by
    intro t ht
    rw [hTκ t F x, Kernel.transitionOp]
    have hnull : κ t x (Function.support (F : S → ℝ)) = 0 :=
      measure_mono_null hsupp (hκU t ht)
    have hae : (F : S → ℝ) =ᵐ[κ t x] 0 :=
      (Measure.measure_support_eq_zero_iff (μ := κ t x) (f := (F : S → ℝ))).mp hnull
    exact integral_eq_zero_of_ae hae
  have hlim_pos : Tendsto (fun t : ℝ≥0 ↦ T t F x) (𝓝[>] 0) (𝓝 (F x)) :=
    (hT.tendsto_zero F x).mono_left nhdsWithin_le_nhds
  have heq_pos : (fun t : ℝ≥0 ↦ T t F x) =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hTF0 t ht
  have hlim0 : Tendsto (fun t : ℝ≥0 ↦ T t F x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' heq_pos.symm
  have hFx0 : F x = 0 := tendsto_nhds_unique hlim_pos hlim0
  linarith [hFx]

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] in
private lemma transitionOp_eq_integral_density {κ : ℝ≥0 → Kernel S S} {ρ : Measure S}
    {p : ℝ≥0 → S → S → ℝ≥0}
    (hp_cont : ContinuousOn (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) {q | 0 < q.2.2})
    (hp_eq : ∀ t x, 0 < t → κ t x = ρ.withDensity fun y ↦ (p t x y : ℝ≥0∞))
    {t : ℝ≥0} (ht : 0 < t) (x : S) (F : S → ℝ) :
    (κ t).transitionOp F x = ∫ y, (p t x y : ℝ) * F y ∂ρ := by
  rw [Kernel.transitionOp, hp_eq t x ht]
  have hmeas : Measurable (fun y : S ↦ p t x y) :=
    (continuous_density_apply hp_cont ht x).measurable
  rw [integral_withDensity_eq_integral_smul hmeas F]
  rfl

omit [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [BorelSpace S] in
private lemma tendsto_integral_norm_of_tendsto_eLpNorm_one {P : Measure S}
    {g : ℕ → S → ℝ} {g0 : S → ℝ} (hg : ∀ n, Integrable (g n) P) (hg0 : Integrable g0 P)
    (h : Tendsto (fun n ↦ eLpNorm (fun y ↦ g n y - g0 y) 1 P) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ y, ‖g n y - g0 y‖ ∂P) atTop (𝓝 0) := by
  have hf_eq : ∀ n, eLpNorm (fun y ↦ g n y - g0 y) 1 P =
      ENNReal.ofReal (∫ y, ‖g n y - g0 y‖ ∂P) := fun n ↦ by
    have hsub : Integrable (fun y ↦ g n y - g0 y) P := (hg n).sub hg0
    rw [eLpNorm_one_eq_lintegral_enorm (f := fun y ↦ g n y - g0 y) hsub.aestronglyMeasurable]
    exact (ofReal_integral_norm_eq_lintegral_enorm hsub).symm
  have hf_ne_top : ∀ n, eLpNorm (fun y ↦ g n y - g0 y) 1 P ≠ ∞ := by
    intro n
    rw [hf_eq n]
    exact ENNReal.ofReal_ne_top
  have hreal : Tendsto (fun n ↦ (eLpNorm (fun y ↦ g n y - g0 y) 1 P).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal_zero_iff hf_ne_top).2 h
  have htoReal : ∀ n, (eLpNorm (fun y ↦ g n y - g0 y) 1 P).toReal =
      ∫ y, ‖g n y - g0 y‖ ∂P := fun n ↦ by
    rw [hf_eq n]
    exact ENNReal.toReal_ofReal (integral_nonneg fun y ↦ norm_nonneg _)
  simpa only [htoReal] using hreal

omit [LocallyCompactSpace S] [T2Space S] in
/-- Used for [kallenberg2021], Theorem 26.12: for a supporting measure `ρ` and probability kernels
`κ t`, the operators `T_t F(x) = ∫ F dκ t x` are continuous on `(0, ∞) × S` for every bounded
measurable real function `F`, by Scheffé's lemma. -/
theorem continuousOn_transitionOp {κ : ℝ≥0 → Kernel S S} {ρ : Measure S}
    (hρ : HasContinuousPositiveDensity κ ρ) (hprob : ∀ t, IsMarkovKernel (κ t))
    {F : S → ℝ} (hFm : Measurable F) (hFb : ∃ C, ∀ x, |F x| ≤ C) :
    ContinuousOn (fun q : ℝ≥0 × S ↦ (κ q.1).transitionOp F q.2) {q | 0 < q.1} := by
  obtain ⟨p, hp_cont, hp_pos, hp_eq⟩ := hρ.exists_density
  obtain ⟨C, hFC⟩ := hFb
  intro q0 hq0
  have hcontAt : ContinuousAt (fun q : ℝ≥0 × S ↦ (κ q.1).transitionOp F q.2) q0 := by
    rw [ContinuousAt]
    refine tendsto_of_seq_tendsto ?_
    intro u hu
    classical
    let t : ℕ → ℝ≥0 := fun n ↦ (u n).1
    let x : ℕ → S := fun n ↦ (u n).2
    have ht : Tendsto t atTop (𝓝 q0.1) := (continuous_fst.tendsto q0).comp hu
    have hx : Tendsto x atTop (𝓝 q0.2) := (continuous_snd.tendsto q0).comp hu
    have hpos_ev : ∀ᶠ n in atTop, 0 < t n := ht.eventually (Ioi_mem_nhds hq0)
    let g : ℕ → S → ℝ := fun n y ↦ if 0 < t n then (p (t n) (x n) y : ℝ) else 0
    let g0 : S → ℝ := fun y ↦ (p q0.1 q0.2 y : ℝ)
    have hg_nn : ∀ n, ∀ᵐ y ∂ρ, 0 ≤ g n y := fun n ↦
      Eventually.of_forall fun y ↦ by
        by_cases hn : 0 < t n
        · simp [g, hn]
        · simp [g, hn]
    have hg_int : ∀ n, Integrable (g n) ρ := by
      intro n
      by_cases hn : 0 < t n
      · have hInt := integrable_density_apply hp_cont hp_eq hprob hn (x n)
        refine hInt.congr (Eventually.of_forall fun y ↦ ?_)
        simp [g, hn]
      · have h0 : g n = fun _ ↦ (0 : ℝ) := by
          funext y
          simp [g, hn]
        rw [h0]
        exact integrable_zero _ _ _
    have hg0_int : Integrable g0 ρ :=
      integrable_density_apply hp_cont hp_eq hprob hq0 q0.2
    have hlim : ∀ᵐ y ∂ρ, Tendsto (fun n ↦ g n y) atTop (𝓝 (g0 y)) := by
      refine Eventually.of_forall fun y ↦ ?_
      have hopen : IsOpen {q : S × S × ℝ≥0 | 0 < q.2.2} :=
        isOpen_Ioi.preimage (continuous_snd.comp continuous_snd)
      have hmem : (q0.2, y, q0.1) ∈ {q : S × S × ℝ≥0 | 0 < q.2.2} := hq0
      have hcontAt_p : ContinuousAt (fun q : S × S × ℝ≥0 ↦ p q.2.2 q.1 q.2.1) (q0.2, y, q0.1) :=
        hp_cont.continuousAt (hopen.mem_nhds hmem)
      have hw : Tendsto (fun n ↦ (x n, y, t n)) atTop (𝓝 (q0.2, y, q0.1)) :=
        hx.prodMk_nhds (tendsto_const_nhds.prodMk_nhds ht)
      have hp_tendsto : Tendsto (fun n ↦ p (t n) (x n) y) atTop (𝓝 (p q0.1 q0.2 y)) :=
        hcontAt_p.tendsto.comp hw
      have hreal_tendsto : Tendsto (fun n ↦ (p (t n) (x n) y : ℝ)) atTop (𝓝 (g0 y)) :=
        (continuous_subtype_val.tendsto (p q0.1 q0.2 y)).comp hp_tendsto
      have heq : (fun n ↦ g n y) =ᶠ[atTop] fun n ↦ (p (t n) (x n) y : ℝ) := by
        filter_upwards [hpos_ev] with n hn
        simp [g, hn]
      exact hreal_tendsto.congr' heq.symm
    have hint_one : (fun n ↦ ∫ y, g n y ∂ρ) =ᶠ[atTop] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hpos_ev] with n hn
      have hcongr : (fun y ↦ g n y) = fun y ↦ (p (t n) (x n) y : ℝ) := by
        funext y
        simp [g, hn]
      rw [hcongr]
      exact integral_density_apply_eq_one hp_cont hp_eq hprob hn (x n)
    have hint : Tendsto (fun n ↦ ∫ y, g n y ∂ρ) atTop (𝓝 (∫ y, g0 y ∂ρ)) := by
      have h1 : Tendsto (fun n ↦ ∫ y, g n y ∂ρ) atTop (𝓝 1) :=
        tendsto_const_nhds.congr' hint_one.symm
      have h2 : ∫ y, g0 y ∂ρ = 1 := integral_density_apply_eq_one hp_cont hp_eq hprob hq0 q0.2
      simpa [h2] using h1
    have hL1 : Tendsto (fun n ↦ eLpNorm (fun y ↦ g n y - g0 y) 1 ρ) atTop (𝓝 0) :=
      tendsto_eLpNorm_sub_of_tendsto_integral hg_int hg0_int hg_nn hlim hint
    have hnorm : Tendsto (fun n ↦ ∫ y, ‖g n y - g0 y‖ ∂ρ) atTop (𝓝 0) :=
      tendsto_integral_norm_of_tendsto_eLpNorm_one hg_int hg0_int hL1
    have hCnonneg : 0 ≤ C := le_trans (abs_nonneg (F q0.2)) (hFC q0.2)
    have hbound : ∀ n, ‖∫ y, g n y * F y ∂ρ - ∫ y, g0 y * F y ∂ρ‖
        ≤ C * ∫ y, ‖g n y - g0 y‖ ∂ρ := by
      intro n
      have hprod_int : Integrable (fun y ↦ g n y * F y) ρ :=
        (hg_int n).mul_bdd hFm.aestronglyMeasurable (Eventually.of_forall fun y ↦ by
          simpa [Real.norm_eq_abs] using hFC y)
      have hprod0_int : Integrable (fun y ↦ g0 y * F y) ρ :=
        hg0_int.mul_bdd hFm.aestronglyMeasurable (Eventually.of_forall fun y ↦ by
          simpa [Real.norm_eq_abs] using hFC y)
      have hsub_int : Integrable (fun y ↦ (g n y - g0 y) * F y) ρ :=
        ((hg_int n).sub hg0_int).mul_bdd hFm.aestronglyMeasurable (Eventually.of_forall fun y ↦ by
          simpa [Real.norm_eq_abs] using hFC y)
      have hdiff : ∫ y, g n y * F y ∂ρ - ∫ y, g0 y * F y ∂ρ
          = ∫ y, (g n y - g0 y) * F y ∂ρ := by
        rw [← integral_sub hprod_int hprod0_int]
        congr 1
        funext y
        ring
      rw [hdiff]
      calc
        ‖∫ y, (g n y - g0 y) * F y ∂ρ‖
            ≤ ∫ y, ‖(g n y - g0 y) * F y‖ ∂ρ := norm_integral_le_integral_norm _
        _ ≤ ∫ y, C * ‖g n y - g0 y‖ ∂ρ := by
          have hRHS_int : Integrable (fun y ↦ C * ‖g n y - g0 y‖) ρ :=
            ((hg_int n).sub hg0_int).norm.const_mul C
          refine integral_mono_ae hsub_int.norm hRHS_int ?_
          filter_upwards with y
          have hFy : ‖F y‖ ≤ C := by simpa [Real.norm_eq_abs] using hFC y
          rw [norm_mul]
          calc
            ‖g n y - g0 y‖ * ‖F y‖ = ‖F y‖ * ‖g n y - g0 y‖ := mul_comm _ _
            _ ≤ C * ‖g n y - g0 y‖ :=
              mul_le_mul_of_nonneg_right hFy (norm_nonneg (g n y - g0 y))
        _ = C * ∫ y, ‖g n y - g0 y‖ ∂ρ := integral_const_mul _ _
    have hnorm_tendsto : Tendsto (fun n ↦
        ‖∫ y, g n y * F y ∂ρ - ∫ y, g0 y * F y ∂ρ‖) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦
        norm_nonneg (∫ y, g n y * F y ∂ρ - ∫ y, g0 y * F y ∂ρ)) hbound ?_
      simpa using hnorm.const_mul C
    have hlim_int_sub : Tendsto (fun n ↦
        ∫ y, g n y * F y ∂ρ - ∫ y, g0 y * F y ∂ρ) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tendsto
    have hlim_int : Tendsto (fun n ↦ ∫ y, g n y * F y ∂ρ) atTop (𝓝 (∫ y, g0 y * F y ∂ρ)) := by
      have h := hlim_int_sub.add (tendsto_const_nhds (x := ∫ y, g0 y * F y ∂ρ))
      simpa using h
    have hTeq_ev : (fun n ↦ (κ (t n)).transitionOp F (x n)) =ᶠ[atTop]
        fun n ↦ ∫ y, g n y * F y ∂ρ := by
      filter_upwards [hpos_ev] with n hn
      have h1 := transitionOp_eq_integral_density hp_cont hp_eq hn (x n) F
      have hg_eq : (fun y ↦ (p (t n) (x n) y : ℝ) * F y) = (fun y ↦ g n y * F y) := by
        funext y
        simp [g, hn]
      rw [h1, hg_eq]
    have hlim_orig : Tendsto (fun n ↦ (κ (t n)).transitionOp F (x n)) atTop
        (𝓝 ((κ q0.1).transitionOp F q0.2)) := by
      have h0 := transitionOp_eq_integral_density hp_cont hp_eq hq0 q0.2 F
      have hlim_int' : Tendsto (fun n ↦ ∫ y, g n y * F y ∂ρ) atTop
          (𝓝 ((κ q0.1).transitionOp F q0.2)) := by
        simpa [h0, g0] using hlim_int
      exact hlim_int'.congr' hTeq_ev.symm
    exact hlim_orig
  exact hcontAt.continuousWithinAt

omit [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [BorelSpace S] in
private lemma transitionOpENNReal_eq_ofReal_transitionOp_toReal
    {κ : ℝ≥0 → Kernel S S} (hprob : ∀ t, IsMarkovKernel (κ t))
    {F : S → ℝ≥0∞} (hFm : Measurable F) {C : ℝ≥0∞} (hFC : ∀ x, F x ≤ C) (hC : C ≠ ∞)
    (t : ℝ≥0) (x : S) :
    (κ t).transitionOpENNReal F x =
      ENNReal.ofReal ((κ t).transitionOp (fun y ↦ (F y).toReal) x) := by
  have hCtop : C < ∞ := lt_top_iff_ne_top.mpr hC
  have hF_finite : ∀ y, F y ≠ ∞ := fun y ↦ ne_of_lt (lt_of_le_of_lt (hFC y) hCtop)
  have hf_meas : Measurable (fun y : S ↦ (F y).toReal) :=
    ENNReal.measurable_toReal.comp hFm
  have hnn : 0 ≤ᵐ[κ t x] (fun y : S ↦ (F y).toReal) :=
    Eventually.of_forall fun y ↦ ENNReal.toReal_nonneg
  have hmarkov : IsMarkovKernel (κ t) := hprob t
  have hprobx : IsProbabilityMeasure (κ t x) := inferInstance
  have hint : Integrable (fun y : S ↦ (F y).toReal) (κ t x) := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable C.toReal ?_
    refine Eventually.of_forall fun y ↦ ?_
    have hle : (F y).toReal ≤ C.toReal := ENNReal.toReal_mono hC (hFC y)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact hle
  have hF_eq : F = fun y : S ↦ ENNReal.ofReal ((F y).toReal) := by
    funext y
    exact (ENNReal.ofReal_toReal (hF_finite y)).symm
  calc
    (κ t).transitionOpENNReal F x = ∫⁻ y, F y ∂κ t x := by
      rw [Kernel.transitionOpENNReal]
    _ = ∫⁻ y, ENNReal.ofReal ((F y).toReal) ∂κ t x :=
      congrArg (fun g : S → ℝ≥0∞ ↦ ∫⁻ y, g y ∂κ t x) hF_eq
    _ = ENNReal.ofReal (∫ y, (F y).toReal ∂κ t x) :=
      (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ = ENNReal.ofReal ((κ t).transitionOp (fun y ↦ (F y).toReal) x) := by
      rw [Kernel.transitionOp]

omit [LocallyCompactSpace S] [T2Space S] in
/-- The version of `continuousOn_transitionOp` for functions `F : S → ℝ≥0∞` bounded by a
finite constant. -/
theorem continuousOn_transitionOpENNReal {κ : ℝ≥0 → Kernel S S} {ρ : Measure S}
    (hρ : HasContinuousPositiveDensity κ ρ) (hprob : ∀ t, IsMarkovKernel (κ t))
    {F : S → ℝ≥0∞} (hFm : Measurable F) (hFb : ∃ C : ℝ≥0, ∀ x, F x ≤ (C : ℝ≥0∞)) :
    ContinuousOn (fun q : ℝ≥0 × S ↦ (κ q.1).transitionOpENNReal F q.2) {q | 0 < q.1} := by
  obtain ⟨C, hFC⟩ := hFb
  let f : S → ℝ := fun y ↦ (F y).toReal
  have hfm : Measurable f := ENNReal.measurable_toReal.comp hFm
  have hfb : ∃ C' : ℝ, ∀ x, |f x| ≤ C' := ⟨C, fun x ↦ by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (hFC x)⟩
  have hinner : ContinuousOn (fun q : ℝ≥0 × S ↦ (κ q.1).transitionOp f q.2) {q | 0 < q.1} :=
    continuousOn_transitionOp hρ hprob hfm hfb
  have hcomp : ContinuousOn
      (fun q : ℝ≥0 × S ↦ ENNReal.ofReal ((κ q.1).transitionOp f q.2)) {q | 0 < q.1} :=
    ENNReal.continuous_ofReal.comp_continuousOn hinner
  refine hcomp.congr fun q hq ↦ ?_
  exact transitionOpENNReal_eq_ofReal_transitionOp_toReal hprob hFm hFC ENNReal.coe_ne_top q.1 q.2
