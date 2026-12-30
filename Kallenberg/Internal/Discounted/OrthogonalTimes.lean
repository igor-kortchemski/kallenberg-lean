/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.Internal.Discounted.PointCompensator
public import Kallenberg.Internal.Discounted.FundamentalMartingale
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Compensator.PredictableCriteria
public import Kallenberg.Compensator.RandomMeasures

/-! # Orthogonal times: no common jumps (helper for [kallenberg2021] 10.26) -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

set_option linter.style.longFile 0

namespace Kallenberg.Internal.Discounted

set_option linter.unusedSectionVars false
section OrthogonalTimes

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-- The strict left-limit process of an adapted càdlàg process is predictable on the predictable
σ-field. -/
lemma isStronglyPredictable_leftLim_of_adapted {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
    (hcad : ∀ ω, IsCadlag fun t => X t ω) :
    IsStronglyPredictable 𝓕 (fun t ω => Function.leftLim (fun s => X s ω) t) := by
  have hstrong : StronglyAdapted 𝓕 (fun t ω => Function.leftLim (fun s => X s ω) t) :=
    fun t => (nodeMeasurableLeftLimApply hX hcad t).stronglyMeasurable
  have hlc : ∀ ω, IsLeftContinuous fun t => Function.leftLim (fun s => X s ω) t := by
    intro ω t
    exact continuousWithinAt_Iio_iff_Iic.mpr
      (continuousWithinAt_leftLim_Iic ((hcad ω).tendsto_nhdsLT_leftLim t))
  exact isStronglyPredictable_of_isLeftContinuous hstrong hlc
where
  /-- Measurability at a fixed time of the left limit. -/
  nodeMeasurableLeftLimApply {X : ℝ≥0 → Ω → ℝ} (hX : Adapted 𝓕 X)
      (hcad : ∀ ω, IsCadlag fun t => X t ω) (t : ℝ≥0) :
      Measurable[𝓕 t] fun ω => Function.leftLim (fun s => X s ω) t := by
    let m : ℕ → ℝ≥0 := fun n => (n : ℝ≥0) + 1
    let L : ℕ → ℝ≥0 := fun n => ((Nat.ceil (m n * t) - 1 : ℕ) : ℝ≥0) / m n
    have hm : ∀ n, (0 : ℝ≥0) < m n := fun n => by positivity
    have hLle (n : ℕ) : L n ≤ t := by
      by_cases hpos : 0 < Nat.ceil (m n * t)
      · have hceil : (Nat.ceil (m n * t) : ℝ≥0) < m n * t + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hsub : ((Nat.ceil (m n * t) - 1 : ℕ) : ℝ≥0) + 1 =
            (Nat.ceil (m n * t) : ℝ≥0) := by
          have hnat : Nat.ceil (m n * t) - 1 + 1 = Nat.ceil (m n * t) :=
            Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)
          exact_mod_cast hnat
        have hlt : ((Nat.ceil (m n * t) - 1 : ℕ) : ℝ≥0) < m n * t := by
          have := hceil
          rw [← hsub] at this
          exact (add_lt_add_iff_right (1 : ℝ≥0)).mp this
        dsimp only [L]
        rw [div_le_iff₀ (hm n)]
        exact (hlt.trans_eq (mul_comm (m n) t)).le
      · have hceil0 : Nat.ceil (m n * t) = 0 := Nat.eq_zero_of_not_pos hpos
        have ht0 : t = 0 := by
          by_contra ht
          have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
          exact hpos (Nat.ceil_pos.mpr (mul_pos (hm n) htpos))
        subst t
        simp [L]
    have hLlt (n : ℕ) (ht : 0 < t) : L n < t := by
      have hceil_pos : 0 < Nat.ceil (m n * t) := Nat.ceil_pos.mpr (mul_pos (hm n) ht)
      have hceil : (Nat.ceil (m n * t) : ℝ≥0) < m n * t + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hsub : ((Nat.ceil (m n * t) - 1 : ℕ) : ℝ≥0) + 1 =
          (Nat.ceil (m n * t) : ℝ≥0) := by
        have hnat : Nat.ceil (m n * t) - 1 + 1 = Nat.ceil (m n * t) :=
          Nat.sub_add_cancel (Nat.succ_le_of_lt hceil_pos)
        exact_mod_cast hnat
      have hlt : ((Nat.ceil (m n * t) - 1 : ℕ) : ℝ≥0) < m n * t := by
        have := hceil
        rw [← hsub] at this
        exact (add_lt_add_iff_right (1 : ℝ≥0)).mp this
      dsimp only [L]
      rw [div_lt_iff₀ (hm n)]
      exact hlt.trans_eq (mul_comm (m n) t)
    have hLlow (n : ℕ) : t - 1 / m n ≤ L n := by
      rw [tsub_le_iff_right]
      by_cases hpos : 0 < Nat.ceil (m n * t)
      · have hle_t : t ≤ (Nat.ceil (m n * t) : ℝ≥0) / m n := by
          rw [le_div_iff₀ (hm n), mul_comm t]
          exact_mod_cast Nat.le_ceil (m n * t)
        have hadd : L n + 1 / m n = (Nat.ceil (m n * t) : ℝ≥0) / m n := by
          dsimp only [L]
          rw [← add_div]
          congr 1
          have hnat : Nat.ceil (m n * t) - 1 + 1 = Nat.ceil (m n * t) :=
            Nat.sub_add_cancel (Nat.succ_le_of_lt hpos)
          exact_mod_cast hnat
        rw [hadd]
        exact hle_t
      · have ht0 : t = 0 := by
          by_contra ht
          have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
          exact hpos (Nat.ceil_pos.mpr (mul_pos (hm n) htpos))
        subst t
        simp [L]
    have hLtend : Tendsto L atTop (𝓝 t) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun n => hLlow n) (fun n => hLle n)
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ≥0) / m n) atTop (𝓝 0) := by
        simpa [m] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
      simpa using (tendsto_const_nhds (x := t)).sub h1
    have hmeas_n (n : ℕ) : Measurable[𝓕 t] (fun ω => X (L n) ω) :=
      (hX (L n)).mono (𝓕.mono (hLle n)) le_rfl
    have hlim : ∀ ω, Tendsto (fun n : ℕ => X (L n) ω) atTop
        (𝓝 (Function.leftLim (fun s => X s ω) t)) := by
      intro ω
      by_cases ht : t = 0
      · subst t
        have hL0 : ∀ n, L n = 0 := by
          intro n
          dsimp only [L]
          have hceil : Nat.ceil (m n * 0) = 0 := by simp
          simp
        have hleft0 : Function.leftLim (fun s => X s ω) 0 = X 0 ω := by
          apply leftLim_eq_of_isBot
          intro b
          exact bot_le
        have hfun : (fun n : ℕ => X (L n) ω) =
            fun _ => Function.leftLim (fun s => X s ω) 0 := by
          funext n
          rw [hL0 n, hleft0]
        rw [hfun]
        exact tendsto_const_nhds
      · have htpos : 0 < t := lt_of_le_of_ne zero_le (Ne.symm ht)
        exact ((hcad ω).tendsto_nhdsLT_leftLim t).comp
          (tendsto_nhdsWithin_iff.2 ⟨hLtend, Filter.Eventually.of_forall fun n => hLlt n htpos⟩)
    exact @measurable_of_tendsto_metrizable Ω ℝ (𝓕 t) _ _ _ _
      (fun n : ℕ => fun ω : Ω => X (L n) ω)
      (fun ω : Ω => Function.leftLim (fun s => X s ω) t)
      hmeas_n (tendsto_pi_nhds.2 hlim)

omit [IsProbabilityMeasure P] in
/-- For a predictable random measure on `(0, ∞) × S`, the time marginal's point mass
`(t, ω) ↦ η ω {t}` is predictable. -/
private lemma nodeMeasurableFstSingleton
    {η : Ω → Measure (ℝ≥0 × S)} (hη_marked : IsMarkedRandomMeasure η)
    (hη_pred : IsPredictableMeasure 𝓕 η) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω => (η p.2).fst {p.1} := by
  let g : ℕ → ℝ≥0 × Ω → ℝ≥0∞ := fun n p =>
    η p.2 ({p.1} ×ˢ LocalizedSpace.seq S n)
  have hg : ∀ n, Measurable[𝓕.predictable] (g n) := by
    intro n
    let B := LocalizedSpace.seq S n
    have hB : MeasurableSet B := LocalizedSpace.measurableSet_seq n
    have hBbd : Bornology.IsBounded B := LocalizedSpace.isBounded_seq n
    have hJ := measurable_pathJump_markProcess (𝓕 := 𝓕) hη_marked hη_pred hB hBbd
    have hEq : g n = fun p : ℝ≥0 × Ω =>
        ENNReal.ofReal (pathJump (fun s => markProcess η B s p.2) p.1) := by
      funext p
      exact markProcess_singleton_eq_ofReal_pathJump hη_marked hη_pred hB hBbd p.1 p.2
    rw [hEq]
    exact ENNReal.continuous_ofReal.measurable.comp hJ
  have hfun : (fun p : ℝ≥0 × Ω => (η p.2).fst {p.1}) = fun p => ⨆ n, g n p := by
    funext p
    simp only [g]
    rw [Measure.fst_apply (measurableSet_singleton p.1)]
    have hpre : Prod.fst ⁻¹' ({p.1} : Set ℝ≥0) = ({p.1} ×ˢ Set.univ : Set (ℝ≥0 × S)) := by
      ext q
      simp
    rw [hpre]
    have hmono : Monotone fun n => ({p.1} ×ˢ LocalizedSpace.seq S n : Set (ℝ≥0 × S)) :=
      fun m n hmn => Set.prod_mono subset_rfl (LocalizedSpace.monotone_seq hmn)
    have hunion : (⋃ n, ({p.1} ×ˢ LocalizedSpace.seq S n : Set (ℝ≥0 × S))) =
        ({p.1} ×ˢ Set.univ : Set (ℝ≥0 × S)) := by
      ext q
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, hq1, _⟩
        exact ⟨hq1, trivial⟩
      · rintro ⟨hq1, _⟩
        have hq : q.2 ∈ ⋃ n, LocalizedSpace.seq S n := by
          rw [LocalizedSpace.iUnion_seq]
          exact Set.mem_univ q.2
        rcases Set.mem_iUnion.mp hq with ⟨n, hn⟩
        exact ⟨n, hq1, hn⟩
    rw [← hunion]
    exact hmono.measure_iUnion
  rw [hfun]
  exact Measurable.iSup hg

/-- For an integrable function on a product measure, the integral over `(0, r] × S` tends to the
integral over `(0, t) × S` as `r` increases to `t > 0`. -/
private lemma nodeTendsto_setIntegral_Ioc_prod_univ_nhdsLT
    {μ : Measure (ℝ≥0 × S)} {f : ℝ≥0 × S → ℝ} (hfi : Integrable f μ)
    {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun r : ℝ≥0 => ∫ p in (Set.Ioc 0 r ×ˢ (Set.univ : Set S)), f p ∂μ)
      (𝓝[<] t) (𝓝 (∫ p in (Set.Ioo 0 t ×ˢ (Set.univ : Set S)), f p ∂μ)) := by
  let s : ℝ≥0 → Set (ℝ≥0 × S) := fun r => Set.Ioc 0 r ×ˢ (Set.univ : Set S)
  let s0 : Set (ℝ≥0 × S) := Set.Ioo 0 t ×ˢ (Set.univ : Set S)
  have hsm : ∀ r, MeasurableSet (s r) := fun r => measurableSet_Ioc.prod MeasurableSet.univ
  have hs0m : MeasurableSet s0 := measurableSet_Ioo.prod MeasurableSet.univ
  have hF : ∀ r, (∫ p in s r, f p ∂μ) = ∫ p, (s r).indicator f p ∂μ :=
    fun r => (integral_indicator (hsm r)).symm
  have hG : (∫ p in s0, f p ∂μ) = ∫ p, s0.indicator f p ∂μ :=
    (integral_indicator hs0m).symm
  have hbdint : Integrable (s0.indicator (fun p => |f p|)) μ :=
    hfi.abs.indicator hs0m
  have hmeas : ∀ᶠ r in 𝓝[<] t,
      AEStronglyMeasurable ((s r).indicator f) μ :=
    Eventually.of_forall fun r => (hfi.aestronglyMeasurable.indicator (hsm r))
  have hbd : ∀ᶠ r in 𝓝[<] t,
      ∀ᵐ p ∂μ, ‖(s r).indicator f p‖ ≤ s0.indicator (fun p => |f p|) p := by
    filter_upwards [Ioo_mem_nhdsLT ht] with r hr
    refine Eventually.of_forall fun p => ?_
    by_cases hp : p ∈ s r
    · have hp0 : p ∈ s0 := ⟨⟨hp.1.1, lt_of_le_of_lt hp.1.2 hr.2⟩, hp.2⟩
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp0, Real.norm_eq_abs]
    · rw [Set.indicator_of_notMem hp, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) p
  have hlim : ∀ᵐ p ∂μ,
      Tendsto (fun r : ℝ≥0 => (s r).indicator f p) (𝓝[<] t) (𝓝 (s0.indicator f p)) := by
    refine Eventually.of_forall fun p => ?_
    by_cases hp : p ∈ s0
    · have hev : ∀ᶠ r in 𝓝[<] t, (s r).indicator f p = f p := by
        filter_upwards [Ioo_mem_nhdsLT hp.1.2] with r hr
        have hpr : p ∈ s r := ⟨⟨hp.1.1, hr.1.le⟩, hp.2⟩
        rw [Set.indicator_of_mem hpr]
      rw [Set.indicator_of_mem hp]
      exact Tendsto.congr' (Filter.EventuallyEq.symm hev) tendsto_const_nhds
    · have hev : ∀ᶠ r in 𝓝[<] t, (s r).indicator f p = 0 := by
        by_cases hp0 : 0 < p.1
        · have hle : t ≤ p.1 := by
            by_contra hlt
            have hplt : p.1 < t := lt_of_not_ge hlt
            exact hp ⟨⟨hp0, hplt⟩, Set.mem_univ p.2⟩
          filter_upwards [Ioo_mem_nhdsLT ht] with r hr
          exact Set.indicator_of_notMem
            (fun h => not_le_of_gt (lt_of_lt_of_le hr.2 hle) h.1.2) f
        · have hp0eq : p.1 = 0 := le_antisymm (le_of_not_gt hp0) zero_le
          refine Eventually.of_forall fun r => ?_
          exact Set.indicator_of_notMem
            (fun h => hp0 (by simpa [hp0eq] using h.1.1)) f
      rw [Set.indicator_of_notMem hp]
      exact Tendsto.congr' (Filter.EventuallyEq.symm hev) tendsto_const_nhds
  have hmain : Tendsto (fun r : ℝ≥0 => ∫ p, (s r).indicator f p ∂μ)
      (𝓝[<] t) (𝓝 (∫ p, s0.indicator f p ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (s0.indicator (fun p => |f p|))
      hmeas hbd hbdint hlim
  have hmain' := hmain
  rw [show (fun r : ℝ≥0 => ∫ p, (s r).indicator f p ∂μ) =
      (fun r : ℝ≥0 => ∫ p in (Set.Ioc 0 r ×ˢ (Set.univ : Set S)), f p ∂μ) from
        funext fun r => (hF r).symm] at hmain'
  rw [show (∫ p, s0.indicator f p ∂μ) =
      ∫ p in (Set.Ioo 0 t ×ˢ (Set.univ : Set S)), f p ∂μ from hG.symm] at hmain'
  exact hmain'

/-- For a fixed path, the indicator of `{τ ≤ r}` tends to the indicator of `{τ < t}` as `r`
increases to `t`. -/
private lemma nodeTendsto_indicator_tau_le_nhdsLT
    {τ : Ω → WithTop ℝ≥0} {ω : Ω} (X : Ω → ℝ) (t : ℝ≥0) :
    Tendsto (fun r : ℝ≥0 => ({ω' : Ω | τ ω' ≤ (r : WithTop ℝ≥0)}.indicator X ω))
      (𝓝[<] t) (𝓝 (({ω' : Ω | τ ω' < (t : WithTop ℝ≥0)}.indicator X ω))) := by
  by_cases h : τ ω < (t : WithTop ℝ≥0)
  · have hev : ∀ᶠ r : ℝ≥0 in 𝓝[<] t,
        ({ω' : Ω | τ ω' ≤ (r : WithTop ℝ≥0)}.indicator X ω) = X ω := by
      cases hτ : τ ω with
      | top => rw [hτ] at h; exact absurd h (not_lt_of_ge le_top)
      | coe q =>
        have hqt : q < t := WithTop.coe_lt_coe.mp (by simpa [hτ] using h)
        filter_upwards [Ioo_mem_nhdsLT hqt] with r hr
        have hle : τ ω ≤ (r : WithTop ℝ≥0) := by
          rw [hτ]; exact WithTop.coe_le_coe.mpr hr.1.le
        rw [Set.indicator_of_mem (show ω ∈ {ω' : Ω | τ ω' ≤ (r : WithTop ℝ≥0)} from hle)]
    rw [Set.indicator_of_mem (show ω ∈ {ω' : Ω | τ ω' < (t : WithTop ℝ≥0)} from h)]
    exact Tendsto.congr' (Filter.EventuallyEq.symm hev) tendsto_const_nhds
  · have hev : ∀ᶠ r : ℝ≥0 in 𝓝[<] t,
        ({ω' : Ω | τ ω' ≤ (r : WithTop ℝ≥0)}.indicator X ω) = 0 := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hnot : ¬ τ ω ≤ (r : WithTop ℝ≥0) := by
        intro hle
        exact h (lt_of_le_of_lt hle (WithTop.coe_lt_coe.mpr hr))
      rw [Set.indicator_of_notMem (show ω ∉ {ω' : Ω | τ ω' ≤ (r : WithTop ℝ≥0)} from hnot)]
    rw [Set.indicator_of_notMem (show ω ∉ {ω' : Ω | τ ω' < (t : WithTop ℝ≥0)} from h)]
    exact Tendsto.congr' (Filter.EventuallyEq.symm hev) tendsto_const_nhds

/-- At a positive time, the jump of the fundamental process is the value carried by a point at
that time minus the integral against the compensator over that time. -/
private lemma nodePathJump_fundamentalProcess_eq
    {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η : Ω → Measure (ℝ≥0 × S)}
    {U : ℝ≥0 → Ω → S → ℝ} {ω : Ω} {t : ℝ≥0}
    (hint : Integrable (fun p : ℝ≥0 × S => U p.1 ω p.2) (η ω)) (ht : 0 < t) :
    pathJump (fun s => fundamentalProcess τ χ η U s ω) t =
      (if τ ω = (t : WithTop ℝ≥0) then U t ω (χ ω) else 0) -
        ∫ p in ({t} ×ˢ (Set.univ : Set S)), U p.1 ω p.2 ∂η ω := by
  classical
  let v : ℝ := valueAtPair U τ χ ω
  let s_t : Set (ℝ≥0 × S) := Set.Ioc 0 t ×ˢ (Set.univ : Set S)
  let s_lt : Set (ℝ≥0 × S) := Set.Ioo 0 t ×ˢ (Set.univ : Set S)
  let I_t : ℝ := ∫ p in s_t, U p.1 ω p.2 ∂η ω
  let I_lt : ℝ := ∫ p in s_lt, U p.1 ω p.2 ∂η ω
  have hMtend : Tendsto (fun r : ℝ≥0 => fundamentalProcess τ χ η U r ω) (𝓝[<] t)
      (𝓝 (({ω' : Ω | τ ω' < (t : WithTop ℝ≥0)}.indicator (valueAtPair U τ χ) ω) - I_lt)) := by
    have h1 := nodeTendsto_indicator_tau_le_nhdsLT (Ω := Ω) (τ := τ) (ω := ω)
      (valueAtPair U τ χ) t
    have h2 := nodeTendsto_setIntegral_Ioc_prod_univ_nhdsLT (S := S) (μ := η ω)
      (f := fun p : ℝ≥0 × S => U p.1 ω p.2) hint ht
    have hsub := h1.sub h2
    simpa [fundamentalProcess, markedIntegral, s_t, s_lt, I_t, I_lt] using hsub
  have hleft : Function.leftLim (fun s => fundamentalProcess τ χ η U s ω) t =
      ({ω' : Ω | τ ω' < (t : WithTop ℝ≥0)}.indicator (valueAtPair U τ χ) ω) - I_lt :=
    leftLim_eq_of_tendsto (h := nhdsLT_neBot_of_exists_lt (a := t) ⟨0, ht⟩) hMtend
  let A_t : ℝ := ({ω' : Ω | τ ω' ≤ (t : WithTop ℝ≥0)}.indicator (valueAtPair U τ χ)) ω
  let A_lt : ℝ := ({ω' : Ω | τ ω' < (t : WithTop ℝ≥0)}.indicator (valueAtPair U τ χ)) ω
  let B_t : ℝ := ∫ p in s_t, U p.1 ω p.2 ∂η ω
  let B_lt : ℝ := ∫ p in s_lt, U p.1 ω p.2 ∂η ω
  have hA : A_t - A_lt = if τ ω = (t : WithTop ℝ≥0) then v else 0 := by
    rcases lt_trichotomy (τ ω) (t : WithTop ℝ≥0) with hlt | heq | hgt
    · have hle : τ ω ≤ (t : WithTop ℝ≥0) := le_of_lt hlt
      have hm_t : ω ∈ {ω' : Ω | τ ω' ≤ (t : WithTop ℝ≥0)} := hle
      have hm_lt : ω ∈ {ω' : Ω | τ ω' < (t : WithTop ℝ≥0)} := hlt
      have hnot : ¬ τ ω = (t : WithTop ℝ≥0) := ne_of_lt hlt
      dsimp only [A_t, A_lt]
      rw [Set.indicator_of_mem hm_t, Set.indicator_of_mem hm_lt, ite_eq_right hnot]
      exact sub_self _
    · have hm_t : ω ∈ {ω' : Ω | τ ω' ≤ (t : WithTop ℝ≥0)} := le_of_eq heq
      have hm_lt : ω ∉ {ω' : Ω | τ ω' < (t : WithTop ℝ≥0)} := by
        intro hmem
        exact lt_irrefl (t : WithTop ℝ≥0) (by simpa [heq] using hmem)
      dsimp only [A_t, A_lt]
      rw [Set.indicator_of_mem hm_t, Set.indicator_of_notMem hm_lt, ite_eq_left heq]
      exact sub_zero v
    · have hm_t : ω ∉ {ω' : Ω | τ ω' ≤ (t : WithTop ℝ≥0)} := by
        simpa using not_le_of_gt hgt
      have hm_lt : ω ∉ {ω' : Ω | τ ω' < (t : WithTop ℝ≥0)} := by
        simpa using not_lt_of_gt hgt
      have hnot : ¬ τ ω = (t : WithTop ℝ≥0) := ne_of_gt hgt
      dsimp only [A_t, A_lt]
      rw [Set.indicator_of_notMem hm_t, Set.indicator_of_notMem hm_lt, ite_eq_right hnot]
      exact sub_self (0 : ℝ)
  have hB : B_t - B_lt = ∫ p in ({t} ×ˢ (Set.univ : Set S)), U p.1 ω p.2 ∂η ω := by
    have hsub : s_lt ⊆ s_t := Set.prod_mono_left Set.Ioo_subset_Ioc_self
    have hdiff : s_t \ s_lt = ({t} ×ˢ (Set.univ : Set S)) := by
      ext p
      constructor
      · rintro ⟨hp, hnp⟩
        have hpt : p.1 = t := by
          have hle : p.1 ≤ t := hp.1.2
          have hnotlt : ¬ p.1 < t := fun hlt => hnp ⟨⟨hp.1.1, hlt⟩, hp.2⟩
          exact le_antisymm hle (le_of_not_gt hnotlt)
        exact ⟨hpt, hp.2⟩
      · rintro ⟨hpt, _⟩
        have hp1 : p.1 = t := hpt
        refine ⟨⟨⟨?_, ?_⟩, Set.mem_univ p.2⟩, ?_⟩
        · rw [hp1]; exact ht
        · rw [hp1]
        · intro hmem
          have hmem1 : p.1 ∈ Set.Ioo 0 t := hmem.1
          rw [hp1] at hmem1
          exact lt_irrefl t hmem1.2
    have hsdiff := setIntegral_sdiff (μ := η ω) (f := fun p : ℝ≥0 × S => U p.1 ω p.2)
      (s := s_t) (t := s_lt) (measurableSet_Ioo.prod MeasurableSet.univ)
      (hint.integrableOn) hsub
    rw [hdiff] at hsdiff
    exact hsdiff.symm
  have hfund_t : fundamentalProcess τ χ η U t ω = A_t - B_t := by
    simp only [fundamentalProcess, markedIntegral, A_t, B_t, s_t]
  have hleft' : Function.leftLim (fun s => fundamentalProcess τ χ η U s ω) t = A_lt - B_lt := by
    simpa [A_lt, B_lt, I_lt] using hleft
  have hraw : pathJump (fun s => fundamentalProcess τ χ η U s ω) t =
      (A_t - B_t) - (A_lt - B_lt) := by
    rw [pathJump, hfund_t, hleft']
  have hstep : pathJump (fun s => fundamentalProcess τ χ η U s ω) t =
      (A_t - A_lt) - (B_t - B_lt) := by
    rw [hraw]; ring
  rw [hstep, hA, hB]
  by_cases hτ : τ ω = (t : WithTop ℝ≥0)
  · rw [ite_eq_left hτ, ite_eq_left hτ]
    congr 1
    simp only [v, valueAtPair]
    rw [hτ, WithTop.untopD_coe]
  · rw [ite_eq_right hτ, ite_eq_right hτ]

/-- A nonzero jump of the fundamental process at a positive time forces either the time of the
point to equal that time or the compensator to have an atom at that time. -/
private lemma nodeEq_tau_or_fst_singleton_ne_zero_of_pathJump_ne_zero
    {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η : Ω → Measure (ℝ≥0 × S)}
    {U : ℝ≥0 → Ω → S → ℝ} {ω : Ω} {t : ℝ≥0}
    (hint : Integrable (fun p : ℝ≥0 × S => U p.1 ω p.2) (η ω))
    (ht : 0 < t)
    (hJ : pathJump (fun s => fundamentalProcess τ χ η U s ω) t ≠ 0) :
    τ ω = (t : WithTop ℝ≥0) ∨ (η ω).fst {t} ≠ 0 := by
  by_contra h
  have hτ : ¬ τ ω = (t : WithTop ℝ≥0) := fun h' => h (Or.inl h')
  have hη0 : (η ω).fst {t} = 0 := by
    have h' : ¬ (η ω).fst {t} ≠ 0 := fun h' => h (Or.inr h')
    simpa only [ne_eq, not_not] using h'

  have hformula := nodePathJump_fundamentalProcess_eq (τ := τ) (χ := χ) (η := η)
    (U := U) (ω := ω) hint ht
  rw [hformula] at hJ
  have hslice0 : η ω ({t} ×ˢ (Set.univ : Set S)) = 0 := by
    have hpre : Prod.fst ⁻¹' ({t} : Set ℝ≥0) = ({t} ×ˢ (Set.univ : Set S)) := by
      ext p; simp
    rw [← hpre, ← Measure.fst_apply (measurableSet_singleton t)]
    exact hη0
  have hint_zero : ∫ p in ({t} ×ˢ (Set.univ : Set S)), U p.1 ω p.2 ∂η ω = 0 :=
    setIntegral_measure_zero (fun p : ℝ≥0 × S => U p.1 ω p.2) hslice0
  rw [ite_eq_right hτ, hint_zero, sub_zero] at hJ
  exact hJ rfl

end OrthogonalTimes

/-- Let `(τ, χ)` and `(τ', χ')` be adapted pairs whose compensators have disjoint sets of time
atoms, with `τ' < ∞` almost surely. Then the compensator of the first pair has almost surely no mass
at the time of the second. -/
theorem ae_measure_fst_singleton_eq_zero_of_disjoint_atoms
    {Ω S S' : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    [MeasurableSpace S'] [Bornology S'] [LocalizedSpace S']
    (h𝓕 : 𝓕.IsCompleteFor P) {τ τ' : Ω → WithTop ℝ≥0} {χ : Ω → S} {χ' : Ω → S'}
    {η : Ω → Measure (ℝ≥0 × S)} {η' : Ω → Measure (ℝ≥0 × S')}
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hη' : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ' χ') η')
    (hfin' : ∀ᵐ ω ∂P, τ' ω < ⊤)
    (hdisj : ∀ᵐ ω ∂P, Disjoint (Measure.atoms (η ω).fst) (Measure.atoms (η' ω).fst)) :
    ∀ᵐ ω ∂P, (η ω).fst {(τ' ω).untopD 0} = 0 := by
  classical
  let D : Set (ℝ≥0 × Ω) := {p | (η p.2).fst {p.1} ≠ 0}
  have hη_marked : IsMarkedRandomMeasure η := hη.isMarkedRandomMeasure
  have hη_pred : IsPredictableMeasure 𝓕 η :=
    isPredictableMeasure_of_isCompensatorMeasure (P := P) hη
  have hDpred : MeasurableSet[𝓕.predictable] D := by
    have hm := nodeMeasurableFstSingleton (𝓕 := 𝓕) (η := η) hη_marked hη_pred
    have hpre : MeasurableSet ({(0 : ℝ≥0∞)}ᶜ) :=
      (measurableSet_singleton (0 : ℝ≥0∞)).compl
    convert hm hpre using 1
    ext p
    simp [D]
  let V : ℝ≥0 → Ω → S' → ℝ≥0∞ := fun s ω _ => if (s, ω) ∈ D then 1 else 0
  have hV : IsPredictableOnMarks 𝓕 V := by
    unfold IsPredictableOnMarks
    have hpre : MeasurableSet[𝓕.predictable.prod (inferInstance : MeasurableSpace S')]
        (Prod.fst ⁻¹' D) := hDpred.preimage measurable_fst
    have hind : Measurable[𝓕.predictable.prod (inferInstance : MeasurableSpace S')]
        ((Prod.fst ⁻¹' D).indicator fun _ => (1 : ℝ≥0∞)) :=
      Measurable.indicator measurable_const hpre
    convert hind using 1
    funext q
    change V q.1.1 q.1.2 q.2 = if q ∈ Prod.fst ⁻¹' D then (1 : ℝ≥0∞) else 0
    simp [V]
  have hlin := (Kallenberg.isCompensatorMeasure_iff_lintegral_eq (𝓕 := 𝓕) (P := P)
    (ξ := singlePointMeasure τ' χ') (η := η') h𝓕 hη'.source
    (isAdaptedMeasure_of_isCompensatorMeasure (P := P) hη')
    (isLocallyIntegrableMeasure_singlePointMeasure (𝓕 := 𝓕) (P := P) (τ := τ') (χ := χ'))
    hη'.isMarkedRandomMeasure (isPredictableMeasure_of_isCompensatorMeasure (P := P) hη')
    ).mp hη' V hV
  have hη_fin : ∀ᵐ ω ∂P, η ω Set.univ < ∞ :=
    ae_compensatorMeasure_univ_lt_top (𝓕 := 𝓕) (P := P) hη
  have hRHS_zero : ∀ᵐ ω ∂P, markedLIntegral V η' ω = 0 := by
    filter_upwards [hdisj, hη_fin] with ω hdisjω hfinω
    let A : Set ℝ≥0 := Measure.atoms ((η ω).fst)
    have nodeFstFinite : IsFiniteMeasure ((η ω).fst) :=
      ⟨by rw [Measure.fst_univ]; exact hfinω⟩
    have hAcount : A.Countable := @countable_atoms ℝ≥0 _ _ ((η ω).fst) nodeFstFinite
    have hAmeas : MeasurableSet A := hAcount.measurableSet
    have hAzero : (η' ω).fst A = 0 := by
      have hsing : ∀ s ∈ A, (η' ω).fst ({s} : Set ℝ≥0) = 0 := by
        intro s hs
        have hnot : s ∉ Measure.atoms ((η' ω).fst) := Set.disjoint_left.mp hdisjω hs
        by_contra hne
        exact hnot (by simpa [Measure.atoms, pos_iff_ne_zero] using hne)
      calc
        (η' ω).fst A = (η' ω).fst (⋃ s ∈ A, ({s} : Set ℝ≥0)) := by
          congr 1
          ext s
          simp
        _ = 0 := (measure_biUnion_null_iff hAcount).mpr hsing
    have hVfixed : (fun p : ℝ≥0 × S' => V p.1 ω p.2) =
        ({p : ℝ≥0 × S' | p.1 ∈ A}).indicator fun _ => (1 : ℝ≥0∞) := by
      funext p
      have hmem : p ∈ {q : ℝ≥0 × S' | q.1 ∈ A} ↔ (η ω).fst {p.1} ≠ 0 := by
        simp [A, Measure.atoms, pos_iff_ne_zero]
      by_cases h : (η ω).fst {p.1} ≠ 0
      · rw [Set.indicator_of_mem (hmem.mpr h)]
        simp [V, D, h]
      · rw [Set.indicator_of_notMem (fun h' => h (hmem.mp h'))]
        simp [V, D, h]
    have hTmeas : MeasurableSet {p : ℝ≥0 × S' | p.1 ∈ A} := measurable_fst hAmeas
    calc
      markedLIntegral V η' ω = ∫⁻ p, (fun p : ℝ≥0 × S' => V p.1 ω p.2) p ∂η' ω := rfl
      _ = ∫⁻ p, ({p : ℝ≥0 × S' | p.1 ∈ A}).indicator (fun _ => (1 : ℝ≥0∞)) p ∂η' ω := by rw [hVfixed]
      _ = η' ω {p : ℝ≥0 × S' | p.1 ∈ A} := lintegral_indicator_one hTmeas
      _ = (η' ω).fst A := (Measure.fst_apply hAmeas).symm
      _ = 0 := hAzero
  have hRHS_zero_int : ∫⁻ ω, markedLIntegral V η' ω ∂P = 0 :=
    (lintegral_eq_zero_iff' ((measurable_markedLIntegral (𝓕 := 𝓕)
      hη'.isMarkedRandomMeasure hV).aemeasurable)).mpr hRHS_zero
  let G : Ω → ℝ≥0∞ := fun ω => markedLIntegral V (singlePointMeasure τ' χ') ω
  have hGmeas : Measurable G :=
    measurable_markedLIntegral (𝓕 := 𝓕) hη'.source hV
  have hG_int_zero : ∫⁻ ω, G ω ∂P = 0 := hlin.trans hRHS_zero_int
  have hG_ae : G =ᵐ[P] 0 := (lintegral_eq_zero_iff' hGmeas.aemeasurable).mp hG_int_zero
  have hG_formula : ∀ᵐ ω ∂P,
      G ω = if ((τ' ω).untopD 0, ω) ∈ D then (1 : ℝ≥0∞) else 0 := by
    filter_upwards [hfin'] with ω hfinω
    have htop : τ' ω ≠ ⊤ := ne_of_lt hfinω
    let p0 : ℝ≥0 × S' := ((τ' ω).untopD 0, χ' ω)
    have hVsec : Measurable fun p : ℝ≥0 × S' => V p.1 ω p.2 := by
      have hDprod : MeasurableSet D :=
        Kallenberg.Internal.Compensator.node_predictable_le_product 𝓕 D hDpred
      have hsec : MeasurableSet {p : ℝ≥0 × S' | (p.1, ω) ∈ D} :=
        hDprod.preimage (measurable_fst.prodMk measurable_const)
      have heq : (fun p : ℝ≥0 × S' => V p.1 ω p.2) =
          ({p : ℝ≥0 × S' | (p.1, ω) ∈ D}).indicator (fun _ => (1 : ℝ≥0∞)) := by
        funext p
        by_cases hp : (p.1, ω) ∈ D
        · rw [Set.indicator_of_mem (show p ∈ {q : ℝ≥0 × S' | (q.1, ω) ∈ D} from hp)]
          simp [V, hp]
        · rw [Set.indicator_of_notMem (show p ∉ {q : ℝ≥0 × S' | (q.1, ω) ∈ D} from hp)]
          simp [V, hp]
      rw [heq]
      exact Measurable.indicator measurable_const hsec
    unfold G markedLIntegral
    rw [singlePointMeasure, ite_eq_right htop, lintegral_dirac' p0 hVsec]
  filter_upwards [hfin', hG_ae, hG_formula] with ω hfinω hGzero hGeq
  have hval : (if ((τ' ω).untopD 0, ω) ∈ D then (1 : ℝ≥0∞) else 0) = 0 := by
    rw [← hGeq]
    exact hGzero
  have hnotD : ((τ' ω).untopD 0, ω) ∉ D := by
    intro hmem
    have h1 : (if ((τ' ω).untopD 0, ω) ∈ D then (1 : ℝ≥0∞) else 0) = 1 :=
      ite_eq_left hmem
    rw [h1] at hval
    exact one_ne_zero hval
  simpa [D] using hnotD

/-- The processes `U_{τ, χ} 1 {τ ≤ t} - ∫_{(0, t]} U dη` of two pairs with orthogonal times have
almost surely no common jump. -/
theorem ae_pathJump_fundamentalProcess_eq_zero_of_orthogonal
    {Ω S S' : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    [MeasurableSpace S'] [Bornology S'] [LocalizedSpace S']
    (h𝓕 : 𝓕.IsCompleteFor P) {τ τ' : Ω → WithTop ℝ≥0} {χ : Ω → S} {χ' : Ω → S'}
    {η : Ω → Measure (ℝ≥0 × S)} {η' : Ω → Measure (ℝ≥0 × S')}
    (hη : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hη' : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ' χ') η')
    (hfin : ∀ᵐ ω ∂P, τ ω < ⊤) (hfin' : ∀ᵐ ω ∂P, τ' ω < ⊤)
    (hne : ∀ᵐ ω ∂P, τ ω ≠ τ' ω)
    (hdisj : ∀ᵐ ω ∂P, Disjoint (Measure.atoms (η ω).fst) (Measure.atoms (η' ω).fst))
    {U : ℝ≥0 → Ω → S → ℝ} {U' : ℝ≥0 → Ω → S' → ℝ}
    (hU : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S ↦ U p.1 ω p.2) (η ω))
    (hU' : ∀ᵐ ω ∂P, Integrable (fun p : ℝ≥0 × S' ↦ U' p.1 ω p.2) (η' ω)) :
    ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ fundamentalProcess τ χ η U s ω) t ≠ 0 →
      pathJump (fun s ↦ fundamentalProcess τ' χ' η' U' s ω) t = 0 := by
  have h1 : ∀ᵐ ω ∂P, (η ω).fst {(τ' ω).untopD 0} = 0 :=
    ae_measure_fst_singleton_eq_zero_of_disjoint_atoms h𝓕 hη hη' hfin' hdisj
  have h2 : ∀ᵐ ω ∂P, (η' ω).fst {(τ ω).untopD 0} = 0 := by
    have hdisj' : ∀ᵐ ω ∂P, Disjoint (Measure.atoms (η' ω).fst) (Measure.atoms (η ω).fst) :=
      hdisj.mono fun ω h => h.symm
    exact ae_measure_fst_singleton_eq_zero_of_disjoint_atoms (S := S') (S' := S) (χ := χ')
      (χ' := χ) (η := η') (η' := η) h𝓕 hη' hη hfin hdisj'
  filter_upwards [hne, hdisj, hU, hU', h1, h2] with ω hneω hdisjω hUω hU'ω h1ω h2ω
  intro t hJ
  by_contra hJ'
  have htpos : 0 < t := by
    rcases eq_or_ne t 0 with ht0 | htne
    · subst t
      simp [pathJump_zero] at hJ
    · exact lt_of_le_of_ne zero_le (Ne.symm htne)
  have hcase := nodeEq_tau_or_fst_singleton_ne_zero_of_pathJump_ne_zero
    (τ := τ) (χ := χ) (η := η) (U := U) (ω := ω) hUω htpos hJ
  have hcase' := nodeEq_tau_or_fst_singleton_ne_zero_of_pathJump_ne_zero
    (τ := τ') (χ := χ') (η := η') (U := U') (ω := ω) hU'ω htpos hJ'
  rcases hcase with hτt | hηt
  · rcases hcase' with hτ't | hη't
    · exact hneω (hτt.trans hτ't.symm)
    · have hu : (τ ω).untopD 0 = t := by
        rw [hτt, WithTop.untopD_coe]
      rw [hu] at h2ω
      exact hη't h2ω
  · rcases hcase' with hτ't | hη't
    · have hu : (τ' ω).untopD 0 = t := by
        rw [hτ't, WithTop.untopD_coe]
      rw [hu] at h1ω
      exact hηt h1ω
    · have hmem : t ∈ Measure.atoms ((η ω).fst) := by
        simpa [Measure.atoms, pos_iff_ne_zero] using hηt
      have hmem' : t ∈ Measure.atoms ((η' ω).fst) := by
        simpa [Measure.atoms, pos_iff_ne_zero] using hη't
      exact (Set.disjoint_left.mp hdisjω hmem) hmem'

end Kallenberg.Internal.Discounted
