/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.DiscountedDefinitions
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Topology.Order.AtTopBotIxx

/-! # Compensators of point measures: shared lemmas

Facts used by several proofs about the compensator of a single point measure: the measure itself
and its mass processes, compensator measures, measurability of càdlàg and predictable processes,
integrals and masses over the time intervals `(0, t]`, and measurability of the events before a
fixed time. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Discounted

section SinglePoint

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}

/-- A value below `⊤` is recovered from `WithTop.untopD`. -/
lemma coe_untopD_of_lt_top {x : WithTop ℝ≥0} (h : x < ⊤) :
    (((x.untopD 0) : ℝ≥0) : WithTop ℝ≥0) = x := by
  cases x with
  | top => exact absurd h (lt_irrefl ⊤)
  | coe r => rw [WithTop.untopD_coe]

/-- If a single point measure never charges time `0`, then the time of its point is positive. -/
lemma pos_of_singlePointMeasure_singleton_zero_eq_zero {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}
    (hzero : ∀ ω, singlePointMeasure τ χ ω ({0} ×ˢ Set.univ) = 0) :
    ∀ ω, 0 < τ ω := by
  intro ω
  by_contra hnot
  have hle : τ ω ≤ (0 : WithTop ℝ≥0) := not_lt.mp hnot
  have hτ0 : τ ω = 0 := le_antisymm hle bot_le
  have hne_top : τ ω ≠ ⊤ := by rw [hτ0]; exact WithTop.zero_ne_top
  have hval : singlePointMeasure τ χ ω ({0} ×ˢ (Set.univ : Set S)) = 1 := by
    rw [singlePointMeasure, ite_eq_right hne_top]
    have hmem : ((τ ω).untopD 0, χ ω) ∈ ({0} ×ˢ (Set.univ : Set S)) := by
      simp [hτ0]
    exact Measure.dirac_apply_of_mem hmem
  have h0 := hzero ω
  rw [hval] at h0
  exact one_ne_zero h0

/-- A single point measure gives mass at most one to every set. -/
lemma singlePointMeasure_apply_le_one
    {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} (ω : Ω) (s : Set (ℝ≥0 × S)) :
    singlePointMeasure τ χ ω s ≤ 1 := by
  unfold singlePointMeasure
  split_ifs
  · exact zero_le_one
  · exact (measure_mono (Set.subset_univ s)).trans_eq (by simp)

/-- The mass process of a single point measure is at most one. -/
lemma markProcess_singlePointMeasure_le_one
    {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} (B : Set S) (t : ℝ≥0) (ω : Ω) :
    markProcess (singlePointMeasure τ χ) B t ω ≤ 1 := by
  unfold markProcess
  exact (ENNReal.toReal_mono ENNReal.one_ne_top
    (singlePointMeasure_apply_le_one (τ := τ) (χ := χ) ω (Set.Ioc 0 t ×ˢ B))).trans_eq (by simp)

/-- A process bounded by one has an integrable limit under a probability measure. -/
lemma hasIntegrableLimit_of_le_one {A : ℝ≥0 → Ω → ℝ} (hA : ∀ t ω, A t ω ≤ 1) :
    HasIntegrableLimit P A := by
  unfold HasIntegrableLimit
  have hterm : ∀ ω, terminalValue A ω ≤ 1 := by
    intro ω
    refine iSup_le fun t => ?_
    simpa using ENNReal.ofReal_le_ofReal (hA t ω)
  calc ∫⁻ ω, terminalValue A ω ∂P
      ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂P := lintegral_mono hterm
    _ = 1 := by simp
    _ < ∞ := ENNReal.one_lt_top

/-- The mass process of a single point measure has an integrable limit. -/
lemma hasIntegrableLimit_markProcess_singlePointMeasure (B : Set S) :
    HasIntegrableLimit P (markProcess (singlePointMeasure τ χ) B) :=
  hasIntegrableLimit_of_le_one (markProcess_singlePointMeasure_le_one B)

/-- A single point measure is locally integrable. -/
lemma isLocallyIntegrableMeasure_singlePointMeasure [Bornology S] :
    IsLocallyIntegrableMeasure 𝓕 P (singlePointMeasure τ χ) := by
  intro B _ _
  refine ⟨fun _ _ => ⊤, isLocalizingSequence_const_top 𝓕 P, fun n => ?_⟩
  rw [stoppedProcess_const_top]
  exact hasIntegrableLimit_markProcess_singlePointMeasure B

/-- If the time of the point is positive, the mass process of a single point measure on `B` is the
indicator of the event that the point has arrived with its mark in `B`. -/
lemma markProcess_singlePointMeasure_eq_indicator {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}
    (hpos : ∀ ω, 0 < τ ω) {B : Set S} (hB : MeasurableSet B) (t : ℝ≥0) (ω : Ω) :
    markProcess (singlePointMeasure τ χ) B t ω =
      ({ω' | τ ω' ≤ (t : WithTop ℝ≥0) ∧ χ ω' ∈ B}).indicator (1 : Ω → ℝ) ω := by
  unfold markProcess
  by_cases htop : τ ω = ⊤
  · have hR' : ω ∉ {ω' | τ ω' ≤ (t : WithTop ℝ≥0) ∧ χ ω' ∈ B} := by
      intro h
      simp only [Set.mem_ofPred_eq] at h
      rw [htop] at h
      exact WithTop.not_top_le_coe t h.1
    rw [singlePointMeasure, ite_eq_left htop,
      Set.indicator_of_notMem hR' (1 : Ω → ℝ)]
    simp
  · have hlt : τ ω < ⊤ := lt_top_iff_ne_top.mpr htop
    have hx : (((τ ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) = τ ω := coe_untopD_of_lt_top hlt
    have hpos' : 0 < (τ ω).untopD 0 := by
      have h : (0 : WithTop ℝ≥0) < τ ω := hpos ω
      rw [← hx] at h
      exact WithTop.coe_lt_coe.mp h
    have hle : (τ ω).untopD 0 ≤ t ↔ τ ω ≤ (t : WithTop ℝ≥0) := by
      constructor
      · intro h
        rw [← hx]
        exact WithTop.coe_le_coe.mpr h
      · intro h
        have h' : (((τ ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := by rwa [hx]
        exact WithTop.coe_le_coe.mp h'
    rw [singlePointMeasure, ite_eq_right htop, Measure.dirac_apply' _ (measurableSet_Ioc.prod hB)]
    by_cases hmem : ((τ ω).untopD 0, χ ω) ∈ Set.Ioc 0 t ×ˢ B
    · have hR : τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B := by
        simp only [Set.mem_prod, Set.mem_Ioc] at hmem
        exact ⟨hle.mp hmem.1.2, hmem.2⟩
      have hR' : ω ∈ {ω' | τ ω' ≤ (t : WithTop ℝ≥0) ∧ χ ω' ∈ B} := hR
      rw [Set.indicator_of_mem hmem (1 : (ℝ≥0 × S) → ℝ≥0∞),
        Set.indicator_of_mem hR' (1 : Ω → ℝ)]
      simp
    · have hR : ¬ (τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B) := by
        intro h
        apply hmem
        simp only [Set.mem_prod, Set.mem_Ioc]
        exact ⟨⟨hpos', hle.mpr h.1⟩, h.2⟩
      have hR' : ω ∉ {ω' | τ ω' ≤ (t : WithTop ℝ≥0) ∧ χ ω' ∈ B} := hR
      rw [Set.indicator_of_notMem hmem (1 : (ℝ≥0 × S) → ℝ≥0∞),
        Set.indicator_of_notMem hR' (1 : Ω → ℝ)]
      simp

/-- A measurable single point measure whose point has a positive time is a marked random measure. -/
lemma isMarkedRandomMeasure_singlePointMeasure [Bornology S]
    (hpos : ∀ ω, 0 < τ ω) (hmeas : Measurable (singlePointMeasure τ χ)) :
    IsMarkedRandomMeasure (singlePointMeasure τ χ) where
  measurable := hmeas
  measure_zero := by
    intro ω
    by_cases htop : τ ω = ⊤
    · simp [singlePointMeasure, htop]
    · have hlt : τ ω < ⊤ := lt_top_iff_ne_top.mpr htop
      have hx : (((τ ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) = τ ω := coe_untopD_of_lt_top hlt
      have hpos' : 0 < (τ ω).untopD 0 := by
        have h : (0 : WithTop ℝ≥0) < τ ω := hpos ω
        rw [← hx] at h
        exact WithTop.coe_lt_coe.mp h
      have hne0 : (τ ω).untopD 0 ≠ 0 := ne_of_gt hpos'
      have hnot : ((τ ω).untopD 0, χ ω) ∉ ({0} ×ˢ (Set.univ : Set S)) := by
        simp [hne0]
      rw [singlePointMeasure, ite_eq_right htop,
        Measure.dirac_apply' _ ((measurableSet_singleton (0 : ℝ≥0)).prod MeasurableSet.univ),
        Set.indicator_of_notMem hnot (1 : (ℝ≥0 × S) → ℝ≥0∞)]
  isBoundedlyFinite := fun ω => by
    unfold singlePointMeasure
    split_ifs
    · infer_instance
    · infer_instance

end SinglePoint

section CompensatorMeasure

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] {ξ η : Ω → Measure (ℝ≥0 × S)}

/-- A random measure that has a compensator measure is adapted. -/
lemma isAdaptedMeasure_of_isCompensatorMeasure {ξ η : Ω → Measure (ℝ≥0 × S)}
    (hη : MeasureTheory.IsCompensatorMeasure 𝓕 P ξ η) : MeasureTheory.IsAdaptedMeasure 𝓕 ξ := by
  intro B hB hb
  have hc := hη.isCompensator B hB hb
  have hXA : StronglyAdapted 𝓕
      (fun t ω => markProcess ξ B t ω - markProcess η B t ω) :=
    hc.isLocalMartingale.stronglyAdapted
  have hA : StronglyAdapted 𝓕 (markProcess η B) :=
    hc.isIncreasingProcess.adapted.stronglyAdapted
  have hsum : StronglyAdapted 𝓕
      (fun t ω => (markProcess ξ B t ω - markProcess η B t ω) + markProcess η B t ω) :=
    hXA.add hA
  have hX : StronglyAdapted 𝓕 (markProcess ξ B) := by
    convert hsum using 1
    funext t ω
    simp
  exact hX.adapted

/-- A compensator measure is predictable. -/
lemma isPredictableMeasure_of_isCompensatorMeasure {ξ η : Ω → Measure (ℝ≥0 × S)}
    (hη : MeasureTheory.IsCompensatorMeasure 𝓕 P ξ η) : MeasureTheory.IsPredictableMeasure 𝓕 η :=
  fun B hB hb => (hη.isCompensator B hB hb).isPredictable

end CompensatorMeasure

section Cadlag

/-- A right-continuous function of nonnegative time is measurable. -/
lemma measurable_of_isRightContinuous {f : ℝ≥0 → ℝ} (hf : IsRightContinuous f) : Measurable f := by
  let c : ℕ → ℕ → ℝ≥0 := fun k n => ((n : ℝ≥0) + 1) / ((k : ℝ≥0) + 1)
  let a : ℕ → ℝ≥0 → ℕ := fun k s => ⌊((k : ℝ≥0) + 1) * s⌋₊
  have h1 (k : ℕ) : Measurable fun s : ℝ≥0 => f (c k (a k s)) := by
    have ha : Measurable fun s : ℝ≥0 => a k s :=
      Nat.measurable_floor.comp (measurable_id.const_mul ((k : ℝ≥0) + 1))
    have hfc : Measurable fun n : ℕ => f (c k n) := measurable_from_top
    exact hfc.comp ha
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun s => ?_)
  have h2 (k : ℕ) : s ≤ c k (a k s) := by
    simp only [c, a]
    rw [le_div_iff₀ (by positivity : (0 : ℝ≥0) < (k : ℝ≥0) + 1)]
    rw [mul_comm s]
    exact_mod_cast (Nat.lt_floor_add_one (((k : ℝ≥0) + 1) * s)).le
  have h3 (k : ℕ) : c k (a k s) ≤ s + 1 / ((k : ℝ≥0) + 1) := by
    have hk : (k : ℝ≥0) + 1 ≠ 0 := by positivity
    simp only [c, a]
    rw [div_le_iff₀ (by positivity)]
    calc
      (⌊((k : ℝ≥0) + 1) * s⌋₊ : ℝ≥0) + 1 ≤ ((k : ℝ≥0) + 1) * s + 1 := by
        have hfloor : (⌊((k : ℝ≥0) + 1) * s⌋₊ : ℝ≥0) ≤ ((k : ℝ≥0) + 1) * s :=
          Nat.floor_le (by positivity)
        exact add_le_add hfloor le_rfl
      _ = (s + 1 / ((k : ℝ≥0) + 1)) * ((k : ℝ≥0) + 1) := by
        field_simp [hk]
  have h4 : Tendsto (fun k ↦ c k (a k s)) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ h2 h3
    simpa using (tendsto_const_nhds (x := s)).add
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have h5 : ContinuousWithinAt f (Set.Ici s) s :=
    continuousWithinAt_Ioi_iff_Ici.1 (hf s)
  exact h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨h4, Filter.Eventually.of_forall h2⟩)

/-- The left limit of a càdlàg function is measurable. -/
lemma measurable_leftLim_of_isCadlag {f : ℝ≥0 → ℝ} (hf : IsCadlag f) :
    Measurable (Function.leftLim f) := by
  let u : ℕ → ℝ≥0 → ℝ≥0 := fun n t ↦ t * ((n : ℝ≥0) / ((n : ℝ≥0) + 1))
  have hu_meas (n : ℕ) : Measurable (u n) := by
    simp only [u]
    fun_prop
  have h1 (n : ℕ) : Measurable fun t : ℝ≥0 => f (u n t) := by
    exact (measurable_of_isRightContinuous hf.isRightContinuous).comp (hu_meas n)
  refine measurable_of_tendsto_metrizable h1 (tendsto_pi_nhds.2 fun t => ?_)
  by_cases ht : t = 0
  · subst ht
    have hbot : IsBot (0 : ℝ≥0) := fun _ => zero_le
    rw [leftLim_eq_of_isBot hbot]
    have hu0 : ∀ n, u n 0 = 0 := fun n => by simp [u]
    have hconst : (fun n => f (u n 0)) = fun _ => f 0 := funext fun n => by rw [hu0 n]
    rw [hconst]
    exact tendsto_const_nhds
  · have htpos : 0 < t := pos_iff_ne_zero.mpr ht
    have hu_lt (n : ℕ) : u n t < t := by
      simp only [u]
      have hfrac : (n : ℝ≥0) / ((n : ℝ≥0) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast Nat.lt_succ_self n
      have := mul_lt_mul_of_pos_left hfrac htpos
      simpa [mul_one] using this
    have hu_tend : Tendsto (fun n : ℕ => u n t) atTop (𝓝 t) := by
      have hlim : Tendsto (fun n : ℕ => (n : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 1) := by
        simpa [add_comm] using tendsto_natCast_div_add_atTop (𝕜 := ℝ≥0) (1 : ℝ≥0)
      have := (tendsto_const_nhds (x := t)).mul hlim
      simpa [u, mul_comm, mul_one] using this
    have hu_mem : Tendsto (fun n : ℕ => u n t) atTop (𝓝[<] t) :=
      tendsto_nhdsWithin_iff.2 ⟨hu_tend, Filter.Eventually.of_forall hu_lt⟩
    exact (hf.tendsto_nhdsLT_leftLim t).comp hu_mem

/-- A bound on the absolute value of a càdlàg function of nonnegative time holds for its left
limits. -/
lemma abs_leftLim_le_of_abs_le {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {C : ℝ}
    (hC : ∀ t, |f t| ≤ C) (s : ℝ≥0) : |Function.leftLim f s| ≤ C := by
  by_cases hs : s = 0
  · subst hs
    rw [leftLim_eq_of_isBot (f := f) (a := 0) (fun _ => zero_le)]
    exact hC 0
  · have hs0 : 0 < s := pos_iff_ne_zero.mpr hs
    have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
    have htend : Tendsto (fun x => |f x|) (𝓝[<] s) (𝓝 |Function.leftLim f s|) :=
      (continuous_abs.tendsto _).comp (hf.tendsto_nhdsLT_leftLim s)
    exact le_of_tendsto htend (Eventually.of_forall hC)

/-- A uniform limit of càdlàg real functions of nonnegative time is càdlàg. -/
lemma isCadlag_of_uniform_limit {f : ℕ → ℝ≥0 → ℝ} {g : ℝ≥0 → ℝ}
    (hf : ∀ n, IsCadlag (f n))
    (hconv : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ t, |f n t - g t| ≤ ε) :
    IsCadlag g := by
  have hunif_cauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ t, |f m t - f n t| ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hconv (ε / 2) (by linarith)
    refine ⟨N, fun m hm n hn t => ?_⟩
    have h1 := hN m hm t
    have h2 := hN n hn t
    calc |f m t - f n t| ≤ |f m t - g t| + |g t - f n t| := abs_sub_le _ _ _
      _ = |f m t - g t| + |f n t - g t| := by rw [abs_sub_comm (g t) (f n t)]
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
      _ = ε := by ring
  constructor
  · intro t₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hconv (ε / 4) (by linarith)
    have hright := (hf N).isRightContinuous t₀
    rw [Metric.continuousWithinAt_iff] at hright
    obtain ⟨δ, hδ, hball⟩ := hright (ε / 4) (by linarith)
    refine ⟨δ, hδ, fun x hx hdist => ?_⟩
    have h1 : dist (g x) (f N x) ≤ ε / 4 := by
      rw [Real.dist_eq, abs_sub_comm]
      exact hN N le_rfl x
    have h2 : dist (f N x) (f N t₀) < ε / 4 := hball (x := x) hx hdist
    have h3 : dist (f N t₀) (g t₀) ≤ ε / 4 := by
      rw [Real.dist_eq]
      exact hN N le_rfl t₀
    have h4 := dist_triangle4 (g x) (f N x) (f N t₀) (g t₀)
    linarith
  · intro t₀
    by_cases ht : t₀ = 0
    · subst ht
      refine ⟨g 0, ?_⟩
      have hbot : 𝓝[<] (0 : ℝ≥0) = ⊥ := by simp
      rw [hbot]
      exact tendsto_bot
    · have ht0 : 0 < t₀ := pos_iff_ne_zero.mpr ht
      have hne : (𝓝[<] t₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht0⟩
      have hcauchy : CauchySeq (fun n => Function.leftLim (f n) t₀) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := hunif_cauchy (ε / 2) (by linarith)
        refine ⟨N, fun m hm n hn => ?_⟩
        rw [Real.dist_eq]
        have hdiff : Tendsto (fun s => f m s - f n s) (𝓝[<] t₀)
            (𝓝 (Function.leftLim (f m) t₀ - Function.leftLim (f n) t₀)) :=
          (hf m).tendsto_nhdsLT_leftLim t₀ |>.sub ((hf n).tendsto_nhdsLT_leftLim t₀)
        have hnorm : Tendsto (fun s => |f m s - f n s|) (𝓝[<] t₀)
            (𝓝 |Function.leftLim (f m) t₀ - Function.leftLim (f n) t₀|) :=
          (continuous_abs.tendsto _).comp hdiff
        have hle : |Function.leftLim (f m) t₀ - Function.leftLim (f n) t₀| ≤ ε / 2 :=
          le_of_tendsto hnorm (Eventually.of_forall (fun s => hN m hm n hn s))
        linarith
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
      refine ⟨L, ?_⟩
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hconvN : ∀ᶠ n in atTop, ∀ t, |f n t - g t| ≤ ε / 4 := by
        obtain ⟨N, hN⟩ := hconv (ε / 4) (by linarith)
        exact eventually_atTop.2 ⟨N, hN⟩
      have hLN : ∀ᶠ n in atTop, |Function.leftLim (f n) t₀ - L| < ε / 4 := by
        have h := (Metric.tendsto_nhds.mp hL) (ε / 4) (by linarith)
        filter_upwards [h] with n hn
        rwa [Real.dist_eq] at hn
      obtain ⟨n, hn_conv, hn_lim⟩ := (hconvN.and hLN).exists
      have hfl : Tendsto (f n) (𝓝[<] t₀) (𝓝 (Function.leftLim (f n) t₀)) :=
        (hf n).tendsto_nhdsLT_leftLim t₀
      have hedge : ∀ᶠ s in 𝓝[<] t₀, |f n s - Function.leftLim (f n) t₀| < ε / 4 := by
        have h := (Metric.tendsto_nhds.mp hfl) (ε / 4) (by linarith)
        filter_upwards [h] with s hs
        rwa [Real.dist_eq] at hs
      filter_upwards [hedge] with s hs
      rw [Real.dist_eq]
      have h1 : |g s - f n s| ≤ ε / 4 := by
        rw [abs_sub_comm]
        exact hn_conv s
      have h3 : |Function.leftLim (f n) t₀ - L| < ε / 4 := hn_lim
      have htri1 : |g s - L| ≤ |g s - f n s| + |f n s - L| := abs_sub_le _ _ _
      have htri2 : |f n s - L| ≤ |f n s - Function.leftLim (f n) t₀| +
          |Function.leftLim (f n) t₀ - L| := abs_sub_le _ _ _
      linarith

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

private lemma tendsto_leftLim_of_cadlag {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) :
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

variable {Ω : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m}

/-- The left limits of a predictable càdlàg process form a predictable process. -/
lemma measurable_leftLim_of_isStronglyPredictable {X : ℝ≥0 → Ω → ℝ}
    (hX : MeasureTheory.IsStronglyPredictable 𝓕 X) (hcad : ∀ ω, IsCadlag fun t ↦ X t ω) :
    Measurable[𝓕.predictable]
      (Function.uncurry fun t ω ↦ Function.leftLim (fun s ↦ X s ω) t) := by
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
    exact tendsto_leftLim_of_cadlag (hcad ω) s
  exact @measurable_of_tendsto_metrizable (ℝ≥0 × Ω) ℝ 𝓕.predictable _ _ _ _
    (fun n => Function.uncurry (v n))
    (Function.uncurry fun t ω => Function.leftLim (fun s => X s ω) t)
    (fun n => hvmeas n) hlim

end Cadlag

/-- The sequence `1 / (n + 1)` of nonnegative reals is antitone. -/
lemma antitone_one_div_natCast_add_one :
    Antitone (fun n : ℕ ↦ (1 : ℝ≥0) / ((n : ℝ≥0) + 1)) := by
  apply antitone_nat_of_succ_le
  intro n
  apply one_div_le_one_div_of_le
  · positivity
  · norm_num

/-- A finite measure on a space with measurable singletons has countably many atoms. -/
lemma countable_atoms {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (a : Measure α) [IsFiniteMeasure a] : (Measure.atoms a).Countable := by
  have h := Measure.countable_meas_pos_of_disjoint_iUnion (μ := a)
    (fun s : α => measurableSet_singleton s)
    (fun s t hst => Set.disjoint_singleton.mpr hst)
  simpa [Measure.atoms] using h

section BoundedIntegrals

variable {a : Measure ℝ≥0} [IsFiniteMeasure a]

/-- A bounded measurable function is integrable on `(0, t]` for a finite measure. -/
lemma integrableOn_Ioc_of_abs_le {g : ℝ≥0 → ℝ} (hgm : Measurable g) {C : ℝ}
    (hg : ∀ t, |g t| ≤ C) (t : ℝ≥0) :
    IntegrableOn g (Set.Ioc 0 t) a := by
  refine IntegrableOn.of_bound (measure_lt_top a _) hgm.aestronglyMeasurable C ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioc (fun s _ => by
    rw [Real.norm_eq_abs]
    exact hg s)

/-- The indicator on `(0, t]` of a bounded measurable function is integrable for a finite
measure. -/
lemma integrable_indicator_Ioc_of_abs_le {g : ℝ≥0 → ℝ} (hgm : Measurable g)
    {C : ℝ} (hg : ∀ t, |g t| ≤ C) (t : ℝ≥0) :
    Integrable ((Set.Ioc 0 t).indicator g) a :=
  (integrableOn_Ioc_of_abs_le hgm hg t).integrable_indicator measurableSet_Ioc

/-- As `r` increases to `t₀ > 0`, the integral over `(0, r]` of a bounded measurable function tends
to its integral over `(0, t₀)`. -/
lemma tendsto_integral_Ioc_nhdsLT {g : ℝ≥0 → ℝ} (hgm : Measurable g)
    {C : ℝ} (hg : ∀ t, |g t| ≤ C) {t₀ : ℝ≥0} (ht₀ : 0 < t₀) :
    Tendsto (fun r => ∫ s in Set.Ioc 0 r, g s ∂a) (𝓝[<] t₀)
      (𝓝 (∫ s in Set.Ioo 0 t₀, g s ∂a)) := by
  have hF : ∀ r, (∫ s in Set.Ioc 0 r, g s ∂a) = ∫ s, (Set.Ioc 0 r).indicator g s ∂a :=
    fun r => (integral_indicator measurableSet_Ioc).symm
  have hG : (∫ s in Set.Ioo 0 t₀, g s ∂a) =
      ∫ s, (Set.Ioo 0 t₀).indicator g s ∂a :=
    (integral_indicator measurableSet_Ioo).symm
  have hbound : Integrable ((Set.Ioc 0 t₀).indicator (fun s => |g s|)) a := by
    exact integrable_indicator_Ioc_of_abs_le (a := a)
      (continuous_abs.measurable.comp hgm) (C := C)
      (fun s => by simpa using hg s) t₀
  have hmeas : ∀ᶠ r in 𝓝[<] t₀,
      AEStronglyMeasurable ((Set.Ioc 0 r).indicator g) a :=
    Eventually.of_forall (fun r => (hgm.indicator measurableSet_Ioc).aestronglyMeasurable)
  have hbd : ∀ᶠ r in 𝓝[<] t₀,
      ∀ᵐ s ∂a,
        ‖(Set.Ioc 0 r).indicator g s‖ ≤ (Set.Ioc 0 t₀).indicator (fun s => |g s|) s := by
    filter_upwards [Ioo_mem_nhdsLT ht₀] with r hr
    refine Eventually.of_forall (fun s => ?_)
    by_cases hs : s ∈ Set.Ioc 0 r
    · have hs' : s ∈ Set.Ioc 0 t₀ := Set.Ioc_subset_Ioc_right hr.2.le hs
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs', Real.norm_eq_abs]
    · rw [Set.indicator_of_notMem hs, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) s
  have hlim : ∀ᵐ s ∂a,
      Tendsto (fun r => (Set.Ioc 0 r).indicator g s) (𝓝[<] t₀)
        (𝓝 ((Set.Ioo 0 t₀).indicator g s)) := by
    refine Eventually.of_forall (fun s => ?_)
    by_cases hs : s ∈ Set.Ioo 0 t₀
    · have hev : ∀ᶠ r in 𝓝[<] t₀, (Set.Ioc 0 r).indicator g s = g s := by
        filter_upwards [Ioo_mem_nhdsLT hs.2] with r hr
        exact Set.indicator_of_mem (show s ∈ Set.Ioc 0 r from ⟨hs.1, hr.1.le⟩) g
      rw [Set.indicator_of_mem hs]
      exact Tendsto.congr' (Filter.EventuallyEq.symm hev) tendsto_const_nhds
    · have hev : ∀ᶠ r in 𝓝[<] t₀, (Set.Ioc 0 r).indicator g s = 0 := by
        by_cases hs0 : 0 < s
        · have hst : t₀ ≤ s := le_of_not_gt (fun h => hs ⟨hs0, h⟩)
          filter_upwards [Ioo_mem_nhdsLT ht₀] with r hr
          exact Set.indicator_of_notMem (fun h => not_lt_of_ge (hst.trans h.2) hr.2) g
        · exact Eventually.of_forall (fun r =>
            Set.indicator_of_notMem (fun h => hs0 h.1) g)
      rw [Set.indicator_of_notMem hs]
      exact Tendsto.congr' (Filter.EventuallyEq.symm hev) tendsto_const_nhds
  have hmain : Tendsto (fun r => ∫ s, (Set.Ioc 0 r).indicator g s ∂a) (𝓝[<] t₀)
      (𝓝 (∫ s, (Set.Ioo 0 t₀).indicator g s ∂a)) :=
    tendsto_integral_filter_of_dominated_convergence
      ((Set.Ioc 0 t₀).indicator (fun s => |g s|)) hmeas hbd hbound hlim
  rw [hG]
  exact hmain.congr' (Eventually.of_forall (fun r => (hF r).symm))

end BoundedIntegrals

section TimeMarks

variable {Ω S : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S]

/-- At a fixed sample point, a predictable function on marks is measurable in time and mark. -/
lemma measurable_prodMk_of_isPredictableOnMarks {E : Type*} [MeasurableSpace E]
    {V : ℝ≥0 → Ω → S → E}
    (hV : IsPredictableOnMarks 𝓕 V) (ω : Ω) : Measurable fun p : ℝ≥0 × S ↦ V p.1 ω p.2 := by
  have hg : Measurable[Prod.instMeasurableSpace, 𝓕.predictable]
      fun p : ℝ≥0 × S ↦ (p.1, ω) := by
    apply measurable_generateFrom
    rintro s (⟨A, _hA, rfl⟩ | ⟨i, A, _hA, rfl⟩)
    · by_cases hω : ω ∈ A
      · have hpre : (fun p : ℝ≥0 × S ↦ (p.1, ω)) ⁻¹' ({⊥} ×ˢ A) =
            ({⊥} : Set ℝ≥0) ×ˢ (Set.univ : Set S) := by
          ext p
          simp [hω]
        rw [hpre]
        exact (measurableSet_singleton (⊥ : ℝ≥0)).prod MeasurableSet.univ
      · have hpre : (fun p : ℝ≥0 × S ↦ (p.1, ω)) ⁻¹' ({⊥} ×ˢ A) = ∅ := by
          ext p
          simp [hω]
        rw [hpre]
        exact MeasurableSet.empty
    · by_cases hω : ω ∈ A
      · have hpre : (fun p : ℝ≥0 × S ↦ (p.1, ω)) ⁻¹' (Set.Ioi i ×ˢ A) =
            Set.Ioi i ×ˢ (Set.univ : Set S) := by
          ext p
          simp [hω]
        rw [hpre]
        exact measurableSet_Ioi.prod MeasurableSet.univ
      · have hpre : (fun p : ℝ≥0 × S ↦ (p.1, ω)) ⁻¹' (Set.Ioi i ×ˢ A) = ∅ := by
          ext p
          simp [hω]
        rw [hpre]
        exact MeasurableSet.empty
  have h2 : Measurable[Prod.instMeasurableSpace, (𝓕.predictable).prod inferInstance]
      fun p : ℝ≥0 × S ↦ ((p.1, ω), p.2) :=
    hg.prodMk measurable_snd
  exact hV.comp h2

/-- For a finite measure on time and mark, the mass of `(0, s]` is right-continuous in `s`. -/
lemma tendsto_measure_Ioc_prod_univ_nhdsGT {S : Type*} [MeasurableSpace S]
    (μ : Measure (ℝ≥0 × S)) (hfin : μ Set.univ < ∞) (t : ℝ≥0) :
    Tendsto (fun s : ℝ≥0 => μ (Set.Ioc 0 s ×ˢ (Set.univ : Set S))) (𝓝[>] t)
      (𝓝 (μ (Set.Ioc 0 t ×ˢ (Set.univ : Set S)))) := by
  have hInter : (⋂ r, ⋂ (_ : t < r), (Set.Ioc 0 r ×ˢ (Set.univ : Set S))) =
      Set.Ioc 0 t ×ˢ (Set.univ : Set S) := by
    ext p
    simp only [Set.mem_iInter, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true]
    constructor
    · intro h
      have hp0 : 0 < p.1 := (h (t + 1) (lt_add_one t)).1
      have hple : p.1 ≤ t := by
        by_contra hlt
        have hgt : t < p.1 := lt_of_not_ge hlt
        obtain ⟨r, htr, hrp⟩ := exists_between hgt
        exact (not_lt_of_ge (h r htr).2) hrp
      exact ⟨hp0, hple⟩
    · rintro ⟨hp0, hpt⟩ r hrt
      exact ⟨hp0, hpt.trans hrt.le⟩
  have htend := tendsto_measure_biInter_gt
    (μ := μ) (s := fun r : ℝ≥0 => Set.Ioc 0 r ×ˢ (Set.univ : Set S)) (a := t)
    (fun r _ => (measurableSet_Ioc.prod MeasurableSet.univ).nullMeasurableSet)
    (fun i j _ hij x hx => by
      rw [Set.mem_prod] at hx ⊢
      exact ⟨Set.Ioc_subset_Ioc_right hij hx.1, hx.2⟩)
    ⟨t + 1, lt_add_one t,
      ne_of_lt ((measure_mono (Set.subset_univ _)).trans_lt hfin)⟩
  simpa [hInter, Function.comp_def] using htend

/-- For a measure on time and mark with no mass at time `0`, the mass of `(0, s]` tends to
the mass of the times before `t > 0` as `s` increases to `t`. -/
lemma tendsto_measure_Ioc_prod_univ_nhdsLT {S : Type*} [MeasurableSpace S]
    (μ : Measure (ℝ≥0 × S)) (hzero : μ (({0} : Set ℝ≥0) ×ˢ Set.univ) = 0)
    {t : ℝ≥0} (ht : 0 < t) :
    Tendsto (fun s : ℝ≥0 => μ (Set.Ioc 0 s ×ˢ (Set.univ : Set S))) (𝓝[<] t)
      (𝓝 (μ (Set.Iio t ×ˢ (Set.univ : Set S)))) := by
  have hunion : (⋃ r : Set.Iio t, Set.Ioc 0 (r : ℝ≥0) ×ˢ (Set.univ : Set S)) =
      (Set.Ioi 0 ∩ Set.Iio t) ×ˢ (Set.univ : Set S) := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ioc, Set.mem_inter_iff, Set.mem_Ioi,
      Set.mem_Iio, Set.mem_univ, and_true]
    constructor
    · rintro ⟨r, hp0, hpr⟩
      exact ⟨hp0, hpr.trans_lt r.2⟩
    · rintro ⟨hp0, hpt⟩
      exact ⟨⟨p.1, hpt⟩, hp0, le_rfl⟩
  have hmono : Monotone fun r : Set.Iio t =>
      Set.Ioc 0 (r : ℝ≥0) ×ˢ (Set.univ : Set S) := by
    intro r s hrs
    exact Set.prod_mono (Set.Ioc_subset_Ioc_right hrs) (Set.Subset.refl _)
  have hsub : Tendsto (fun r : Set.Iio t => μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ (Set.univ : Set S)))
      atTop (𝓝 (μ ((Set.Ioi 0 ∩ Set.Iio t) ×ˢ (Set.univ : Set S)))) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ)
      (s := fun r : Set.Iio t => Set.Ioc 0 (r : ℝ≥0) ×ˢ (Set.univ : Set S)) hmono
    simpa [hunion, Function.comp_def] using h
  have hIio : μ (Set.Iio t ×ˢ (Set.univ : Set S)) =
      μ ((Set.Ioi 0 ∩ Set.Iio t) ×ˢ (Set.univ : Set S)) := by
    have hset : Set.Iio t = ({0} : Set ℝ≥0) ∪ (Set.Ioi 0 ∩ Set.Iio t) := by
      ext x
      simp only [Set.mem_Iio, Set.mem_union, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_Ioi]
      constructor
      · intro hx
        rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ x) with h0 | hpos
        · exact Or.inl h0.symm
        · exact Or.inr ⟨hpos, hx⟩
      · rintro (rfl | ⟨_, hx⟩)
        · exact ht
        · exact hx
    have hprod : Set.Iio t ×ˢ (Set.univ : Set S) =
        (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set S)) ∪
          ((Set.Ioi 0 ∩ Set.Iio t) ×ˢ (Set.univ : Set S)) := by
      conv_lhs => rw [hset]
      rw [Set.union_prod]
    have hdisj : Disjoint (({0} : Set ℝ≥0) ×ˢ (Set.univ : Set S))
        ((Set.Ioi 0 ∩ Set.Iio t) ×ˢ (Set.univ : Set S)) := by
      rw [Set.disjoint_left]
      intro p hp hp'
      simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true] at hp
      have h0 : 0 < p.1 := hp'.1.1
      exact h0.ne' hp
    rw [hprod, measure_union hdisj
      ((measurableSet_Ioi.inter measurableSet_Iio).prod MeasurableSet.univ), hzero, zero_add]
  have hcomp : Tendsto (fun r : Set.Iio t => μ (Set.Ioc 0 (r : ℝ≥0) ×ˢ (Set.univ : Set S)))
      atTop (𝓝 (μ (Set.Iio t ×ˢ (Set.univ : Set S)))) := by
    rw [hIio]
    exact hsub
  exact (tendsto_comp_coe_Iio_atTop
    (f := fun s : ℝ≥0 => μ (Set.Ioc 0 s ×ˢ (Set.univ : Set S))) (a := t)).mp hcomp

/-- The times after a fixed, possibly infinite, time form a measurable set of pairs. -/
lemma measurableSet_lt_coe_fst (c : WithTop ℝ≥0) :
    MeasurableSet {p : ℝ≥0 × S | c < (p.1 : WithTop ℝ≥0)} := by
  cases c with
  | top =>
    convert MeasurableSet.empty
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_top_lt
  | coe r =>
    simp only [WithTop.coe_lt_coe]
    exact measurable_fst measurableSet_Ioi

/-- Exchanging the sample point and the time is measurable into the predictable σ-field. -/
lemma measurable_swap_predictable
    (𝓕 : Filtration ℝ≥0 m) :
    Measurable[m.prod (MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0)
      (inferInstance : MeasurableSpace S)), 𝓕.predictable]
      (fun q : Ω × (ℝ≥0 × S) => (q.2.1, q.1)) := by
  apply measurable_generateFrom
  rintro s (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
  · have hpre : (fun q : Ω × (ℝ≥0 × S) => (q.2.1, q.1)) ⁻¹' ({⊥} ×ˢ A) =
        (A : Set Ω) ×ˢ (({⊥} : Set ℝ≥0) ×ˢ (Set.univ : Set S)) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩
        exact ⟨h1, h2⟩
    rw [hpre]
    exact (𝓕.le ⊥ A hA).prod ((measurableSet_singleton (⊥ : ℝ≥0)).prod MeasurableSet.univ)
  · have hpre : (fun q : Ω × (ℝ≥0 × S) => (q.2.1, q.1)) ⁻¹' (Set.Ioi i ×ˢ A) =
        (A : Set Ω) ×ˢ (Set.Ioi i ×ˢ (Set.univ : Set S)) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioi, Set.mem_univ, and_true]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩
        exact ⟨h1, h2⟩
    rw [hpre]
    exact (𝓕.le i A hA).prod (measurableSet_Ioi.prod MeasurableSet.univ)

variable [Bornology S] [LocalizedSpace S]

/-- The integral of a predictable function on marks against a marked random measure is
measurable. -/
lemma measurable_markedLIntegral
    {η : Ω → Measure (ℝ≥0 × S)} (hη : IsMarkedRandomMeasure η)
    {W : ℝ≥0 → Ω → S → ℝ≥0∞} (hW : IsPredictableOnMarks 𝓕 W) :
    Measurable fun ω => markedLIntegral W η ω := by
  let κ : Kernel Ω (ℝ≥0 × S) := ⟨η, hη.measurable⟩
  have : IsSFiniteKernel κ :=
    ProbabilityTheory.Kernel.isSFiniteKernel_of_isBoundedlyFinite κ fun ω => by
      simpa [κ] using hη.isBoundedlyFinite ω
  let f : Ω → (ℝ≥0 × S) → ℝ≥0∞ := fun ω p => W p.1 ω p.2
  have hf : Measurable (Function.uncurry f) := by
    have hmap : Measurable[m.prod (MeasurableSpace.prod (inferInstance : MeasurableSpace ℝ≥0)
        (inferInstance : MeasurableSpace S)),
        (𝓕.predictable).prod (inferInstance : MeasurableSpace S)]
        (fun q : Ω × (ℝ≥0 × S) => ((q.2.1, q.1), q.2.2)) :=
      (measurable_swap_predictable (Ω := Ω) (S := S) (m := m) 𝓕).prodMk
        (measurable_snd.comp measurable_snd)
    exact hW.comp hmap
  have hmeas := hf.lintegral_kernel_prod_right (κ := κ)
  simpa [markedLIntegral, f, κ] using hmeas

end TimeMarks

section Predictable

variable {Ω S : Type*} {m : MeasurableSpace Ω} {𝓕 : Filtration ℝ≥0 m} [MeasurableSpace S]

/-- The first coordinate `(t, ω) ↦ t` is measurable for the predictable σ-field. -/
lemma measurable_fst_predictable (𝓕 : Filtration ℝ≥0 m) :
    Measurable[𝓕.predictable] (Prod.fst : ℝ≥0 × Ω → ℝ≥0) := by
  rw [measurable_iff_comap_le]
  rw [show NNReal.measurableSpace = borel ℝ≥0 from NNReal.borelSpace.measurable_eq]
  rw [borel_eq_generateFrom_Ioi, MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro t ⟨a, ⟨u, rfl⟩, rfl⟩
  have h : Prod.fst ⁻¹' Set.Ioi u = Set.Ioi u ×ˢ (Set.univ : Set Ω) := by
    ext x; simp
  rw [h]
  exact measurableSet_predictable_Ioi_prod (𝓕 := 𝓕) (i := u) MeasurableSet.univ

/-- A deterministic function of time with a Borel-measurable trajectory is predictable. -/
lemma measurable_predictable_of_measurable_time {E : Type*} [MeasurableSpace E]
    {f : ℝ≥0 → E} (hf : Measurable f) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω => f p.1 :=
  hf.comp (measurable_fst_predictable 𝓕)

/-- A deterministic function of time with a Borel-measurable trajectory is strongly predictable. -/
lemma isStronglyPredictable_of_measurable_time {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    IsStronglyPredictable 𝓕 (fun t _ => f t) :=
  (measurable_predictable_of_measurable_time (𝓕 := 𝓕) hf).stronglyMeasurable

/-- A predictable process is measurable in time at each sample point. -/
lemma measurable_apply_of_measurable_predictable {m' : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m'} {f : ℝ≥0 → Ω → ℝ}
    (hf : Measurable[𝓕.predictable] (Function.uncurry f)) (ω : Ω) :
    Measurable (fun t : ℝ≥0 => f t ω) := by
  have hmap : Measurable[inferInstance, 𝓕.predictable] (fun t : ℝ≥0 => (t, ω)) := by
    apply measurable_generateFrom
    rintro s (⟨A, _hA, rfl⟩ | ⟨i, A, _hA, rfl⟩)
    · by_cases hω : ω ∈ A
      · have hpre : (fun t : ℝ≥0 => (t, ω)) ⁻¹' ({⊥} ×ˢ A) = {⊥} := by
          ext t; simp [hω]
        rw [hpre]; exact measurableSet_singleton ⊥
      · have hpre : (fun t : ℝ≥0 => (t, ω)) ⁻¹' ({⊥} ×ˢ A) = ∅ := by
          ext t; simp [hω]
        rw [hpre]; exact MeasurableSet.empty
    · by_cases hω : ω ∈ A
      · have hpre : (fun t : ℝ≥0 => (t, ω)) ⁻¹' (Set.Ioi i ×ˢ A) = Set.Ioi i := by
          ext t; simp [hω]
        rw [hpre]; exact measurableSet_Ioi
      · have hpre : (fun t : ℝ≥0 => (t, ω)) ⁻¹' (Set.Ioi i ×ˢ A) = ∅ := by
          ext t; simp [hω]
        rw [hpre]; exact MeasurableSet.empty
  exact hf.comp hmap

/-- The remaining mass is nonnegative when the measure has total mass at most one. -/
lemma survivalProcess_nonneg_of_measure_univ_le_one {ζ : Ω → Measure (ℝ≥0 × S)} (ω : Ω)
    (hνle : ζ ω Set.univ ≤ 1) (t : ℝ≥0) :
    0 ≤ survivalProcess ζ t ω := by
  let ν : Measure (ℝ≥0 × S) := ζ ω
  let T : Set (ℝ≥0 × S) := Set.Ioc 0 t ×ˢ Set.univ
  have hνfin : ν Set.univ < ∞ := hνle.trans_lt ENNReal.one_lt_top
  have instFinite : IsFiniteMeasure ν := ⟨hνfin⟩
  have hZdef : survivalProcess ζ t ω = 1 - ν.real T := by
    simp [ν, T, survivalProcess, markProcess, Measure.real]
  have h1 : ν.real T ≤ ν.real Set.univ := measureReal_mono (μ := ν) (Set.subset_univ T)
  have h2 : ν.real Set.univ = (ν Set.univ).toReal := rfl
  have h3 : (ν Set.univ).toReal ≤ (1 : ℝ≥0∞).toReal :=
    ENNReal.toReal_mono ENNReal.one_ne_top hνle
  have hle : ν.real T ≤ 1 := by simpa using h1.trans (h2.trans_le h3)
  linarith

/-- For a right-continuous real path, the value at `t` is bounded by the supremum over rational
times. -/
lemma enorm_le_iSup_nnrat_of_isCadlag {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (t : ℝ≥0) :
    ‖f t‖ₑ ≤ ⨆ r : ℚ≥0, ‖f (r : ℝ≥0)‖ₑ := by
  classical
  let q : ℕ → ℚ := fun n ↦
    Classical.choose (exists_rat_btwn (x := (t : ℝ)) (y := (t : ℝ) + 1 / ((n : ℝ) + 1))
      (by have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith))
  have hq (n : ℕ) : (t : ℝ) < (q n : ℝ) ∧ (q n : ℝ) < (t : ℝ) + 1 / ((n : ℝ) + 1) :=
    Classical.choose_spec (exists_rat_btwn (x := (t : ℝ))
      (y := (t : ℝ) + 1 / ((n : ℝ) + 1))
      (by have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith))
  let r : ℕ → ℚ≥0 := fun n ↦
    ⟨q n, le_of_lt (by
      have hpos : (0 : ℝ) < (q n : ℝ) :=
        lt_of_le_of_lt (NNReal.coe_nonneg t) (hq n).1
      exact_mod_cast hpos)⟩
  have hcast_lt (n : ℕ) : (t : ℝ≥0) < (r n : ℝ≥0) := by
    have h := (hq n).1
    have hr : ((r n : ℚ≥0) : ℝ) = (q n : ℝ) := rfl
    have hcoe : ((r n : ℝ≥0) : ℝ) = ((r n : ℚ≥0) : ℝ) := rfl
    rw [← NNReal.coe_lt_coe, hcoe, hr]
    exact h
  have hcast_le (n : ℕ) : (r n : ℝ≥0) ≤ t + 1 / ((n : ℝ≥0) + 1) := by
    have h := (hq n).2
    have hr : ((r n : ℚ≥0) : ℝ) = (q n : ℝ) := rfl
    have hcoe : ((r n : ℝ≥0) : ℝ) = ((r n : ℚ≥0) : ℝ) := rfl
    rw [← NNReal.coe_le_coe, hcoe, hr]
    have h1 : ((t + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) = (t : ℝ) + 1 / ((n : ℝ) + 1) := by
      simp
    rw [h1]
    exact h.le
  have htend : Tendsto (fun n : ℕ ↦ (r n : ℝ≥0)) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun n ↦ (hcast_lt n).le) hcast_le
    have hlim : Tendsto (fun n : ℕ ↦ (t : ℝ≥0) + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
    exact hlim
  have hnhds : Tendsto (fun n : ℕ ↦ (r n : ℝ≥0)) atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.2 ⟨htend, Eventually.of_forall hcast_lt⟩
  have hright_t : Tendsto f (𝓝[>] t) (𝓝 (f t)) := hf.isRightContinuous t
  have hright : Tendsto (fun n : ℕ ↦ f (r n : ℝ≥0)) atTop (𝓝 (f t)) :=
    hright_t.comp hnhds
  have hen : Tendsto (fun n : ℕ ↦ ‖f (r n : ℝ≥0)‖ₑ) atTop (𝓝 ‖f t‖ₑ) := hright.enorm
  refine le_of_tendsto hen ?_
  exact Eventually.of_forall fun n ↦ le_iSup (fun r : ℚ≥0 ↦ ‖f (r : ℝ≥0)‖ₑ) (r n)

section SinglePointIntegrals

variable {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}

/-- At each sample point, a predictable function on marks is integrable against the single point
measure. -/
lemma integrable_prodMk_singlePointMeasure
    {f : ℝ≥0 → Ω → S → ℝ} (hf : IsPredictableOnMarks 𝓕 f) (ω : Ω) :
    Integrable (fun p : ℝ≥0 × S ↦ f p.1 ω p.2) (singlePointMeasure τ χ ω) := by
  by_cases htop : τ ω = ⊤
  · have hzero : singlePointMeasure τ χ ω = 0 := by
      unfold singlePointMeasure
      rw [ite_eq_left htop]
    rw [hzero]
    exact integrable_zero_measure
  · have hdirac : singlePointMeasure τ χ ω = Measure.dirac ((τ ω).untopD 0, χ ω) := by
      unfold singlePointMeasure
      rw [ite_eq_right htop]
    rw [hdirac]
    have hmeas : StronglyMeasurable fun p : ℝ≥0 × S ↦ f p.1 ω p.2 :=
      (measurable_prodMk_of_isPredictableOnMarks hf ω).stronglyMeasurable
    exact integrable_dirac' hmeas (by simp)

/-- The marked `lintegral` of `ENNReal.ofReal ‖f‖` against a single point measure is the value of
`f` at the random pair, zeroed when the time is infinite. -/
lemma lintegral_ofReal_norm_singlePointMeasure
    {f : ℝ≥0 → Ω → S → ℝ} (hf : IsPredictableOnMarks 𝓕 f) (ω : Ω) :
    ∫⁻ p : ℝ≥0 × S, ENNReal.ofReal ‖f p.1 ω p.2‖ ∂singlePointMeasure τ χ ω =
      ENNReal.ofReal ‖{ω | τ ω < ⊤}.indicator (valueAtPair f τ χ) ω‖ := by
  classical
  have hmeas : Measurable fun p : ℝ≥0 × S ↦ ENNReal.ofReal ‖f p.1 ω p.2‖ :=
    (ENNReal.measurable_ofReal.comp
        (continuous_norm.measurable.comp (measurable_prodMk_of_isPredictableOnMarks hf ω)))
  by_cases htop : τ ω = ⊤
  · simp [singlePointMeasure, htop]
  · have hlt : τ ω < ⊤ := lt_top_iff_ne_top.mpr htop
    have hsp : singlePointMeasure τ χ ω = Measure.dirac ((τ ω).untopD 0, χ ω) := by
      unfold singlePointMeasure
      rw [ite_eq_right htop]
    rw [hsp, lintegral_dirac' ((τ ω).untopD 0, χ ω) hmeas]
    rw [Set.indicator_of_mem (show ω ∈ {ω | τ ω < ⊤} from hlt)]
    rfl

end SinglePointIntegrals

end Predictable

section TimeEvents

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → S} {η : Ω → Measure (ℝ≥0 × S)}

/-- For a single point measure with a compensator, `{τ ≤ t}` belongs to `𝓕 t`. -/
lemma measurableSet_time_le
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) (t : ℝ≥0) :
    MeasurableSet[𝓕 t] {ω | τ ω ≤ (t : WithTop ℝ≥0)} := by
  have hpos := pos_of_singlePointMeasure_singleton_zero_eq_zero (τ := τ) (χ := χ)
    hηc.source.measure_zero
  have hadapted := isAdaptedMeasure_of_isCompensatorMeasure (𝓕 := 𝓕) (P := P) hηc
  have hunion : {ω | τ ω ≤ (t : WithTop ℝ≥0)} =
      ⋃ n : ℕ, {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ LocalizedSpace.seq S n} := by
    ext ω
    constructor
    · intro h
      have hmem : χ ω ∈ ⋃ n, LocalizedSpace.seq S n := by
        rw [LocalizedSpace.iUnion_seq]; exact Set.mem_univ _
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
      exact Set.mem_iUnion.mpr ⟨n, h, hn⟩
    · intro h
      obtain ⟨n, h1, _⟩ := Set.mem_iUnion.mp h
      exact h1
  rw [hunion]
  refine MeasurableSet.iUnion fun n => ?_
  let B := LocalizedSpace.seq S n
  have hBmeas : MeasurableSet B := LocalizedSpace.measurableSet_seq n
  have hBbdd : Bornology.IsBounded B := LocalizedSpace.isBounded_seq n
  have hmeas : Measurable[𝓕 t] (markProcess (singlePointMeasure τ χ) B t) :=
    (hadapted B hBmeas hBbdd) t
  have hpre : {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B} =
      (fun ω => markProcess (singlePointMeasure τ χ) B t ω) ⁻¹' {1} := by
    ext ω
    rw [Set.mem_preimage, Set.mem_singleton_iff,
      markProcess_singlePointMeasure_eq_indicator hpos hBmeas t ω]
    by_cases h : τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B
    · have h' : ω ∈ {ω' | τ ω' ≤ (t : WithTop ℝ≥0) ∧ χ ω' ∈ B} := h
      rw [Set.indicator_of_mem h']
      exact ⟨fun _ => rfl, fun _ => h⟩
    · have h' : ω ∉ {ω' : Ω | τ ω' ≤ (t : WithTop ℝ≥0) ∧ χ ω' ∈ B} := h
      rw [Set.indicator_of_notMem h']
      exact ⟨fun hh => absurd hh h, fun hh => absurd hh (by norm_num)⟩
  rw [hpre]
  exact hmeas (measurableSet_singleton 1)

/-- For a single point measure with a compensator, `{τ ≤ t} ∩ {χ ∈ B}` belongs to `𝓕 t`. -/
lemma measurableSet_time_le_and_mark_mem
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (t : ℝ≥0) {B : Set S} (hB : MeasurableSet B) :
    MeasurableSet[𝓕 t] {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B} := by
  have hpos := pos_of_singlePointMeasure_singleton_zero_eq_zero (τ := τ) (χ := χ)
    hηc.source.measure_zero
  have hadapted := isAdaptedMeasure_of_isCompensatorMeasure (𝓕 := 𝓕) (P := P) hηc
  have hbounded : ∀ {B : Set S}, MeasurableSet B → Bornology.IsBounded B →
      MeasurableSet[𝓕 t] {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B} := by
    intro B hB hBbdd
    have hmeas : Measurable[𝓕 t] (markProcess (singlePointMeasure τ χ) B t) :=
      (hadapted B hB hBbdd) t
    have hpre : {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B} =
        (fun ω => markProcess (singlePointMeasure τ χ) B t ω) ⁻¹' {1} := by
      ext ω
      rw [Set.mem_preimage, Set.mem_singleton_iff,
        markProcess_singlePointMeasure_eq_indicator hpos hB t ω]
      by_cases h : τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B
      · have h' : ω ∈ {ω' | τ ω' ≤ (t : WithTop ℝ≥0) ∧ χ ω' ∈ B} := h
        rw [Set.indicator_of_mem h']
        exact ⟨fun _ => rfl, fun _ => h⟩
      · have h' : ω ∉ {ω' : Ω | τ ω' ≤ (t : WithTop ℝ≥0) ∧ χ ω' ∈ B} := h
        rw [Set.indicator_of_notMem h']
        exact ⟨fun hh => absurd hh h, fun hh => absurd hh (by norm_num)⟩
    rw [hpre]
    exact hmeas (measurableSet_singleton 1)
  have hunion : {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B} =
      ⋃ n : ℕ, {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B ∩ LocalizedSpace.seq S n} := by
    ext ω
    constructor
    · rintro ⟨hτ, hχB⟩
      have hmem : χ ω ∈ ⋃ n, LocalizedSpace.seq S n := by
        rw [LocalizedSpace.iUnion_seq]; exact Set.mem_univ _
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
      exact Set.mem_iUnion.mpr ⟨n, hτ, hχB, hn⟩
    · intro h
      obtain ⟨n, hτ, hχB, _⟩ := Set.mem_iUnion.mp h
      exact ⟨hτ, hχB⟩
  rw [hunion]
  refine MeasurableSet.iUnion fun n => ?_
  exact hbounded (hB.inter (LocalizedSpace.measurableSet_seq n))
    ((LocalizedSpace.isBounded_seq n).subset Set.inter_subset_right)

/-- For a single point measure with a compensator and a predictable set `G`, the event
`{τ ≤ t} ∩ {(τ, ω) ∈ G}` belongs to `𝓕 t`. -/
lemma measurableSet_time_le_and_predictable_mem
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η) (t : ℝ≥0)
    {G : Set (ℝ≥0 × Ω)} (hG : MeasurableSet[𝓕.predictable] G) :
    MeasurableSet[𝓕 t] ({ω | τ ω ≤ (t : WithTop ℝ≥0)} ∩
      {ω | ((τ ω).untopD 0, ω) ∈ G}) := by
  let s : Set Ω := {ω | τ ω ≤ (t : WithTop ℝ≥0)}
  have hs : MeasurableSet[𝓕 t] s := measurableSet_time_le hηc t
  let m' : MeasurableSpace (ℝ≥0 × Ω) :=
    { MeasurableSet' := fun G => MeasurableSet[𝓕 t] (s ∩ {ω | ((τ ω).untopD 0, ω) ∈ G})
      measurableSet_empty := by simp
      measurableSet_compl := by
        intro G hG
        have heq : s ∩ {ω | ((τ ω).untopD 0, ω) ∈ Gᶜ} =
            s \ (s ∩ {ω | ((τ ω).untopD 0, ω) ∈ G}) := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
          tauto
        rw [heq]
        exact hs.diff hG
      measurableSet_iUnion := by
        intro f hf
        have heq : s ∩ {ω | ((τ ω).untopD 0, ω) ∈ ⋃ i, f i} =
            ⋃ i, (s ∩ {ω | ((τ ω).untopD 0, ω) ∈ f i}) := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
          tauto
        rw [heq]
        exact MeasurableSet.iUnion fun i => hf i }
  have hle : 𝓕.predictable ≤ m' := by
    refine MeasurableSpace.generateFrom_le ?_
    rintro G (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
    · change MeasurableSet[𝓕 t] (s ∩ {ω | ((τ ω).untopD 0, ω) ∈ ({⊥} ×ˢ A)})
      have hEq : s ∩ {ω | ((τ ω).untopD 0, ω) ∈ ({⊥} ×ˢ A)} =
          {ω | τ ω = (0 : WithTop ℝ≥0)} ∩ A := by
        ext ω
        constructor
        · rintro ⟨hωs, hmem⟩
          have hlt : τ ω < ⊤ := lt_of_le_of_lt hωs (WithTop.coe_lt_top t)
          have hcoe := coe_untopD_of_lt_top hlt
          simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff] at hmem
          have h0 : (τ ω).untopD 0 = (0 : ℝ≥0) := by simpa using hmem.1
          refine ⟨?_, hmem.2⟩
          change τ ω = (0 : WithTop ℝ≥0)
          rw [← hcoe, h0]
          rfl
        · rintro ⟨hτ0, hA⟩
          have hτ0' : τ ω = (0 : WithTop ℝ≥0) := hτ0
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff]
          refine ⟨?_, ?_, hA⟩
          · show τ ω ≤ (t : WithTop ℝ≥0)
            rw [hτ0']
            exact bot_le
          · have h0 : ((τ ω).untopD 0 : ℝ≥0) = (⊥ : ℝ≥0) := by
              rw [hτ0']
              rfl
            exact h0
      rw [hEq]
      have hτ0_meas : MeasurableSet[𝓕 0] {ω | τ ω = (0 : WithTop ℝ≥0)} := by
        have h := measurableSet_time_le (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
          (η := η) hηc 0
        simpa using h
      have hA' : MeasurableSet[𝓕 t] A := by
        exact 𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t) A (by simpa using hA)
      exact (𝓕.mono (zero_le : (0 : ℝ≥0) ≤ t) _ hτ0_meas).inter hA'
    · change MeasurableSet[𝓕 t] (s ∩ {ω | ((τ ω).untopD 0, ω) ∈ (Set.Ioi i ×ˢ A)})
      have hEq : s ∩ {ω | ((τ ω).untopD 0, ω) ∈ (Set.Ioi i ×ˢ A)} =
          s ∩ {ω | (i : WithTop ℝ≥0) < τ ω} ∩ A := by
        ext ω
        constructor
        · rintro ⟨hωs, hmem⟩
          have hlt : τ ω < ⊤ := lt_of_le_of_lt hωs (WithTop.coe_lt_top t)
          have hcoe := coe_untopD_of_lt_top hlt
          simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioi] at hmem
          have hi : (i : WithTop ℝ≥0) < τ ω := by
            rw [← hcoe]
            exact WithTop.coe_lt_coe.mpr hmem.1
          exact ⟨⟨hωs, hi⟩, hmem.2⟩
        · rintro ⟨⟨hωs, hi⟩, hA⟩
          have hlt : τ ω < ⊤ := lt_of_le_of_lt hωs (WithTop.coe_lt_top t)
          have hcoe := coe_untopD_of_lt_top hlt
          have hi' : (i : WithTop ℝ≥0) < τ ω := hi
          simp only [Set.mem_prod, Set.mem_Ioi]
          refine ⟨hωs, ?_, hA⟩
          exact WithTop.coe_lt_coe.mp (by rw [hcoe]; exact hi')
      rw [hEq]
      rcases le_total i t with hit | hit
      · have hA_t : MeasurableSet[𝓕 t] A := 𝓕.mono hit A hA
        have hτ_le_i : MeasurableSet[𝓕 t] {ω | τ ω ≤ (i : WithTop ℝ≥0)} :=
          𝓕.mono hit _ (measurableSet_time_le hηc i)
        have hlt_i : MeasurableSet[𝓕 t] {ω | (i : WithTop ℝ≥0) < τ ω} := by
          have hset : {ω | (i : WithTop ℝ≥0) < τ ω} =
              {ω | τ ω ≤ (i : WithTop ℝ≥0)}ᶜ := by
            ext ω
            exact (lt_iff_not_ge (a := (i : WithTop ℝ≥0)) (b := τ ω))
          rw [hset]
          exact hτ_le_i.compl
        exact (hs.inter hlt_i).inter hA_t
      · have hempty : s ∩ {ω | (i : WithTop ℝ≥0) < τ ω} = ∅ := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and]
          intro hωs hi
          have hi' : (i : WithTop ℝ≥0) < τ ω := hi
          have hωs' : τ ω ≤ (t : WithTop ℝ≥0) := hωs
          exact not_lt_of_ge (le_trans hωs' (WithTop.coe_le_coe.mpr hit)) hi'
        rw [hempty, Set.empty_inter]
        exact @MeasurableSet.empty Ω (𝓕 t)
  exact (MeasurableSpace.le_def.mp hle) G hG

/-- For a single point measure with a compensator and a predictable process `V` on marks, the event
`{τ ≤ t} ∩ {V_{τ, χ} ∈ B}` belongs to `𝓕 t`. -/
lemma measurableSet_time_le_and_valueAtPair_mem {E : Type*} [MeasurableSpace E]
    {V : ℝ≥0 → Ω → S → E}
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hV : IsPredictableOnMarks 𝓕 V) (t : ℝ≥0) {B : Set E} (hB : MeasurableSet B) :
    MeasurableSet[𝓕 t] {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ valueAtPair V τ χ ω ∈ B} := by
  let s : Set Ω := {ω | τ ω ≤ (t : WithTop ℝ≥0)}
  have hs : MeasurableSet[𝓕 t] s := measurableSet_time_le hηc t
  let Ψ : Ω → (ℝ≥0 × Ω) × S := fun ω => (((τ ω).untopD 0, ω), χ ω)
  let mS : MeasurableSpace ((ℝ≥0 × Ω) × S) :=
    { MeasurableSet' := fun E => MeasurableSet[𝓕 t] (s ∩ Ψ ⁻¹' E)
      measurableSet_empty := by
        have h : Ψ ⁻¹' (∅ : Set ((ℝ≥0 × Ω) × S)) = ∅ := by ext ω; simp
        rw [h, Set.inter_empty]
        exact @MeasurableSet.empty Ω (𝓕 t)
      measurableSet_compl := by
        intro E hE
        have heq : s ∩ Ψ ⁻¹' Eᶜ = s \ (s ∩ Ψ ⁻¹' E) := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage, Set.mem_sdiff]
          tauto
        rw [heq]
        exact hs.diff hE
      measurableSet_iUnion := by
        intro f hf
        have heq : s ∩ Ψ ⁻¹' (⋃ i, f i) = ⋃ i, (s ∩ Ψ ⁻¹' f i) := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_preimage]
          tauto
        rw [heq]
        exact MeasurableSet.iUnion fun i => hf i }
  have hfst : @Measurable ((ℝ≥0 × Ω) × S) (ℝ≥0 × Ω) mS 𝓕.predictable Prod.fst := by
    intro G hG
    change MeasurableSet[𝓕 t] (s ∩ {ω | ((τ ω).untopD 0, ω) ∈ G})
    exact measurableSet_time_le_and_predictable_mem (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
      (η := η) hηc t hG
  have hsnd : @Measurable ((ℝ≥0 × Ω) × S) S mS inferInstance Prod.snd := by
    intro B hB
    change MeasurableSet[𝓕 t] (s ∩ {ω | χ ω ∈ B})
    exact measurableSet_time_le_and_mark_mem (𝓕 := 𝓕) (P := P) (τ := τ) (χ := χ)
      (η := η) hηc t hB
  have hprod : (𝓕.predictable).prod (inferInstance : MeasurableSpace S) ≤ mS := by
    rw [MeasurableSpace.prod]
    exact sup_le hfst.comap_le hsnd.comap_le
  have hE : MeasurableSet[(𝓕.predictable).prod (inferInstance : MeasurableSpace S)]
      ((fun p : (ℝ≥0 × Ω) × S => V p.1.1 p.1.2 p.2) ⁻¹' B) := hV hB
  have hmeas := (MeasurableSpace.le_def.mp hprod) _ hE
  change MeasurableSet[𝓕 t]
    (s ∩ Ψ ⁻¹' ((fun p : (ℝ≥0 × Ω) × S => V p.1.1 p.1.2 p.2) ⁻¹' B)) at hmeas
  have hset : s ∩ Ψ ⁻¹' ((fun p : (ℝ≥0 × Ω) × S => V p.1.1 p.1.2 p.2) ⁻¹' B) =
      {ω | τ ω ≤ (t : WithTop ℝ≥0) ∧ valueAtPair V τ χ ω ∈ B} := by
    ext ω
    simp [s, Ψ, valueAtPair]
  rw [← hset]
  exact hmeas

/-- For an adapted pair, a predictable process evaluated at `(τ, χ)` is measurable when `τ < ∞`
almost surely and the filtration is complete. -/
lemma measurable_valueAtPair_of_isPredictableOnMarks {E : Type*} [MeasurableSpace E]
    {V : ℝ≥0 → Ω → S → E} (h𝓕 : 𝓕.IsCompleteFor P)
    (hηc : IsCompensatorMeasure 𝓕 P (singlePointMeasure τ χ) η)
    (hV : IsPredictableOnMarks 𝓕 V)
    (hfin : ∀ᵐ ω ∂P, τ ω < ⊤) :
    Measurable (valueAtPair V τ χ) := by
  intro B hB
  let U : Set Ω := {ω | τ ω < ⊤}
  let s : ℕ → Set Ω := fun n => {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}
  have hU_eq : U = ⋃ n : ℕ, s n := by
    ext ω
    simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion, s]
    constructor
    · intro hlt
      cases hτ : τ ω with
      | top => simp [hτ] at hlt
      | coe r =>
        obtain ⟨n, hn⟩ := exists_nat_ge r
        exact ⟨n, WithTop.coe_le_coe.mpr hn⟩
    · rintro ⟨n, hn⟩
      exact lt_of_le_of_lt hn (WithTop.coe_lt_top (n : ℝ≥0))
  have hU : MeasurableSet U := by
    rw [hU_eq]
    refine MeasurableSet.iUnion fun n => ?_
    exact (𝓕.le n) _ (measurableSet_time_le hηc (n : ℝ≥0))
  have hInter : MeasurableSet (valueAtPair V τ χ ⁻¹' B ∩ U) := by
    have hEq : valueAtPair V τ χ ⁻¹' B ∩ U =
        ⋃ n : ℕ, {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) ∧ valueAtPair V τ χ ω ∈ B} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, U, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hval, hlt⟩
        cases hτ : τ ω with
        | top => simp [hτ] at hlt
        | coe r =>
          obtain ⟨n, hn⟩ := exists_nat_ge r
          exact ⟨n, WithTop.coe_le_coe.mpr hn, hval⟩
      · rintro ⟨n, hn, hval⟩
        exact ⟨hval, lt_of_le_of_lt hn (WithTop.coe_lt_top (n : ℝ≥0))⟩
    rw [hEq]
    refine MeasurableSet.iUnion fun n => ?_
    exact (𝓕.le n) _ (measurableSet_time_le_and_valueAtPair_mem hηc hV (n : ℝ≥0) hB)
  have hUc_null : P Uᶜ = 0 := by
    rw [ae_iff] at hfin
    simpa [U, Set.compl_ofPred] using hfin
  have hBad : MeasurableSet (valueAtPair V τ χ ⁻¹' B ∩ Uᶜ) := by
    refine h𝓕.isComplete.out _ ?_
    refine measure_mono_null Set.inter_subset_right hUc_null
  have hEq : valueAtPair V τ χ ⁻¹' B =
      (valueAtPair V τ χ ⁻¹' B ∩ U) ∪ (valueAtPair V τ χ ⁻¹' B ∩ Uᶜ) := by
    ext ω
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  rw [hEq]
  exact hInter.union hBad

end TimeEvents

/-- A bounded set of times lies in some interval `[0, t]`. -/
lemma exists_Icc_subset_of_isBounded {A : Set ℝ≥0} (hA : Bornology.IsBounded A) :
    ∃ t : ℝ≥0, A ⊆ Set.Icc 0 t := by
  obtain ⟨t, ht⟩ := hA.bddAbove
  exact ⟨t, fun _ hx => ⟨zero_le, ht hx⟩⟩

/-- A space in which every set is bounded is localized: the constant exhaustion by the whole space
works. -/
instance (priority := 100) instLocalizedSpaceOfBoundedSpace {S : Type*} [MeasurableSpace S]
    [Bornology S] [BoundedSpace S] : LocalizedSpace S where
  exists_seq := ⟨fun _ => Set.univ, monotone_const, fun _ => MeasurableSet.univ,
    fun _ => Bornology.IsBounded.all _, fun _ _ => ⟨0, Set.subset_univ _⟩⟩

end Kallenberg.Internal.Discounted
