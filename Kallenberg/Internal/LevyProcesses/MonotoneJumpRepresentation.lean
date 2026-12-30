/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.LevyProcesses.JumpIntegrals
public import Kallenberg.Internal.LevyProcesses.JumpSets
public import Kallenberg.Internal.LevyProcesses.NonnegativeOrthant
public import Mathlib.Order.SuccPred.IntervalSucc

/-! # Uniqueness, converse and existence for the representation of nondecreasing processes

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.IndependentIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-! ### Deterministic facts on paths and cumulative integrals -/

section JumpIntegral

variable {d : ℕ}

/-- The cumulative integral `∫_{(0, t] × univ} x m(ds dx)` of a measure on times and nonzero jumps.
-/
private noncomputable def jumpIntegral (μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
    (t : ℝ≥0) : EuclideanSpace ℝ (Fin d) :=
  ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂μ

/-- The increment of the cumulative integral is the integral over `(s, t]`. -/
private lemma jumpIntegral_sub (μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
    (hint : ∀ t, IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (Set.Ioc 0 t ×ˢ Set.univ) μ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    jumpIntegral μ t - jumpIntegral μ s =
      ∫ p in Set.Ioc s t ×ˢ Set.univ, p.2.val ∂μ := by
  have hs : MeasurableSet (Set.Ioc 0 s ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have ht : MeasurableSet (Set.Ioc s t ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hdisj : Disjoint (Set.Ioc 0 s ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d)))))
      (Set.Ioc s t ×ˢ Set.univ) := by
    rw [Set.disjoint_left]
    rintro p ⟨hp, -⟩ ⟨hp', -⟩
    exact (not_lt_of_ge hp.2) hp'.1
  have hunion : (Set.Ioc 0 s ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) ∪
      (Set.Ioc s t ×ˢ Set.univ) = Set.Ioc 0 t ×ˢ Set.univ := by
    ext p
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1.1, h1.2.trans hst⟩, h2⟩
      · exact ⟨⟨lt_of_le_of_lt (bot_le) h1.1, h1.2⟩, h2⟩
    · rintro ⟨⟨h0, ht'⟩, hpt⟩
      by_cases hsp : p.1 ≤ s
      · exact Or.inl ⟨⟨h0, hsp⟩, hpt⟩
      · exact Or.inr ⟨⟨lt_of_not_ge hsp, ht'⟩, hpt⟩
  have hIntS : IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (Set.Ioc s t ×ˢ Set.univ) μ :=
    (hint t).mono_set (by
      rintro p ⟨h1, h2⟩
      exact ⟨⟨lt_of_le_of_lt (bot_le) h1.1, h1.2⟩, h2⟩)
  have hsum := setIntegral_union hdisj ht (hint s) hIntS
  have hsplit : jumpIntegral μ t = jumpIntegral μ s +
      ∫ p in Set.Ioc s t ×ˢ Set.univ, p.2.val ∂μ := by
    rw [jumpIntegral, ← hunion, setIntegral_union hdisj ht (hint s) hIntS]
    rfl
  rw [hsplit]
  abel

/-- The cumulative integral is right-continuous. -/
private lemma tendsto_jumpIntegral_nhdsGT (μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
    (hint : ∀ t, IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (Set.Ioc 0 t ×ˢ Set.univ) μ) (t : ℝ≥0) :
    Tendsto (jumpIntegral μ) (𝓝[>] t) (𝓝 (jumpIntegral μ t)) := by
  let f : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun p ↦ p.2.val
  let A : ℝ≥0 → Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) :=
    fun u ↦ Set.Ioc 0 u ×ˢ Set.univ
  let S : ℝ≥0 → Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) :=
    fun u ↦ Set.Ioc t u ×ˢ Set.univ
  let F : ℝ≥0 → ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun u p ↦ (S u).indicator f p
  let bound : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) → ℝ :=
    (A (t + 1)).indicator (fun p ↦ ‖f p‖)
  have hAmeas : MeasurableSet (A (t + 1)) := measurableSet_Ioc.prod MeasurableSet.univ
  have hfmeas : Measurable f := JumpVector.measurable_val.comp measurable_snd
  have hbound_int : Integrable bound μ := by
    rw [integrable_indicator_iff hAmeas]
    have hnorm : IntegrableOn (fun p ↦ ‖f p‖) (A (t + 1)) μ := (hint (t + 1)).norm
    simpa [bound, f, A] using hnorm
  have hF_meas : ∀ᶠ u in 𝓝[>] t, AEStronglyMeasurable (F u) μ :=
    Eventually.of_forall fun u ↦ by
      have hSm : MeasurableSet (S u) := measurableSet_Ioc.prod MeasurableSet.univ
      exact hfmeas.aestronglyMeasurable.indicator hSm
  have h_bound : ∀ᶠ u in 𝓝[>] t, ∀ᵐ p ∂μ, ‖F u p‖ ≤ bound p := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t))] with u hu
    refine Eventually.of_forall fun p ↦ ?_
    by_cases hp : p ∈ S u
    · have hpA : p ∈ A (t + 1) :=
        ⟨⟨lt_of_le_of_lt (bot_le) hp.1.1, hp.1.2.trans hu.le⟩, hp.2⟩
      simp [F, bound, hp, hpA, f]
    · have hF0 : F u p = 0 := Set.indicator_of_notMem hp f
      rw [hF0, norm_zero]
      exact Set.indicator_nonneg (fun q _ ↦ norm_nonneg (f q)) p
  have h_lim : ∀ᵐ p ∂μ, Tendsto (fun u ↦ F u p) (𝓝[>] t) (𝓝 0) := by
    refine Eventually.of_forall fun p ↦ ?_
    by_cases htp : t < p.1
    · have hev : ∀ᶠ u in 𝓝[>] t, u < p.1 := nhdsWithin_le_nhds (Iio_mem_nhds htp)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with u hu
      have hnot : p ∉ S u := fun hp ↦ (not_lt_of_ge hp.1.2) hu
      simp [F, hnot]
    · have hle : p.1 ≤ t := le_of_not_gt htp
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun u ↦ ?_)
      have hnot : p ∉ S u := fun hp ↦ (not_lt_of_ge hle) hp.1.1
      simp [F, hnot]
  have hdc : Tendsto (fun u ↦ ∫ p, F u p ∂μ) (𝓝[>] t) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound hbound_int h_lim
  have heq : ∀ᶠ u in 𝓝[>] t, jumpIntegral μ u - jumpIntegral μ t = ∫ p, F u p ∂μ := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t))] with u hu hlt
    have hut : t ≤ u := le_of_lt hu
    rw [jumpIntegral_sub μ hint hut]
    have hSm : MeasurableSet (S u) := measurableSet_Ioc.prod MeasurableSet.univ
    exact (integral_indicator hSm).symm
  have hdiff : Tendsto (fun u ↦ jumpIntegral μ u - jumpIntegral μ t) (𝓝[>] t) (𝓝 0) :=
    hdc.congr' (heq.mono fun u hu ↦ hu.symm)
  have hsum := hdiff.add_const (jumpIntegral μ t)
  simpa [sub_add_cancel, zero_add] using hsum

/-- The cumulative integral has left limits, the integral over `(0, t)`. -/
private lemma tendsto_jumpIntegral_nhdsLT (μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
    (hint : ∀ t, IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (Set.Ioc 0 t ×ˢ Set.univ) μ) (t : ℝ≥0) :
    Tendsto (jumpIntegral μ) (𝓝[<] t)
      (𝓝 (∫ p in Set.Ioo 0 t ×ˢ Set.univ, p.2.val ∂μ)) := by
  let f : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun p ↦ p.2.val
  let A : ℝ≥0 → Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) :=
    fun u ↦ Set.Ioc 0 u ×ˢ Set.univ
  let Aoo : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := Set.Ioo 0 t ×ˢ Set.univ
  let F : ℝ≥0 → ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    fun u p ↦ (A u).indicator f p
  let g : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) :=
    Aoo.indicator f
  let bound : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) → ℝ :=
    (A t).indicator (fun p ↦ ‖f p‖)
  have hAmeas : MeasurableSet (A t) := measurableSet_Ioc.prod MeasurableSet.univ
  have hAoo : MeasurableSet Aoo := measurableSet_Ioo.prod MeasurableSet.univ
  have hfmeas : Measurable f := JumpVector.measurable_val.comp measurable_snd
  have hbound_int : Integrable bound μ := by
    rw [integrable_indicator_iff hAmeas]
    have hnorm : IntegrableOn (fun p ↦ ‖f p‖) (A t) μ := (hint t).norm
    simpa [bound, f, A] using hnorm
  have hF_meas : ∀ᶠ u in 𝓝[<] t, AEStronglyMeasurable (F u) μ :=
    Eventually.of_forall fun u ↦ by
      have hAu : MeasurableSet (A u) := measurableSet_Ioc.prod MeasurableSet.univ
      exact hfmeas.aestronglyMeasurable.indicator hAu
  have h_bound : ∀ᶠ u in 𝓝[<] t, ∀ᵐ p ∂μ, ‖F u p‖ ≤ bound p := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    refine Eventually.of_forall fun p ↦ ?_
    by_cases hp : p ∈ A u
    · have hpA : p ∈ A t :=
        ⟨⟨hp.1.1, hp.1.2.trans hu.le⟩, hp.2⟩
      simp [F, bound, hp, hpA, f]
    · have hF0 : F u p = 0 := Set.indicator_of_notMem hp f
      rw [hF0, norm_zero]
      exact Set.indicator_nonneg (fun q _ ↦ norm_nonneg (f q)) p
  have h_lim : ∀ᵐ p ∂μ, Tendsto (fun u ↦ F u p) (𝓝[<] t) (𝓝 (g p)) := by
    refine Eventually.of_forall fun p ↦ ?_
    by_cases hp0 : 0 < p.1
    · by_cases hpt : p.1 < t
      · have hev : ∀ᶠ u in 𝓝[<] t, p.1 < u := nhdsWithin_le_nhds (Ioi_mem_nhds hpt)
        have hevlt : ∀ᶠ u in 𝓝[<] t, u < t := self_mem_nhdsWithin
        refine (tendsto_const_nhds (x := g p)).congr' ?_
        filter_upwards [hev, hevlt] with u hpu hut
        have hpAu : p ∈ A u := ⟨⟨hp0, le_of_lt hpu⟩, trivial⟩
        have hpAoo : p ∈ Aoo := ⟨⟨hp0, hpt⟩, trivial⟩
        simp [F, g, hpAu, hpAoo, f]
      · have hpgt : t ≤ p.1 := le_of_not_gt hpt
        have hnotg : p ∉ Aoo := fun hp ↦ (not_lt_of_ge hpgt) hp.1.2
        refine (tendsto_const_nhds (x := g p)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hut
        have hnotu : p ∉ A u := fun hp ↦ (not_lt_of_ge hp.1.2) (hut.trans_le hpgt)
        simp [F, g, hnotu, hnotg]
    · have hpnon : ¬ 0 < p.1 := hp0
      have hnotg : p ∉ Aoo := fun hp ↦ hpnon hp.1.1
      refine (tendsto_const_nhds (x := g p)).congr' (Eventually.of_forall fun u ↦ ?_)
      have hnotu : p ∉ A u := fun hp ↦ hpnon hp.1.1
      simp [F, g, hnotu, hnotg]
  have hdc := tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound hbound_int h_lim
  rw [show ∫ p, g p ∂μ = ∫ p in Set.Ioo 0 t ×ˢ Set.univ, p.2.val ∂μ from
    integral_indicator hAoo] at hdc
  refine hdc.congr' (Eventually.of_forall fun u ↦ ?_)
  have hAu : MeasurableSet (A u) := measurableSet_Ioc.prod MeasurableSet.univ
  simpa [F, A, f, jumpIntegral] using integral_indicator hAu

/-- The cumulative integral is right-continuous with left limits. -/
private lemma isCadlag_jumpIntegral (μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
    (hint : ∀ t, IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (Set.Ioc 0 t ×ˢ Set.univ) μ) :
    IsCadlag (jumpIntegral μ) where
  isRightContinuous t := tendsto_jumpIntegral_nhdsGT μ hint t
  tendsto_nhdsLT t := ⟨_, tendsto_jumpIntegral_nhdsLT μ hint t⟩

/-- At a positive time, the jump of the cumulative integral is the integral over the fibre. -/
private lemma pathJump_jumpIntegral (μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
    (hint : ∀ t, IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (Set.Ioc 0 t ×ˢ Set.univ) μ) {s : ℝ≥0} (hs : 0 < s) :
    pathJump (jumpIntegral μ) s =
      ∫ p in ({s} ×ˢ Set.univ), p.2.val ∂μ := by
  let f : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun p ↦ p.2.val
  have instNhdsLTNeBot : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  have hleft : Function.leftLim (jumpIntegral μ) s =
      ∫ p in Set.Ioo 0 s ×ˢ Set.univ, f p ∂μ :=
    leftLim_eq_of_tendsto (tendsto_jumpIntegral_nhdsLT μ hint s)
  have hm1 : MeasurableSet (Set.Ioo 0 s ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have hm2 : MeasurableSet ({s} ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) :=
    measurableSet_singleton s |>.prod MeasurableSet.univ
  have hdisj : Disjoint (Set.Ioo 0 s ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d)))))
      ({s} ×ˢ Set.univ) := by
    rw [Set.disjoint_left]
    rintro p ⟨hp, -⟩ ⟨hp', -⟩
    exact hp.2.ne (Set.mem_singleton_iff.mp hp')
  have hunion : (Set.Ioo 0 s ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) ∪
      ({s} ×ˢ Set.univ) = Set.Ioc 0 s ×ˢ Set.univ := by
    ext p
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1.1, h1.2.le⟩, h2⟩
      · exact ⟨⟨h1 ▸ hs, h1.le⟩, h2⟩
    · rintro ⟨⟨h0, hle⟩, hp⟩
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl ⟨⟨h0, hlt⟩, hp⟩
      · exact Or.inr ⟨heq, hp⟩
  have hInt1 : IntegrableOn f (Set.Ioo 0 s ×ˢ Set.univ) μ :=
    (hint s).mono_set (by
      rintro p ⟨h1, h2⟩
      exact ⟨⟨h1.1, h1.2.le⟩, h2⟩)
  have hInt2 : IntegrableOn f ({s} ×ˢ Set.univ) μ :=
    (hint s).mono_set (by
      rintro p ⟨h1, h2⟩
      exact ⟨⟨h1 ▸ hs, h1.le⟩, h2⟩)
  have hsplit : ∫ p in Set.Ioc 0 s ×ˢ Set.univ, f p ∂μ =
      (∫ p in Set.Ioo 0 s ×ˢ Set.univ, f p ∂μ) + (∫ p in {s} ×ˢ Set.univ, f p ∂μ) := by
    rw [← hunion]
    exact setIntegral_union hdisj hm2 hInt1 hInt2
  rw [pathJump, hleft, jumpIntegral, hsplit]
  abel

/-- If the measure has no mass outside the nonnegative orthant, integrals over `(s, t]` stay in the
orthant. -/
private lemma setIntegral_mem_nonnegOrthant (μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
    (hμ : μ {p | p.2.val ∉ nonnegOrthant d} = 0) {s t : ℝ≥0}
    (hint : IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (Set.Ioc 0 t ×ˢ Set.univ) μ) :
    ∫ p in Set.Ioc s t ×ˢ Set.univ, p.2.val ∂μ ∈ nonnegOrthant d := by
  have hSint : IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (Set.Ioc s t ×ˢ Set.univ) μ :=
    hint.mono_set (by
      rintro p ⟨h1, h2⟩
      exact ⟨⟨lt_of_le_of_lt (bot_le) h1.1, h1.2⟩, h2⟩)
  have hae : ∀ᵐ p ∂μ.restrict (Set.Ioc s t ×ˢ Set.univ), p.2.val ∈ nonnegOrthant d := by
    have h0 := measure_eq_zero_iff_ae_notMem.1 hμ
    exact ae_restrict_of_ae (by
      filter_upwards [h0] with p hp
      exact not_not.mp hp)
  intro i
  have hcoord_nonneg : 0 ≤ᵐ[μ.restrict (Set.Ioc s t ×ˢ Set.univ)]
      fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val i := by
    filter_upwards [hae] with p hp
    exact hp i
  have hcoord : ∫ p in Set.Ioc s t ×ˢ Set.univ, p.2.val i ∂μ =
      (∫ p in Set.Ioc s t ×ˢ Set.univ, p.2.val ∂μ) i := by
    simpa [EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hSint
  have hnonneg : 0 ≤ ∫ p in Set.Ioc s t ×ˢ Set.univ, p.2.val i ∂μ :=
    setIntegral_nonneg_of_ae_restrict hcoord_nonneg
  exact hnonneg.trans_eq hcoord

/-- If a point measure has at most one point at a positive time and has its point `(s, v)`, then the
fibre integral is `v`. -/
private lemma setIntegral_fibre_eq_mark_of_isPointMeasure
    {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hpt : μ.IsPointMeasure)
    {s : ℝ≥0} (hle : μ ({s} ×ˢ Set.univ) ≤ 1) {v : JumpVector (EuclideanSpace ℝ (Fin d))}
    (hne : μ {(s, v)} ≠ 0) :
    ∫ p in ({s} ×ˢ Set.univ), p.2.val ∂μ = v.val := by
  let p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) := (s, v)
  obtain ⟨n, hn⟩ := hpt {p} (measurableSet_singleton p) Bornology.isBounded_singleton
  have hsubset : ({p} : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) ⊆ {s} ×ˢ Set.univ := by
    rintro q rfl
    exact ⟨rfl, trivial⟩
  have h1 := (measure_mono hsubset).trans hle
  have h2 := hne
  rw [hn] at h1 h2
  have h3 : n ≤ 1 := by exact_mod_cast h1
  have h4 : n ≠ 0 := by exact_mod_cast h2
  obtain rfl : n = 1 := by omega
  have hp1 : μ {p} = 1 := by simp [hn]
  have hfib : μ ({s} ×ˢ Set.univ) = 1 := by
    refine le_antisymm hle ?_
    rw [← hp1]
    exact measure_mono hsubset
  have hzero : μ (({s} ×ˢ Set.univ) \ {p}) = 0 := by
    rw [measure_sdiff hsubset (measurableSet_singleton p).nullMeasurableSet (by simp [hp1]),
      hfib, hp1]
    simp
  have hae : ({s} ×ˢ Set.univ) =ᵐ[μ] ({p} : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) := by
    rw [ae_eq_set]
    exact ⟨hzero, by rw [Set.sdiff_eq_empty.2 hsubset, measure_empty]⟩
  rw [Measure.restrict_congr_set hae, integral_singleton]
  have hreal : μ.real {p} = 1 := by simp [Measure.real, hp1]
  rw [hreal, one_smul]

/-- The integral over a time fibre with zero mass is `0`. -/
private lemma setIntegral_fibre_eq_zero_of_measure_zero
    {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} {s : ℝ≥0}
    (h : μ ({s} ×ˢ Set.univ) = 0) :
    ∫ p in ({s} ×ˢ Set.univ), p.2.val ∂μ = 0 := by
  rw [Measure.restrict_eq_zero.2 h]
  simp

/-- For the jump point measure of a càdlàg path, the cumulative integral has the same jumps as the
path. -/
private lemma pathJump_jumpIntegral_jumpPointMeasure
    {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hx : IsCadlag x)
    (hint : ∀ t, IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (Set.Ioc 0 t ×ˢ Set.univ) (jumpPointMeasure x)) {s : ℝ≥0} (hs : 0 < s) :
    pathJump (jumpIntegral (jumpPointMeasure x)) s = pathJump x s := by
  rw [pathJump_jumpIntegral (jumpPointMeasure x) hint hs]
  by_cases hj : pathJump x s = 0
  · have hB : MeasurableSet ({s} ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) :=
      measurableSet_singleton s |>.prod MeasurableSet.univ
    have hfib : jumpPointMeasure x ({s} ×ˢ Set.univ) = 0 := by
      by_contra hne
      obtain ⟨r, v, _, hv, hp⟩ := (jumpPointMeasure_ne_zero_iff hx hB).1 hne
      have hrs : r = s := hp.1
      rw [hrs] at hv
      have : pathJump x s ≠ 0 := by rw [hv]; exact v.2
      exact this hj
    rw [setIntegral_fibre_eq_zero_of_measure_zero hfib, hj]
  · let v : JumpVector (EuclideanSpace ℝ (Fin d)) := ⟨pathJump x s, hj⟩
    have hval : jumpPointMeasure x {(s, v)} = 1 := by
      rw [jumpPointMeasure_singleton hx (s, v)]
      have hcond : 0 < (s, v).1 ∧ pathJump x (s, v).1 = (s, v).2.val := ⟨hs, rfl⟩
      simp [hcond]
    have hne : jumpPointMeasure x {(s, v)} ≠ 0 := by simp [hval]
    have hle := jumpPointMeasure_singleton_prod_le_one hx s
    rw [setIntegral_fibre_eq_mark_of_isPointMeasure (isPointMeasure_jumpPointMeasure hx) hle hne]
    rfl

end JumpIntegral

/-! ### Almost sure integrability for an extended Poisson jump process -/

section ExistenceAux

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

omit [IsProbabilityMeasure P] in
/-- The norm integral over the small jumps up to `t` is almost surely finite under the first-order
integrability hypothesis. -/
private lemma ae_lintegral_smallJumps_lt_top
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hη : IsExtendedPoissonProcess η P)
    (hint : ∀ t : ℝ≥0, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min ‖p.2.val‖ₑ 1 ∂P.bind η < ∞)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∫⁻ p in {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) |
      p.1 ∈ Set.Ioc 0 t ∧ ‖p.2.val‖ ≤ 1}, ‖p.2.val‖ₑ ∂η ω < ∞ := by
  let g : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ := fun p ↦ min ‖p.2.val‖ₑ 1
  have hηmeas : Measurable η :=
    hη.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure.measurable
  have hnorm : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ ‖p.2.val‖ₑ :=
    measurable_enorm.comp (JumpVector.measurable_val.comp measurable_snd)
  have hg : Measurable g := hnorm.min measurable_const
  have hAmeas : MeasurableSet (Set.Ioc 0 t ×ˢ
      (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hlin : ∫⁻ ω, (∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, g p ∂η ω) ∂P =
      ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, g p ∂(P.bind η) := by
    have hbind := Measure.lintegral_bind (m := P) (μ := η) hηmeas.aemeasurable
      (hg.indicator hAmeas).aemeasurable
    simpa only [lintegral_indicator hAmeas] using hbind.symm
  have hinner_meas : Measurable fun ω ↦ ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, g p ∂η ω := by
    have h := (Measure.measurable_lintegral (hg.indicator hAmeas)).comp hηmeas
    simpa only [Function.comp_def, lintegral_indicator hAmeas] using h
  have hinner_lt : ∫⁻ ω, (∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, g p ∂η ω) ∂P < ∞ := by
    rw [hlin]
    exact hint t
  have hae_min : ∀ᵐ ω ∂P, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, g p ∂η ω < ∞ :=
    ae_lt_top hinner_meas (ne_of_lt hinner_lt)
  have hsmall_meas : MeasurableSet {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) |
      p.1 ∈ Set.Ioc 0 t ∧ ‖p.2.val‖ ≤ 1} := measurableSet_smallJumps _ t
  have hsub : {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) |
      p.1 ∈ Set.Ioc 0 t ∧ ‖p.2.val‖ ≤ 1} ⊆
      Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d)))) := by
    rintro p ⟨hp, -⟩
    exact ⟨hp, trivial⟩
  filter_upwards [hae_min] with ω hω
  have hcong : ∫⁻ p in {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) |
      p.1 ∈ Set.Ioc 0 t ∧ ‖p.2.val‖ ≤ 1}, ‖p.2.val‖ₑ ∂η ω =
      ∫⁻ p in {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) |
      p.1 ∈ Set.Ioc 0 t ∧ ‖p.2.val‖ ≤ 1}, g p ∂η ω := by
    refine setLIntegral_congr_fun hsmall_meas fun p hp ↦ ?_
    have hle : ‖p.2.val‖ₑ ≤ 1 := by
      simpa [ofReal_norm, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.2
    change ‖p.2.val‖ₑ = min ‖p.2.val‖ₑ 1
    exact (min_eq_left hle).symm
  rw [hcong]
  exact lt_of_le_of_lt (lintegral_mono_set hsub) hω

omit [IsProbabilityMeasure P] in
/-- The jump vector is almost surely integrable over each bounded time interval. -/
private lemma ae_integrableOn_jumpIntegral
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hη : IsExtendedPoissonProcess η P)
    (hint : ∀ t : ℝ≥0, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min ‖p.2.val‖ₑ 1 ∂P.bind η < ∞)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (Set.Ioc 0 t ×ˢ Set.univ) (η ω) := by
  have hfmeas : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val :=
    JumpVector.measurable_val.comp measurable_snd
  have hlarge := ae_lintegral_largeJumps_lt_top hη t
  have hsmall := ae_lintegral_smallJumps_lt_top hη hint t
  filter_upwards [hsmall, hlarge] with ω hsmallω hlargeω
  let A : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := Set.Ioc 0 t ×ˢ Set.univ
  let S : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) :=
    {p | p.1 ∈ Set.Ioc 0 t ∧ ‖p.2.val‖ ≤ 1}
  let L : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) :=
    {p | p.1 ∈ Set.Ioc 0 t ∧ 1 < ‖p.2.val‖}
  have hu : S ∪ L = A := by
    ext p
    constructor
    · rintro (hp | hp)
      · exact ⟨hp.1, trivial⟩
      · exact ⟨hp.1, trivial⟩
    · rintro ⟨hp, -⟩
      rcases le_or_gt ‖p.2.val‖ 1 with hle | hgt
      · exact Or.inl ⟨hp, hle⟩
      · exact Or.inr ⟨hp, hgt⟩
  have hdisj : Disjoint S L := by
    rw [Set.disjoint_left]
    intro p hpS hpL
    exact (not_lt_of_ge hpS.2) hpL.2
  have hLmeas : MeasurableSet L := measurableSet_largeJumps _ t
  have hnorm_meas : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ ‖p.2.val‖ₑ :=
    measurable_enorm.comp hfmeas
  have hlin : ∫⁻ p in A, ‖p.2.val‖ₑ ∂η ω =
      (∫⁻ p in S, ‖p.2.val‖ₑ ∂η ω) + (∫⁻ p in L, ‖p.2.val‖ₑ ∂η ω) := by
    rw [← hu]
    exact lintegral_union hLmeas hdisj
  have hfin : ∫⁻ p in A, ‖p.2.val‖ₑ ∂η ω < ∞ := by
    rw [hlin]
    exact ENNReal.add_lt_top.2 ⟨hsmallω, hlargeω⟩
  refine ⟨hfmeas.aestronglyMeasurable, ?_⟩
  simpa [IntegrableOn, HasFiniteIntegral, A] using hfin

omit [IsProbabilityMeasure P] in
/-- For all times together, the jump vector is almost surely integrable. -/
lemma ae_forall_integrableOn_jumpIntegral
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hη : IsExtendedPoissonProcess η P)
    (hint : ∀ t : ℝ≥0, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min ‖p.2.val‖ₑ 1 ∂P.bind η < ∞) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
        (Set.Ioc 0 t ×ˢ Set.univ) (η ω) := by
  have hnat : ∀ᵐ ω ∂P, ∀ n : ℕ,
      IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
        (Set.Ioc 0 (n : ℝ≥0) ×ˢ Set.univ) (η ω) :=
    ae_all_iff.2 fun n ↦ ae_integrableOn_jumpIntegral hη hint (n : ℝ≥0)
  filter_upwards [hnat] with ω hnatω t
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact (hnatω n).mono_set (by
    rintro p ⟨hp, hp2⟩
    exact ⟨⟨hp.1, hp.2.trans hn⟩, hp2⟩)

end ExistenceAux

/-! ### Versions of càdlàg processes -/

/-! ### Consequences of the monotone representation -/

section RepresentationAux

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- The set of jumps outside the nonnegative orthant is measurable. -/
private lemma measurableSet_jump_notMem_nonnegOrthant :
    MeasurableSet {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) | p.2.val ∉ nonnegOrthant d} := by
  have hval : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val :=
    JumpVector.measurable_val.comp measurable_snd
  exact (Kallenberg.Internal.InfinitelyDivisible.isClosed_nonnegOrthant (d := d)).measurableSet.compl.preimage hval

omit [IsProbabilityMeasure P] in
/-- If a process has the representation of `IsMonotoneRepresentation`, its increments lie in the
orthant. -/
private lemma ae_orthant_increments_of_isMonotoneRepresentation
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {a : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (h : IsMonotoneRepresentation X a η P) :
    ∀ᵐ ω ∂P, ∀ s t, s ≤ t → X t ω - X s ω ∈ nonnegOrthant d := by
  have hηmeas : Measurable η := h.isExtendedPoissonProcess.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure.measurable
  have horth : ∀ᵐ ω ∂P,
      (η ω) {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) | p.2.val ∉ nonnegOrthant d} = 0 :=
    ae_measure_eq_zero_of_bind_eq_zero hηmeas (measurableSet_jump_notMem_nonnegOrthant (d := d))
      h.measure_compl_orthant
  filter_upwards [horth, h.integrable, h.ae_eq] with ω horthω hint heq s t hst
  have heq' : ∀ u : ℝ≥0, X u ω = a u + jumpIntegral (η ω) u := by
    intro u
    simpa [jumpIntegral] using heq u
  have hsplit : X t ω - X s ω =
      (a t - a s) + ∫ p in Set.Ioc s t ×ˢ Set.univ, p.2.val ∂η ω := by
    calc
      X t ω - X s ω = (a t + jumpIntegral (η ω) t) - (a s + jumpIntegral (η ω) s) := by
        rw [heq' t, heq' s]
      _ = (a t - a s) + (jumpIntegral (η ω) t - jumpIntegral (η ω) s) := by abel
      _ = (a t - a s) + ∫ p in Set.Ioc s t ×ˢ Set.univ, p.2.val ∂η ω := by
        rw [jumpIntegral_sub (η ω) hint hst]
  rw [hsplit]
  exact add_mem_nonnegOrthant (d := d) (h.monotone_drift s t hst)
    (setIntegral_mem_nonnegOrthant (η ω) horthω (hint t))

/-- A process with a monotone representation has independent increments. -/
private lemma indepIncrements_of_isMonotoneRepresentation
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {a : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (h : IsMonotoneRepresentation X a η P) :
    HasIndepIncrements X P := by
  rw [hasIndepIncrements_iff_nat]
  intro t ht
  let B : ℕ → Set ℝ≥0 := fun i ↦ Set.Ioc (t i) (t (i + 1))
  have hηmeas : Measurable η :=
    h.isExtendedPoissonProcess.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure.measurable
  have hmarked : HasIndepMarkedMasses η P :=
    (Kallenberg.hasIndepMarkedMasses_iff_isExtendedPoissonProcess
      h.isExtendedPoissonProcess.isMarkedPointProcess).mpr h.isExtendedPoissonProcess
  have hindRestr : iIndepFun (fun i ω ↦ (η ω).restrict (B i ×ˢ Set.univ)) P :=
    Kallenberg.Internal.PointProcesses.iIndepFun_restrict_of_hasIndepMarkedMasses
      h.isExtendedPoissonProcess.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure hmarked
      (fun i ↦ measurableSet_Ioc)
      (Monotone.pairwise_disjoint_on_Ioc_succ ht)
  have hfmeas : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val :=
    JumpVector.measurable_val.comp measurable_snd
  have hindRaw := hindRestr.comp
    (fun i (ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) ↦
      ∫ p in B i ×ˢ Set.univ, p.2.val ∂ρ)
    (fun i ↦ Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure hfmeas
      (measurableSet_Ioc.prod MeasurableSet.univ))
  have hindInt : iIndepFun
      (fun i ω ↦ ∫ p in B i ×ˢ Set.univ, p.2.val ∂η ω) P := by
    refine (iIndepFun_congr
      (f := fun i ω ↦ ∫ p in B i ×ˢ Set.univ, p.2.val ∂η ω)
      (g := fun i ω ↦ ∫ p in B i ×ˢ Set.univ, p.2.val ∂((η ω).restrict (B i ×ˢ Set.univ))) ?_).mpr ?_
    · intro i
      filter_upwards with ω
      simp only [B]
      rw [Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ), Set.inter_self]
    · simpa [Function.comp_def] using hindRaw
  have hindPlus : iIndepFun
      (fun i ω ↦ (a (t (i + 1)) - a (t i)) +
        ∫ p in B i ×ˢ Set.univ, p.2.val ∂η ω) P :=
    hindInt.comp
      (fun i (y : EuclideanSpace ℝ (Fin d)) ↦ (a (t (i + 1)) - a (t i)) + y)
      (fun _ ↦ measurable_const.add measurable_id)
  refine (iIndepFun_congr (f := fun i ω ↦ X (t (i + 1)) ω - X (t i) ω)
    (g := fun i ω ↦ (a (t (i + 1)) - a (t i)) +
      ∫ p in B i ×ˢ Set.univ, p.2.val ∂η ω) ?_).mpr hindPlus
  intro i
  filter_upwards [h.integrable, h.ae_eq] with ω hint heq
  have heq' : ∀ u : ℝ≥0, X u ω = a u + jumpIntegral (η ω) u := by
    intro u
    simpa [jumpIntegral] using heq u
  have hsub := jumpIntegral_sub (η ω) hint (ht (Nat.le_succ i))
  calc
    X (t (i + 1)) ω - X (t i) ω =
        (a (t (i + 1)) + jumpIntegral (η ω) (t (i + 1))) -
          (a (t i) + jumpIntegral (η ω) (t i)) := by
      rw [heq' (t (i + 1)), heq' (t i)]
    _ = (a (t (i + 1)) - a (t i)) +
        (jumpIntegral (η ω) (t (i + 1)) - jumpIntegral (η ω) (t i)) := by abel
    _ = (a (t (i + 1)) - a (t i)) +
        ∫ p in B i ×ˢ Set.univ, p.2.val ∂η ω := by
      rw [hsub]

/-- If `η` is the jump point measure and the drift is continuous, the cumulative integral has no
extra jumps. -/
private lemma eq_jumpPointMeasure_of_representation_of_continuous
    {a : ℝ≥0 → EuclideanSpace ℝ (Fin d)} {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (ha : Continuous a) (hpt : μ.IsPointMeasure) (hbf : μ.IsBoundedlyFinite)
    (h0 : μ ({0} ×ˢ Set.univ) = 0) (hle : ∀ s, μ ({s} ×ˢ Set.univ) ≤ 1)
    (hx : IsCadlag x)
    (hint : ∀ t, IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (Set.Ioc 0 t ×ˢ Set.univ) μ)
    (heq : ∀ t, x t = a t + jumpIntegral μ t) :
    μ = jumpPointMeasure x := by
  have hxadd : ∀ s : ℝ≥0, pathJump x s =
      pathJump a s + pathJump (jumpIntegral μ) s := by
    intro s
    have hfun : (fun t ↦ x t) = fun t ↦ a t + jumpIntegral μ t := funext heq
    have hxj : pathJump x s = pathJump (fun t ↦ a t + jumpIntegral μ t) s :=
      congrArg (fun f : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ pathJump f s) hfun
    rw [hxj]
    exact pathJump_add_of_isCadlag ha.isCadlag (isCadlag_jumpIntegral μ hint) s
  refine eq_jumpPointMeasure_of_forall_pathJump hpt hbf h0 hle hx ?_ ?_
  · intro s hs v hne
    rw [hxadd s, pathJump_eq_zero_of_continuous ha s, zero_add, pathJump_jumpIntegral μ hint hs]
    exact setIntegral_fibre_eq_mark_of_isPointMeasure hpt (hle s) hne
  · intro s hs hzero
    rw [hxadd s, pathJump_eq_zero_of_continuous ha s, zero_add, pathJump_jumpIntegral μ hint hs,
      setIntegral_fibre_eq_zero_of_measure_zero hzero]

end RepresentationAux

/-! ### Uniqueness of the monotone representation -/

section Uniqueness

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

omit [IsProbabilityMeasure P] in
/-- A path given by a monotone representation is almost surely càdlàg. -/
private lemma isCadlag_of_isMonotoneRepresentation
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {a : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (h : IsMonotoneRepresentation X a η P) :
    ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω := by
  filter_upwards [h.integrable, h.ae_eq] with ω hint heq
  have hfun : (fun t ↦ X t ω) = fun t ↦ a t + jumpIntegral (η ω) t := by
    funext t
    rw [heq t]
    rfl
  rw [hfun]
  exact h.isCadlag_drift.add (isCadlag_jumpIntegral (η ω) hint)

/-- [kallenberg2021], Theorem 16.3 (ii), uniqueness, made precise: two representations of two
versions of a non-decreasing process, where the point processes are the jump point processes, have
the same function `a` and, almost surely, the same point process. -/
theorem isMonotoneRepresentation_unique {X X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {a a' : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    {η η' : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hversion : IsVersion P X X')
    (h : IsMonotoneRepresentation X a η P) (hjump : ∀ᵐ ω ∂P, η ω = jumpMeasure X ω)
    (h' : IsMonotoneRepresentation X' a' η' P) (hjump' : ∀ᵐ ω ∂P, η' ω = jumpMeasure X' ω) :
    a = a' ∧ ∀ᵐ ω ∂P, η ω = η' ω := by
  have hX : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω := isCadlag_of_isMonotoneRepresentation h
  have hX' : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X' t ω := isCadlag_of_isMonotoneRepresentation h'
  have hXeq : ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω :=
    ae_eq_of_isVersion_of_isCadlag hversion hX hX'
  have hηae : ∀ᵐ ω ∂P, η ω = η' ω := by
    filter_upwards [hXeq, hjump, hjump'] with ω hx hη hη'
    rw [hη, hη']
    have hpath : (fun t ↦ X t ω) = fun t ↦ X' t ω := funext hx
    rw [jumpMeasure, jumpMeasure, hpath]
  have hae : ∀ᵐ ω ∂P, (∀ t, X t ω = a t + jumpIntegral (η ω) t) ∧
      (∀ t, X' t ω = a' t + jumpIntegral (η' ω) t) ∧
      (∀ t, X t ω = X' t ω) ∧ η ω = η' ω := by
    filter_upwards [h.ae_eq, h'.ae_eq, hXeq, hηae] with ω h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have instAeNeBot : NeBot (ae P) := IsProbabilityMeasure.ae_neBot
  obtain ⟨ω, hω⟩ := hae.exists
  have hfun : a = a' := by
    funext t
    have hx := hω.2.2.1 t
    have heq1 := hω.1 t
    have heq2 := hω.2.1 t
    have hηeq := hω.2.2.2
    calc
      a t = (a t + jumpIntegral (η ω) t) - jumpIntegral (η ω) t := by abel
      _ = X t ω - jumpIntegral (η ω) t := by rw [← heq1]
      _ = X' t ω - jumpIntegral (η' ω) t := by rw [hx, hηeq]
      _ = a' t := by rw [heq2]; abel
  exact ⟨hfun, hηae⟩

end Uniqueness

/-! ### Converse of the monotone representation -/

section Converse

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- If the point process of a monotone representation is the jump point process, the drift is
continuous. -/
private lemma continuous_of_ae_jumpMeasure_eq
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {a : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (h : IsMonotoneRepresentation X a η P)
    (hjump : ∀ᵐ ω ∂P, η ω = jumpMeasure X ω) :
    Continuous a := by
  have hcad := isCadlag_of_isMonotoneRepresentation h
  have hae : ∀ᵐ ω ∂P,
      IsCadlag (fun t ↦ X t ω) ∧
      (∀ t, IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
        (Set.Ioc 0 t ×ˢ Set.univ) (η ω)) ∧
      (∀ t, X t ω = a t + jumpIntegral (η ω) t) ∧ η ω = jumpMeasure X ω := by
    filter_upwards [hcad, h.integrable, h.ae_eq, hjump] with ω hcadω hint heq hηjump
    exact ⟨hcadω, hint, fun t ↦ by simpa [jumpIntegral] using heq t, hηjump⟩
  have instAeNeBot : NeBot (ae P) := IsProbabilityMeasure.ae_neBot
  obtain ⟨ω, hcadω, hint, heq, hηjump⟩ := hae.exists
  have heq' : ∀ u : ℝ≥0, X u ω = a u + jumpIntegral (η ω) u := heq
  have hintJP : ∀ u : ℝ≥0, IntegrableOn
      (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (Set.Ioc 0 u ×ˢ Set.univ) (jumpPointMeasure fun v ↦ X v ω) := by
    intro u
    have hu := hint u
    rw [show η ω = jumpPointMeasure (fun v ↦ X v ω) by simpa [jumpMeasure] using hηjump] at hu
    exact hu
  have hzero : ∀ t : ℝ≥0, pathJump a t = 0 := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · exact pathJump_zero_eq a
    · have htpos : 0 < t := pos_iff_ne_zero.2 ht
      have hXJ : pathJump (fun u ↦ X u ω) t =
          pathJump a t + pathJump (jumpIntegral (η ω)) t := by
        have hfun : (fun u ↦ X u ω) = fun u ↦ a u + jumpIntegral (η ω) u := funext heq'
        have hxj := congrArg (fun f : ℝ≥0 → EuclideanSpace ℝ (Fin d) ↦ pathJump f t) hfun
        rw [hxj]
        exact pathJump_add_of_isCadlag h.isCadlag_drift (isCadlag_jumpIntegral (η ω) hint) t
      have hJX : pathJump (jumpIntegral (η ω)) t = pathJump (fun u ↦ X u ω) t := by
        rw [hηjump]
        exact pathJump_jumpIntegral_jumpPointMeasure hcadω hintJP htpos
      have hsum : pathJump (fun u ↦ X u ω) t =
          pathJump a t + pathJump (fun u ↦ X u ω) t := by
        calc
          pathJump (fun u ↦ X u ω) t =
              pathJump a t + pathJump (jumpIntegral (η ω)) t := hXJ
          _ = pathJump a t + pathJump (fun u ↦ X u ω) t := by rw [hJX]
      have hsub := congrArg (fun v ↦ v - pathJump (fun u ↦ X u ω) t) hsum
      simpa using hsub.symm
  exact continuous_of_isCadlag_of_pathJump_eq_zero h.isCadlag_drift hzero

omit [IsProbabilityMeasure P] in
/-- If the drift of a monotone representation is continuous, the point process is the jump point
process. -/
private lemma ae_jumpMeasure_of_continuous
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {a : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (h : IsMonotoneRepresentation X a η P) (ha : Continuous a) :
    ∀ᵐ ω ∂P, η ω = jumpMeasure X ω := by
  have hηmeas : Measurable η :=
    h.isExtendedPoissonProcess.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure.measurable
  have h0meas : MeasurableSet ({(0 : ℝ≥0)} ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) :=
    measurableSet_singleton (0 : ℝ≥0) |>.prod MeasurableSet.univ
  have h0 : ∀ᵐ ω ∂P, η ω ({(0 : ℝ≥0)} ×ˢ Set.univ) = 0 :=
    ae_measure_eq_zero_of_bind_eq_zero hηmeas h0meas h.measure_zero
  have hcad := isCadlag_of_isMonotoneRepresentation h
  filter_upwards [h0, hcad, h.integrable, h.ae_eq,
    h.isExtendedPoissonProcess.isMarkedPointProcess.ae_isPointMeasure,
    h.isExtendedPoissonProcess.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure.ae_isBoundedlyFinite,
    h.isExtendedPoissonProcess.isMarkedPointProcess.ae_le_one] with
    ω h0ω hcadω hint heq hpt hbf hle
  have heq' : ∀ u : ℝ≥0, X u ω = a u + jumpIntegral (η ω) u := by
    intro u
    simpa [jumpIntegral] using heq u
  have hm := eq_jumpPointMeasure_of_representation_of_continuous ha hpt hbf h0ω hle hcadω hint heq'
  simpa [jumpMeasure] using hm

/-- [kallenberg2021], Theorem 16.3 (ii), converse: a process with the representation of
`IsMonotoneRepresentation` starts at `0`, has almost surely right-continuous paths with left limits,
which are non-decreasing in each coordinate, and has independent increments. The process `η` is the
jump point process of `X` iff `a` is continuous. -/
theorem hasIndepIncrements_of_isMonotoneRepresentation {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {a : ℝ≥0 → EuclideanSpace ℝ (Fin d)} {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (h : IsMonotoneRepresentation X a η P) :
    (∀ᵐ ω ∂P, X 0 ω = 0) ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) ∧ (∀ t, AEMeasurable (X t) P) ∧ HasIndepIncrements X P ∧
      (∀ᵐ ω ∂P, ∀ s t, s ≤ t → X t ω - X s ω ∈ nonnegOrthant d) ∧ ((∀ᵐ ω ∂P, η ω = jumpMeasure X ω) ↔ Continuous a) := by
  have hηmeas : Measurable η :=
    h.isExtendedPoissonProcess.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure.measurable
  have hfmeas : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val :=
    JumpVector.measurable_val.comp measurable_snd
  have hzero : ∀ᵐ ω ∂P, X 0 ω = 0 := by
    filter_upwards [h.ae_eq] with ω heq
    rw [heq 0, h.drift_zero, zero_add]
    simp
  have hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω :=
    isCadlag_of_isMonotoneRepresentation h
  have hmeas : ∀ t, AEMeasurable (X t) P := by
    intro t
    have hJ : AEMeasurable (fun ω ↦ jumpIntegral (η ω) t) P := by
      refine ((Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure
        (f := fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val) hfmeas
        (measurableSet_Ioc.prod MeasurableSet.univ)).comp hηmeas).aemeasurable
    have hplus : AEMeasurable (fun ω ↦ a t + jumpIntegral (η ω) t) P :=
      aemeasurable_const.add hJ
    refine hplus.congr ?_
    filter_upwards [h.ae_eq] with ω heq
    exact (heq t).symm
  have hind : HasIndepIncrements X P := indepIncrements_of_isMonotoneRepresentation h
  have horth : ∀ᵐ ω ∂P, ∀ s t, s ≤ t → X t ω - X s ω ∈ nonnegOrthant d :=
    ae_orthant_increments_of_isMonotoneRepresentation h
  have hiff : (∀ᵐ ω ∂P, η ω = jumpMeasure X ω) ↔ Continuous a :=
    ⟨continuous_of_ae_jumpMeasure_eq h, ae_jumpMeasure_of_continuous h⟩
  exact ⟨hzero, hcad, hmeas, hind, horth, hiff⟩

end Converse

/-! ### Existence of a monotone representation -/

section Existence

/-- [kallenberg2021], Theorem 16.3 (ii), any choice may occur: for every function `a` and every
extended Poisson process `η` with the properties in `IsMonotoneRepresentation`, there is a process
with this representation. In particular the integrals `∫_0^t ∫ x η(ds dx)` exist almost surely. -/
theorem exists_isMonotoneRepresentation_of_isExtendedPoissonProcess {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {d : ℕ} {a : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (ha : IsCadlag a)
    (hmono : ∀ s t, s ≤ t → a t - a s ∈ nonnegOrthant d) (hzero : a 0 = 0)
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hη : IsExtendedPoissonProcess η P)
    (hη0 : P.bind η ({0} ×ˢ Set.univ) = 0) (horth : P.bind η {p | p.2.val ∉ nonnegOrthant d} = 0)
    (hint : ∀ t : ℝ≥0, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min ‖p.2.val‖ₑ 1 ∂P.bind η < ∞) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), IsMonotoneRepresentation X a η P := by
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω ↦ a t + jumpIntegral (η ω) t
  refine ⟨X, ?_⟩
  refine
    { isCadlag_drift := ha
      monotone_drift := hmono
      drift_zero := hzero
      isExtendedPoissonProcess := hη
      measure_zero := hη0
      measure_compl_orthant := horth
      lintegral_lt_top := hint
      integrable := ae_forall_integrableOn_jumpIntegral hη hint
      ae_eq := ?_ }
  refine Eventually.of_forall fun ω t ↦ ?_
  rfl

end Existence

end Kallenberg.Internal.LevyProcesses
