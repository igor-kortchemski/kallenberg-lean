/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.BrownianCalculus.InverseClock
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Mathlib.MeasureTheory.Measure.Support
import all Kallenberg.Internal.BrownianCalculus.InverseClock

/-! # Auxiliary results: Strict inverse and right accumulation

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.InverseExcursions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v

namespace Kallenberg.Internal.LocalTime

section InverseRate

variable {Ω : Type u}

/-- Check of `inverseRate`: for every path, `T_s < ∞` iff `s < L_∞`. -/
theorem inverseRate_ne_top_iff_lt_terminalValue (L : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    inverseRate L (s : ℝ) ω ≠ ⊤ ↔ (s : ℝ≥0∞) < terminalValue L ω := by
  have hlt : inverseRate L (s : ℝ) ω < ⊤ ↔ ∃ t : ℝ≥0, (s : ℝ) < L t ω := by
    rw [inverseRate, debut, sInf_lt_iff]
    constructor
    · rintro ⟨a, ⟨t, ht, rfl⟩, -⟩
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨(t : WithTop ℝ≥0), ⟨t, ht, rfl⟩, WithTop.coe_lt_top t⟩
  rw [← lt_top_iff_ne_top, hlt, terminalValue, lt_iSup_iff]
  refine exists_congr fun t ↦ ?_
  rw [← ENNReal.ofReal_coe_nnreal (p := s), ENNReal.ofReal_lt_ofReal_iff']
  exact ⟨fun h ↦ ⟨h, lt_of_le_of_lt (by positivity) h⟩, fun h ↦ h.1⟩

end InverseRate

/-- For a continuous nondecreasing path `f` with `f 0 = 0`, the inverse time of the level `s`
equals `t` iff `f t = s` and `f` grows strictly above `s` to the right of `t`. -/
theorem inverse_spec {f : ℝ≥0 → ℝ} (hcont : Continuous f) (hmono : Monotone f) (h0 : f 0 = 0)
    (s t : ℝ≥0) :
    sInf ((fun u : ℝ≥0 ↦ (u : WithTop ℝ≥0)) '' {u | (s : ℝ) < f u}) = (t : WithTop ℝ≥0) ↔
      f t = (s : ℝ) ∧ ∀ u : ℝ≥0, t < u → (s : ℝ) < f u := by
  constructor
  · intro hτ
    refine ⟨Kallenberg.Internal.BrownianCalculus.value_at_sInf hcont h0 hτ, ?_⟩
    intro u hu
    have hlt : sInf ((fun u : ℝ≥0 ↦ (u : WithTop ℝ≥0)) '' {u | (s : ℝ) < f u}) < (u : WithTop ℝ≥0) := by
      rw [hτ]
      exact WithTop.coe_lt_coe.2 hu
    obtain ⟨a, ⟨v, hv, rfl⟩, hav⟩ := sInf_lt_iff.1 hlt
    exact lt_of_lt_of_le hv (hmono (WithTop.coe_lt_coe.1 hav).le)
  · rintro ⟨hft, hgrowth⟩
    refine le_antisymm ?_ ?_
    · rw [sInf_le_iff_forall_lt]
      intro b hb
      rcases eq_or_ne b ⊤ with rfl | hbne
      · obtain ⟨v, htv, -⟩ := exists_between (lt_add_one t : t < t + 1)
        exact ⟨(v : WithTop ℝ≥0), ⟨v, hgrowth v htv, rfl⟩, WithTop.coe_lt_top v⟩
      · obtain ⟨u, rfl⟩ := WithTop.ne_top_iff_exists.1 hbne
        have htu : t < u := WithTop.coe_lt_coe.1 hb
        obtain ⟨v, htv, hvu⟩ := exists_between htu
        exact ⟨(v : WithTop ℝ≥0), ⟨v, hgrowth v htv, rfl⟩, WithTop.coe_lt_coe.2 hvu⟩
    · refine le_sInf ?_
      rintro a ⟨u, hu, rfl⟩
      rw [WithTop.coe_le_coe]
      by_contra hlt
      rw [not_le] at hlt
      have hle : f u ≤ f t := hmono hlt.le
      rw [hft] at hle
      exact not_lt_of_ge hle hu

section RightGrowth

variable {S : Type v} [TopologicalSpace S] {a : S}

/-- For a continuous nondecreasing path `f` whose Stieltjes measure has support
`closure (x.timesAt a)`, the path `f` grows strictly to the right of `t` iff the path `x`
visits `a` strictly between `t` and every time `u > t`. -/
theorem right_growth {f : ℝ≥0 → ℝ} (hcont : Continuous f) (hmono : Monotone f)
    (x : CadlagPath S) (hsupp : (pathMeasure f).support = closure (x.timesAt a)) (t : ℝ≥0) :
    (∀ u : ℝ≥0, t < u → f t < f u) ↔
      ∀ u : ℝ≥0, t < u → ∃ s ∈ x.timesAt a, t < s ∧ s < u := by
  have hrc : IsRightContinuous f := hcont.isRightContinuous
  have hsing : ∀ u : ℝ≥0, pathMeasure f {u} = 0 :=
    (Kallenberg.Internal.StochasticCalculus.continuous_iff_pathMeasure_singleton hmono hrc).1 hcont
  have hIoo : ∀ {t u : ℝ≥0}, t < u → pathMeasure f (Set.Ioo t u) = ENNReal.ofReal (f u - f t) := by
    intro t u htu
    have hunion : Set.Ioc t u = Set.Ioo t u ∪ {u} := by
      ext r
      simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
      constructor
      · rintro ⟨htr, hru⟩
        rcases eq_or_lt_of_le hru with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨htr, hlt⟩
      · rintro (⟨htr, hru⟩ | rfl)
        · exact ⟨htr, hru.le⟩
        · exact ⟨htu, le_rfl⟩
    have hdisj : Disjoint (Set.Ioo t u) {u} := by
      rw [Set.disjoint_singleton_right]
      intro hmem
      exact (ne_of_lt hmem.2) rfl
    have hIoo_eq : pathMeasure f (Set.Ioo t u) = pathMeasure f (Set.Ioc t u) := by
      rw [hunion, measure_union hdisj (measurableSet_singleton u), hsing u, add_zero]
    rw [hIoo_eq, (pathMeasure_spec hmono hrc).1 t u]
  constructor
  · intro hgrowth u hu
    have hpos : 0 < pathMeasure f (Set.Ioo t u) := by
      rw [hIoo hu, ENNReal.ofReal_pos]
      exact sub_pos.2 (hgrowth u hu)
    obtain ⟨r, hrIoo, hrSupp⟩ := Measure.nonempty_inter_support_of_pos hpos
    rw [hsupp] at hrSupp
    have hr_nhds : Set.Ioo t u ∈ 𝓝 r := isOpen_Ioo.mem_nhds hrIoo
    obtain ⟨s, hsIoo, hsC⟩ := mem_closure_iff_nhds.1 hrSupp (Set.Ioo t u) hr_nhds
    exact ⟨s, hsC, hsIoo.1, hsIoo.2⟩
  · intro hvisits u hu
    have hle : f t ≤ f u := hmono hu.le
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hzero : pathMeasure f (Set.Ioo t u) = 0 := by
      rw [hIoo hu, heq, sub_self, ENNReal.ofReal_zero]
    obtain ⟨s, hsC, hts, hsu⟩ := hvisits u hu
    have hmemSupp : s ∈ (pathMeasure f).support := by
      rw [hsupp]
      exact subset_closure hsC
    have hs_nhds : Set.Ioo t u ∈ 𝓝 s := isOpen_Ioo.mem_nhds ⟨hts, hsu⟩
    have hpos := (Measure.mem_support_iff_forall (μ := pathMeasure f) s).1 hmemSupp (Set.Ioo t u) hs_nhds
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos

end RightGrowth

section InverseLocalTime

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] {a : S}
  {X : Ω → CadlagPath S} {ν : Measure (CadlagPath S)} {c : ℝ≥0} {L : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], Theorem 29.13 (i), last part: almost surely the finite values of `T = L⁻¹` are
the points of `Ξ'`, the set of the points of `Ξ` that are not isolated from the right. The points of
the closure of `Ξ` that are isolated from the right are the left ends of the gaps. -/
theorem ae_range_inverseRate_eq (hL : IsExcursionLocalTime 𝓕 P a X ν c L) :
    ∀ᵐ ω ∂P, {t : ℝ≥0 | ∃ s : ℝ≥0, inverseRate L (s : ℝ) ω = t} = (X ω).timesAt a \ gapStarts ((X ω).timesAt a) := by
  filter_upwards [hL.ae_zero, hL.ae_monotone, hL.ae_continuous, hL.ae_support_eq] with ω h0 hmono hcont hsupp
  ext t
  constructor
  · rintro ⟨s, hs⟩
    have hs' : sInf ((fun u : ℝ≥0 ↦ (u : WithTop ℝ≥0)) '' {u | (s : ℝ) < L u ω}) = (t : WithTop ℝ≥0) := by
      simpa [inverseRate, debut] using hs
    obtain ⟨hLt, hgrowth⟩ := (inverse_spec hcont hmono h0 s t).1 hs'
    have hgrowth' : ∀ u : ℝ≥0, t < u → L t ω < L u ω := by
      intro u hu
      rw [hLt]
      exact hgrowth u hu
    have hvisits : ∀ u : ℝ≥0, t < u → ∃ r ∈ (X ω).timesAt a, t < r ∧ r < u :=
      (right_growth (f := fun u : ℝ≥0 ↦ L u ω) hcont hmono (X ω) hsupp t).1 hgrowth'
    have hXt : (X ω).1 t = a := by
      have hseq : ∀ n : ℕ, ∃ r : ℝ≥0, t < r ∧ r < t + ((n : ℝ≥0) + 1)⁻¹ ∧ (X ω).1 r = a := by
        intro n
        obtain ⟨r, hrC, htr, hru⟩ := hvisits (t + ((n : ℝ≥0) + 1)⁻¹) (lt_add_of_pos_right t (by positivity))
        exact ⟨r, htr, hru, hrC⟩
      choose r hr_gt hr_lt hr_val using hseq
      have hr_tendsto : Tendsto r atTop (𝓝[>] t) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun n ↦ hr_gt n⟩
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n ↦ (hr_gt n).le) (fun n ↦ (hr_lt n).le)
        simpa [one_div] using
          (tendsto_const_nhds (x := t)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
      have hlim : Tendsto (fun n : ℕ ↦ (X ω).1 (r n)) atTop (𝓝 ((X ω).1 t)) :=
        ((X ω).2.isRightContinuous t).tendsto.comp hr_tendsto
      have hconst : (fun n : ℕ ↦ (X ω).1 (r n)) = fun _ ↦ a := funext fun n ↦ hr_val n
      rw [hconst] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    have htC : t ∈ (X ω).timesAt a := hXt
    have hnot : t ∉ gapStarts ((X ω).timesAt a) := by
      intro hgs
      have hlt : (t : ℝ≥0∞) < gapEnd ((X ω).timesAt a) t := hgs.2
      have hle : gapEnd ((X ω).timesAt a) t ≤ (t : ℝ≥0∞) := by
        rw [gapEnd, sInf_le_iff_forall_lt]
        intro b hb
        rcases eq_or_ne b ⊤ with rfl | hbne
        · obtain ⟨r, hrC, htr, -⟩ := hvisits (t + 1) (lt_add_one t)
          exact ⟨(r : ℝ≥0∞), ⟨r, ⟨htr, hrC⟩, rfl⟩, ENNReal.coe_lt_top⟩
        · obtain ⟨u, rfl⟩ := WithTop.ne_top_iff_exists.1 hbne
          have htu : t < u := ENNReal.coe_lt_coe.1 hb
          obtain ⟨r, hrC, htr, hru⟩ := hvisits u htu
          exact ⟨(r : ℝ≥0∞), ⟨r, ⟨htr, hrC⟩, rfl⟩, ENNReal.coe_lt_coe.2 hru⟩
      exact (not_lt_of_ge hle) hlt
    exact ⟨htC, hnot⟩
  · intro ht
    have htC : t ∈ (X ω).timesAt a := ht.1
    have hnotGS : t ∉ gapStarts ((X ω).timesAt a) := ht.2
    have ht_closure : t ∈ closure ((X ω).timesAt a) := subset_closure htC
    have hgap_le : gapEnd ((X ω).timesAt a) t ≤ (t : ℝ≥0∞) := by
      by_contra h
      rw [not_le] at h
      exact hnotGS ⟨ht_closure, h⟩
    have hgap_eq : gapEnd ((X ω).timesAt a) t = (t : ℝ≥0∞) := by
      refine le_antisymm hgap_le ?_
      rw [gapEnd]
      refine le_sInf ?_
      rintro a ⟨r, ⟨htr, -⟩, rfl⟩
      exact le_of_lt (ENNReal.coe_lt_coe.2 htr)
    have hvisits : ∀ u : ℝ≥0, t < u → ∃ r ∈ (X ω).timesAt a, t < r ∧ r < u := by
      intro u hu
      have hlt : gapEnd ((X ω).timesAt a) t < (u : ℝ≥0∞) := by
        rw [hgap_eq]
        exact ENNReal.coe_lt_coe.2 hu
      rw [gapEnd] at hlt
      obtain ⟨b, ⟨r, ⟨htr, hrC⟩, rfl⟩, hbru⟩ := sInf_lt_iff.1 hlt
      exact ⟨r, hrC, htr, ENNReal.coe_lt_coe.1 hbru⟩
    have hgrowth : ∀ u : ℝ≥0, t < u → L t ω < L u ω :=
      (right_growth (f := fun u : ℝ≥0 ↦ L u ω) hcont hmono (X ω) hsupp t).2 hvisits
    have hnonneg : 0 ≤ L t ω := by
      simpa [h0] using hmono zero_le
    refine ⟨(L t ω).toNNReal, ?_⟩
    have hs : ((L t ω).toNNReal : ℝ) = L t ω := Real.coe_toNNReal _ hnonneg
    have hres : sInf ((fun u : ℝ≥0 ↦ (u : WithTop ℝ≥0)) '' {u | ((L t ω).toNNReal : ℝ) < L u ω}) = (t : WithTop ℝ≥0) :=
      (inverse_spec hcont hmono h0 (L t ω).toNNReal t).2 ⟨hs.symm, fun u hu ↦ by rw [hs]; exact hgrowth u hu⟩
    simpa [inverseRate, debut] using hres

end InverseLocalTime

end Kallenberg.Internal.LocalTime
