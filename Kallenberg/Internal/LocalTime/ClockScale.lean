/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.ClockSupport
public import Kallenberg.Internal.LocalTime.IdentifyMarks
import all Kallenberg.Internal.LocalTime.IdentifyMarks
public import Kallenberg.Internal.LocalTime.LawScaling
public import Kallenberg.Internal.LocalTime.SparseCounts
public import Kallenberg.Internal.LocalTime.RecoverClock
import all Kallenberg.Internal.LocalTime.RecoverClock

/-! # Auxiliary results: Common normalization in all regimes

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ExcursionClocks`.

Two excursion local times have proportional measures, `ν' = d ν`. It remains to compare the clocks.
* If `ν` is infinite, the numbers of completed excursions longer than `b_n`, divided by their
  masses, converge to both clocks.
* If `ν` is finite, both clocks are multiples of the time spent at `a`. If moreover `ν ≠ 0`, the
  constants are compared through the probability that the path stays at `a` up to the time `1`,
  which is the probability that a Poisson process has no point at the levels up to `1 / c`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

/-! ### One path: staying at `a` up to a given time -/

section Deterministic

variable {S : Type*} [TopologicalSpace S] {a : S} {x : CadlagPath S}

/-- A path that starts at `a` and has no gap before the time `t` stays at `a` before `t`. -/
theorem ClockScale.Iio_subset_timesAt [T1Space S] (h0 : x.1 0 = a) {t : ℝ≥0} (h : ∀ s ∈ gapStarts (x.timesAt a), t ≤ s) :
    Set.Iio t ⊆ x.timesAt a := by
  have hcl : Set.Iio t ⊆ closure (x.timesAt a) := by
    intro r hr
    by_contra hrcl
    have hrc : r ∈ (closure (x.timesAt a))ᶜ := hrcl
    rw [(compl_closure_eq_iUnion_gaps (C := x.timesAt a) (subset_closure h0)).1] at hrc
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hrc
    obtain ⟨s, hs, hsr, -⟩ := hrc
    exact (h s hs).not_gt (hsr.trans hr)
  intro r hr
  by_contra hne
  have hev : ∀ᶠ s in 𝓝[>] r, x.1 s ∈ ({a}ᶜ : Set S) :=
    (x.2.isRightContinuous r).tendsto (isClosed_singleton.isOpen_compl.mem_nhds hne)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  obtain ⟨q, hrq, hq⟩ := exists_between (show r < min u t from lt_min hu hr)
  obtain ⟨y, hy, hya⟩ := mem_closure_iff.1 (hcl (hq.trans_le (min_le_right _ _))) (Set.Ioo r u) isOpen_Ioo
    ⟨hrq, hq.trans_le (min_le_left _ _)⟩
  exact hsub hy hya

variable [MeasurableSpace S] [MeasurableSingletonClass (CadlagPath S)] {l : ℝ≥0 → ℝ} {μ : Measure (ℝ≥0 × CadlagPath S)} {c : ℝ≥0}

/-- Without points at the levels up to `t / c`, the path stays at `a` up to the time `t`. -/
private lemma mul_eq_of_no_point [T1Space S] (hc : Clocked a x l μ) (hc0 : 0 < c)
    (hocc : ∀ t : ℝ≥0, lebesgueNNReal (x.timesAt a ∩ Set.Iic t) = ENNReal.ofReal (c * l t)) {t : ℝ≥0}
    (hz : ¬ 0 < μ (Set.Iic (t / c) ×ˢ Set.univ)) : (c : ℝ) * l t = t := by
  have hc0' : (0 : ℝ) < c := NNReal.coe_pos.2 hc0
  have hle : ∀ s : ℝ≥0, (c : ℝ) * l s ≤ s := fun s ↦ by
    refine (ENNReal.ofReal_le_ofReal_iff s.coe_nonneg).1 ?_
    rw [← hocc s, ENNReal.ofReal_coe_nnreal, ← Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic s]
    exact measure_mono Set.inter_subset_right
  have hgap : ∀ s ∈ gapStarts (x.timesAt a), t ≤ s := by
    intro s hs
    by_contra hst
    refine hz (hc.pos_of_gap hs (Set.mem_Iic.2 ?_) (Set.mem_univ _))
    rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_div, le_div_iff₀ hc0', mul_comm]
    exact (hle s).trans (NNReal.coe_le_coe.2 (not_le.1 hst).le)
  refine le_antisymm (hle t) ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc0'.le (hc.nonneg t))).1 ?_)
  rw [← hocc t, ENNReal.ofReal_coe_nnreal]
  calc (t : ℝ≥0∞) = lebesgueNNReal (Set.Ico 0 t) := by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico, ENNReal.coe_zero, tsub_zero]
    _ ≤ lebesgueNNReal (x.timesAt a ∩ Set.Iic t) := measure_mono fun r hr ↦ ⟨ClockScale.Iio_subset_timesAt hc.start hgap hr.2, hr.2.le⟩

/-- If the path stays at `a` up to the time `t`, then there is no point at the levels below `t / c`.
-/
private lemma no_point_of_mul_eq (hc : Clocked a x l μ) (hc0 : 0 < c)
    (hocc : ∀ t : ℝ≥0, lebesgueNNReal (x.timesAt a ∩ Set.Iic t) = ENNReal.ofReal (c * l t)) {t : ℝ≥0}
    (ht : (c : ℝ) * l t = t) : ¬ 0 < μ (Set.Ico 0 (t / c) ×ˢ Set.univ) := by
  intro hpos
  have hc0' : (0 : ℝ) < c := NNReal.coe_pos.2 hc0
  have hlt : (l t).toNNReal = t / c := by
    refine NNReal.coe_injective ?_
    rw [Real.coe_toNNReal _ (hc.nonneg t), NNReal.coe_div, eq_div_iff hc0'.ne', mul_comm, ht]
  obtain ⟨s, hs, hsJ, -⟩ := hc.exists_gap (fun y hy ↦ (ENNReal.coe_le_coe.2 (hy.2.le.trans hlt.ge)).trans (level_le_iSup l t)) hpos
  have hst : s < t := by
    by_contra hnot
    have h1 := Real.toNNReal_le_toNNReal (hc.mono (not_lt.1 hnot))
    rw [hlt] at h1
    exact h1.not_gt hsJ.2
  obtain ⟨v, hsv, hv⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs.2
  obtain ⟨q, hsq, hq⟩ := exists_between (lt_min hst (ENNReal.coe_lt_coe.1 hsv))
  have hqt : q < t := hq.trans_le (min_le_left _ _)
  have hsub : x.timesAt a ∩ Set.Iic t ⊆ Set.Iic s ∪ Set.Ioc q t := by
    rintro r ⟨hr, hrt⟩
    rcases le_or_gt r s with h | h
    · exact Or.inl h
    · refine Or.inr ⟨?_, hrt⟩
      have h2 : (v : ℝ≥0∞) < r := hv.trans_le (gapEnd_le_of_mem_closure h (subset_closure hr))
      exact (hq.trans_le (min_le_right _ _)).trans (ENNReal.coe_lt_coe.1 h2)
  have h3 : (t : ℝ≥0∞) ≤ s + (t - q) := by
    calc (t : ℝ≥0∞) = lebesgueNNReal (x.timesAt a ∩ Set.Iic t) := by rw [hocc t, ht, ENNReal.ofReal_coe_nnreal]
      _ ≤ lebesgueNNReal (Set.Iic s ∪ Set.Ioc q t) := measure_mono hsub
      _ ≤ lebesgueNNReal (Set.Iic s) + lebesgueNNReal (Set.Ioc q t) := measure_union_le _ _
      _ = s + (t - q) := by rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  rw [← ENNReal.coe_sub, ← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_sub hqt.le] at h3
  have h4 : (s : ℝ) < q := NNReal.coe_lt_coe.2 hsq
  linarith

end Deterministic

/-! ### Comparison of two excursion local times -/

section Comparison

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S}
  {ν ν' : Measure (CadlagPath S)} {c c' : ℝ≥0} {L L' : ℝ≥0 → Ω → ℝ}

/-- For an excursion local time with a constant `c > 0`, the probability that the time spent at `a`
before `t` is not `t` is `1 - exp (- (t / c) k)`, where `k ∈ [0, ∞]` is the total mass of `ν`. -/
theorem ClockScale.measure_mul_ne (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hL : IsExcursionLocalTime 𝓕 P a X ν c L) (hc : 0 < c) (t : ℝ≥0) :
    P {ω | (c : ℝ) * L t ω ≠ t} = ENNReal.oneSubExpNeg ((t / c : ℝ≥0) * ν Set.univ) := by
  have : StandardBorelSpace (CadlagPath S) := (standardBorelSpace_continuousPath_and_cadlagPath (S := S)).2
  obtain ⟨Ω', m', P', π, ξ, hξ⟩ := hL.exists_isExcursionPointProcess
  have : SigmaFinite ν := hξ.sigmaFinite
  have hq := hξ.measurePreserving.quasiMeasurePreserving
  have hE : MeasurableSet {ω | (c : ℝ) * L t ω ≠ t} :=
    (measurableSet_eq_fun (((hL.adapted t).mono (𝓕.le t) le_rfl).const_mul (c : ℝ)) measurable_const).compl
  rw [← hξ.measurePreserving.measure_preimage hE.nullMeasurableSet]
  refine le_antisymm ?_ ?_
  · have h1 : P' {ω | 0 < ξ ω (Set.Iic (t / c) ×ˢ Set.univ)} = ENNReal.oneSubExpNeg ((t / c : ℝ≥0) * ν Set.univ) := by
      rw [Kallenberg.Internal.PointProcesses.measure_poisson_pos hξ.isPoissonProcess (measurableSet_Iic.prod MeasurableSet.univ), Measure.prod_prod,
        Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
    rw [← h1]
    refine measure_mono_ae ?_
    filter_upwards [ae_clocked h0 hL hξ, hq.ae hL.ae_lebesgueNNReal_eq] with ω h2 h3 h4
    by_contra h5
    exact h4 (mul_eq_of_no_point h2 hc h3 h5)
  · have h1 : P' {ω | 0 < ξ ω (Set.Ico 0 (t / c) ×ˢ Set.univ)} = ENNReal.oneSubExpNeg ((t / c : ℝ≥0) * ν Set.univ) := by
      rw [Kallenberg.Internal.PointProcesses.measure_poisson_pos hξ.isPoissonProcess (measurableSet_Ico.prod MeasurableSet.univ), Measure.prod_prod,
        Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico, ENNReal.coe_zero, tsub_zero]
    rw [← h1]
    refine measure_mono_ae ?_
    filter_upwards [ae_clocked h0 hL hξ, hq.ae hL.ae_lebesgueNNReal_eq] with ω h2 h3 h4 h5
    exact no_point_of_mul_eq h2 hc h3 h5 h4

/-- The function `1 - e^{-x}` is injective on the finite numbers. -/
private lemma oneSubExpNeg_coe_injective {y z : ℝ≥0} (h : ENNReal.oneSubExpNeg y = ENNReal.oneSubExpNeg z) : y = z := by
  rw [Kallenberg.Internal.PointProcesses.oneSubExpNeg_spec.1, Kallenberg.Internal.PointProcesses.oneSubExpNeg_spec.1] at h
  have hn : ∀ w : ℝ≥0, 0 ≤ 1 - Real.exp (-(w : ℝ)) := fun w ↦ sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 w.coe_nonneg))
  have h1 := (ENNReal.ofReal_eq_ofReal_iff (hn y) (hn z)).1 h
  exact NNReal.coe_injective (neg_injective (Real.exp_injective (sub_right_injective h1)))

omit [PolishSpace S] [BorelSpace S] in
/-- Two excursion local times are both multiples of the time spent at `a`: almost surely
`c' L' = c L`. -/
theorem ClockScale.ae_mul_eq_mul (hL : IsExcursionLocalTime 𝓕 P a X ν c L) (hL' : IsExcursionLocalTime 𝓕 P a X ν' c' L') :
    ∀ᵐ ω ∂P, ∀ t, (c : ℝ) * L t ω = c' * L' t ω := by
  filter_upwards [hL.ae_zero, hL.ae_monotone, hL.ae_lebesgueNNReal_eq, hL'.ae_zero, hL'.ae_monotone, hL'.ae_lebesgueNNReal_eq]
    with ω h1 h2 h3 h4 h5 h6 t
  have hn : 0 ≤ L t ω := h1 ▸ h2 zero_le
  have hn' : 0 ≤ L' t ω := h4 ▸ h5 zero_le
  refine (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 ?_
  rw [← h3 t, ← h6 t]

/-- If the measure of an excursion local time is finite and not zero, and another one has the
measure `ν' = d ν`, then its constant is `c' = d c`. -/
theorem ClockScale.const_eq_mul_of_finite (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a)
    (hL : IsExcursionLocalTime 𝓕 P a X ν c L) (hL' : IsExcursionLocalTime 𝓕 P a X ν' c' L') (hc : 0 < c) (hc' : 0 < c') {d : ℝ≥0}
    (hd : ν' = d • ν) (hν0 : ν ≠ 0) (hν : ν Set.univ ≠ ∞) : c' = d * c := by
  have h1 : P {ω | (c : ℝ) * L 1 ω ≠ (1 : ℝ≥0)} = P {ω | (c' : ℝ) * L' 1 ω ≠ (1 : ℝ≥0)} := by
    refine measure_congr ?_
    filter_upwards [ClockScale.ae_mul_eq_mul hL hL'] with ω h
    exact congrArg (fun y : ℝ ↦ y ≠ (1 : ℝ≥0)) (h 1)
  obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, ν Set.univ = k := ⟨_, (ENNReal.coe_toNNReal hν).symm⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hν0 (Measure.measure_univ_eq_zero.1 hk)
  rw [ClockScale.measure_mul_ne h0 hL hc, ClockScale.measure_mul_ne h0 hL' hc', hd, Measure.smul_apply, hk, ENNReal.smul_def, smul_eq_mul,
    ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_mul] at h1
  have h2 := oneSubExpNeg_coe_injective h1
  have h3 := hc.ne'
  have h4 := hc'.ne'
  field_simp at h2
  exact h2.trans (mul_comm _ _)

/-- If the measure of an excursion local time is infinite, and another one has the measure
`ν' = d ν` with `d > 0`, then its clock is `L' = d⁻¹ L`. -/
theorem ClockScale.ae_eq_inv_mul_of_infinite (hX : Measurable X) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a)
    (hlaw : IsExcursionLaw a X ν P) (hL : IsExcursionLocalTime 𝓕 P a X ν c L) (hL' : IsExcursionLocalTime 𝓕 P a X ν' c' L') {d : ℝ≥0}
    (hd0 : 0 < d) (hd : ν' = d • ν) (hν : ν Set.univ = ∞) : ∀ᵐ ω ∂P, ∀ t, L' t ω = d⁻¹ * L t ω := by
  have hd' : ∀ A, ν' A = d * ν A := fun A ↦ by rw [hd, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  have hd1 : (d : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hd0.ne'
  have htop : ν (excursionPaths a) = ∞ := by
    refine top_le_iff.1 (hν ▸ ?_)
    calc ν Set.univ = ν (excursionPaths a ∪ (excursionPaths a)ᶜ) := by rw [Set.union_compl_self]
      _ ≤ ν (excursionPaths a) + ν (excursionPaths a)ᶜ := measure_union_le _ _
      _ = ν (excursionPaths a) := by rw [hlaw.measure_compl, add_zero]
  have hlim := tendsto_measure_longExcursions_nhdsGT_zero a ν
  rw [htop] at hlim
  have hlim' : Tendsto (fun h : ℝ≥0 ↦ (d : ℝ≥0∞) * ν (longExcursions a h)) (𝓝[>] 0) (𝓝 ∞) := by
    have h1 := ENNReal.Tendsto.const_mul hlim (Or.inr (ENNReal.coe_ne_top (r := d)))
    rwa [ENNReal.mul_top hd1] at h1
  have hex : ∀ n : ℕ, ∃ b : ℝ≥0, 0 < b ∧ (n : ℝ≥0∞) ^ 2 ≤ ν (longExcursions a b) ∧ (n : ℝ≥0∞) ^ 2 ≤ ν' (longExcursions a b) := by
    intro n
    have hn : (n : ℝ≥0∞) ^ 2 < ∞ := ENNReal.pow_lt_top (ENNReal.natCast_lt_top n)
    have hpos : ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), 0 < h := self_mem_nhdsWithin
    obtain ⟨b, h1, h2, h3⟩ := (hpos.and
      ((hlim.eventually (lt_mem_nhds hn)).and (hlim'.eventually (lt_mem_nhds hn)))).exists
    exact ⟨b, h1, h2.le, by rw [hd']; exact h3.le⟩
  choose b hb hbν hbν' using hex
  have hfin : ∀ n, ν (longExcursions a (b n)) ≠ ∞ := fun n ↦ by
    obtain ⟨Ω', m', P', π, ξ, hξ⟩ := hL.exists_isExcursionPointProcess
    exact IdentifyMarks.measure_longExcursions_ne_top h0 hL hξ (hb n)
  have hfin' : ∀ n, ν' (longExcursions a (b n)) ≠ ∞ := fun n ↦ by
    rw [hd']
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin n)
  have hσ : SigmaFinite ν := isExcursionLaw_sigmaFinite hlaw
  have hnull : ∀ n, NullMeasurableSet (longExcursions a (b n)) ν := fun n ↦ nullMeasurableSet_longExcursions (b n) ν
  have hnull' : ∀ n, NullMeasurableSet (longExcursions a (b n)) ν' := fun n ↦ by
    rw [hd]
    exact (hnull n).smul_measure d
  filter_upwards [SparseCounts.ae_sparse hX hL hnull hfin (.of_forall hbν), SparseCounts.ae_sparse hX hL' hnull' hfin' (.of_forall hbν'),
    hL.ae_zero, hL.ae_monotone, hL'.ae_zero, hL'.ae_monotone] with ω h1 h2 h3 h4 h5 h6 t
  have hn : 0 ≤ L t ω := h3 ▸ h4 zero_le
  have hn' : 0 ≤ L' t ω := h5 ▸ h6 zero_le
  -- the normalized counts at the time `t` converge to both clocks
  have h7 : Tendsto (fun n ↦ ((X ω).excursionCount a t (longExcursions a (b n)) : ℝ≥0∞) / ν (longExcursions a (b n))) atTop
      (𝓝 (ENNReal.ofReal (L t ω))) := by
    refine tendsto_of_edist_tendsto_zero ENNReal.ofReal_ne_top ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1 t) (fun n ↦ zero_le)
      fun n ↦ le_iSup (fun s : Set.Iic t ↦ edist (((X ω).excursionCount a (s : ℝ≥0) (longExcursions a (b n)) : ℝ≥0∞) /
        ν (longExcursions a (b n))) (ENNReal.ofReal (L (s : ℝ≥0) ω))) ⟨t, le_rfl⟩
  have h8 : Tendsto (fun n ↦ ((X ω).excursionCount a t (longExcursions a (b n)) : ℝ≥0∞) / ν' (longExcursions a (b n))) atTop
      (𝓝 (ENNReal.ofReal (L' t ω))) := by
    refine tendsto_of_edist_tendsto_zero ENNReal.ofReal_ne_top ?_
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h2 t) (fun n ↦ zero_le)
      fun n ↦ le_iSup (fun s : Set.Iic t ↦ edist (((X ω).excursionCount a (s : ℝ≥0) (longExcursions a (b n)) : ℝ≥0∞) /
        ν' (longExcursions a (b n))) (ENNReal.ofReal (L' (s : ℝ≥0) ω))) ⟨t, le_rfl⟩
  have h9 := ENNReal.Tendsto.const_mul (a := ((d⁻¹ : ℝ≥0) : ℝ≥0∞)) h7 (Or.inr ENNReal.coe_ne_top)
  have h10 := tendsto_nhds_unique h8 (h9.congr fun n ↦ by
    rw [hd', ENNReal.coe_inv hd0.ne', div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hd1) (Or.inl ENNReal.coe_ne_top)]
    ring)
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (d⁻¹).coe_nonneg] at h10
  simpa using (ENNReal.ofReal_eq_ofReal_iff hn' (by positivity)).1 h10

end Comparison

section Target

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S}
  {R : Measure (ℝ≥0 → S)}

/-- [kallenberg2021], Theorem 29.11, uniqueness: the product `ν · L` is almost surely unique. Two
excursion local times, with their measures and constants, differ by a normalization `r ∈ (0, ∞)`:
`L' = r L`, `ν' = r⁻¹ ν` and `c' = r⁻¹ c`. Hence `L'_t ν' = L_t ν` for all `t`, almost surely. That
the closure of `Ξ` is perfect follows from the existence of `L`. -/
theorem exists_normalization_of_isExcursionLocalTime [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    (hX : IsRegenerativeAt (fun t ω ↦ (X ω).1 t) 𝓕 a R P) (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) {ν ν' : Measure (CadlagPath S)} {c c' : ℝ≥0}
    {L L' : ℝ≥0 → Ω → ℝ} (hL : IsExcursionLocalTime 𝓕 P a X ν c L) (hL' : IsExcursionLocalTime 𝓕 P a X ν' c' L') :
    (∃ r : ℝ≥0, 0 < r ∧ ν' = r⁻¹ • ν ∧ c' = r⁻¹ * c ∧ ∀ᵐ ω ∂P, ∀ t, L' t ω = r * L t ω) ∧
      ∀ᵐ ω ∂P, ∀ t, ENNReal.ofReal (L' t ω) • ν' = ENNReal.ofReal (L t ω) • ν := by
  have hlaw := isExcursionLaw_of_isExcursionLocalTime h𝓕 hX h0 hL
  have hlaw' := isExcursionLaw_of_isExcursionLocalTime h𝓕 hX h0 hL'
  have hXm : Measurable X := Measurable.subtype_mk (measurable_pi_iff.2 fun t ↦ (hX.adapted t).mono (𝓕.le t) le_rfl)
  obtain ⟨d, hd0, hd⟩ := exists_eq_smul_of_isExcursionLaw hlaw hlaw'
  have hocc := ClockScale.ae_mul_eq_mul hL hL'
  have key : ∃ r : ℝ≥0, 0 < r ∧ ν' = r⁻¹ • ν ∧ c' = r⁻¹ * c ∧ ∀ᵐ ω ∂P, ∀ t, L' t ω = r * L t ω := by
    by_cases hν : ν Set.univ = ∞
    · have h1 := ClockScale.ae_eq_inv_mul_of_infinite hXm h0 hlaw hL hL' hd0 hd hν
      refine ⟨d⁻¹, inv_pos.2 hd0, by rw [inv_inv, hd], ?_, by simpa using h1⟩
      obtain ⟨ω, h2, h3, h4, h5, h6, h7, h8⟩ := (h1.and (hocc.and (hL.ae_zero.and (hL.ae_monotone.and
        (hL.ae_continuous.and (hL.ae_support_eq.and h0)))))).exists
      have hpos : 0 < L 1 ω := ClockSupport.pos_of_pos h4 h5 h6 h7 h8 one_pos
      have h9 := h3 1
      have hd1 : (d : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hd0.ne'
      rw [h2 1, ← mul_assoc] at h9
      have h10 := mul_right_cancel₀ hpos.ne' h9
      refine NNReal.coe_injective ?_
      rw [inv_inv, NNReal.coe_mul, h10, NNReal.coe_inv]
      field_simp
    · have hf : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.2 hν⟩
      have hf' : IsFiniteMeasure ν' := by
        rw [hd]
        infer_instance
      have hc : 0 < c := (excursionLocalTime_const_eq_zero_iff h0 hL).2 hf
      have hc' : 0 < c' := (excursionLocalTime_const_eq_zero_iff h0 hL').2 hf'
      have hc1 : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc.ne'
      have hc2 : (c' : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc'.ne'
      refine ⟨c / c', div_pos hc hc', ?_, ?_, ?_⟩
      · rcases eq_or_ne ν 0 with hν0 | hν0
        · rw [hd, hν0, smul_zero, smul_zero]
        · have h1 := ClockScale.const_eq_mul_of_finite h0 hL hL' hc hc' hd hν0 hν
          rw [inv_div, h1, mul_div_assoc, div_self hc.ne', mul_one, hd]
      · rw [inv_div, div_mul_cancel₀ _ hc.ne']
      · filter_upwards [hocc] with ω h t
        rw [NNReal.coe_div, div_mul_eq_mul_div, h t, mul_comm, mul_div_assoc, div_self hc2, mul_one]
  refine ⟨key, ?_⟩
  obtain ⟨r, hr, h1, -, h2⟩ := key
  filter_upwards [h2] with ω h t
  have hr1 : (r : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hr.ne'
  rw [h t, h1, ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal, ← Measure.coe_nnreal_smul, smul_smul, ENNReal.coe_inv hr.ne',
    mul_right_comm, ENNReal.mul_inv_cancel hr1 ENNReal.coe_ne_top, one_mul]

end Target

end Kallenberg.Internal.LocalTime
