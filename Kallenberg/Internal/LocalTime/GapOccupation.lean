/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.ClockRange
public import Kallenberg.Internal.LocalTime.GapIntervals
public import Kallenberg.Internal.LocalTime.GapPaths
public import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.ErgodicTheory.ShiftInvariance
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Order.LeftRightNhds

/-! # Auxiliary results: Simultaneous elapsed-time decomposition

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.InverseExcursions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.LocalTime

local instance gapOccupationNullSingletonLebesgueNNReal : NullSingletonClass lebesgueNNReal :=
  ⟨fun _ => Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton _⟩

private noncomputable def pathInverse (f : ℝ≥0 → ℝ) (s : ℝ) : WithTop ℝ≥0 :=
  sInf ((fun u : ℝ≥0 ↦ (u : WithTop ℝ≥0)) '' {u | s < f u})

private lemma ofReal_mul_coe_coe (c s : ℝ≥0) :
    ENNReal.ofReal ((c : ℝ) * (s : ℝ)) = (c : ℝ≥0∞) * (s : ℝ≥0∞) := by
  rw [← NNReal.coe_mul, ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul]

section DeterministicGaps

variable {S : Type*} [TopologicalSpace S]

private lemma timesAt_mem_of_frequently_right [T1Space S] {a : S} {x : CadlagPath S} {t : ℝ≥0}
    (hfreq : ∃ᶠ r in 𝓝[>] t, r ∈ x.timesAt a) :
    t ∈ x.timesAt a := by
  have hfreq' : ∃ᶠ r in 𝓝[>] t, x.1 r ∈ ({a} : Set S) := by
    simpa [CadlagPath.timesAt] using hfreq
  have hmem : x.1 t ∈ ({a} : Set S) :=
    isClosed_singleton.mem_of_frequently_of_tendsto hfreq' (x.2.isRightContinuous t)
  simpa [CadlagPath.timesAt] using hmem

private lemma gapEnd_le_of_frequently_right [T1Space S] {a : S} {x : CadlagPath S} {t : ℝ≥0}
    (hvisits : ∀ u : ℝ≥0, t < u → ∃ r ∈ x.timesAt a, t < r ∧ r < u) :
    gapEnd (x.timesAt a) t ≤ (t : ℝ≥0∞) := by
  rw [gapEnd, sInf_le_iff_forall_lt]
  intro b hb
  rcases eq_or_ne b ⊤ with rfl | hbne
  · obtain ⟨r, hrC, htr, -⟩ := hvisits (t + 1) (lt_add_one t)
    exact ⟨(r : ℝ≥0∞), ⟨r, ⟨htr, hrC⟩, rfl⟩, ENNReal.coe_lt_top⟩
  · obtain ⟨u, rfl⟩ := WithTop.ne_top_iff_exists.1 hbne
    have htu : t < u := ENNReal.coe_lt_coe.1 hb
    obtain ⟨r, hrC, htr, hru⟩ := hvisits u htu
    exact ⟨(r : ℝ≥0∞), ⟨r, ⟨htr, hrC⟩, rfl⟩, ENNReal.coe_lt_coe.2 hru⟩

private lemma not_mem_gapStarts_of_frequently_right [T1Space S] {a : S} {x : CadlagPath S} {t : ℝ≥0}
    (hvisits : ∀ u : ℝ≥0, t < u → ∃ r ∈ x.timesAt a, t < r ∧ r < u) :
    t ∉ gapStarts (x.timesAt a) := by
  intro ht
  exact (not_lt_of_ge (gapEnd_le_of_frequently_right hvisits)) ht.2

private lemma closure_diff_subset_gapStarts [T1Space S] {a : S} {x : CadlagPath S} :
    closure (x.timesAt a) \ x.timesAt a ⊆ gapStarts (x.timesAt a) := by
  intro t ht
  refine ⟨ht.1, ?_⟩
  have hnotC : t ∉ x.timesAt a := ht.2
  have hxa : x.1 t ≠ a := by simpa [CadlagPath.timesAt] using hnotC
  have hopen : IsOpen ({a} : Set S)ᶜ := isClosed_singleton.isOpen_compl
  have hmemU : x.1 t ∈ ({a} : Set S)ᶜ := by simpa using hxa
  have hev : ∀ᶠ r in 𝓝[>] t, x.1 r ∈ ({a} : Set S)ᶜ :=
    (x.2.isRightContinuous t).eventually (hopen.mem_nhds hmemU)
  obtain ⟨u, htu, hsub⟩ := (nhdsGT_basis t).mem_iff.1 hev
  have hno : ∀ r : ℝ≥0, t < r → r < u → r ∉ x.timesAt a := by
    intro r htr hru hrC
    have hmem : x.1 r ∈ ({a} : Set S)ᶜ := hsub ⟨htr, hru⟩
    exact hmem (by simpa [CadlagPath.timesAt] using hrC)
  have hbound : ∀ y ∈ (fun r : ℝ≥0 ↦ (r : ℝ≥0∞)) '' {r | t < r ∧ r ∈ x.timesAt a},
      (u : ℝ≥0∞) ≤ y := by
    rintro y ⟨r, ⟨htr, hrC⟩, rfl⟩
    have hle : u ≤ r := by
      by_contra hlt
      rw [not_le] at hlt
      exact hno r htr hlt hrC
    exact ENNReal.coe_le_coe.mpr hle
  have hu_le : (u : ℝ≥0∞) ≤ gapEnd (x.timesAt a) t := le_sInf hbound
  exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr htu) hu_le

private lemma gapEnd_eq_top_or_coe (C : Set ℝ≥0) (d : ℝ≥0) :
    gapEnd C d = ⊤ ∨ ∃ e : ℝ≥0, gapEnd C d = (e : ℝ≥0∞) := by
  by_cases h : gapEnd C d = ⊤
  · exact Or.inl h
  · obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.1 h
    exact Or.inr ⟨e, he.symm⟩

private lemma gapSet_eq_Ioi_of_gapEnd_eq_top {C : Set ℝ≥0} {d : ℝ≥0}
    (h : gapEnd C d = ⊤) :
    {r : ℝ≥0 | d < r ∧ (r : ℝ≥0∞) < gapEnd C d} = Set.Ioi d := by
  ext r
  simp [h]

private lemma gapSet_eq_Ioo_of_gapEnd_eq_coe {C : Set ℝ≥0} {d e : ℝ≥0}
    (h : gapEnd C d = (e : ℝ≥0∞)) :
    {r : ℝ≥0 | d < r ∧ (r : ℝ≥0∞) < gapEnd C d} = Set.Ioo d e := by
  ext r
  simp [h, ENNReal.coe_lt_coe]

private lemma measurableSet_gapSet (C : Set ℝ≥0) (d : ℝ≥0) :
    MeasurableSet {r : ℝ≥0 | d < r ∧ (r : ℝ≥0∞) < gapEnd C d} := by
  rcases gapEnd_eq_top_or_coe C d with h | ⟨e, h⟩
  · rw [gapSet_eq_Ioi_of_gapEnd_eq_top h]
    exact measurableSet_Ioi
  · rw [gapSet_eq_Ioo_of_gapEnd_eq_coe h]
    exact measurableSet_Ioo

private lemma lebesgueNNReal_Ioi (d : ℝ≥0) : lebesgueNNReal (Set.Ioi d) = ⊤ := by
  apply le_antisymm le_top
  rw [← ENNReal.iSup_natCast]
  refine iSup_le fun n : ℕ => ?_
  have hsub : Set.Ioc d (d + (n : ℝ≥0)) ⊆ Set.Ioi d := fun r hr => hr.1
  have hbound : lebesgueNNReal (Set.Ioc d (d + (n : ℝ≥0))) ≤ lebesgueNNReal (Set.Ioi d) :=
    measure_mono hsub
  have hval : lebesgueNNReal (Set.Ioc d (d + (n : ℝ≥0))) = (n : ℝ≥0∞) := by
    rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc, ← ENNReal.coe_sub, add_tsub_cancel_left]
    simp
  rwa [hval] at hbound

private lemma lebesgueNNReal_gapSet [T1Space S] {a : S} {x : CadlagPath S} {d : ℝ≥0}
    (hd : d ∈ gapStarts (x.timesAt a)) :
    lebesgueNNReal {r : ℝ≥0 | d < r ∧ (r : ℝ≥0∞) < gapEnd (x.timesAt a) d} =
      (x.excursionFrom a d).excursionLength a := by
  let C := x.timesAt a
  have hsum : (d : ℝ≥0∞) + (x.excursionFrom a d).excursionLength a = gapEnd C d :=
    (excursionFrom_mem_excursionPaths hd).2
  by_cases htop : gapEnd C d = ⊤
  · have hlen : (x.excursionFrom a d).excursionLength a = ⊤ := by
      have h := hsum
      rw [htop] at h
      rcases ENNReal.add_eq_top.1 h with hdtop | hltop
      · exact absurd hdtop ENNReal.coe_ne_top
      · exact hltop
    rw [gapSet_eq_Ioi_of_gapEnd_eq_top htop, lebesgueNNReal_Ioi, hlen]
  · obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.1 htop
    have hgap : gapEnd C d = (e : ℝ≥0∞) := he.symm
    have hsum' : (d : ℝ≥0∞) + (x.excursionFrom a d).excursionLength a = (e : ℝ≥0∞) := by
      rw [← hgap]
      exact hsum
    have hlen_ne_top : (x.excursionFrom a d).excursionLength a ≠ ⊤ := by
      intro hl
      have h : (e : ℝ≥0∞) = ⊤ := by
        rw [← hsum', hl, add_top]
      exact ENNReal.coe_ne_top h
    let l : ℝ≥0 := (x.excursionFrom a d).excursionLength a |>.toNNReal
    have hl_coe : (l : ℝ≥0∞) = (x.excursionFrom a d).excursionLength a :=
      ENNReal.coe_toNNReal hlen_ne_top
    have hdadd : (d : ℝ≥0∞) + (l : ℝ≥0∞) = (e : ℝ≥0∞) := by
      rw [hl_coe]
      exact hsum'
    have hdadd_nn : d + l = e := by
      apply ENNReal.coe_inj.1
      rw [ENNReal.coe_add]
      exact hdadd
    have hde : d < e := by
      have hlt := hd.2
      rw [hgap] at hlt
      exact ENNReal.coe_lt_coe.1 hlt
    have hIocIoo : Set.Ioc d e = Set.Ioo d e ∪ {e} := by
      ext r
      simp only [Set.mem_Ioc, Set.mem_union, Set.mem_Ioo, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hdr, hre⟩
        rcases eq_or_lt_of_le hre with rfl | hlt
        · exact Or.inr rfl
        · exact Or.inl ⟨hdr, hlt⟩
      · rintro (⟨hdr, hre⟩ | rfl)
        · exact ⟨hdr, hre.le⟩
        · exact ⟨hde, le_rfl⟩
    have hdisj : Disjoint (Set.Ioo d e) ({e} : Set ℝ≥0) := by
      rw [Set.disjoint_left]
      intro r hr1 hr2
      exact (ne_of_lt hr1.2) hr2
    have hIoc_eq : lebesgueNNReal (Set.Ioc d e) = lebesgueNNReal (Set.Ioo d e) := by
      conv_lhs => rw [hIocIoo]
      rw [measure_union hdisj (measurableSet_singleton e),
        Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton e, add_zero]
    have hval : lebesgueNNReal (Set.Ioo d e) = (e : ℝ≥0∞) - (d : ℝ≥0∞) := by
      rw [← hIoc_eq, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    have hsub_nn : e - d = l := by
      rw [← hdadd_nn, add_tsub_cancel_left]
    rw [gapSet_eq_Ioo_of_gapEnd_eq_coe hgap, hval, ← ENNReal.coe_sub, hsub_nn, hl_coe]

private lemma lebesgueNNReal_Iic_eq_add_compl {a : S} {x : CadlagPath S} (u : ℝ≥0) :
    lebesgueNNReal (Set.Iic u) =
      lebesgueNNReal (Set.Iic u ∩ closure (x.timesAt a)) +
        lebesgueNNReal ((closure (x.timesAt a))ᶜ ∩ Set.Iic u) := by
  have h := measure_inter_add_sdiff (μ := lebesgueNNReal) (Set.Iic u)
    (isClosed_closure (s := x.timesAt a)).measurableSet
  have hdiff : Set.Iic u \ closure (x.timesAt a) = (closure (x.timesAt a))ᶜ ∩ Set.Iic u := by
    ext r
    simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_inter_iff]
    tauto
  rw [hdiff] at h
  exact h.symm

private lemma lebesgueNNReal_inter_closure_eq_inter [T1Space S] {a : S} {x : CadlagPath S} (u : ℝ≥0) :
    lebesgueNNReal (Set.Iic u ∩ closure (x.timesAt a)) =
      lebesgueNNReal (Set.Iic u ∩ x.timesAt a) := by
  have hnull : lebesgueNNReal (closure (x.timesAt a) \ x.timesAt a) = 0 := by
    have hcnt : (closure (x.timesAt a) \ x.timesAt a).Countable :=
      (countable_gapStarts (x.timesAt a)).mono (closure_diff_subset_gapStarts (a := a) (x := x))
    exact hcnt.measure_zero lebesgueNNReal
  have hdiff_null : lebesgueNNReal ((Set.Iic u ∩ closure (x.timesAt a)) \ (Set.Iic u ∩ x.timesAt a)) = 0 := by
    apply measure_mono_null ?_ hnull
    intro r hr
    simp only [Set.mem_sdiff, Set.mem_inter_iff] at hr ⊢
    exact ⟨hr.1.2, fun hC => hr.2 ⟨hr.1.1, hC⟩⟩
  apply le_antisymm
  · have hsub_union : Set.Iic u ∩ closure (x.timesAt a) ⊆
        (Set.Iic u ∩ x.timesAt a) ∪ ((Set.Iic u ∩ closure (x.timesAt a)) \ (Set.Iic u ∩ x.timesAt a)) := by
      intro r hr
      by_cases hC : r ∈ x.timesAt a
      · exact Or.inl ⟨hr.1, hC⟩
      · exact Or.inr ⟨hr, fun h => hC h.2⟩
    calc lebesgueNNReal (Set.Iic u ∩ closure (x.timesAt a))
        ≤ lebesgueNNReal ((Set.Iic u ∩ x.timesAt a) ∪
            ((Set.Iic u ∩ closure (x.timesAt a)) \ (Set.Iic u ∩ x.timesAt a))) :=
          measure_mono hsub_union
      _ ≤ lebesgueNNReal (Set.Iic u ∩ x.timesAt a) +
            lebesgueNNReal ((Set.Iic u ∩ closure (x.timesAt a)) \ (Set.Iic u ∩ x.timesAt a)) :=
          measure_union_le _ _
      _ = lebesgueNNReal (Set.Iic u ∩ x.timesAt a) := by rw [hdiff_null, add_zero]
  · exact measure_mono (Set.inter_subset_inter_right _ (subset_closure))

private lemma lebesgueNNReal_compl_inter_Iic_eq_tsum {a : S} {x : CadlagPath S}
    (h0 : x.1 0 = a) (u : ℝ≥0) :
    lebesgueNNReal ((closure (x.timesAt a))ᶜ ∩ Set.Iic u) =
      ∑' d : gapStarts (x.timesAt a),
        lebesgueNNReal ({r : ℝ≥0 | d.1 < r ∧ (r : ℝ≥0∞) < gapEnd (x.timesAt a) d.1} ∩ Set.Iic u) := by
  set C := x.timesAt a
  have h0cl : (0 : ℝ≥0) ∈ closure C :=
    subset_closure (by simpa [C, CadlagPath.timesAt] using h0)
  let G : ℝ≥0 → Set ℝ≥0 := fun d => {r : ℝ≥0 | d < r ∧ (r : ℝ≥0∞) < gapEnd C d}
  have hdecomp := compl_closure_eq_iUnion_gaps (C := C) h0cl
  have hcompl : (closure C)ᶜ = ⋃ d ∈ gapStarts C, G d := hdecomp.1
  have hdisj : (gapStarts C).PairwiseDisjoint G := hdecomp.2.1
  have hset : (closure C)ᶜ ∩ Set.Iic u =
      ⋃ d ∈ gapStarts C, (G d ∩ Set.Iic u) := by
    rw [hcompl]
    ext r
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨⟨d, hd, hr⟩, hu⟩
      exact ⟨d, hd, hr, hu⟩
    · rintro ⟨d, hd, hr, hu⟩
      exact ⟨⟨d, hd, hr⟩, hu⟩
  rw [hset]
  refine measure_biUnion (countable_gapStarts C) ?_ ?_
  · intro d hd d' hd' hne
    exact (hdisj hd hd' hne).mono Set.inter_subset_left Set.inter_subset_left
  · intro d _
    exact (measurableSet_gapSet C d).inter measurableSet_Iic

end DeterministicGaps

section DeterministicIdentity

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S}

private theorem path_identity {x : CadlagPath S} {L : ℝ≥0 → ℝ} {c : ℝ≥0}
    {μ : Measure (ℝ≥0 × CadlagPath S)}
    (h0 : x.1 0 = a) (hzero : L 0 = 0) (hmono : Monotone L) (hcont : Continuous L)
    (hsupp : (pathMeasure L).support = closure (x.timesAt a))
    (hocc : ∀ u : ℝ≥0, lebesgueNNReal (x.timesAt a ∩ Set.Iic u) = ENNReal.ofReal (c * L u))
    (hμ : μ.restrict ({u : ℝ≥0 | (u : ℝ≥0∞) ≤ ⨆ t, ENNReal.ofReal (L t)} ×ˢ Set.univ) =
      x.excursionPointMeasure a L)
    (s : ℝ≥0) :
    timeToENNReal (pathInverse L (s : ℝ)) =
      (c : ℝ≥0∞) * (s : ℝ≥0∞) +
        ∫⁻ p in Set.Iic s ×ˢ Set.univ, p.2.excursionLength a ∂μ := by
  let C := x.timesAt a
  let T := pathInverse L (s : ℝ)
  by_cases hTtop : T = ⊤
  · have hL_le_s : ∀ u : ℝ≥0, L u ≤ (s : ℝ) := by
      intro u
      by_contra hlt
      rw [not_le] at hlt
      have hmem : (u : WithTop ℝ≥0) ∈
          (fun v : ℝ≥0 ↦ (v : WithTop ℝ≥0)) '' {v | (s : ℝ) < L v} := ⟨u, hlt, rfl⟩
      have hle : T ≤ (u : WithTop ℝ≥0) := sInf_le hmem
      rw [hTtop] at hle
      exact not_le_of_gt (WithTop.coe_lt_top u) hle
    have hterm_le : (⨆ v : ℝ≥0, ENNReal.ofReal (L v)) ≤ (s : ℝ≥0∞) := by
      refine iSup_le fun v => ?_
      calc ENNReal.ofReal (L v) ≤ ENNReal.ofReal (s : ℝ) := ENNReal.ofReal_le_ofReal (hL_le_s v)
        _ = (s : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    let B : Set (ℝ≥0 × CadlagPath S) := Set.Iic s ×ˢ Set.univ
    let A : Set (ℝ≥0 × CadlagPath S) :=
      {u : ℝ≥0 | (u : ℝ≥0∞) ≤ ⨆ v : ℝ≥0, ENNReal.ofReal (L v)} ×ˢ Set.univ
    have hμm : μ.restrict A = x.excursionPointMeasure a L := by
      simpa [A] using hμ
    have hAB : A ⊆ B := by
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      exact ⟨ENNReal.coe_le_coe.1 (le_trans hu hterm_le), trivial⟩
    have hInt_A : ∫⁻ p in A, p.2.excursionLength a ∂μ =
        ∫⁻ p, p.2.excursionLength a ∂(x.excursionPointMeasure a L) := by
      rw [hμm]
    let gapOccupationCadlagStandardBorel : StandardBorelSpace (CadlagPath S) :=
      (Kallenberg.standardBorelSpace_continuousPath_and_cadlagPath (S := S)).2
    let gapOccupationProductMeasurableSingleton : MeasurableSingletonClass (ℝ≥0 × CadlagPath S) :=
      inferInstance
    let gapOccupationGapStartsCountable : Countable (gapStarts C) :=
      Set.countable_coe_iff.mpr (countable_gapStarts C)
    have hInt_full : ∫⁻ p, p.2.excursionLength a ∂(x.excursionPointMeasure a L) =
        ∑' d : gapStarts C, (x.excursionFrom a d.1).excursionLength a := by
      simp only [CadlagPath.excursionPointMeasure]
      rw [lintegral_sum_measure]
      apply tsum_congr
      intro d
      exact lintegral_dirac _ _
    have hsum_top : ⊤ ≤ (c : ℝ≥0∞) * (s : ℝ≥0∞) +
        ∑' d : gapStarts C, (x.excursionFrom a d.1).excursionLength a := by
      rw [← ENNReal.iSup_natCast]
      refine iSup_le fun n : ℕ => ?_
      let u : ℝ≥0 := (n : ℝ≥0)
      have hsplit := lebesgueNNReal_Iic_eq_add_compl (a := a) (x := x) u
      have hclosure := lebesgueNNReal_inter_closure_eq_inter (a := a) (x := x) u
      have hocc_u : lebesgueNNReal (Set.Iic u ∩ x.timesAt a) = ENNReal.ofReal (c * L u) := by
        rw [Set.inter_comm]
        exact hocc u
      have hterm1 : lebesgueNNReal (Set.Iic u ∩ x.timesAt a) ≤ (c : ℝ≥0∞) * (s : ℝ≥0∞) := by
        rw [hocc_u]
        calc ENNReal.ofReal (c * L u) ≤ ENNReal.ofReal (c * (s : ℝ)) := by
              apply ENNReal.ofReal_le_ofReal
              exact mul_le_mul_of_nonneg_left (hL_le_s u) (NNReal.coe_nonneg c)
          _ = (c : ℝ≥0∞) * (s : ℝ≥0∞) := ofReal_mul_coe_coe c s
      have hterm2 : lebesgueNNReal ((closure (x.timesAt a))ᶜ ∩ Set.Iic u) ≤
          ∑' d : gapStarts C, (x.excursionFrom a d.1).excursionLength a := by
        rw [lebesgueNNReal_compl_inter_Iic_eq_tsum (a := a) (x := x) h0 u]
        refine ENNReal.tsum_le_tsum fun d => ?_
        calc lebesgueNNReal ({r : ℝ≥0 | d.1 < r ∧ (r : ℝ≥0∞) < gapEnd (x.timesAt a) d.1} ∩ Set.Iic u)
            ≤ lebesgueNNReal {r : ℝ≥0 | d.1 < r ∧ (r : ℝ≥0∞) < gapEnd (x.timesAt a) d.1} :=
              measure_mono Set.inter_subset_left
          _ = (x.excursionFrom a d.1).excursionLength a := lebesgueNNReal_gapSet d.2
      have hle : lebesgueNNReal (Set.Iic u) = (n : ℝ≥0∞) := by
        rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
        simp [u]
      rw [← hle, hsplit, hclosure]
      exact add_le_add hterm1 hterm2
    have hsum_eq_top : (∑' d : gapStarts C, (x.excursionFrom a d.1).excursionLength a) = ⊤ := by
      have htot : (c : ℝ≥0∞) * (s : ℝ≥0∞) +
          ∑' d : gapStarts C, (x.excursionFrom a d.1).excursionLength a = ⊤ :=
        le_antisymm le_top hsum_top
      have hcs_ne_top : (c : ℝ≥0∞) * (s : ℝ≥0∞) ≠ ⊤ := by
        rw [← ENNReal.coe_mul]
        exact ENNReal.coe_ne_top
      rcases ENNReal.add_eq_top.mp htot with hcs | hsum
      · exact absurd hcs hcs_ne_top
      · exact hsum
    have hInt_ge : (∑' d : gapStarts C, (x.excursionFrom a d.1).excursionLength a) ≤
        ∫⁻ p in B, p.2.excursionLength a ∂μ := by
      calc ∑' d : gapStarts C, (x.excursionFrom a d.1).excursionLength a
          = ∫⁻ p, p.2.excursionLength a ∂(x.excursionPointMeasure a L) := hInt_full.symm
        _ = ∫⁻ p in A, p.2.excursionLength a ∂μ := hInt_A.symm
        _ ≤ ∫⁻ p in B, p.2.excursionLength a ∂μ := lintegral_mono_set hAB
    have hInt_top : ∫⁻ p in B, p.2.excursionLength a ∂μ = ⊤ :=
      le_antisymm le_top (hsum_eq_top ▸ hInt_ge)
    have hInt_top' : ∫⁻ p in Set.Iic s ×ˢ (Set.univ : Set (CadlagPath S)),
        p.2.excursionLength a ∂μ = ⊤ := by
      simpa [B] using hInt_top
    rw [show pathInverse L (s : ℝ) = ⊤ from hTtop, hInt_top', add_top]
    rfl
  · obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hTtop
    have hTt : T = (t : WithTop ℝ≥0) := ht.symm
    obtain ⟨hLt, hgrowth⟩ :=
      (inverse_spec hcont hmono hzero s t).1 (by simpa [T, pathInverse] using hTt)
    have hgrowth' : ∀ u : ℝ≥0, t < u → L t < L u := by
      intro u hu
      rw [hLt]
      exact hgrowth u hu
    have hvisits : ∀ u : ℝ≥0, t < u → ∃ r ∈ x.timesAt a, t < r ∧ r < u :=
      (right_growth (f := L) hcont hmono x hsupp t).1 hgrowth'
    have hfreq : ∃ᶠ r in 𝓝[>] t, r ∈ x.timesAt a := by
      rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨u, htu, hsub⟩ := (nhdsGT_basis t).mem_iff.1 hU
      obtain ⟨r, hrC, htr, hru⟩ := hvisits u htu
      exact ⟨r, hsub ⟨htr, hru⟩, hrC⟩
    have htC : t ∈ C := timesAt_mem_of_frequently_right (a := a) (x := x) hfreq
    have hnot_gapStarts : t ∉ gapStarts C :=
      not_mem_gapStarts_of_frequently_right (a := a) (x := x) hvisits
    have hgap_term : ∀ d : gapStarts C,
        lebesgueNNReal ({r : ℝ≥0 | d.1 < r ∧ (r : ℝ≥0∞) < gapEnd C d.1} ∩ Set.Iic t) =
          if d.1 < t then (x.excursionFrom a d.1).excursionLength a else 0 := by
      intro d
      by_cases hdt : d.1 < t
      · have hle : gapEnd C d.1 ≤ (t : ℝ≥0∞) := sInf_le ⟨t, ⟨hdt, htC⟩, rfl⟩
        have hsubset : {r : ℝ≥0 | d.1 < r ∧ (r : ℝ≥0∞) < gapEnd C d.1} ⊆ Set.Iic t := by
          intro r hr
          have hrt : (r : ℝ≥0∞) < (t : ℝ≥0∞) := lt_of_lt_of_le hr.2 hle
          exact ENNReal.coe_le_coe.1 hrt.le
        have hinter : {r : ℝ≥0 | d.1 < r ∧ (r : ℝ≥0∞) < gapEnd C d.1} ∩ Set.Iic t =
            {r : ℝ≥0 | d.1 < r ∧ (r : ℝ≥0∞) < gapEnd C d.1} :=
          Set.inter_eq_left.mpr hsubset
        rw [hinter, lebesgueNNReal_gapSet d.2, ite_eq_left hdt]
      · have hempty : {r : ℝ≥0 | d.1 < r ∧ (r : ℝ≥0∞) < gapEnd C d.1} ∩ Set.Iic t = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          intro r hr
          exact hdt (lt_of_lt_of_le hr.1.1 hr.2)
        rw [hempty, measure_empty, ite_eq_right hdt]
    have hsum_gaps : lebesgueNNReal ((closure C)ᶜ ∩ Set.Iic t) =
        ∑' d : gapStarts C, if d.1 < t then (x.excursionFrom a d.1).excursionLength a else 0 := by
      calc lebesgueNNReal ((closure C)ᶜ ∩ Set.Iic t)
          = ∑' d : gapStarts C,
              lebesgueNNReal ({r : ℝ≥0 | d.1 < r ∧ (r : ℝ≥0∞) < gapEnd C d.1} ∩ Set.Iic t) := by
            exact lebesgueNNReal_compl_inter_Iic_eq_tsum (a := a) (x := x) h0 t
        _ = ∑' d : gapStarts C,
              if d.1 < t then (x.excursionFrom a d.1).excursionLength a else 0 := by
            apply tsum_congr
            intro d
            exact hgap_term d
    have hIic_split := lebesgueNNReal_Iic_eq_add_compl (a := a) (x := x) t
    have hmeasure_closure_eq := lebesgueNNReal_inter_closure_eq_inter (a := a) (x := x) t
    have hocc_val : lebesgueNNReal (Set.Iic t ∩ C) = (c : ℝ≥0∞) * (s : ℝ≥0∞) := by
      have hocc' : lebesgueNNReal (C ∩ Set.Iic t) = ENNReal.ofReal (c * L t) := hocc t
      rw [Set.inter_comm, hocc', hLt]
      exact ofReal_mul_coe_coe c s
    have hsplit_eq : (t : ℝ≥0∞) = (c : ℝ≥0∞) * (s : ℝ≥0∞) +
        ∑' d : gapStarts C, if d.1 < t then (x.excursionFrom a d.1).excursionLength a else 0 := by
      have h := hIic_split
      rw [Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic, hmeasure_closure_eq, hocc_val, hsum_gaps] at h
      exact h
    let B : Set (ℝ≥0 × CadlagPath S) := Set.Iic s ×ˢ Set.univ
    let A : Set (ℝ≥0 × CadlagPath S) :=
      {u : ℝ≥0 | (u : ℝ≥0∞) ≤ ⨆ v : ℝ≥0, ENNReal.ofReal (L v)} ×ˢ Set.univ
    have hμm : μ.restrict A = x.excursionPointMeasure a L := by
      simpa [A] using hμ
    have hsLt : (s : ℝ≥0∞) < ⨆ v : ℝ≥0, ENNReal.ofReal (L v) := by
      have hstep := hgrowth (t + 1) (lt_add_one t)
      have hpos : 0 < L (t + 1) := lt_of_le_of_lt (NNReal.coe_nonneg s) hstep
      have hof : (s : ℝ≥0∞) < ENNReal.ofReal (L (t + 1)) := by
        rw [← ENNReal.ofReal_coe_nnreal (p := s)]
        exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hstep, hpos⟩
      exact lt_of_lt_of_le hof (le_iSup (fun v : ℝ≥0 ↦ ENNReal.ofReal (L v)) (t + 1))
    have hBA : B ⊆ A := by
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      have huE : (u : ℝ≥0∞) ≤ (s : ℝ≥0∞) := ENNReal.coe_le_coe.mpr hu
      exact ⟨le_trans huE hsLt.le, trivial⟩
    have hInt_eq : ∫⁻ p in B, p.2.excursionLength a ∂μ =
        ∫⁻ p in B, p.2.excursionLength a ∂(μ.restrict A) := by
      rw [Measure.restrict_restrict_of_subset hBA]
    have hInt_mu : ∫⁻ p in B, p.2.excursionLength a ∂μ =
        ∫⁻ p in B, p.2.excursionLength a ∂(x.excursionPointMeasure a L) := by
      calc ∫⁻ p in B, p.2.excursionLength a ∂μ
          = ∫⁻ p in B, p.2.excursionLength a ∂(μ.restrict A) := hInt_eq
        _ = ∫⁻ p in B, p.2.excursionLength a ∂(x.excursionPointMeasure a L) := by rw [hμm]
    let gapOccupationCadlagStandardBorel : StandardBorelSpace (CadlagPath S) :=
      (Kallenberg.standardBorelSpace_continuousPath_and_cadlagPath (S := S)).2
    let gapOccupationProductMeasurableSingleton : MeasurableSingletonClass (ℝ≥0 × CadlagPath S) :=
      inferInstance
    let gapOccupationGapStartsCountable : Countable (gapStarts C) :=
      Set.countable_coe_iff.mpr (countable_gapStarts C)
    have hInt_point : ∫⁻ p in B, p.2.excursionLength a ∂(x.excursionPointMeasure a L) =
        ∑' d : gapStarts C, if d.1 < t then (x.excursionFrom a d.1).excursionLength a else 0 := by
      classical
      simp only [CadlagPath.excursionPointMeasure]
      change ∫⁻ p, p.2.excursionLength a ∂
          ((Measure.sum fun d : gapStarts C ↦
            Measure.dirac ((L d.1).toNNReal, x.excursionFrom a d.1)).restrict B) = _
      rw [Measure.restrict_sum_of_countable, lintegral_sum_measure]
      apply tsum_congr
      intro d
      have hdirac : ∫⁻ p, p.2.excursionLength a ∂
          ((Measure.dirac ((L d.1).toNNReal, x.excursionFrom a d.1)).restrict B) =
          if ((L d.1).toNNReal, x.excursionFrom a d.1) ∈ B then
            (x.excursionFrom a d.1).excursionLength a else 0 :=
        setLIntegral_dirac (a := ((L d.1).toNNReal, x.excursionFrom a d.1)) _ B
      rw [hdirac]
      have hcond : ((L d.1).toNNReal, x.excursionFrom a d.1) ∈ B ↔ d.1 < t := by
        have hmemB : ((L d.1).toNNReal, x.excursionFrom a d.1) ∈ B ↔ (L d.1).toNNReal ≤ s := by
          simp [B]
        rw [hmemB, Real.toNNReal_le_iff_le_coe]
        constructor
        · intro hle
          have hle' : d.1 ≤ t := by
            by_contra hlt
            have htd : t < d.1 := not_le.mp hlt
            exact (not_lt_of_ge hle) (hgrowth d.1 htd)
          exact lt_of_le_of_ne hle' (fun h => hnot_gapStarts (h ▸ d.2))
        · intro hlt
          rw [← hLt]
          exact hmono (le_of_lt hlt)
      by_cases hdt : d.1 < t
      · rw [ite_eq_left (hcond.mpr hdt), ite_eq_left hdt]
      · rw [ite_eq_right (fun h => hdt (hcond.mp h)), ite_eq_right hdt]
    have hInt_sum : ∫⁻ p in B, p.2.excursionLength a ∂μ =
        ∑' d : gapStarts C, if d.1 < t then (x.excursionFrom a d.1).excursionLength a else 0 :=
      hInt_mu.trans hInt_point
    have htime : timeToENNReal T = (t : ℝ≥0∞) := by
      rw [hTt]
      rfl
    have hgoal : timeToENNReal T = (c : ℝ≥0∞) * (s : ℝ≥0∞) +
        ∫⁻ p in B, p.2.excursionLength a ∂μ := by
      rw [htime, hInt_sum]
      exact hsplit_eq
    simpa [B] using hgoal

end DeterministicIdentity

section InverseLocalTime

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S}
  {X : Ω → CadlagPath S} {ν : Measure (CadlagPath S)} {c : ℝ≥0} {L : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], Theorem 29.13 (ii): almost surely, for every level `s` simultaneously,
the inverse local time is the drift `c s` plus the integral of the excursion lengths over the
excursion point process up to the level `s`. -/
theorem ae_inverseRate_eq_add_lintegral (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a)
    (hL : IsExcursionLocalTime 𝓕 P a X ν c L)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {π : Ω' → Ω}
    {ξ : Ω' → Measure (ℝ≥0 × CadlagPath S)}
    (hξ : IsExcursionPointProcess a X ν L P π ξ P') :
    ∀ᵐ ω ∂P', ∀ s : ℝ≥0, timeToENNReal (inverseRate L (s : ℝ) (π ω)) =
      c * s + ∫⁻ p in Set.Iic s ×ˢ Set.univ, p.2.excursionLength a ∂ξ ω := by
  have h0' : ∀ᵐ ω ∂P', (X (π ω)).1 0 = a :=
    hξ.measurePreserving.quasiMeasurePreserving.ae h0
  have hzero' : ∀ᵐ ω ∂P', L 0 (π ω) = 0 :=
    hξ.measurePreserving.quasiMeasurePreserving.ae hL.ae_zero
  have hmono' : ∀ᵐ ω ∂P', Monotone fun t ↦ L t (π ω) :=
    hξ.measurePreserving.quasiMeasurePreserving.ae hL.ae_monotone
  have hcont' : ∀ᵐ ω ∂P', Continuous fun t ↦ L t (π ω) :=
    hξ.measurePreserving.quasiMeasurePreserving.ae hL.ae_continuous
  have hsupp' : ∀ᵐ ω ∂P', (pathMeasure fun t ↦ L t (π ω)).support = closure ((X (π ω)).timesAt a) :=
    hξ.measurePreserving.quasiMeasurePreserving.ae hL.ae_support_eq
  have hocc' : ∀ᵐ ω ∂P', ∀ u : ℝ≥0, lebesgueNNReal ((X (π ω)).timesAt a ∩ Set.Iic u) =
      ENNReal.ofReal (c * L u (π ω)) :=
    hξ.measurePreserving.quasiMeasurePreserving.ae hL.ae_lebesgueNNReal_eq
  filter_upwards [h0', hzero', hmono', hcont', hsupp', hocc', hξ.ae_restrict_eq]
    with ω h0ω hzeroω hmonoω hcontω hsuppω hoccω hξω
  intro s
  have h := path_identity (a := a) (x := X (π ω)) (L := fun t ↦ L t (π ω)) (c := c)
    (μ := ξ ω) h0ω hzeroω hmonoω hcontω hsuppω hoccω (by simpa [terminalValue] using hξω) s
  simpa [inverseRate, debut, pathInverse] using h

end InverseLocalTime

end Kallenberg.Internal.LocalTime
