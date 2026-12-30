/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.Internal.OneDimensionalDiffusions.StateContinuity
public import Kallenberg.Internal.OneDimensionalDiffusions.RemoteEnd
public import Kallenberg.Internal.OneDimensionalDiffusions.ScaleCriterion
import Kallenberg.Internal.OneDimensionalDiffusions.CrossingLaw
-- `import all` for the private `coe_mem_uIcc`
import all Kallenberg.Internal.OneDimensionalDiffusions.CrossingLaw
import Kallenberg.Internal.OneDimensionalDiffusions.HitEvents
import Kallenberg.Internal.OneDimensionalDiffusions.IntervalEnds
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Auxiliary results: Zero difference at finite omitted ends

Lemmas for the proofs of the statements of `Kallenberg.OneDimensionalDiffusions.Speed`: continuity
of observed means at finite boundary points and the matching relation for two diffusions on natural
scale. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg
namespace Internal.OneDimensionalDiffusions

open StateContinuity

variable {I : Set ℝ} {P : Kernel EReal (ContinuousPath EReal)}

namespace BoundaryLimit

/-- Continuity along the interior of `I` at a boundary point extends to continuity along its
closure. -/
private lemma continuousWithinAt_closure_of_nhdsWithin_interior
    (hp : IsRegularDiffusion I P) {e : EReal}
    (he_mem : e ∈ ((↑) '' closure I : Set EReal)) (hInt : e ∉ ((↑) '' interior I : Set EReal))
    {g : EReal → ℝ}
    (hlim : Tendsto g (𝓝[((↑) '' interior I : Set EReal)] e) (𝓝 (g e))) :
    ContinuousWithinAt g ((↑) '' closure I) e := by
  obtain ⟨eR, heR_cl, rfl⟩ := he_mem
  obtain ⟨a, b, hab, hclE, hint, hclR, hends⟩ :=
    IntervalEnds.ends hp.ordConnected hp.nonempty_interior
  have he_ab : (eR : EReal) = a ∨ (eR : EReal) = b := by
    have hmem : (eR : EReal) ∈ Set.Icc a b := by
      have := heR_cl
      rw [hclR] at this
      exact this
    have hnot : (eR : EReal) ∉ Set.Ioo a b := by
      intro h
      apply hInt
      rw [hint]
      exact h
    have hmem2 : (eR : EReal) ∈ ({a, b} : Set EReal) := by
      rw [← Set.Icc_sdiff_Ioo_same hab.le]
      exact ⟨hmem, hnot⟩
    simpa using hmem2
  have hT_sub : ((↑) '' closure I : Set EReal) ⊆ ((↑) '' interior I : Set EReal) ∪ {a, b} := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hmem : (x : EReal) ∈ Set.Icc a b := by
      have := hx
      rw [hclR] at this
      exact this
    by_cases hIoo : (x : EReal) ∈ Set.Ioo a b
    · left
      rw [hint]
      exact hIoo
    · right
      have hmem2 : (x : EReal) ∈ ({a, b} : Set EReal) := by
        rw [← Set.Icc_sdiff_Ioo_same hab.le]
        exact ⟨hmem, hIoo⟩
      simpa using hmem2
  have hTe : (eR : EReal) ∈ ((↑) '' closure I : Set EReal) := ⟨eR, heR_cl, rfl⟩
  rcases he_ab with hea | heb
  · obtain ⟨c, hc1, hc2⟩ := exists_between hab
    rw [← hea] at hc1
    let V : Set EReal := Set.Iio c
    have hVopen : IsOpen V := isOpen_Iio
    have hVmem : (eR : EReal) ∈ V := hc1
    have hInter : ((↑) '' closure I : Set EReal) ∩ V =
        (((↑) '' interior I : Set EReal) ∪ {(eR : EReal)}) ∩ V := by
      ext z
      constructor
      · intro ⟨hzT, hzV⟩
        rcases hT_sub hzT with hzS | hzab
        · exact ⟨Or.inl hzS, hzV⟩
        · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hzab
          rcases hzab with hza | hzb
          · exact ⟨Or.inr (by rw [Set.mem_singleton_iff, hea]; exact hza), hzV⟩
          · exact absurd (hzb ▸ hzV) (not_lt_of_gt hc2)
      · intro ⟨hzU, hzV⟩
        refine ⟨?_, hzV⟩
        rcases hzU with hzS | hze
        · exact Set.image_mono (interior_subset.trans subset_closure) hzS
        · rw [Set.mem_singleton_iff.1 hze]
          exact hTe
    have hEq : 𝓝[((↑) '' closure I : Set EReal)] (eR : EReal) =
        𝓝[(((↑) '' interior I : Set EReal) ∪ {(eR : EReal)})] (eR : EReal) :=
      nhdsWithin_eq_nhdsWithin' (hVopen.mem_nhds hVmem) hInter
    change Tendsto g (𝓝[((↑) '' closure I : Set EReal)] (eR : EReal)) (𝓝 (g (eR : EReal)))
    rw [hEq, nhdsWithin_union, nhdsWithin_singleton]
    exact hlim.sup (tendsto_pure_nhds g (eR : EReal))
  · obtain ⟨c, hc1, hc2⟩ := exists_between hab
    rw [← heb] at hc2
    let V : Set EReal := Set.Ioi c
    have hVopen : IsOpen V := isOpen_Ioi
    have hVmem : (eR : EReal) ∈ V := hc2
    have hInter : ((↑) '' closure I : Set EReal) ∩ V =
        (((↑) '' interior I : Set EReal) ∪ {(eR : EReal)}) ∩ V := by
      ext z
      constructor
      · intro ⟨hzT, hzV⟩
        rcases hT_sub hzT with hzS | hzab
        · exact ⟨Or.inl hzS, hzV⟩
        · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hzab
          rcases hzab with hza | hzb
          · exfalso
            have hzgt : c < z := hzV
            rw [hza] at hzgt
            exact not_lt_of_gt hc1 hzgt
          · exact ⟨Or.inr (by rw [Set.mem_singleton_iff, heb]; exact hzb), hzV⟩
      · intro ⟨hzU, hzV⟩
        refine ⟨?_, hzV⟩
        rcases hzU with hzS | hze
        · exact Set.image_mono (interior_subset.trans subset_closure) hzS
        · rw [Set.mem_singleton_iff.1 hze]
          exact hTe
    have hEq : 𝓝[((↑) '' closure I : Set EReal)] (eR : EReal) =
        𝓝[(((↑) '' interior I : Set EReal) ∪ {(eR : EReal)})] (eR : EReal) :=
      nhdsWithin_eq_nhdsWithin' (hVopen.mem_nhds hVmem) hInter
    change Tendsto g (𝓝[((↑) '' closure I : Set EReal)] (eR : EReal)) (𝓝 (g (eR : EReal)))
    rw [hEq, nhdsWithin_union, nhdsWithin_singleton]
    exact hlim.sup (tendsto_pure_nhds g (eR : EReal))

/-- On natural scale, from a point between two distinct interior points, the probability to reach
one before an inaccessible endpoint on the other side is at most the natural-scale crossing
probability. -/
private lemma measureReal_hit_le
    (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {e u y : ℝ} (he : (e : EReal) ∈ intervalEndpoints I) (hu : u ∈ interior I) (hy : y ∈ interior I)
    (huy : y ∈ Set.Ioo (min e u) (max e u))
    (hna : ¬ IsAccessiblePoint I P (e : EReal)) (t : ℝ≥0) :
    (P (y : EReal)).real {w | firstHitTime (u : EReal) w.1 ≤ t} ≤ (e - y) / (e - u) := by
  have := hp.isMarkovKernel
  obtain ⟨a, b, hab, hclE, hint, hclR, hends⟩ :=
    IntervalEnds.ends hp.ordConnected hp.nonempty_interior
  have he_ab : (e : EReal) = a ∨ (e : EReal) = b := by
    rw [hends] at he
    simpa using he
  have hu_ab : (u : EReal) ∈ Set.Ioo a b := by
    rw [← hint]
    exact ⟨u, hu, rfl⟩
  have hy_ab : (y : EReal) ∈ Set.Ioo a b := by
    rw [← hint]
    exact ⟨y, hy, rfl⟩
  have hne_ue : u ≠ e := by
    rintro rfl
    simp at huy
  have hor : (u < y ∧ y < e) ∨ (e < y ∧ y < u) := by
    rcases lt_or_gt_of_ne hne_ue with hue | heu
    · left
      rw [min_eq_right hue.le, max_eq_left hue.le] at huy
      exact huy
    · right
      rw [min_eq_left heu.le, max_eq_right heu.le] at huy
      exact huy
  have hzero : ∀ x ∈ interior I, P (x : EReal) {w | firstHitTime (e : EReal) w.1 < ⊤} = 0 := by
    intro x hx
    by_contra h
    exact hna ⟨x, hx, h⟩
  let z : ℕ → ℝ := fun n => e - (e - y) / ((n : ℝ) + 2)
  have hz_tendsto : Tendsto z atTop (𝓝 e) := by
    have hdiv : Tendsto (fun n : ℕ => (e - y) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_div_atTop (e - y)
    simpa [z] using tendsto_const_nhds.sub hdiv
  have hz_ereal_tendsto : Tendsto (fun n : ℕ => (z n : EReal)) atTop (𝓝 (e : EReal)) :=
    EReal.tendsto_coe.mpr hz_tendsto
  have hz_between : ∀ n : ℕ, (y < z n ∧ z n < e) ∨ (e < z n ∧ z n < y) := by
    intro n
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    rcases hor with ⟨huy1, hye⟩ | ⟨hey, hyu⟩
    · left
      have hpos : 0 < e - y := by linarith
      have h1 : (e - y) / ((n : ℝ) + 2) < e - y := by
        rw [div_lt_iff₀ hden]; nlinarith
      have h2 : 0 < (e - y) / ((n : ℝ) + 2) := div_pos hpos hden
      simp only [z]
      constructor <;> linarith
    · right
      have hneg : e - y < 0 := by linarith
      have h1 : e - y < (e - y) / ((n : ℝ) + 2) := by
        rw [lt_div_iff₀ hden]; nlinarith
      have h2 : (e - y) / ((n : ℝ) + 2) < 0 := div_neg_of_neg_of_pos hneg hden
      simp only [z]
      constructor <;> linarith
  have hyz_of_right : ∀ n : ℕ, u < y → y < e → y < z n := by
    intro n h1 h2
    rcases hz_between n with h | h
    · exact h.1
    · linarith [h.1, h.2, h2]
  have hzy_of_left : ∀ n : ℕ, e < y → y < u → z n < y := by
    intro n h1 h2
    rcases hz_between n with h | h
    · linarith [h.1, h.2, h1]
    · exact h.2
  have hz_mem : ∀ n : ℕ, z n ∈ interior I := by
    intro n
    have hmem : (z n : EReal) ∈ Set.Ioo a b := by
      rcases hor with ⟨huy1, hye⟩ | ⟨hey, hyu⟩
      · have hb : (e : EReal) = b := by
          rcases he_ab with hea | heb
          · exfalso
            have h1 : (y : EReal) < a := by
              have : (y : EReal) < (e : EReal) := EReal.coe_lt_coe hye
              rwa [hea] at this
            exact not_lt_of_ge hy_ab.1.le h1
          · exact heb
        have hyz : y < z n := hyz_of_right n huy1 hye
        have hze : z n < e := by
          rcases hz_between n with h | h
          · exact h.2
          · linarith [h.1, h.2, hye]
        refine ⟨?_, ?_⟩
        · have h1 : (y : EReal) < (z n : EReal) := EReal.coe_lt_coe hyz
          exact hy_ab.1.trans h1
        · have h1 : (z n : EReal) < (e : EReal) := EReal.coe_lt_coe hze
          rwa [hb] at h1
      · have ha' : (e : EReal) = a := by
          rcases he_ab with hea | heb
          · exact hea
          · exfalso
            have h1 : (y : EReal) < b := hy_ab.2
            have h2 : b < (y : EReal) := by
              have : (e : EReal) < (y : EReal) := EReal.coe_lt_coe hey
              rwa [heb] at this
            exact not_lt_of_ge h1.le h2
        have hzy : z n < y := hzy_of_left n hey hyu
        have hze : e < z n := by
          rcases hz_between n with h | h
          · linarith [h.1, h.2, hey]
          · exact h.1
        refine ⟨?_, ?_⟩
        · have h1 : (e : EReal) < (z n : EReal) := EReal.coe_lt_coe hze
          rwa [ha'] at h1
        · have h1 : (z n : EReal) < (y : EReal) := EReal.coe_lt_coe hzy
          exact h1.trans hy_ab.2
    rw [← hint] at hmem
    obtain ⟨x, hx, hxz⟩ := hmem
    rw [EReal.coe_injective hxz] at hx
    exact hx
  have hy_uIcc_real : ∀ n : ℕ, y ∈ Set.uIcc u (z n) := by
    intro n
    rcases hor with ⟨huy1, hye⟩ | ⟨hey, hyu⟩
    · have hyz : y < z n := hyz_of_right n huy1 hye
      exact Set.mem_uIcc.2 (Or.inl ⟨huy1.le, hyz.le⟩)
    · have hzy : z n < y := hzy_of_left n hey hyu
      exact Set.mem_uIcc.2 (Or.inr ⟨hzy.le, hyu.le⟩)
  have hy_uIcc : ∀ n : ℕ, (y : EReal) ∈ Set.uIcc (u : EReal) (z n : EReal) :=
    fun n => coe_mem_uIcc (hy_uIcc_real n)
  have hcross : ∀ n : ℕ,
      (P (y : EReal)).real {w | firstHitTime (u : EReal) w.1 < firstHitTime (z n : EReal) w.1} =
        (z n - y) / (z n - u) := by
    intro n
    have hznI : z n ∈ I := interior_subset (hz_mem n)
    have huI : u ∈ I := interior_subset hu
    rcases hor with ⟨huy1, hye⟩ | ⟨hey, hyu⟩
    · have hyz : y < z n := hyz_of_right n huy1 hye
      have huzn : u < z n := huy1.trans hyz
      have hy_Icc : y ∈ Set.Icc u (z n) := ⟨huy1.le, hyz.le⟩
      have h1 := ScaleCriterion.measureReal_eq_of_isScaleFunction hp hs huI hznI huzn hy_Icc
      simp only [id_eq] at h1
      have h2 := CrossingLaw.measureReal_firstHitTime_lt_add hp huI hznI (ne_of_lt huzn) (hy_uIcc_real n)
      have hden : z n - u ≠ 0 := sub_ne_zero.2 (ne_of_gt huzn)
      rw [h1] at h2
      field_simp [hden] at h2 ⊢
      linarith
    · have hzy : z n < y := hzy_of_left n hey hyu
      have hznu : z n < u := hzy.trans hyu
      have hy_Icc : y ∈ Set.Icc (z n) u := ⟨hzy.le, hyu.le⟩
      have h1 := ScaleCriterion.measureReal_eq_of_isScaleFunction hp hs hznI huI hznu hy_Icc
      simp only [id_eq] at h1
      rw [h1]
      have hden1 : u - z n ≠ 0 := sub_ne_zero.2 (ne_of_gt hznu)
      have hden2 : z n - u ≠ 0 := sub_ne_zero.2 (ne_of_lt hznu)
      field_simp [hden1, hden2]
      ring
  let A : ℕ → Set (ContinuousPath EReal) := fun n =>
    {w | firstHitTime (u : EReal) w.1 < firstHitTime (z n : EReal) w.1}
  let B : ℕ → Set (ContinuousPath EReal) := fun n =>
    {w | w.1 0 = (y : EReal)} ∩ A n
  have hz_mono_uIcc : ∀ n m : ℕ, n ≤ m → (z n : EReal) ∈ Set.uIcc (y : EReal) (z m : EReal) := by
    intro n m hnm
    rcases hor with ⟨huy1, hye⟩ | ⟨hey, hyu⟩
    · have hz1 : y < z n := hyz_of_right n huy1 hye
      have hle : z n ≤ z m := by
        have hnum : 0 < e - y := by linarith
        have hden : (n : ℝ) + 2 ≤ (m : ℝ) + 2 := by
          have : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hnm
          linarith
        have hdiv : (e - y) / ((m : ℝ) + 2) ≤ (e - y) / ((n : ℝ) + 2) :=
          div_le_div_of_nonneg_left hnum.le (by positivity) hden
        simp only [z]
        linarith
      exact coe_mem_uIcc (Set.mem_uIcc.2 (Or.inl ⟨hz1.le, hle⟩))
    · have hz1 : z n < y := hzy_of_left n hey hyu
      have hle : z m ≤ z n := by
        have hnum : 0 < y - e := by linarith
        have hden : (n : ℝ) + 2 ≤ (m : ℝ) + 2 := by
          have : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hnm
          linarith
        have hdiv : (y - e) / ((m : ℝ) + 2) ≤ (y - e) / ((n : ℝ) + 2) :=
          div_le_div_of_nonneg_left hnum.le (by positivity) hden
        have hzn_eq : z n = e + (y - e) / ((n : ℝ) + 2) := by simp [z]; ring
        have hzm_eq : z m = e + (y - e) / ((m : ℝ) + 2) := by simp [z]; ring
        linarith
      exact coe_mem_uIcc (Set.mem_uIcc.2 (Or.inr ⟨hle, hz1.le⟩))
  have hB_mono : Monotone B := by
    intro n m hnm w hw
    rcases hw with ⟨hw0, hwA⟩
    refine ⟨hw0, ?_⟩
    have hcross_le : firstHitTime (z n : EReal) w.1 ≤ firstHitTime (z m : EReal) w.1 := by
      refine HitEvents.cross w ?_
      rw [hw0]
      exact hz_mono_uIcc n m hnm
    exact lt_of_lt_of_le hwA hcross_le
  have hnull0 : P (y : EReal) {w | w.1 0 ≠ (y : EReal)} = 0 := by
    have h := hp.ae_eval_zero (y : EReal)
    rwa [ae_iff] at h
  have hA_real : ∀ n : ℕ, (P (y : EReal)).real (A n) = (P (y : EReal)).real (B n) := by
    intro n
    have hsub : B n ⊆ A n := Set.inter_subset_right
    have hdiff : P (y : EReal) (A n \ B n) = 0 := by
      refine measure_mono_null ?_ hnull0
      intro w hw
      obtain ⟨hwA, hwB⟩ := hw
      by_contra hw0
      exact hwB ⟨by simpa using hw0, hwA⟩
    have hempty : P (y : EReal) (B n \ A n) = 0 :=
      measure_mono_null (fun w hw => hw.2 (Set.inter_subset_right hw.1)) measure_empty
    have hae : B n =ᵐ[P (y : EReal)] A n := (ae_eq_set).2 ⟨hempty, hdiff⟩
    rw [Measure.real_def, Measure.real_def, measure_congr hae]
  have hcross_tendsto : Tendsto (fun n : ℕ => (z n - y) / (z n - u)) atTop (𝓝 ((e - y) / (e - u))) := by
    have hnum : Tendsto (fun n : ℕ => z n - y) atTop (𝓝 (e - y)) := hz_tendsto.sub tendsto_const_nhds
    have hden : Tendsto (fun n : ℕ => z n - u) atTop (𝓝 (e - u)) := hz_tendsto.sub tendsto_const_nhds
    exact hnum.div hden (sub_ne_zero.2 (Ne.symm hne_ue))
  have hB_union_tendsto :
      Tendsto (fun n : ℕ => (P (y : EReal)).real (B n)) atTop
        (𝓝 ((P (y : EReal)).real (⋃ n, B n))) := by
    have h := tendsto_measure_iUnion_atTop (μ := P (y : EReal)) hB_mono
    exact (ENNReal.tendsto_toReal (measure_ne_top (P (y : EReal)) (⋃ n, B n))).comp h
  have h_union_eq : (P (y : EReal)).real (⋃ n, B n) = (e - y) / (e - u) := by
    have hA_lim : Tendsto (fun n : ℕ => (P (y : EReal)).real (A n)) atTop (𝓝 ((e - y) / (e - u))) := by
      refine hcross_tendsto.congr' (Eventually.of_forall fun n => ?_)
      exact (hcross n).symm
    have hB_lim : Tendsto (fun n : ℕ => (P (y : EReal)).real (B n)) atTop (𝓝 ((e - y) / (e - u))) :=
      hA_lim.congr' (Eventually.of_forall fun n => (hA_real n))
    exact tendsto_nhds_unique hB_union_tendsto hB_lim
  have hcapture : ∀ w : ContinuousPath EReal,
      w.1 0 = (y : EReal) →
      (∀ t, w.1 t ∈ closure ((↑) '' I : Set EReal)) →
      firstHitTime (e : EReal) w.1 = ⊤ →
      firstHitTime (u : EReal) w.1 < ⊤ →
      w ∈ ⋃ n, B n := by
    intro w hw0 hwcl hwe hwu
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hwu.ne
    have hne_e : ∀ t : ℝ≥0, w.1 t ≠ (e : EReal) := by
      intro t ht
      have hle : firstHitTime (e : EReal) w.1 ≤ ((t : ℝ≥0) : WithTop ℝ≥0) := sInf_le ⟨t, ht, rfl⟩
      rw [hwe] at hle
      exact WithTop.coe_ne_top (le_antisymm le_top hle)
    have hcont : ContinuousOn (fun t : ℝ≥0 => w.1 t) (Set.Icc (0 : ℝ≥0) s) := w.2.continuousOn
    have hne_Icc : (Set.Icc (0 : ℝ≥0) s).Nonempty := ⟨0, le_rfl, zero_le⟩
    rcases hor with ⟨huy1, hye⟩ | ⟨hey, hyu⟩
    · -- right endpoint
      have hb : (e : EReal) = b := by
        rcases he_ab with hea | heb
        · exfalso
          have h1 : (y : EReal) < a := by
            have : (y : EReal) < (e : EReal) := EReal.coe_lt_coe hye
            rwa [hea] at this
          exact not_lt_of_ge hy_ab.1.le h1
        · exact heb
      have hlt_e : ∀ t : ℝ≥0, w.1 t < (e : EReal) := by
        intro t
        have hmem : w.1 t ∈ Set.Icc a b := by
          have := hwcl t
          rwa [hclE] at this
        have hle : w.1 t ≤ (e : EReal) := by
          have h2 : w.1 t ≤ b := hmem.2
          rwa [← hb] at h2
        exact lt_of_le_of_ne hle (hne_e t)
      have hcomp : IsCompact (Set.Icc (0 : ℝ≥0) s) := isCompact_Icc
      obtain ⟨t0, ht0, hmax⟩ := hcomp.exists_isMaxOn hne_Icc hcont
      have hM_lt : w.1 t0 < (e : EReal) := hlt_e t0
      obtain ⟨n, hn⟩ := (hz_ereal_tendsto.eventually (isOpen_Ioi.mem_nhds hM_lt)).exists
      refine Set.mem_iUnion.2 ⟨n, hw0, ?_⟩
      simp only [A, Set.mem_ofPred_eq]
      rw [← hs]
      by_contra hle
      push Not at hle
      have hne_top : firstHitTime (z n : EReal) w.1 ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top hle
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne_top
      have hr_le : r ≤ s := by
        rw [← hr] at hle
        exact WithTop.coe_le_coe.1 hle
      have hwr : w.1 r = (z n : EReal) := by
        have := (firstHitTime_eq_coe_iff w.2 (z n : EReal) r).1 hr.symm
        exact this.1
      have hmem_Icc : r ∈ Set.Icc (0 : ℝ≥0) s := ⟨zero_le, hr_le⟩
      have hleM : w.1 r ≤ w.1 t0 := hmax hmem_Icc
      rw [hwr] at hleM
      exact (not_lt_of_ge hleM) hn
    · -- left endpoint
      have ha' : (e : EReal) = a := by
        rcases he_ab with hea | heb
        · exact hea
        · exfalso
          have h1 : (y : EReal) < b := hy_ab.2
          have h2 : b < (y : EReal) := by
            have : (e : EReal) < (y : EReal) := EReal.coe_lt_coe hey
            rwa [heb] at this
          exact not_lt_of_ge h1.le h2
      have hgt_e : ∀ t : ℝ≥0, (e : EReal) < w.1 t := by
        intro t
        have hmem : w.1 t ∈ Set.Icc a b := by
          have := hwcl t
          rwa [hclE] at this
        have hge : (e : EReal) ≤ w.1 t := by
          have h2 : a ≤ w.1 t := hmem.1
          rwa [← ha'] at h2
        exact lt_of_le_of_ne hge (Ne.symm (hne_e t))
      have hcomp : IsCompact (Set.Icc (0 : ℝ≥0) s) := isCompact_Icc
      obtain ⟨t0, ht0, hmin⟩ := hcomp.exists_isMinOn hne_Icc hcont
      have hM_gt : (e : EReal) < w.1 t0 := hgt_e t0
      obtain ⟨n, hn⟩ := (hz_ereal_tendsto.eventually (isOpen_Iio.mem_nhds hM_gt)).exists
      refine Set.mem_iUnion.2 ⟨n, hw0, ?_⟩
      simp only [A, Set.mem_ofPred_eq]
      rw [← hs]
      by_contra hle
      push Not at hle
      have hne_top : firstHitTime (z n : EReal) w.1 ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top hle
      obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hne_top
      have hr_le : r ≤ s := by
        rw [← hr] at hle
        exact WithTop.coe_le_coe.1 hle
      have hwr : w.1 r = (z n : EReal) := by
        have := (firstHitTime_eq_coe_iff w.2 (z n : EReal) r).1 hr.symm
        exact this.1
      have hmem_Icc : r ∈ Set.Icc (0 : ℝ≥0) s := ⟨zero_le, hr_le⟩
      have hgeM : w.1 t0 ≤ w.1 r := hmin hmem_Icc
      rw [hwr] at hgeM
      exact (not_lt_of_ge hgeM) hn
  have hlower : P (y : EReal) {w | firstHitTime (u : EReal) w.1 < ⊤} ≤ P (y : EReal) (⋃ n, B n) := by
    let G : Set (ContinuousPath EReal) :=
      {w | w.1 0 = (y : EReal)} ∩ {w | ∀ t, w.1 t ∈ closure ((↑) '' I : Set EReal)} ∩
        {w | firstHitTime (e : EReal) w.1 = ⊤}
    have hG_null : P (y : EReal) Gᶜ = 0 := by
      have h1 := hp.ae_eval_zero (y : EReal)
      have h2 := hp.ae_mem_closure y (interior_subset hy)
      have h3 : ∀ᵐ w ∂P (y : EReal), firstHitTime (e : EReal) w.1 = ⊤ := by
        have h0 : P (y : EReal) {w | firstHitTime (e : EReal) w.1 < ⊤} = 0 := hzero y hy
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with w hw
        exact not_lt_top_iff.1 hw
      have hall : ∀ᵐ w ∂P (y : EReal), w ∈ G := by
        filter_upwards [h1, h2, h3] with w hw1 hw2 hw3
        exact ⟨⟨hw1, hw2⟩, hw3⟩
      rwa [ae_iff] at hall
    calc P (y : EReal) {w | firstHitTime (u : EReal) w.1 < ⊤}
        ≤ P (y : EReal) ((⋃ n, B n) ∪ Gᶜ) := by
          refine measure_mono ?_
          intro w hw
          by_cases hwG : w ∈ G
          · left
            exact hcapture w hwG.1.1 hwG.1.2 hwG.2 hw
          · exact Or.inr hwG
      _ ≤ P (y : EReal) (⋃ n, B n) + P (y : EReal) Gᶜ := measure_union_le _ _
      _ = P (y : EReal) (⋃ n, B n) := by rw [hG_null, add_zero]
  have hupper : P (y : EReal) (⋃ n, B n) ≤ P (y : EReal) {w | firstHitTime (u : EReal) w.1 < ⊤} := by
    refine measure_mono ?_
    intro w hw
    obtain ⟨n, hwB⟩ := Set.mem_iUnion.1 hw
    obtain ⟨-, hwA⟩ := hwB
    have hwA' : firstHitTime (u : EReal) w.1 < firstHitTime (z n : EReal) w.1 := hwA
    exact lt_of_lt_of_le hwA' le_top
  have hmeasure_inf : P (y : EReal) {w | firstHitTime (u : EReal) w.1 < ⊤} = P (y : EReal) (⋃ n, B n) :=
    le_antisymm hlower hupper
  calc (P (y : EReal)).real {w | firstHitTime (u : EReal) w.1 ≤ t}
      ≤ (P (y : EReal)).real {w | firstHitTime (u : EReal) w.1 < ⊤} := by
        refine measureReal_mono ?_
        intro w hw
        exact lt_of_le_of_lt hw (WithTop.coe_lt_top t)
    _ = (P (y : EReal)).real (⋃ n, B n) := by rw [Measure.real_def, Measure.real_def, hmeasure_inf]
    _ = (e - y) / (e - u) := h_union_eq

/-- Near a finite endpoint of an interval with nonempty interior, all interior points lie between
the endpoint and any fixed interior point. -/
private lemma eventually_between_of_endpoint
    (hp : IsRegularDiffusion I P)
    {eR u : ℝ} (he : (eR : EReal) ∈ intervalEndpoints I) (hu : u ∈ interior I) :
    ∀ᶠ y : ℝ in 𝓝[interior I] eR, y ∈ Set.Ioo (min eR u) (max eR u) := by
  obtain ⟨a, b, hab, hclE, hint, hclR, hends⟩ :=
    IntervalEnds.ends hp.ordConnected hp.nonempty_interior
  have he_ab : (eR : EReal) = a ∨ (eR : EReal) = b := by
    rw [hends] at he
    simpa using he
  have hu_ab : (u : EReal) ∈ Set.Ioo a b := by
    rw [← hint]
    exact ⟨u, hu, rfl⟩
  rcases he_ab with hea | heb
  · have heu : eR < u := by
      have h1 : a < (u : EReal) := hu_ab.1
      rw [← hea] at h1
      exact EReal.coe_lt_coe_iff.1 h1
    have hlt : ∀ᶠ y : ℝ in 𝓝[interior I] eR, y < u :=
      nhdsWithin_le_nhds (Iio_mem_nhds heu)
    filter_upwards [self_mem_nhdsWithin, hlt] with y hyI hyu
    have hy_ab : (y : EReal) ∈ Set.Ioo a b := by
      rw [← hint]
      exact ⟨y, hyI, rfl⟩
    have hey : eR < y := by
      have h1 : a < (y : EReal) := hy_ab.1
      rw [← hea] at h1
      exact EReal.coe_lt_coe_iff.1 h1
    rw [min_eq_left heu.le, max_eq_right heu.le]
    exact ⟨hey, hyu⟩
  · have hue : u < eR := by
      have h1 : (u : EReal) < b := hu_ab.2
      rw [← heb] at h1
      exact EReal.coe_lt_coe_iff.1 h1
    have hgt : ∀ᶠ y : ℝ in 𝓝[interior I] eR, u < y :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hue)
    filter_upwards [self_mem_nhdsWithin, hgt] with y hyI hyu
    have hy_ab : (y : EReal) ∈ Set.Ioo a b := by
      rw [← hint]
      exact ⟨y, hyI, rfl⟩
    have hye : y < eR := by
      have h1 : (y : EReal) < b := hy_ab.2
      rw [← heb] at h1
      exact EReal.coe_lt_coe_iff.1 h1
    rw [min_eq_right hue.le, max_eq_left hue.le]
    exact ⟨hyu, hye⟩

/-- From an inaccessible finite endpoint, the probability to reach a fixed interior state in a
finite time tends to zero along the interior of the interval. -/
private lemma tendsto_hit_of_not_accessible
    (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {eR : ℝ} (he_end : (eR : EReal) ∈ intervalEndpoints I)
    (ha : ¬ IsAccessiblePoint I P (eR : EReal))
    {u : ℝ} (hu : u ∈ interior I) (t : ℝ≥0) :
    Tendsto (fun z : EReal ↦ (P z).real {w | firstHitTime (u : EReal) w.1 ≤ t})
      (𝓝[((↑) '' interior I : Set EReal)] (eR : EReal)) (𝓝 0) := by
  have hevent := eventually_between_of_endpoint hp he_end hu
  have hbound : ∀ᶠ y : ℝ in 𝓝[interior I] eR,
      (P (y : EReal)).real {w | firstHitTime (u : EReal) w.1 ≤ t} ≤ (eR - y) / (eR - u) := by
    filter_upwards [self_mem_nhdsWithin, hevent] with y hyI hyIoo
    exact measureReal_hit_le hp hs he_end hu hyI hyIoo ha t
  have hne : eR - u ≠ 0 := by
    intro h
    have heu : eR = u := sub_eq_zero.1 h
    have hmem_int : (u : EReal) ∈ ((↑) '' interior I : Set EReal) := Set.mem_image_of_mem _ hu
    rw [heu] at he_end
    rw [intervalEndpoints] at he_end
    exact he_end.2 hmem_int
  have hlim_rhs : Tendsto (fun y : ℝ => (eR - y) / (eR - u)) (𝓝[interior I] eR) (𝓝 0) := by
    have hc : ContinuousAt (fun y : ℝ => (eR - y) / (eR - u)) eR :=
      (continuousAt_const.sub continuousAt_id).div_const (eR - u)
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[interior I] eR ≤ 𝓝 eR)
    simpa using h
  have hreal : Tendsto (fun y : ℝ => (P (y : EReal)).real {w | firstHitTime (u : EReal) w.1 ≤ t})
      (𝓝[interior I] eR) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun y => ENNReal.toReal_nonneg) hbound
  have hmap : Filter.map ((↑) : ℝ → EReal) (𝓝[interior I] eR) =
      𝓝[((↑) '' interior I : Set EReal)] (eR : EReal) :=
    EReal.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq (interior I) eR
  rw [← hmap]
  exact tendsto_map'_iff.2 hreal

/-- An inaccessible finite endpoint on natural scale is not an entrance boundary. -/
private lemma not_isEntranceBoundary_of_not_accessible
    (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    {eR : ℝ} (he_end : (eR : EReal) ∈ intervalEndpoints I)
    (ha : ¬ IsAccessiblePoint I P (eR : EReal)) :
    ¬ IsEntranceBoundary I P (eR : EReal) := by
  have := hp.isMarkovKernel
  intro hEnt
  obtain ⟨u, hu⟩ := hp.nonempty_interior
  obtain ⟨r, hr⟩ := hEnt.exists_iInf_pos u hu
  obtain ⟨a, b, hab, hclE, hint, hclR, hends⟩ :=
    IntervalEnds.ends hp.ordConnected hp.nonempty_interior
  have he_ab : (eR : EReal) = a ∨ (eR : EReal) = b := by
    rw [hends] at he_end
    simpa using he_end
  have hu_ab : (u : EReal) ∈ Set.Ioo a b := by
    rw [← hint]
    exact ⟨u, hu, rfl⟩
  have hmem_int_of_between : ∀ y : ℝ, a < (y : EReal) → (y : EReal) < b → y ∈ interior I := by
    intro y h1 h2
    have hmem : (y : EReal) ∈ ((↑) '' interior I : Set EReal) := by
      rw [hint]
      exact ⟨h1, h2⟩
    obtain ⟨z, hz, hzy⟩ := hmem
    rwa [EReal.coe_injective hzy] at hz
  let ys : ℕ → ℝ := fun n => eR + (u - eR) * ((n : ℝ) + 2)⁻¹
  have hys_tendsto : Tendsto ys atTop (𝓝 eR) := by
    have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hnat
    have hmul : Tendsto (fun n : ℕ => (u - eR) * ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hinv
    simpa [ys] using tendsto_const_nhds.add hmul
  have hys_props :
      (∀ n, ys n ∈ interior I) ∧
      (∀ n, (ys n : EReal) ∈ Set.Ioo (min (u : EReal) (eR : EReal)) (max (u : EReal) (eR : EReal))) := by
    rcases he_ab with hea | heb
    · have heu : eR < u := by
        have h1 : a < (u : EReal) := hu_ab.1
        rw [← hea] at h1
        exact EReal.coe_lt_coe_iff.1 h1
      constructor
      · intro n
        have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
        have hinv_pos : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.2 hden
        have hinv_lt : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
        have hpos : 0 < (u - eR) * ((n : ℝ) + 2)⁻¹ := mul_pos (by linarith) hinv_pos
        have hlt : (u - eR) * ((n : ℝ) + 2)⁻¹ < u - eR := by
          calc (u - eR) * ((n : ℝ) + 2)⁻¹ < (u - eR) * 1 :=
                mul_lt_mul_of_pos_left hinv_lt (by linarith)
            _ = u - eR := mul_one _
        have hlow : a < (ys n : EReal) := by
          rw [← hea]
          have h1 : eR < ys n := by
            simp only [ys]
            linarith
          exact EReal.coe_lt_coe h1
        have hup : (ys n : EReal) < b := by
          have h1 : ys n < u := by
            simp only [ys]
            linarith
          exact (EReal.coe_lt_coe h1).trans hu_ab.2
        exact hmem_int_of_between _ hlow hup
      · intro n
        have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
        have hinv_pos : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.2 hden
        have hinv_lt : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
        have hpos : 0 < (u - eR) * ((n : ℝ) + 2)⁻¹ := mul_pos (by linarith) hinv_pos
        have hlt : (u - eR) * ((n : ℝ) + 2)⁻¹ < u - eR := by
          calc (u - eR) * ((n : ℝ) + 2)⁻¹ < (u - eR) * 1 :=
                mul_lt_mul_of_pos_left hinv_lt (by linarith)
            _ = u - eR := mul_one _
        simp only [ys]
        rw [min_eq_right (EReal.coe_le_coe heu.le), max_eq_left (EReal.coe_le_coe heu.le)]
        constructor
        · exact EReal.coe_lt_coe (by linarith)
        · exact EReal.coe_lt_coe (by linarith)
    · have hue : u < eR := by
        have h1 : (u : EReal) < b := hu_ab.2
        rw [← heb] at h1
        exact EReal.coe_lt_coe_iff.1 h1
      constructor
      · intro n
        have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
        have hinv_pos : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.2 hden
        have hinv_lt : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
        have hneg : (u - eR) * ((n : ℝ) + 2)⁻¹ < 0 := mul_neg_of_neg_of_pos (by linarith) hinv_pos
        have hgt : u - eR < (u - eR) * ((n : ℝ) + 2)⁻¹ := by
          calc u - eR = (u - eR) * 1 := (mul_one _).symm
            _ < (u - eR) * ((n : ℝ) + 2)⁻¹ := mul_lt_mul_of_neg_left hinv_lt (by linarith)
        have hlow : a < (ys n : EReal) := by
          have h1 : u < ys n := by
            simp only [ys]
            linarith
          exact hu_ab.1.trans (EReal.coe_lt_coe h1)
        have hup : (ys n : EReal) < b := by
          rw [← heb]
          have h1 : ys n < eR := by
            simp only [ys]
            linarith
          exact EReal.coe_lt_coe h1
        exact hmem_int_of_between _ hlow hup
      · intro n
        have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hgt1 : (1 : ℝ) < (n : ℝ) + 2 := by
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
        have hinv_pos : 0 < ((n : ℝ) + 2)⁻¹ := inv_pos.2 hden
        have hinv_lt : ((n : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt1
        have hneg : (u - eR) * ((n : ℝ) + 2)⁻¹ < 0 := mul_neg_of_neg_of_pos (by linarith) hinv_pos
        have hgt : u - eR < (u - eR) * ((n : ℝ) + 2)⁻¹ := by
          calc u - eR = (u - eR) * 1 := (mul_one _).symm
            _ < (u - eR) * ((n : ℝ) + 2)⁻¹ := mul_lt_mul_of_neg_left hinv_lt (by linarith)
        simp only [ys]
        rw [min_eq_left (EReal.coe_le_coe hue.le), max_eq_right (EReal.coe_le_coe hue.le)]
        constructor
        · exact EReal.coe_lt_coe (by linarith)
        · exact EReal.coe_lt_coe (by linarith)
  obtain ⟨hys_int, hys_between⟩ := hys_props

  have hreal_lim : Tendsto (fun y : ℝ => (P (y : EReal)).real {w | firstHitTime (u : EReal) w.1 ≤ r})
      (𝓝[interior I] eR) (𝓝 0) := by
    have h := tendsto_hit_of_not_accessible hp hs he_end ha hu r
    rw [← EReal.isOpenEmbedding_coe.isEmbedding.map_nhdsWithin_eq (interior I) eR] at h
    exact tendsto_map'_iff.1 h
  have hreal_enn : Tendsto (fun y : ℝ => P (y : EReal) {w | firstHitTime (u : EReal) w.1 ≤ r})
      (𝓝[interior I] eR) (𝓝 0) := by
    have h : Tendsto (fun y : ℝ => ENNReal.ofReal ((P (y : EReal)).real {w | firstHitTime (u : EReal) w.1 ≤ r}))
        (𝓝[interior I] eR) (𝓝 0) := by
      have h1 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal_lim
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using h1
    refine h.congr' (Eventually.of_forall fun y => ?_)
    rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top (P (y : EReal)) _)]
  have hys_nhds : Tendsto ys atTop (𝓝[interior I] eR) :=
    tendsto_nhdsWithin_iff.2 ⟨hys_tendsto, Eventually.of_forall hys_int⟩
  have hseq : Tendsto (fun n : ℕ => P (ys n : EReal) {w | firstHitTime (u : EReal) w.1 ≤ r}) atTop (𝓝 0) :=
    hreal_enn.comp hys_nhds
  obtain ⟨n, hn⟩ := (hseq.eventually_lt_const hr).exists
  let S : Set ℝ := {y ∈ interior I | (y : EReal) ∈ Set.Ioo (min (u : EReal) (eR : EReal)) (max (u : EReal) (eR : EReal))}
  have hmemS : ys n ∈ S := ⟨hys_int n, hys_between n⟩
  have hdle : (⨅ y ∈ S, P (y : EReal) {w | firstHitTime (u : EReal) w.1 ≤ r}) ≤
      P (ys n : EReal) {w | firstHitTime (u : EReal) w.1 ≤ r} :=
    biInf_le (fun y : ℝ => P (y : EReal) {w | firstHitTime (u : EReal) w.1 ≤ r}) hmemS
  exact not_lt_of_ge hdle hn

/-- For a state outside `I`, where the diffusion stays constant, the observed mean is the value of
the observable at that state. -/
private lemma obs_of_notMem (hp : IsDiffusion I P) {x : EReal} (hx : x ∉ ((↑) '' I : Set EReal))
    (f : C(EReal, ℝ)) (t : ℝ≥0) : obs P f t x = f x := by
  have := hp.isMarkovKernel
  rw [obs]
  have h : ∫ w, f x ∂P x = f x := by
    rw [integral_const, probReal_univ, one_smul]
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [hp.ae_eq_of_notMem x hx] with w hw
  exact congrArg f (hw t)

/-- For a regular diffusion on natural scale, the mean of a continuous observable at a fixed time is
continuous on the finite points of the closure of `I`. -/
theorem cont (hp : IsRegularDiffusion I P) (hs : IsOnNaturalScale I P)
    (f : C(EReal, ℝ)) (t : ℝ≥0) :
    ContinuousOn (obs P f t) ((↑) '' closure I) := by
  intro e he_mem
  by_cases hInt : e ∈ ((↑) '' interior I : Set EReal)
  · have hAccess : IsAccessiblePoint I P e := by
      obtain ⟨x, hx, rfl⟩ := hInt
      obtain ⟨u, hu⟩ := hp.nonempty_interior
      exact ⟨u, hu, hp.measure_firstHitTime_ne_zero u hu x (interior_subset hx)⟩
    have hlim := StateContinuity.limit hp f t hAccess
    have hopen : IsOpen ((↑) '' interior I : Set EReal) :=
      EReal.isOpenEmbedding_coe.isOpenMap _ isOpen_interior
    have hInt_nhds : ((↑) '' interior I : Set EReal) ∈ 𝓝 e := hopen.mem_nhds hInt
    have hCl_nhds : ((↑) '' closure I : Set EReal) ∈ 𝓝 e :=
      Filter.mem_of_superset hInt_nhds (Set.image_mono (interior_subset.trans subset_closure))
    have heq : 𝓝[((↑) '' interior I : Set EReal)] e = 𝓝[((↑) '' closure I : Set EReal)] e := by
      rw [nhdsWithin_eq_nhds.2 hInt_nhds, nhdsWithin_eq_nhds.2 hCl_nhds]
    change Tendsto (obs P f t) (𝓝[((↑) '' closure I : Set EReal)] e) (𝓝 (obs P f t e))
    simpa [heq] using hlim
  · obtain ⟨eR, heR_cl, rfl⟩ := he_mem
    have he_end : (eR : EReal) ∈ intervalEndpoints I := by
      refine ⟨?_, hInt⟩
      exact image_closure_subset_closure_image (f := Real.toEReal) (s := I) continuous_coe_real_ereal ⟨eR, heR_cl, rfl⟩
    by_cases hAccess : IsAccessiblePoint I P (eR : EReal)
    · have hlim := StateContinuity.limit hp f t hAccess
      exact continuousWithinAt_closure_of_nhdsWithin_interior hp ⟨eR, heR_cl, rfl⟩ hInt hlim
    · have hNotEnt : ¬ IsEntranceBoundary I P (eR : EReal) :=
        not_isEntranceBoundary_of_not_accessible hp hs he_end hAccess
      have hlim := RemoteEnd.limit hp he_end hAccess hNotEnt f t
      have he_notI : (eR : EReal) ∉ ((↑) '' I : Set EReal) := by
        intro hmem
        obtain ⟨x, hxI, hxe⟩ := hmem
        have hx_eq : x = eR := EReal.coe_injective hxe
        rw [hx_eq] at hxI
        obtain ⟨u, hu⟩ := hp.nonempty_interior
        exact hAccess ⟨u, hu, hp.measure_firstHitTime_ne_zero u hu eR hxI⟩
      have hobs : obs P f t (eR : EReal) = f (eR : EReal) :=
        obs_of_notMem hp.toIsDiffusion he_notI f t
      have hlim' : Tendsto (obs P f t) (𝓝[((↑) '' interior I : Set EReal)] (eR : EReal))
          (𝓝 (obs P f t (eR : EReal))) := by
        simpa [hobs] using hlim
      exact continuousWithinAt_closure_of_nhdsWithin_interior hp ⟨eR, heR_cl, rfl⟩ hInt hlim'

/-- The property that two regular diffusions on the same interval, on natural scale, have the same
interior mean exit times and the same boundary type and reflecting boundary mean hitting times. -/
def Match (I : Set ℝ) (P Q : Kernel EReal (ContinuousPath EReal)) : Prop :=
  (∀ a ∈ interior I, ∀ b ∈ interior I, ∀ x ∈ Set.Ioo a b, meanExitTime P a b x = meanExitTime Q a b x) ∧
    ∀ e ∈ closure I \ interior I, (IsAbsorbingPoint P e ↔ IsAbsorbingPoint Q e) ∧
      (IsReflectingPoint P e → ∀ b ∈ interior I,
        (∫⁻ w, timeToENNReal (firstHitTime (b : EReal) w.1) ∂P (e : EReal)) =
        ∫⁻ w, timeToENNReal (firstHitTime (b : EReal) w.1) ∂Q (e : EReal))

end BoundaryLimit
end Internal.OneDimensionalDiffusions
end Kallenberg
