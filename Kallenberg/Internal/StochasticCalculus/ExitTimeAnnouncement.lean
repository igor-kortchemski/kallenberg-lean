/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.Martingale.Debut
public import Mathlib.Topology.Order.Monotone
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Order.WithTop

/-! # Auxiliary results: the exit time of an open set is announced by the times of formula (12)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Ito`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-! ### The first time a path hits a set -/

/-- The first time a path hits a set, `inf S` in `[0, ∞]`. -/
private noncomputable def firstInf (S : Set ℝ≥0) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' S)

private lemma firstInf_empty : firstInf (∅ : Set ℝ≥0) = ⊤ := by
  rw [firstInf, Set.image_empty, WithTop.sInf_empty]

private lemma firstInf_le_coe {S : Set ℝ≥0} {t : ℝ≥0} (ht : t ∈ S) :
    firstInf S ≤ ((t : ℝ≥0) : WithTop ℝ≥0) :=
  sInf_le (Set.mem_image_of_mem _ ht)

private lemma firstInf_eq_top_iff {S : Set ℝ≥0} : firstInf S = ⊤ ↔ S = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨t, ht⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hle : firstInf S ≤ ((t : ℝ≥0) : WithTop ℝ≥0) := firstInf_le_coe ht
    rw [h] at hle
    exact WithTop.coe_ne_top (top_le_iff.mp hle)
  · rintro rfl
    exact firstInf_empty

private lemma coe_le_firstInf_iff {S : Set ℝ≥0} {t : ℝ≥0} :
    ((t : ℝ≥0) : WithTop ℝ≥0) ≤ firstInf S ↔ ∀ s ∈ S, t ≤ s := by
  rw [firstInf, le_sInf_iff]
  constructor
  · intro h s hs
    have hmem : ((s : ℝ≥0) : WithTop ℝ≥0) ∈ (fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' S :=
      Set.mem_image_of_mem _ hs
    exact WithTop.coe_le_coe.mp (h _ hmem)
  · intro h y hy
    rcases hy with ⟨s, hs, rfl⟩
    exact WithTop.coe_le_coe.mpr (h s hs)

private lemma firstInf_mono {S T : Set ℝ≥0} (h : S ⊆ T) : firstInf T ≤ firstInf S := by
  unfold firstInf
  exact sInf_le_sInf (Set.image_mono h)

private lemma firstInf_lt_coe_iff {S : Set ℝ≥0} {t : ℝ≥0} :
    firstInf S < ((t : ℝ≥0) : WithTop ℝ≥0) ↔ ∃ s ∈ S, s < t := by
  unfold firstInf
  rw [sInf_lt_iff]
  constructor
  · rintro ⟨y, hy, hlt⟩
    rcases hy with ⟨s, hs, rfl⟩
    exact ⟨s, hs, WithTop.coe_lt_coe.mp hlt⟩
  · rintro ⟨s, hs, hst⟩
    exact ⟨((s : ℝ≥0) : WithTop ℝ≥0), Set.mem_image_of_mem _ hs, WithTop.coe_lt_coe.mpr hst⟩

private lemma firstInf_eq_coe_sInf {S : Set ℝ≥0} (hS : S.Nonempty) :
    firstInf S = ((sInf S : ℝ≥0) : WithTop ℝ≥0) := by
  unfold firstInf
  exact (WithTop.coe_sInf' hS (OrderBot.bddBelow S)).symm

/-! ### Exit time and approach time as `firstInf` -/

private lemma firstExitTime_eq_firstInf {d : ℕ} (X : ℝ≥0 → Ω → Fin d → ℝ)
    (D : Set (Fin d → ℝ)) (ω : Ω) :
    firstExitTime X D ω = firstInf {t : ℝ≥0 | X t ω ∉ D} := rfl

private lemma approachTime_eq_firstInf {d : ℕ} (X : ℝ≥0 → Ω → Fin d → ℝ)
    (D : Set (Fin d → ℝ)) (n : ℕ) (ω : Ω) :
    approachTime X D n ω = min (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0)
      (firstInf {t : ℝ≥0 | Metric.infEDist (X t ω) Dᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹}) := rfl

/-! ### Metric distance to the complement -/

private lemma infEDist_pos_iff_mem {d : ℕ} {D : Set (Fin d → ℝ)} (hD : IsOpen D)
    {y : Fin d → ℝ} : 0 < Metric.infEDist y Dᶜ ↔ y ∈ D := by
  have hclosed : IsClosed Dᶜ := hD.isClosed_compl
  constructor
  · intro hpos
    by_contra hy
    have hymem : y ∈ Dᶜ := hy
    have hzero : Metric.infEDist y Dᶜ = 0 :=
      (Metric.mem_iff_infEDist_zero_of_closed hclosed).mp hymem
    exact (ne_of_gt hpos) hzero
  · intro hy
    have hnot : y ∉ Dᶜ := by simpa using hy
    have hne : Metric.infEDist y Dᶜ ≠ 0 := fun hzero ↦
      hnot ((Metric.mem_iff_infEDist_zero_of_closed hclosed).mpr hzero)
    exact lt_of_le_of_ne zero_le hne.symm

/-! ### Pathwise properties of the exit time and the approach times -/

private lemma mem_of_lt_firstExitTime {d : ℕ} {D : Set (Fin d → ℝ)}
    {x : ℝ≥0 → Fin d → ℝ} {t : ℝ≥0}
    (h : ((t : ℝ≥0) : WithTop ℝ≥0) < firstInf {s : ℝ≥0 | x s ∉ D}) : x t ∈ D := by
  by_contra hxt
  exact (not_le.mpr h) (firstInf_le_coe (t := t) hxt)

private lemma coe_lt_firstExitTime_of_mem_Icc {d : ℕ} {D : Set (Fin d → ℝ)}
    {x : ℝ≥0 → Fin d → ℝ} (hx : Continuous x) (hD : IsOpen D) {t0 : ℝ≥0}
    (h : ∀ s : ℝ≥0, s ≤ t0 → x s ∈ D) :
    ((t0 : ℝ≥0) : WithTop ℝ≥0) < firstInf {s : ℝ≥0 | x s ∉ D} := by
  have hmem : {s : ℝ≥0 | x s ∈ D} ∈ 𝓝 t0 :=
    hx.continuousAt.preimage_mem_nhds (hD.mem_nhds (h t0 le_rfl))
  rw [Metric.mem_nhds_iff] at hmem
  obtain ⟨δ, hδpos, hball⟩ := hmem
  let η : ℝ≥0 := Real.toNNReal δ
  have hηcast : (η : ℝ) = δ := by
    simp [η, le_of_lt hδpos]
  have hηpos : (0 : ℝ≥0) < η := by
    apply NNReal.coe_lt_coe.mp
    rw [hηcast]
    exact hδpos
  have hbound : ∀ s ∈ {s : ℝ≥0 | x s ∉ D}, t0 + η ≤ s := by
    intro s hs
    have hst : t0 ≤ s := by
      by_contra hlt
      exact hs (h s (le_of_lt (not_le.mp hlt)))
    by_contra hlt2
    have hstlt : s < t0 + η := not_le.mp hlt2
    have hdist : dist s t0 < δ := by
      rw [NNReal.dist_eq]
      have hsub : (0 : ℝ) ≤ (s : ℝ) - (t0 : ℝ) :=
        sub_nonneg.mpr (by exact_mod_cast hst)
      rw [abs_of_nonneg hsub]
      have hcast : (s : ℝ) < (t0 : ℝ) + δ := by
        have hc := NNReal.coe_lt_coe.mpr hstlt
        simpa [hηcast] using hc
      linarith
    exact hs (hball (Metric.mem_ball.mpr hdist))
  have hle : ((t0 + η : ℝ≥0) : WithTop ℝ≥0) ≤ firstInf {s : ℝ≥0 | x s ∉ D} := by
    rw [coe_le_firstInf_iff]
    intro s hs
    exact hbound s hs
  have hlt : ((t0 : ℝ≥0) : WithTop ℝ≥0) < ((t0 + η : ℝ≥0) : WithTop ℝ≥0) := by
    rw [WithTop.coe_lt_coe]
    exact lt_add_of_pos_right t0 hηpos
  exact lt_of_lt_of_le hlt hle

private lemma not_mem_of_eq_firstExitTime {d : ℕ} {D : Set (Fin d → ℝ)}
    {x : ℝ≥0 → Fin d → ℝ} (hx : Continuous x) (hD : IsOpen D) {t : ℝ≥0}
    (h : firstInf {s : ℝ≥0 | x s ∉ D} = ((t : ℝ≥0) : WithTop ℝ≥0)) : x t ∉ D := by
  intro hxt
  have hmem : {s : ℝ≥0 | x s ∈ D} ∈ 𝓝 t :=
    hx.continuousAt.preimage_mem_nhds (hD.mem_nhds hxt)
  rw [Metric.mem_nhds_iff] at hmem
  obtain ⟨δ, hδpos, hball⟩ := hmem
  let η : ℝ≥0 := Real.toNNReal δ
  have hηcast : (η : ℝ) = δ := by
    simp [η, le_of_lt hδpos]
  have hηpos : (0 : ℝ≥0) < η := by
    apply NNReal.coe_lt_coe.mp
    rw [hηcast]
    exact hδpos
  have hbound : ∀ s ∈ {s : ℝ≥0 | x s ∉ D}, t + η ≤ s := by
    intro s hs
    have hst : t ≤ s := by
      have hle : firstInf {s : ℝ≥0 | x s ∉ D} ≤ ((s : ℝ≥0) : WithTop ℝ≥0) :=
        firstInf_le_coe hs
      rw [h] at hle
      exact WithTop.coe_le_coe.mp hle
    by_contra hlt2
    have hstlt : s < t + η := not_le.mp hlt2
    have hdist : dist s t < δ := by
      rw [NNReal.dist_eq]
      have hsub : (0 : ℝ) ≤ (s : ℝ) - (t : ℝ) :=
        sub_nonneg.mpr (by exact_mod_cast hst)
      rw [abs_of_nonneg hsub]
      have hcast : (s : ℝ) < (t : ℝ) + δ := by
        have hc := NNReal.coe_lt_coe.mpr hstlt
        simpa [hηcast] using hc
      linarith
    exact hs (hball (Metric.mem_ball.mpr hdist))
  have hle : ((t + η : ℝ≥0) : WithTop ℝ≥0) ≤ firstInf {s : ℝ≥0 | x s ∉ D} := by
    rw [coe_le_firstInf_iff]
    intro s hs
    exact hbound s hs
  rw [h] at hle
  have hle' : t + η ≤ t := WithTop.coe_le_coe.mp hle
  exact (not_lt_of_ge hle') (lt_add_of_pos_right t hηpos)

/-! ### Monotonicity of the approach times -/

private lemma min_const_monotone_firstInf {d : ℕ} {D : Set (Fin d → ℝ)}
    {x : ℝ≥0 → Fin d → ℝ} : Monotone fun n : ℕ =>
      min (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0)
        (firstInf {t : ℝ≥0 | Metric.infEDist (x t) Dᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹}) := by
  intro n m hnm
  have hconst :
      (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) ≤ (((m : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) := by
    rw [WithTop.coe_le_coe]
    have hnm' : (n : ℝ≥0) ≤ (m : ℝ≥0) := by exact_mod_cast hnm
    simpa [add_comm] using add_le_add_right hnm' 1
  have hset : {t : ℝ≥0 | Metric.infEDist (x t) Dᶜ ≤ ((m : ℝ≥0∞) + 1)⁻¹} ⊆
      {t : ℝ≥0 | Metric.infEDist (x t) Dᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹} := by
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht ⊢
    have hle : ((n : ℝ≥0∞) + 1) ≤ ((m : ℝ≥0∞) + 1) := by
      have hnm' : (n : ℝ≥0∞) ≤ (m : ℝ≥0∞) := by exact_mod_cast hnm
      simpa [add_comm] using add_le_add_right hnm' 1
    exact le_trans ht (ENNReal.inv_le_inv' hle)
  exact min_le_min hconst (firstInf_mono hset)

private lemma approachTime_monotone {d : ℕ} (X : ℝ≥0 → Ω → Fin d → ℝ) (D : Set (Fin d → ℝ))
    (ω : Ω) : Monotone fun n ↦ approachTime X D n ω := by
  intro n m hnm
  change approachTime X D n ω ≤ approachTime X D m ω
  rw [approachTime_eq_firstInf X D n ω, approachTime_eq_firstInf X D m ω]
  exact min_const_monotone_firstInf (x := fun t ↦ X t ω) hnm

/-! ### The approach times are below the exit time when it is positive -/

private lemma infEDist_comp_sInf_le {d : ℕ} {D : Set (Fin d → ℝ)}
    {x : ℝ≥0 → Fin d → ℝ} (hx : Continuous x) {S : Set ℝ≥0} (hS : S.Nonempty)
    {c : ℝ≥0∞} (h : ∀ t ∈ S, Metric.infEDist (x t) Dᶜ ≤ c) :
    Metric.infEDist (x (sInf S)) Dᶜ ≤ c := by
  let F : ℝ≥0 → ℝ≥0∞ := fun t ↦ Metric.infEDist (x t) Dᶜ
  have hF : Continuous F := (Metric.continuous_infEDist (s := Dᶜ)).comp hx
  have hclosed : IsClosed {t : ℝ≥0 | F t ≤ c} := isClosed_Iic.preimage hF
  have hmem : sInf S ∈ closure S := csInf_mem_closure hS (OrderBot.bddBelow S)
  exact hclosed.closure_subset_iff.mpr h hmem

private lemma le_infEDist_of_lt {d : ℕ} {D : Set (Fin d → ℝ)}
    {x : ℝ≥0 → Fin d → ℝ} (hx : Continuous x) {a : ℝ≥0} (ha : 0 < a) {c : ℝ≥0∞}
    (hleft : ∀ t : ℝ≥0, t < a → c < Metric.infEDist (x t) Dᶜ) :
    c ≤ Metric.infEDist (x a) Dᶜ := by
  have hF : Continuous fun t : ℝ≥0 ↦ Metric.infEDist (x t) Dᶜ :=
    (Metric.continuous_infEDist (s := Dᶜ)).comp hx
  have : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ha⟩
  have htend : Tendsto (fun t : ℝ≥0 ↦ Metric.infEDist (x t) Dᶜ) (𝓝[<] a)
      (𝓝 (Metric.infEDist (x a) Dᶜ)) :=
    (hF.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ≥0 in 𝓝[<] a, c ≤ Metric.infEDist (x t) Dᶜ := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Iio a)] with t ht
    exact le_of_lt (hleft t ht)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend hev

private lemma approachTime_firstInf_lt_firstExitTime {d : ℕ} {D : Set (Fin d → ℝ)}
    {x : ℝ≥0 → Fin d → ℝ} (hx : Continuous x) (hD : IsOpen D)
    (hζ : 0 < firstInf {s : ℝ≥0 | x s ∉ D}) (n : ℕ) :
    min (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0)
      (firstInf {t : ℝ≥0 | Metric.infEDist (x t) Dᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹})
      < firstInf {s : ℝ≥0 | x s ∉ D} := by
  let c : ℝ≥0∞ := ((n : ℝ≥0∞) + 1)⁻¹
  let S : Set ℝ≥0 := {t : ℝ≥0 | Metric.infEDist (x t) Dᶜ ≤ c}
  let a : WithTop ℝ≥0 := firstInf S
  have hcpos : 0 < c := by
    simp [c]
  rcases le_or_gt a (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) with hale | halt
  · have ha_ne_top : a ≠ ⊤ := ne_of_lt (lt_of_le_of_lt hale (WithTop.coe_lt_top _))
    have hSne : S.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hSe
      have htop : a = ⊤ := by simp [a, hSe, firstInf_empty]
      exact ha_ne_top htop
    have ha_coe : a = ((sInf S : ℝ≥0) : WithTop ℝ≥0) := by
      simpa [a] using firstInf_eq_coe_sInf hSne
    by_cases ha0 : sInf S = 0
    · have hmin0 : min (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) a = 0 := by
        rw [ha_coe, ha0]
        simp
      rw [show min (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) (firstInf S) = 0 from hmin0]
      exact hζ
    · have ha0pos : 0 < sInf S := lt_of_le_of_ne zero_le (Ne.symm ha0)
      have hleft : ∀ t : ℝ≥0, t < sInf S → c < Metric.infEDist (x t) Dᶜ := by
        intro t ht
        by_contra hle
        have htS : t ∈ S := not_lt.mp hle
        have hle' : a ≤ ((t : ℝ≥0) : WithTop ℝ≥0) := firstInf_le_coe htS
        rw [ha_coe] at hle'
        have : sInf S ≤ t := WithTop.coe_le_coe.mp hle'
        exact (not_le_of_gt ht) this
      have hright : Metric.infEDist (x (sInf S)) Dᶜ ≤ c :=
        infEDist_comp_sInf_le hx hSne (fun t ht ↦ ht)
      have hleft' : c ≤ Metric.infEDist (x (sInf S)) Dᶜ :=
        le_infEDist_of_lt hx ha0pos hleft
      have hg_eq : Metric.infEDist (x (sInf S)) Dᶜ = c := le_antisymm hright hleft'
      have hg_pos : 0 < Metric.infEDist (x (sInf S)) Dᶜ := by
        rw [hg_eq]
        exact hcpos
      have hmemD : ∀ s : ℝ≥0, s ≤ sInf S → x s ∈ D := by
        intro s hs
        apply (infEDist_pos_iff_mem hD).mp
        rcases lt_or_eq_of_le hs with hlt | heq
        · exact lt_trans hcpos (hleft s hlt)
        · rw [heq]
          exact hg_pos
      have hζlt : ((sInf S : ℝ≥0) : WithTop ℝ≥0) < firstInf {s : ℝ≥0 | x s ∉ D} :=
        coe_lt_firstExitTime_of_mem_Icc hx hD hmemD
      change min (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) (firstInf S) <
        firstInf {s : ℝ≥0 | x s ∉ D}
      have hmin_le : min (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) (firstInf S) ≤
          ((sInf S : ℝ≥0) : WithTop ℝ≥0) := by
        rw [show firstInf S = ((sInf S : ℝ≥0) : WithTop ℝ≥0) from (by simpa [a] using ha_coe)]
        exact min_le_right _ _
      exact lt_of_le_of_lt hmin_le hζlt
  · have hmin : min (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) a =
        (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) := min_eq_left (le_of_lt halt)
    have hmemD : ∀ s : ℝ≥0, s ≤ ((n : ℝ≥0) + 1 : ℝ≥0) → x s ∈ D := by
      intro s hs
      apply (infEDist_pos_iff_mem hD).mp
      have hcs : c < Metric.infEDist (x s) Dᶜ := by
        by_contra hle
        have hsS : s ∈ S := not_lt.mp hle
        have hle' : a ≤ ((s : ℝ≥0) : WithTop ℝ≥0) := firstInf_le_coe hsS
        have hlt' : (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) < ((s : ℝ≥0) : WithTop ℝ≥0) :=
          lt_of_lt_of_le halt hle'
        have hlt'' : ((n : ℝ≥0) + 1 : ℝ≥0) < s := WithTop.coe_lt_coe.mp hlt'
        exact (not_le_of_gt hlt'') hs
      exact lt_trans hcpos hcs
    have hζlt : (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) <
        firstInf {s : ℝ≥0 | x s ∉ D} :=
      coe_lt_firstExitTime_of_mem_Icc hx hD hmemD
    rw [show min (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) (firstInf S) =
        (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) from hmin]
    exact hζlt

/-! ### Convergence of the approach times to the exit time -/

private lemma tendsto_inv_succ_zero :
    Tendsto (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
  have h := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have heq : (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)) =ᶠ[atTop]
      (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1)⁻¹) := by
    filter_upwards with n
    simp [Nat.cast_add]
  exact h.congr' heq

private lemma approachTime_tendsto_firstExitTime {d : ℕ} {D : Set (Fin d → ℝ)}
    {x : ℝ≥0 → Fin d → ℝ} (hx : Continuous x) (hD : IsOpen D) :
    Tendsto (fun n : ℕ ↦
      min (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0)
        (firstInf {t : ℝ≥0 | Metric.infEDist (x t) Dᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹}))
      atTop (𝓝 (firstInf {s : ℝ≥0 | x s ∉ D})) := by
  let S : ℕ → Set ℝ≥0 := fun n ↦
    {t : ℝ≥0 | Metric.infEDist (x t) Dᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹}
  let a : ℕ → WithTop ℝ≥0 := fun n ↦ firstInf (S n)
  let τ : ℕ → WithTop ℝ≥0 := fun n ↦
    min (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) (a n)
  let ζ : WithTop ℝ≥0 := firstInf {s : ℝ≥0 | x s ∉ D}
  change Tendsto τ atTop (𝓝 ζ)
  have hmono : Monotone τ := min_const_monotone_firstInf (x := x)
  have hτ_le_ζ : ∀ n, τ n ≤ ζ := by
    intro n
    by_cases hζ0 : ζ = 0
    · have hx0not : x 0 ∉ D := by
        have h := not_mem_of_eq_firstExitTime hx hD (t := 0) (by simpa [ζ] using hζ0)
        simpa using h
      have hg0 : Metric.infEDist (x 0) Dᶜ = 0 :=
        (Metric.mem_iff_infEDist_zero_of_closed hD.isClosed_compl).mp hx0not
      have h0S : (0 : ℝ≥0) ∈ S n := by
        simp only [S, Set.mem_ofPred_eq, hg0]
        exact zero_le
      have ha0 : a n = 0 := by
        apply le_antisymm _ zero_le
        have h := firstInf_le_coe h0S
        simpa [a] using h
      have hτ0 : τ n = 0 := by simp [τ, ha0]
      simpa [hζ0] using hτ0.le
    · have hζpos : (0 : WithTop ℝ≥0) < ζ :=
        lt_of_le_of_ne (zero_le (α := WithTop ℝ≥0)) (Ne.symm hζ0)
      have hlt := approachTime_firstInf_lt_firstExitTime hx hD hζpos n
      exact le_of_lt (by simpa [τ, a, S, ζ] using hlt)
  have hb_bound : (⨆ n, τ n) ≤ ζ := iSup_le hτ_le_ζ
  by_cases hb_top : (⨆ n, τ n) = ⊤
  · have hζ_top : ζ = ⊤ := top_le_iff.mp (by rwa [hb_top] at hb_bound)
    have hlim := tendsto_atTop_iSup hmono
    have hb_eq : (⨆ n, τ n) = ζ := by rw [hb_top, hζ_top]
    rwa [hb_eq] at hlim
  · let b : WithTop ℝ≥0 := ⨆ n, τ n
    have hb_ne_top : b ≠ ⊤ := by simpa [b] using hb_top
    have hb_bound' : b ≤ ζ := by simpa [b] using hb_bound
    obtain ⟨β, hb_coe⟩ : ∃ β : ℝ≥0, b = ((β : ℝ≥0) : WithTop ℝ≥0) := by
      cases h : b with
      | top => exact absurd h hb_ne_top
      | coe β => exact ⟨β, rfl⟩
    have hb_lt_top : b < ⊤ := by
      rw [hb_coe]
      exact WithTop.coe_lt_top β
    have hev_large : ∀ᶠ n : ℕ in atTop,
        ((β : ℝ≥0) : WithTop ℝ≥0) < (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) := by
      obtain ⟨N, hN⟩ := exists_nat_gt (β : ℝ)
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [WithTop.coe_lt_coe]
      have hNβ' : β < (N : ℝ≥0) := by
        rw [← NNReal.coe_lt_coe]
        simpa using hN
      have hNn : (N : ℝ≥0) ≤ (n : ℝ≥0) := by exact_mod_cast hn
      calc β < (N : ℝ≥0) := hNβ'
        _ ≤ (n : ℝ≥0) := hNn
        _ < (n : ℝ≥0) + 1 := lt_add_one _
    have hev_an : ∀ᶠ n : ℕ in atTop, τ n = a n ∧ a n ≤ b := by
      filter_upwards [hev_large] with n hn
      have hb_lt : b < (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) := by
        simpa [hb_coe] using hn
      have hτle : τ n ≤ b := by
        simpa [b] using le_iSup (fun n ↦ τ n) n
      have hmin : min (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) (a n) = a n := by
        rcases le_total (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) (a n) with hle | hle
        · exfalso
          have hτeq' : τ n = (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) := by
            simpa [τ] using min_eq_left hle
          exact (not_le_of_gt hb_lt) (hτeq' ▸ hτle)
        · exact min_eq_right hle
      have hτeq : τ n = a n := by simpa [τ] using hmin
      exact ⟨hτeq, hτeq ▸ hτle⟩
    have hev_Sne : ∀ᶠ n : ℕ in atTop, (S n).Nonempty := by
      filter_upwards [hev_an] with n hn
      have han_lt : a n < ⊤ := lt_of_le_of_lt hn.2 hb_lt_top
      rw [Set.nonempty_iff_ne_empty]
      intro hSe
      have htop : a n = ⊤ := by simp [a, hSe, firstInf_empty]
      exact (ne_of_lt han_lt) htop
    have hev_acoef : ∀ᶠ n : ℕ in atTop,
        a n = ((sInf (S n) : ℝ≥0) : WithTop ℝ≥0) := by
      filter_upwards [hev_Sne] with n hn
      simpa [a] using firstInf_eq_coe_sInf hn
    have hev_τeqa : τ =ᶠ[atTop] a := by
      filter_upwards [hev_an] with n hn
      exact hn.1
    have hlimτ : Tendsto τ atTop (𝓝 b) := by
      simpa [b] using tendsto_atTop_iSup hmono
    have hlima : Tendsto a atTop (𝓝 b) := hlimτ.congr' hev_τeqa
    have huntop : Tendsto (WithTop.untopD β) (𝓝 b) (𝓝 β) := by
      rw [hb_coe]
      have h := WithTop.tendsto_untopD β (WithTop.coe_ne_top : ((β : ℝ≥0) : WithTop ℝ≥0) ≠ ⊤)
      rw [show WithTop.untopD β ((β : ℝ≥0) : WithTop ℝ≥0) = β from
        WithTop.untopD_coe β β] at h
      exact h
    have huntop_lim : Tendsto (fun n ↦ WithTop.untopD β (a n)) atTop (𝓝 β) :=
      huntop.comp hlima
    have hev_untop : (fun n ↦ WithTop.untopD β (a n)) =ᶠ[atTop]
        (fun n ↦ sInf (S n)) := by
      filter_upwards [hev_acoef] with n hn
      rw [hn, WithTop.untopD_coe]
    have hlinear : Tendsto (fun n ↦ sInf (S n)) atTop (𝓝 β) :=
      huntop_lim.congr' hev_untop
    let F : ℝ≥0 → ℝ≥0∞ := fun t ↦ Metric.infEDist (x t) Dᶜ
    have hFcont : Continuous F := (Metric.continuous_infEDist (s := Dᶜ)).comp hx
    have hF_lim : Tendsto (fun n ↦ F (sInf (S n))) atTop (𝓝 (F β)) :=
      (hFcont.tendsto β).comp hlinear
    have hn_ineq : ∀ᶠ n : ℕ in atTop, F (sInf (S n)) ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
      filter_upwards [hev_Sne] with n hn
      exact infEDist_comp_sInf_le hx hn (fun t ht ↦ ht)
    have hFβ_zero : F β = 0 :=
      le_antisymm (le_of_tendsto_of_tendsto hF_lim tendsto_inv_succ_zero hn_ineq) zero_le
    have hxβnot : x β ∉ D :=
      (Metric.mem_iff_infEDist_zero_of_closed hD.isClosed_compl).mpr hFβ_zero
    have hζ_le_b : ζ ≤ b := by
      rw [hb_coe]
      exact firstInf_le_coe hxβnot
    have hb_eq_ζ : b = ζ := le_antisymm hb_bound' hζ_le_b
    have hlim := tendsto_atTop_iSup hmono
    have hb_eq_iSup : (⨆ n, τ n) = b := rfl
    rw [hb_eq_iSup, hb_eq_ζ] at hlim
    exact hlim

/-! ### Optionality of the approach times -/

private lemma isStoppingTime_of_ae_eq {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    (h𝓕 : 𝓕.IsCompleteFor P) {τ σ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (h : τ =ᵐ[P] σ) : IsStoppingTime 𝓕 σ := by
  intro t
  let N : Set Ω := {ω | τ ω ≠ σ ω}
  have hN0 : P N = 0 := by
    have h' : ∀ᵐ ω ∂P, τ ω = σ ω := h
    rw [ae_iff] at h'
    simpa [N] using h'
  have hNt : MeasurableSet[𝓕 t] N := h𝓕.measurableSet_of_null t N hN0
  have hS : MeasurableSet[𝓕 t] {ω | τ ω ≤ t} := hτ t
  have hset : {ω | σ ω ≤ t} = ({ω | σ ω ≤ t} ∩ N) ∪ ({ω | τ ω ≤ t} ∩ Nᶜ) := by
    ext ω
    by_cases hω : ω ∈ N
    · simp [hω]
    · have hEq : τ ω = σ ω := by
        by_contra hne
        exact hω hne
      simp [hω, hEq]
  rw [hset]
  refine MeasurableSet.union ?_ ?_
  · exact h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right hN0)
  · exact hS.inter hNt.compl

private lemma isStoppingTime_approachTime {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    [IsProbabilityMeasure P] [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) (hX : Adapted 𝓕 X)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {D : Set (Fin d → ℝ)} (n : ℕ) :
    IsStoppingTime 𝓕 (approachTime X D n) := by
  classical
  let N : Set Ω := {ω | ¬ Continuous fun t ↦ X t ω}
  have hN0 : P N = 0 := by
    have h := hcont
    rw [ae_iff] at h
    exact h
  have hNmeas : MeasurableSet[𝓕 0] N := h𝓕.measurableSet_of_null 0 N hN0
  let decN : DecidablePred (fun ω : Ω ↦ ω ∈ N) := Classical.decPred _
  let Y : ℝ≥0 → Ω → Fin d → ℝ := fun t ω ↦
    @ite (Fin d → ℝ) (ω ∈ N) (decN ω) 0 (X t ω)
  have hYcont : ∀ ω, Continuous fun t ↦ Y t ω := by
    intro ω
    by_cases hω : ω ∈ N
    · have hconst : (fun t : ℝ≥0 ↦ Y t ω) = fun _ ↦ (0 : Fin d → ℝ) := by
        funext t
        simp [Y, hω]
      rw [hconst]
      exact continuous_const
    · have hXω : Continuous fun t ↦ X t ω := by
        by_contra h
        exact hω h
      have hfun : (fun t : ℝ≥0 ↦ Y t ω) = fun t ↦ X t ω := by
        funext t
        simp [Y, hω]
      rw [hfun]
      exact hXω
  have hYadapt : Adapted 𝓕 Y := by
    intro t
    have hNt : MeasurableSet[𝓕 t] N := 𝓕.mono (show (0 : ℝ≥0) ≤ t from zero_le) N hNmeas
    have hconst : Measurable[𝓕 t] (fun _ : Ω ↦ (0 : Fin d → ℝ)) := measurable_const
    have hit : Measurable[𝓕 t]
        (fun ω ↦ @ite (Fin d → ℝ) (ω ∈ N) (decN ω) (0 : Fin d → ℝ) (X t ω)) :=
      @Measurable.ite Ω (Fin d → ℝ) (fun _ ↦ (0 : Fin d → ℝ)) (X t) (𝓕 t) _
        (fun ω : Ω ↦ ω ∈ N) decN hNt hconst (hX t)
    simpa [Y] using hit
  have hYstrong : StronglyAdapted 𝓕 Y := fun t ↦ (hYadapt t).stronglyMeasurable
  have hYprog : IsStronglyProgressive 𝓕 Y :=
    hYstrong.isStronglyProgressive_of_continuous hYcont
  let A : Set (ℝ≥0 × Ω) :=
    {p | Metric.infEDist (Y p.1 p.2) Dᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹}
  have hAprog : IsProgressive 𝓕
      (fun t ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (t, ω)) := by
    intro t
    let gY : Set.Iic t × Ω → ℝ≥0∞ := fun p ↦ Metric.infEDist (Y p.1 p.2) Dᶜ
    have hgY : StronglyMeasurable[Subtype.instMeasurableSpace.prod (𝓕 t)] gY :=
      (Metric.continuous_infEDist (s := Dᶜ)).comp_stronglyMeasurable (hYprog t)
    have hgYmeas : Measurable[Subtype.instMeasurableSpace.prod (𝓕 t)] gY := hgY.measurable
    have hB : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 t)]
        {p : Set.Iic t × Ω | gY p ≤ ((n : ℝ≥0∞) + 1)⁻¹} :=
      measurableSet_Iic.preimage hgYmeas
    have hEq : (fun p : Set.Iic t × Ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (p.1, p.2)) =
        ({p : Set.Iic t × Ω | gY p ≤ ((n : ℝ≥0∞) + 1)⁻¹}).indicator (fun _ ↦ (1 : ℝ)) := by
      funext p
      simp [Set.indicator, A, gY]
    rw [hEq]
    exact Measurable.indicator measurable_const hB
  have hdebut : IsStoppingTime 𝓕 (debut A) :=
    Kallenberg.Internal.Martingale.isStoppingTime_debut h𝓕 hAprog
  have happY : IsStoppingTime 𝓕 (approachTime Y D n) := by
    have hmin := hdebut.min_const (((n : ℝ≥0) + 1 : ℝ≥0))
    have hmin_eq : approachTime Y D n =
        fun ω ↦ min (debut A ω) (((n : ℝ≥0) + 1 : ℝ≥0) : WithTop ℝ≥0) := by
      funext ω
      simp only [approachTime, A]
      exact min_comm _ _
    rw [hmin_eq]
    exact hmin
  have h_ae : approachTime Y D n =ᵐ[P] approachTime X D n := by
    have h_ae_N : ∀ᵐ ω ∂P, ω ∉ N := by
      rw [ae_iff]
      simpa using hN0
    filter_upwards [h_ae_N] with ω hω
    have hYX : ∀ t : ℝ≥0, Y t ω = X t ω := by
      intro t
      simp [Y, hω]
    have hdebut_eq : debut {p : ℝ≥0 × Ω | Metric.infEDist (Y p.1 p.2) Dᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹} ω =
        debut {p : ℝ≥0 × Ω | Metric.infEDist (X p.1 p.2) Dᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹} ω := by
      unfold debut
      have hset' : {t : ℝ≥0 | (t, ω) ∈ {p : ℝ≥0 × Ω | Metric.infEDist (Y p.1 p.2) Dᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹}} =
          {t : ℝ≥0 | (t, ω) ∈ {p : ℝ≥0 × Ω | Metric.infEDist (X p.1 p.2) Dᶜ ≤ ((n : ℝ≥0∞) + 1)⁻¹}} := by
        ext t
        simp only [Set.mem_ofPred_eq]
        rw [hYX t]
      rw [hset']
    simp only [approachTime]
    rw [hdebut_eq]
  exact isStoppingTime_of_ae_eq h𝓕 happY h_ae

/-! ### The main statement -/

/-- [kallenberg2021], before Corollary 18.19, with the times of formula (12): the exit time of an
open set by a continuous adapted process is announced by the times
`n ∧ inf {t ≥ 0 ; ρ (X_t, Dᶜ) ≤ 1 / n}`. -/
theorem isAnnouncedBy_firstExitTime {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ} (hX : Adapted 𝓕 X)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {D : Set (Fin d → ℝ)} (hD : IsOpen D) :
    IsAnnouncedBy 𝓕 P (firstExitTime X D) (approachTime X D) := by
  refine ⟨fun n ↦ isStoppingTime_approachTime h𝓕 hX hcont n, ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun ω ↦ approachTime_monotone X D ω
  · filter_upwards [hcont] with ω hω
    have h := approachTime_tendsto_firstExitTime (x := fun t ↦ X t ω) hω hD
    simpa only [approachTime_eq_firstInf, firstExitTime_eq_firstInf] using h
  · filter_upwards [hcont] with ω hω hζpos n
    have hζpos' : (0 : WithTop ℝ≥0) < firstInf {s : ℝ≥0 | (fun t ↦ X t ω) s ∉ D} := by
      simpa [firstExitTime_eq_firstInf] using hζpos
    have hlt := approachTime_firstInf_lt_firstExitTime (x := fun t ↦ X t ω) hω hD hζpos' n
    simpa only [approachTime_eq_firstInf, firstExitTime_eq_firstInf] using hlt

end Kallenberg.Internal.StochasticCalculus
