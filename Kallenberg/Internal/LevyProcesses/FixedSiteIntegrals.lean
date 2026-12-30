/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.SiteMarks

/-! # Integrals of the jumps at the fixed sites of an extended Poisson process

* `ae_exists_finset_integral_largeJumps_fixedSites`: the integral of the large jumps at the fixed
  sites is a finite sum of the marks of the sites.
* `compensatedJumpSum_approximatingJumps_eq`: the compensated jump sum over the approximating sets
  is the sum of a part off the fixed sites and of the parts at the sites. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

section FibreIntegrals

variable {S T G : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace T]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A measure on a product with countable first coordinate is the sum of its restriction off a
countable set and its restrictions to the fibres over the points of that set. -/
private lemma measure_eq_restrict_compl_add_sum_fibres (μ : Measure (S × T)) {D : Set S}
    (hD : D.Countable) :
    μ = μ.restrict (Dᶜ ×ˢ Set.univ) +
      Measure.sum (fun s : D => μ.restrict ({s.1} ×ˢ Set.univ)) := by
  have : Countable D := hD.to_subtype
  let E : Option D → Set (S × T) := fun o =>
    o.elim (Dᶜ) (fun s => {s.1}) ×ˢ Set.univ
  have hEmeas : ∀ o, MeasurableSet (E o) := by
    intro o; cases o with
    | none => exact (hD.measurableSet.compl).prod MeasurableSet.univ
    | some s => exact (measurableSet_singleton s.1).prod MeasurableSet.univ
  have hEdisj : Pairwise (Function.onFun Disjoint E) := by
    intro a b hab
    cases a with
    | none => cases b with
      | none => exact absurd rfl hab
      | some t =>
          exact Set.disjoint_prod.2 (Or.inl <| Set.disjoint_left.mpr fun x hx hxt => by
            simp only [Option.elim_none, Option.elim_some] at hx hxt
            rw [Set.mem_compl_iff] at hx
            exact hx (hxt ▸ t.2))
    | some s => cases b with
      | none =>
          exact Set.disjoint_prod.2 (Or.inl <| Set.disjoint_left.mpr fun x hx hxs => by
            simp only [Option.elim_none, Option.elim_some] at hx hxs
            rw [Set.mem_compl_iff] at hxs
            exact hxs (hx ▸ s.2))
      | some t =>
          exact Set.disjoint_prod.2 (Or.inl <|
            Set.disjoint_singleton.2 fun h => hab (congrArg some (Subtype.ext h)))
  have hUnion : (⋃ o, E o) = Set.univ := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, E, Set.mem_prod]
    by_cases hz : z.1 ∈ D
    · refine ⟨some ⟨z.1, hz⟩, ?_, trivial⟩
      simp
    · exact ⟨none, hz, trivial⟩
  have hpart := Measure.restrict_iUnion (μ := μ) (s := E) hEdisj hEmeas
  rw [hUnion, Measure.restrict_univ] at hpart
  calc
    μ = Measure.sum (fun o => μ.restrict (E o)) := hpart
    _ = μ.restrict (E none) + Measure.sum (fun s : D => μ.restrict (E (some s))) :=
      Kallenberg.Internal.PointProcesses.measure_sum_option_eq _
    _ = μ.restrict (Dᶜ ×ˢ Set.univ) +
        Measure.sum (fun s : D => μ.restrict ({s.1} ×ˢ Set.univ)) := rfl

end FibreIntegrals

section FixedSiteIntegrals

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}

private lemma largeJumps_inter_fibre_eq {s : ℝ≥0} (hpos : 0 < s) {t : ℝ≥0} (hst : s ≤ t) :
    largeJumps (EuclideanSpace ℝ (Fin d)) t ∩ ({s} ×ˢ Set.univ) =
      ({s} ×ˢ {x : JumpVector (EuclideanSpace ℝ (Fin d)) | 1 < ‖x.val‖}) := by
  ext p
  constructor
  · rintro ⟨hpL, hpS⟩
    have hp1 : p.1 = s := Set.mem_singleton_iff.mp (Set.mem_prod.mp hpS).1
    have hpnorm : 1 < ‖p.2.val‖ := hpL.2
    exact Set.mem_prod.mpr ⟨by simp [hp1], hpnorm⟩
  · rintro hpS
    have hp1 : p.1 = s := Set.mem_singleton_iff.mp (Set.mem_prod.mp hpS).1
    have hpnorm : 1 < ‖p.2.val‖ := (Set.mem_prod.mp hpS).2
    exact ⟨⟨by simp [hp1, hpos, hst], hpnorm⟩,
      Set.mem_prod.mpr ⟨by simp [hp1], trivial⟩⟩

omit [IsProbabilityMeasure P] in
private lemma ae_finite_largeSites (hη : IsExtendedPoissonProcess η P)
    (hint : (P.bind η).IsJumpIntensity) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, {s : (P.bind η).fixedSites | (s : ℝ≥0) ≤ t ∧
      1 < ‖siteMark (d := d) η (s : ℝ≥0) ω‖}.Finite := by
  classical
  let μ := P.bind η
  let D := μ.fixedSites
  have hD0 : (0 : ℝ≥0) ∉ D := by
    intro hmem
    have hpos : 0 < μ ({0} ×ˢ Set.univ) := hmem
    rw [show μ ({0} ×ˢ Set.univ) = 0 from hint.measure_zero] at hpos
    exact (lt_irrefl (0 : ℝ≥0∞)) hpos
  have hgood := ae_marksOver_eq_zero_or_dirac hη
  have hpt := hη.isMarkedPointProcess.ae_isPointMeasure
  have hbf := hη.isMarkedPointProcess.toIsRandomMeasure.ae_isBoundedlyFinite
  filter_upwards [hgood, hpt, hbf] with ω hω hptω hbfω
  by_contra hSfin
  let S : Set D := {s : D | (s : ℝ≥0) ≤ t ∧ 1 < ‖siteMark (d := d) η (s : ℝ≥0) ω‖}
  have hSinf : S.Infinite := hSfin
  let L := largeJumps (EuclideanSpace ℝ (Fin d)) t
  have hLmeas := measurableSet_largeJumps (EuclideanSpace ℝ (Fin d)) t
  have hLbdd := isBounded_largeJumps (EuclideanSpace ℝ (Fin d)) t
  obtain ⟨k, hk⟩ := hptω L hLmeas hLbdd
  rcases hSinf.exists_subset_card_eq (k + 1) with ⟨T, hTS, hTcard⟩
  have hCmeas : MeasurableSet {x : JumpVector (EuclideanSpace ℝ (Fin d)) | 1 < ‖x.val‖} :=
    measurableSet_lt measurable_const (measurable_norm.comp JumpVector.measurable_val)
  have hTval : ∀ s ∈ T, η ω ({s.1} ×ˢ {x : JumpVector (EuclideanSpace ℝ (Fin d)) | 1 < ‖x.val‖}) = 1 := by
    intro s hs
    have hmem : s ∈ S := hTS hs
    have hlarge : 1 < ‖siteMark (d := d) η (s : ℝ≥0) ω‖ := hmem.2
    rcases hω (s : ℝ≥0) with h0 | ⟨v, hv⟩
    · have hξ0 : siteMark (d := d) η (s : ℝ≥0) ω = 0 :=
        siteMark_eq_zero_of_marksOver_eq_zero h0
      rw [hξ0, norm_zero] at hlarge
      linarith
    · have hξv : siteMark (d := d) η (s : ℝ≥0) ω = v.val :=
        siteMark_eq_val_of_marksOver_eq_dirac hv
      have hvlarge : 1 < ‖v.val‖ := by simpa [hξv] using hlarge
      rw [← Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable (η ω) hCmeas, hv]
      simp [hvlarge]
  have hdisj : (T : Set D).PairwiseDisjoint fun s : D =>
      ({s.1} ×ˢ {x : JumpVector (EuclideanSpace ℝ (Fin d)) | 1 < ‖x.val‖}) := by
    intro a _ b _ hab
    change Disjoint ({a.1} ×ˢ _) ({b.1} ×ˢ _)
    rw [Set.disjoint_left]
    rintro p ⟨hp1, _⟩ ⟨hp2, _⟩
    exact hab (Subtype.ext ((Set.mem_singleton_iff.mp hp1).symm.trans (Set.mem_singleton_iff.mp hp2)))
  have hmeasT : ∀ s ∈ T, MeasurableSet
      ({s.1} ×ˢ {x : JumpVector (EuclideanSpace ℝ (Fin d)) | 1 < ‖x.val‖} :
        Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) :=
    fun s _ => (measurableSet_singleton s.1).prod hCmeas
  have hunion := measure_biUnion_finset (μ := η ω) hdisj hmeasT
  have hsubset : (⋃ s ∈ T, ({s.1} ×ˢ {x : JumpVector (EuclideanSpace ℝ (Fin d)) | 1 < ‖x.val‖} :
      Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))) ⊆ L := by
    intro p hp
    simp only [Set.mem_iUnion, Set.mem_prod] at hp
    obtain ⟨s, hs, hp1, hp2⟩ := hp
    have hmem : s ∈ S := hTS hs
    have hs0 : 0 < s.1 := lt_of_le_of_ne bot_le (Ne.symm fun h => hD0 (h ▸ s.2))
    have hp1' : p.1 = s.1 := Set.mem_singleton_iff.mp hp1
    have hp2' : 1 < ‖p.2.val‖ := hp2
    change p.1 ∈ Set.Ioc 0 t ∧ 1 < ‖p.2.val‖
    rw [hp1']
    exact ⟨⟨hs0, hmem.1⟩, hp2'⟩
  have hle_k : (∑ s ∈ T, (1 : ℝ≥0∞)) ≤ (k : ℝ≥0∞) := by
    calc ∑ s ∈ T, (1 : ℝ≥0∞)
        = ∑ s ∈ T, η ω ({s.1} ×ˢ {x : JumpVector (EuclideanSpace ℝ (Fin d)) | 1 < ‖x.val‖}) := by
            refine Finset.sum_congr rfl fun s hs => (hTval s hs).symm
      _ = η ω (⋃ s ∈ T, ({s.1} ×ˢ {x : JumpVector (EuclideanSpace ℝ (Fin d)) | 1 < ‖x.val‖})) :=
            hunion.symm
      _ ≤ η ω L := measure_mono hsubset
      _ = k := hk
  have hcard_le : T.card ≤ k := by
    have hle_k' : (T.card : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by simpa using hle_k
    exact_mod_cast hle_k'
  omega

/-- Almost surely, only finitely many fixed sites up to time `t` carry a jump of norm larger than
`1`, and the integral of the large jumps at the fixed sites is the sum of the marks of these sites.
-/
lemma ae_exists_finset_integral_largeJumps_fixedSites (hη : IsExtendedPoissonProcess η P)
    (hint : (P.bind η).IsJumpIntensity) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ G : Finset (P.bind η).fixedSites,
      (∀ s : (P.bind η).fixedSites, (s : ℝ≥0) ≤ t ∧
          1 < ‖siteMark (d := d) η (s : ℝ≥0) ω‖ ↔ s ∈ G) ∧
        ∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) t ∩
            ((P.bind η).fixedSites ×ˢ Set.univ), p.2.val ∂(η ω) =
          ∑ s ∈ G, siteMark (d := d) η (s : ℝ≥0) ω := by
  classical
  let μ := P.bind η
  let D := μ.fixedSites
  have hDcount : D.Countable :=
    Kallenberg.Internal.PointProcesses.countable_fixedSites hη.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure
  have hD0 : (0 : ℝ≥0) ∉ D := by
    intro hmem
    have hpos : 0 < μ ({0} ×ˢ Set.univ) := hmem
    rw [show μ ({0} ×ˢ Set.univ) = 0 from hint.measure_zero] at hpos
    exact (lt_irrefl (0 : ℝ≥0∞)) hpos
  have hfin := ae_finite_largeSites hη hint t
  have hgood := ae_marksOver_eq_zero_or_dirac hη
  filter_upwards [hfin, hgood] with ω hωfin hωgood
  let S : Set D := {s : D | (s : ℝ≥0) ≤ t ∧ 1 < ‖siteMark (d := d) η (s : ℝ≥0) ω‖}
  let G : Finset D := hωfin.toFinset
  have hGmem : ∀ s : D, s ∈ G ↔ (s : ℝ≥0) ≤ t ∧ 1 < ‖siteMark (d := d) η (s : ℝ≥0) ω‖ := by
    intro s
    simp [G, hωfin.mem_toFinset]
  refine ⟨G, fun s => (hGmem s).symm, ?_⟩
  let L := largeJumps (EuclideanSpace ℝ (Fin d)) t
  have hLmeas := measurableSet_largeJumps (EuclideanSpace ℝ (Fin d)) t
  let A : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := L ∩ (D ×ˢ Set.univ)
  have hAmeas : MeasurableSet A := hLmeas.inter (hDcount.measurableSet.prod MeasurableSet.univ)
  -- decompose η on A into the fibres over D
  have hηdecomp := measure_eq_restrict_compl_add_sum_fibres (η ω) hDcount
  have hdecompA : (η ω).restrict A =
      ((η ω).restrict (Dᶜ ×ˢ Set.univ)).restrict A +
        (Measure.sum (fun s : D => (η ω).restrict ({s.1} ×ˢ Set.univ))).restrict A := by
    have h := congrArg (fun m : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) => m.restrict A) hηdecomp
    rw [Measure.restrict_add] at h
    exact h
  have hfirst0 : ((η ω).restrict (Dᶜ ×ˢ Set.univ)).restrict A = 0 := by
    rw [Measure.restrict_restrict hAmeas]
    have hdisj : A ∩ (Dᶜ ×ˢ Set.univ) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro p hp
      have hpD : p.1 ∈ D := (Set.mem_prod.mp (Set.inter_subset_right hp.1)).1
      have hpDc : p.1 ∉ D := (Set.mem_prod.mp hp.2).1
      exact hpDc hpD
    rw [hdisj, Measure.restrict_empty]
  have hsumrest := Measure.restrict_sum (fun s : D => (η ω).restrict ({s.1} ×ˢ Set.univ)) hAmeas
  have hν_s_eq : ∀ s : D, ((η ω).restrict ({s.1} ×ˢ Set.univ)).restrict A =
      (η ω).restrict (L ∩ ({s.1} ×ˢ Set.univ)) := by
    intro s
    rw [Measure.restrict_restrict hAmeas]
    congr 1
    ext p
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, A]
    constructor
    · rintro ⟨⟨hpL, _⟩, hps⟩
      exact ⟨hpL, hps⟩
    · rintro ⟨hpL, hps⟩
      have hsp : p.1 = s.1 := Set.mem_singleton_iff.mp hps
      exact ⟨⟨hpL, hsp ▸ s.2⟩, hps⟩
  have hCmeas2 : MeasurableSet {x : JumpVector (EuclideanSpace ℝ (Fin d)) | 1 < ‖x.val‖} :=
    measurableSet_lt measurable_const (measurable_norm.comp JumpVector.measurable_val)
  have hν0 : ∀ s : D, s ∉ G → (η ω).restrict (L ∩ ({s.1} ×ˢ Set.univ)) = 0 := by
    intro s hsG
    have hs0 : 0 < s.1 := lt_of_le_of_ne bot_le (Ne.symm fun h => hD0 (h ▸ s.2))
    have hnot : ¬ ((s : ℝ≥0) ≤ t ∧ 1 < ‖siteMark (d := d) η (s : ℝ≥0) ω‖) := by
      intro h; exact hsG ((hGmem s).2 h)
    have hzero : η ω (L ∩ ({s.1} ×ˢ Set.univ)) = 0 := by
      by_cases hst : (s : ℝ≥0) ≤ t
      · have hnotlarge : ¬ 1 < ‖siteMark (d := d) η (s : ℝ≥0) ω‖ := fun h => hnot ⟨hst, h⟩
        rcases hωgood (s : ℝ≥0) with h0 | ⟨v, hv⟩
        · have hmarks : (η ω).marksOver {s.1} = 0 := by simpa using h0
          rw [largeJumps_inter_fibre_eq (d := d) hs0 hst,
            ← Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable (η ω) hCmeas2, hmarks]
          simp
        · have hξv : siteMark (d := d) η (s : ℝ≥0) ω = v.val :=
            siteMark_eq_val_of_marksOver_eq_dirac hv
          have hvle : ‖v.val‖ ≤ 1 := by
            by_contra h
            exact hnotlarge (by simpa [hξv] using lt_of_not_ge h)
          rw [largeJumps_inter_fibre_eq (d := d) hs0 hst,
            ← Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable (η ω) hCmeas2, hv]
          have hnotmem : v ∉ {x : JumpVector (EuclideanSpace ℝ (Fin d)) | 1 < ‖x.val‖} := by
            exact not_lt_of_ge hvle
          rw [Measure.dirac_apply, Set.indicator_of_notMem hnotmem]
      · have hset : L ∩ ({s.1} ×ˢ Set.univ) = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro p hp
          have hpL : p.1 ∈ Set.Ioc 0 t := hp.1.1
          have hp1 : p.1 = s.1 := Set.mem_singleton_iff.mp (Set.mem_prod.mp hp.2).1
          exact hst (hp1 ▸ hpL.2)
        rw [hset]; simp
    exact Measure.measure_univ_eq_zero.mp (by simpa using hzero)
  have hsumG : Measure.sum (fun s : D => ((η ω).restrict ({s.1} ×ˢ Set.univ)).restrict A) =
      ∑ s ∈ G, (η ω).restrict (L ∩ ({s.1} ×ˢ Set.univ)) := by
    have hrewrite : (fun s : D => ((η ω).restrict ({s.1} ×ˢ Set.univ)).restrict A) =
        (fun s : D => (η ω).restrict (L ∩ ({s.1} ×ˢ Set.univ))) := by
      funext s; exact hν_s_eq s
    rw [hrewrite]
    ext B hB
    rw [Measure.sum_apply _ hB]
    have htsum : (∑' s : D, (η ω).restrict (L ∩ ({s.1} ×ˢ Set.univ)) B) =
        ∑ s ∈ G, (η ω).restrict (L ∩ ({s.1} ×ˢ Set.univ)) B := by
      refine tsum_eq_sum ?_
      intro s hs
      have h0 := hν0 s hs
      rw [h0]
      simp
    rw [htsum]
    simp [Finset.sum_apply]
  have hmeasA : (η ω).restrict A = ∑ s ∈ G, (η ω).restrict (L ∩ ({s.1} ×ˢ Set.univ)) := by
    rw [hdecompA, hfirst0, zero_add, hsumrest, hsumG]
  rw [show ∫ p in A, p.2.val ∂(η ω) = ∫ p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)), p.2.val ∂((η ω).restrict A) from rfl]
  rw [hmeasA]
  -- integrability on each fibre
  have hIntG : ∀ s ∈ G, Integrable (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val)
      ((η ω).restrict (L ∩ ({s.1} ×ˢ Set.univ))) := by
    intro s hs
    have hsS := (hGmem s).1 hs
    have hlarge : 1 < ‖siteMark (d := d) η (s : ℝ≥0) ω‖ := hsS.2
    rcases hωgood (s : ℝ≥0) with h0 | ⟨v, hv⟩
    · have hξ0 : siteMark (d := d) η (s : ℝ≥0) ω = 0 :=
        siteMark_eq_zero_of_marksOver_eq_zero h0
      rw [hξ0, norm_zero] at hlarge
      linarith
    · have hξv : siteMark (d := d) η (s : ℝ≥0) ω = v.val :=
        siteMark_eq_val_of_marksOver_eq_dirac hv
      have hvlarge : 1 < ‖v.val‖ := by simpa [hξv] using hlarge
      have hs0 : 0 < s.1 := lt_of_le_of_ne bot_le (Ne.symm fun h => hD0 (h ▸ s.2))
      have hset := largeJumps_inter_fibre_eq (d := d) hs0 hsS.1
      rw [hset]
      have hCmeas : MeasurableSet {x : JumpVector (EuclideanSpace ℝ (Fin d)) | 1 < ‖x.val‖} :=
        measurableSet_lt measurable_const (measurable_norm.comp JumpVector.measurable_val)
      have hintmarks : IntegrableOn (fun x : JumpVector (EuclideanSpace ℝ (Fin d)) => x.val)
          {x : JumpVector (EuclideanSpace ℝ (Fin d)) | 1 < ‖x.val‖} ((η ω).marksOver {s.1}) := by
        rw [hv]
        have hC' : MeasurableSet {x : JumpVector (EuclideanSpace ℝ (Fin d)) | 1 < ‖x.val‖} := hCmeas
        rw [show IntegrableOn (fun x : JumpVector (EuclideanSpace ℝ (Fin d)) => x.val)
            {x : JumpVector (EuclideanSpace ℝ (Fin d)) | 1 < ‖x.val‖} (Measure.dirac v) =
            Integrable (fun x : JumpVector (EuclideanSpace ℝ (Fin d)) => x.val)
              ((Measure.dirac v).restrict {x | 1 < ‖x.val‖}) from rfl]
        rw [restrict_dirac' hC']
        simp [hvlarge]
        exact integrable_dirac (by finiteness)
      exact (integrableOn_prod_singleton_iff_marksOver hCmeas
        JumpVector.measurable_val.stronglyMeasurable).2 (by simpa using hintmarks)
  rw [integral_finsetSum_measure hIntG]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsS := (hGmem s).1 hs
  have hs0 : 0 < s.1 := lt_of_le_of_ne bot_le (Ne.symm fun h => hD0 (h ▸ s.2))
  have hset := largeJumps_inter_fibre_eq (d := d) hs0 hsS.1
  change (∫ p in (L ∩ ({s.1} ×ˢ Set.univ)), p.2.val ∂(η ω)) = siteMark (d := d) η (s : ℝ≥0) ω
  rw [hset]
  have hCmeas : MeasurableSet {x : JumpVector (EuclideanSpace ℝ (Fin d)) | 1 < ‖x.val‖} :=
    measurableSet_lt measurable_const (measurable_norm.comp JumpVector.measurable_val)
  rw [setIntegral_prod_singleton_eq_marksOver hCmeas JumpVector.measurable_val.stronglyMeasurable]
  have hCpre : ({x : JumpVector (EuclideanSpace ℝ (Fin d)) | 1 < ‖x.val‖} : Set _) =
      JumpVector.val ⁻¹' {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖} := rfl
  rw [hCpre, integral_marksOver_val_eq (hωgood (s : ℝ≥0))]
  have hmem : siteMark (d := d) η (s : ℝ≥0) ω ∈
      {x : EuclideanSpace ℝ (Fin d) | 1 < ‖x‖} := hsS.2
  rw [ite_eq_left hmem]

/-- The compensated sum of the jumps in `approximatingJumps`, for a finite set `F` of fixed sites
and a level `r`, is the sum of the compensated sum of the jumps above `r` off the fixed sites, of
the compensated small jumps at the sites in `F`, and of all large jumps at the fixed sites. -/
lemma compensatedJumpSum_approximatingJumps_eq
    (hη : IsExtendedPoissonProcess η P)
    {ω : Ω} (hptω : (η ω).IsPointMeasure) (hleω : ∀ s : ℝ≥0, η ω ({s} ×ˢ Set.univ) ≤ 1)
    (F : Finset (P.bind η).fixedSites) {r : ℝ} (hr : 0 < r) (t : ℝ≥0) :
    compensatedJumpSum (η ω) (P.bind η)
        (approximatingJumps (EuclideanSpace ℝ (Fin d)) (P.bind η).fixedSites
          (F.image Subtype.val) r) t =
      compensatedJumpSum ((η ω).restrict ((P.bind η).fixedSitesᶜ ×ˢ Set.univ))
        ((P.bind η).restrict ((P.bind η).fixedSitesᶜ ×ˢ Set.univ))
        (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t
      + (∫ p in fixedSiteSet (d := d) (P.bind η).fixedSites F ∩ smallJumps (EuclideanSpace ℝ (Fin d)) t,
          p.2.val ∂(η ω))
      - (∫ p in fixedSiteSet (d := d) (P.bind η).fixedSites F ∩ smallJumps (EuclideanSpace ℝ (Fin d)) t,
          p.2.val ∂(P.bind η))
      + (∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) t ∩
          ((P.bind η).fixedSites ×ˢ Set.univ), p.2.val ∂(η ω)) := by
  classical
  let μ := P.bind η
  let D := μ.fixedSites
  let E : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := Dᶜ ×ˢ Set.univ
  let A := fixedSiteSet (d := d) D F
  let B : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) :=
    {p | p.1 ∉ D ∧ r < ‖p.2.val‖}
  let small := smallJumps (EuclideanSpace ℝ (Fin d)) t
  let large := largeJumps (EuclideanSpace ℝ (Fin d)) t
  let η' : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := (η ω).restrict E
  let μ' : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := μ.restrict E
  have hDcount : D.Countable :=
    Kallenberg.Internal.PointProcesses.countable_fixedSites hη.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure
  have hDmeas : MeasurableSet D := hDcount.measurableSet
  have hEmeas : MeasurableSet E := hDmeas.compl.prod MeasurableSet.univ
  have hnorm : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => ‖p.2.val‖ :=
    measurable_norm.comp (JumpVector.measurable_val.comp measurable_snd)
  have hApprox : approximatingJumps (EuclideanSpace ℝ (Fin d)) D (F.image Subtype.val) r = A ∪ B := by
    ext p
    constructor
    · intro hp
      rcases hp with ⟨hpD, hpF⟩ | ⟨hpnD, hrr⟩
      · left
        obtain ⟨s, hs, hsval⟩ := Finset.mem_image.mp hpF
        simp only [A, fixedSiteSet, Set.mem_iUnion, Set.mem_prod, Set.mem_univ, and_true,
          Set.mem_singleton_iff]
        exact ⟨s, hs, hsval.symm⟩
      · right; exact ⟨hpnD, hrr⟩
    · intro hp
      rcases hp with hpA | hpB
      · simp only [A, fixedSiteSet, Set.mem_iUnion, Set.mem_prod, Set.mem_univ, and_true,
          Set.mem_singleton_iff] at hpA
        obtain ⟨s, hs, hp1⟩ := hpA
        exact Or.inl ⟨hp1 ▸ s.2, Finset.mem_image.mpr ⟨s, hs, hp1.symm⟩⟩
      · exact Or.inr hpB
  have hSmallB : B ∩ small = jumpsAbove (EuclideanSpace ℝ (Fin d)) r ∩
      smallJumps (EuclideanSpace ℝ (Fin d)) t ∩ E := by
    ext p
    simp only [B, E, small, jumpsAbove, smallJumps, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Set.mem_prod, Set.mem_compl_iff, Set.mem_univ, and_true]
    tauto
  have hLargeSplit : large = (large ∩ E) ∪ (large ∩ Eᶜ) := by
    ext p
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  have hEc : Eᶜ = D ×ˢ Set.univ := by
    ext p
    simp [E]
  have hSmallUnion : (A ∪ B) ∩ small = (A ∩ small) ∪ (B ∩ small) := by
    rw [Set.union_inter_distrib_right]
  have hDisjSmall : Disjoint (A ∩ small) (B ∩ small) := by
    rw [Set.disjoint_left]
    rintro p ⟨hpA, -⟩ ⟨hpB, -⟩
    have hpD : p.1 ∈ D := by
      simp only [A, fixedSiteSet, Set.mem_iUnion, Set.mem_prod, Set.mem_univ, and_true,
        Set.mem_singleton_iff] at hpA
      obtain ⟨s, _, hp1⟩ := hpA
      rw [hp1]
      exact s.2
    exact hpB.1 hpD
  have hAmeas : MeasurableSet A := by
    simp only [A, fixedSiteSet]
    exact Finset.measurableSet_biUnion F (fun s _ =>
      (measurableSet_singleton s.1).prod MeasurableSet.univ)
  have hBmeas : MeasurableSet B :=
    (hDmeas.compl.preimage measurable_fst).inter (measurableSet_lt measurable_const hnorm)
  have hSmallMeas : MeasurableSet small :=
    (measurableSet_Ioc.preimage measurable_fst).inter
      (measurableSet_le hnorm measurable_const)
  have hLargeMeas : MeasurableSet large := measurableSet_largeJumps (EuclideanSpace ℝ (Fin d)) t
  have hJumpMeas : MeasurableSet (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) :=
    measurableSet_lt measurable_const hnorm
  have hJumpSmallMeas : MeasurableSet (jumpsAbove (EuclideanSpace ℝ (Fin d)) r ∩ small) :=
    hJumpMeas.inter hSmallMeas
  have hA_small_meas : MeasurableSet (A ∩ small) := hAmeas.inter hSmallMeas
  have hB_small_meas : MeasurableSet (B ∩ small) := hBmeas.inter hSmallMeas
  have hμbf : μ.IsBoundedlyFinite :=
    (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_and_fibre_le_one_of_isExtendedPoissonProcess hη).1
  have hμ_fibre : ∀ s : ℝ≥0, μ ({s} ×ˢ Set.univ) ≤ 1 :=
    (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_and_fibre_le_one_of_isExtendedPoissonProcess hη).2
  have hA_fin_eta : η ω (A ∩ small) < ∞ := by
    have hle : η ω (A ∩ small) ≤ η ω A := measure_mono Set.inter_subset_left
    have hA_le := measure_fixedSiteSet_le_card (D := D) (ρ := η ω) hleω F
    exact lt_of_le_of_lt (hle.trans hA_le) (by simp)
  have hA_fin_mu : μ (A ∩ small) < ∞ := by
    have hle : μ (A ∩ small) ≤ μ A := measure_mono Set.inter_subset_left
    have hA_le := measure_fixedSiteSet_le_card (D := D) (ρ := μ) hμ_fibre F
    exact lt_of_le_of_lt (hle.trans hA_le) (by simp)
  have hintA_eta : IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val)
      (A ∩ small) (η ω) := by
    refine integrableOn_of_norm_le_one hA_small_meas hA_fin_eta ?_ ?_
    · exact (JumpVector.measurable_val.comp measurable_snd).aestronglyMeasurable
    · intro p hp
      exact hp.2.2
  have hintA_mu : IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val)
      (A ∩ small) μ := by
    refine integrableOn_of_norm_le_one hA_small_meas hA_fin_mu ?_ ?_
    · exact (JumpVector.measurable_val.comp measurable_snd).aestronglyMeasurable
    · intro p hp
      exact hp.2.2
  have hBbdd : Bornology.IsBounded (B ∩ small) := by
    have hb_time : Bornology.IsBounded (Set.Ioc (0 : ℝ≥0) t) :=
      (Metric.isBounded_Icc (0 : ℝ≥0) t).subset (by intro x hx; exact ⟨bot_le, hx.2⟩)
    have hb_mark : Bornology.IsBounded {x : JumpVector (EuclideanSpace ℝ (Fin d)) |
        r < ‖x.val‖ ∧ ‖x.val‖ ≤ 1} := by
      rw [JumpVector_isBounded_iff]
      exact ⟨r, hr, fun x hx => hx.1.le⟩
    have hprod : Bornology.IsBounded ((Set.Ioc (0 : ℝ≥0) t) ×ˢ
        {x : JumpVector (EuclideanSpace ℝ (Fin d)) | r < ‖x.val‖ ∧ ‖x.val‖ ≤ 1}) :=
      hb_time.prod hb_mark
    refine hprod.subset ?_
    intro p hp
    exact ⟨hp.2.1, hp.1.2, hp.2.2⟩
  have hintB_eta : IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val)
      (B ∩ small) (η ω) := integrableOn_jump_of_isPointMeasure hptω hB_small_meas hBbdd
  have hintB_mu : IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val)
      (B ∩ small) μ := by
    have hfin : μ (B ∩ small) < ∞ := hμbf.measure_lt_top_of_isBounded hBbdd
    refine integrableOn_of_norm_le_one hB_small_meas hfin ?_ ?_
    · exact (JumpVector.measurable_val.comp measurable_snd).aestronglyMeasurable
    · intro p hp
      exact hp.2.2
  have hLbound : Bornology.IsBounded large := isBounded_largeJumps (EuclideanSpace ℝ (Fin d)) t
  have hEcomp_meas : MeasurableSet Eᶜ := hEmeas.compl
  have hintLE_eta : IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val)
      (large ∩ E) (η ω) :=
    integrableOn_jump_of_isPointMeasure hptω (hLargeMeas.inter hEmeas)
      (hLbound.subset Set.inter_subset_left)
  have hintLEC_eta : IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val)
      (large ∩ Eᶜ) (η ω) :=
    integrableOn_jump_of_isPointMeasure hptω (hLargeMeas.inter hEcomp_meas)
      (hLbound.subset Set.inter_subset_left)
  have hSmallSplit_eta : ∫ p in (A ∪ B) ∩ small, p.2.val ∂(η ω) =
      (∫ p in A ∩ small, p.2.val ∂(η ω)) + ∫ p in B ∩ small, p.2.val ∂(η ω) := by
    rw [hSmallUnion]
    exact setIntegral_union hDisjSmall hB_small_meas hintA_eta hintB_eta
  have hSmallSplit_mu : ∫ p in (A ∪ B) ∩ small, p.2.val ∂μ =
      (∫ p in A ∩ small, p.2.val ∂μ) + ∫ p in B ∩ small, p.2.val ∂μ := by
    rw [hSmallUnion]
    exact setIntegral_union hDisjSmall hB_small_meas hintA_mu hintB_mu
  have hLargeSplit_eta : ∫ p in large, p.2.val ∂(η ω) =
      (∫ p in large ∩ E, p.2.val ∂(η ω)) + ∫ p in large ∩ Eᶜ, p.2.val ∂(η ω) := by
    have hdisj : Disjoint (large ∩ E) (large ∩ Eᶜ) := by
      rw [Set.disjoint_left]
      rintro p hp1 hp2
      exact hp2.2 hp1.2
    have h := setIntegral_union hdisj (hLargeMeas.inter hEcomp_meas) hintLE_eta hintLEC_eta
    rw [← hLargeSplit] at h
    exact h
  have hB_eta : ∫ p in B ∩ small, p.2.val ∂(η ω) =
      ∫ p in jumpsAbove (EuclideanSpace ℝ (Fin d)) r ∩ smallJumps (EuclideanSpace ℝ (Fin d)) t,
        p.2.val ∂η' := by
    rw [hSmallB]
    exact (setIntegral_restrict_measure hJumpSmallMeas (f := fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val)).symm
  have hB_mu : ∫ p in B ∩ small, p.2.val ∂μ =
      ∫ p in jumpsAbove (EuclideanSpace ℝ (Fin d)) r ∩ smallJumps (EuclideanSpace ℝ (Fin d)) t,
        p.2.val ∂μ' := by
    rw [hSmallB]
    exact (setIntegral_restrict_measure hJumpSmallMeas (f := fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val)).symm
  have hE_eta : ∫ p in large ∩ E, p.2.val ∂(η ω) =
      ∫ p in large, p.2.val ∂η' := by
    exact (setIntegral_restrict_measure hLargeMeas (f := fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val)).symm
  dsimp only [compensatedJumpSum]
  rw [hApprox, hSmallSplit_eta, hSmallSplit_mu, hLargeSplit_eta, hB_eta, hB_mu, hE_eta, hEc]
  abel

end FixedSiteIntegrals

end Kallenberg.Internal.LevyProcesses
