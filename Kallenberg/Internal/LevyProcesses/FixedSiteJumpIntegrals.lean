/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.CompensatedSmallJumps
public import Kallenberg.Internal.LevyProcesses.FixedTimeJumpSums
public import Kallenberg.Internal.LevyProcesses.PathsWithGivenJumps
public import Kallenberg.Internal.LevyProcesses.FixedSiteIntegrals

/-! # Existence of the integral for an extended Poisson process, and of processes with a given decomposition

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.IndependentIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

section Basic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- The site mean is zero away from the fixed sites. -/
private lemma siteMean_eq_zero_of_not_mem_fixedSites
    {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} {s : ℝ≥0} (hs : s ∉ μ.fixedSites) :
    μ.siteMean s = 0 := by
  have h0 : μ ({s} ×ˢ Set.univ) = 0 := by
    by_contra h
    exact hs (show 0 < μ ({s} ×ˢ Set.univ) from pos_iff_ne_zero.2 h)
  have hmarks : μ.marksOver {s} = 0 := by
    ext B hB
    rw [Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable μ hB]
    exact measure_mono_null (Set.prod_subset_prod_right (Set.subset_univ _)) h0
  simp [Measure.siteMean, hmarks]

/-- For an extended Poisson process, the norm of the site mean is at most one. -/
private lemma norm_siteMean_le_one {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsExtendedPoissonProcess η P) (s : ℝ≥0) :
    ‖(P.bind η).siteMean s‖ ≤ 1 := by
  let μ := P.bind η
  let κ := μ.marksOver {s}
  have hfibre : μ ({s} ×ˢ Set.univ) ≤ 1 :=
    (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_and_fibre_le_one_of_isExtendedPoissonProcess hη).2 s
  have hA : MeasurableSet {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1} := by
    exact measurableSet_le (measurable_norm.comp JumpVector.measurable_val) measurable_const
  have hκA : κ {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1} ≤ 1 := by
    calc κ {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1}
        ≤ κ Set.univ := measure_mono (Set.subset_univ _)
      _ = μ ({s} ×ˢ Set.univ) := by
          rw [Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable μ MeasurableSet.univ]
      _ ≤ 1 := hfibre
  have hκA_lt : κ {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1} < ∞ :=
    lt_of_le_of_lt hκA ENNReal.one_lt_top
  have hint : IntegrableOn (fun x : JumpVector (EuclideanSpace ℝ (Fin d)) ↦ x.val)
      {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1} κ := by
    refine integrableOn_of_norm_le_one hA hκA_lt ?_ ?_
    · exact (JumpVector.measurable_val (E := EuclideanSpace ℝ (Fin d))).aestronglyMeasurable
    · intro x hx
      exact hx
  have hbound : ‖μ.siteMean s‖ ≤ ∫ x in {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1},
      ‖x.val‖ ∂κ := by
    calc ‖μ.siteMean s‖
        = ‖∫ x in {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1}, x.val ∂κ‖ := rfl
      _ ≤ ∫ x in {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1}, ‖x.val‖ ∂κ :=
          norm_integral_le_integral_norm _
  have hintnorm : IntegrableOn (fun x : JumpVector (EuclideanSpace ℝ (Fin d)) ↦ ‖x.val‖)
      {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1} κ := hint.norm
  have hconst : IntegrableOn (fun _ : JumpVector (EuclideanSpace ℝ (Fin d)) ↦ (1 : ℝ))
      {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1} κ :=
    integrableOn_const hκA_lt.ne
  have hle : ∫ x in {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1}, ‖x.val‖ ∂κ ≤
      ∫ _ in {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1}, (1 : ℝ) ∂κ := by
    refine setIntegral_mono_on hintnorm hconst hA ?_
    intro x hx
    exact hx
  have hval : ∫ _ in {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1}, (1 : ℝ) ∂κ =
      (κ {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1}).toReal := by
    rw [setIntegral_const]
    simp [Measure.real]
  have htoReal : (κ {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1}).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top hκA
  calc ‖μ.siteMean s‖
      ≤ ∫ x in {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1}, ‖x.val‖ ∂κ := hbound
    _ ≤ ∫ _ in {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1}, (1 : ℝ) ∂κ := hle
    _ = (κ {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1}).toReal := hval
    _ ≤ 1 := htoReal

/-- For a boundedly finite intensity whose fibres have mass at most one, the site means above
a positive level are locally finite. -/
private lemma finite_setOf_siteMean_gt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {μ : Measure (ℝ≥0 × JumpVector E)} (hμbf : μ.IsBoundedlyFinite)
    (hfibre : ∀ s, μ ({s} ×ˢ Set.univ) ≤ 1) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    {s : ℝ≥0 | s ≤ t ∧ ε < ‖μ.siteMean s‖}.Finite := by
  classical
  let B : Set (JumpVector E) := {x | ε / 2 < ‖x.val‖ ∧ ‖x.val‖ ≤ 1}
  have hnorm : Measurable fun x : JumpVector E ↦ ‖x.val‖ :=
    measurable_norm.comp JumpVector.measurable_val
  have hBmeas : MeasurableSet B :=
    (measurableSet_lt measurable_const hnorm).inter (measurableSet_le hnorm measurable_const)
  have hBbdd : Bornology.IsBounded B := by
    rw [JumpVector_isBounded_iff]
    refine ⟨ε / 2, by positivity, ?_⟩
    intro x hx
    exact hx.1.le
  have hAbdd : Bornology.IsBounded (Set.Icc (0 : ℝ≥0) t ×ˢ B) :=
    (Metric.isBounded_Icc (0 : ℝ≥0) t).prod hBbdd
  have hAfin : μ (Set.Icc (0 : ℝ≥0) t ×ˢ B) < ∞ := hμbf.measure_lt_top_of_isBounded hAbdd
  let S : Set ℝ≥0 := {s : ℝ≥0 | s ≤ t ∧ ε < ‖μ.siteMean s‖}
  have hkey : ∀ s ∈ S, ENNReal.ofReal (ε / 2) ≤ μ ({s} ×ˢ B) := by
    intro s hs
    let κ := μ.marksOver {s}
    have hAm : MeasurableSet {x : JumpVector E | ‖x.val‖ ≤ 1} :=
      measurableSet_le hnorm measurable_const
    have hκfin : κ Set.univ ≤ 1 := by
      rw [Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable μ MeasurableSet.univ]
      simp [hfibre s]
    have hκA_lt : κ {x : JumpVector E | ‖x.val‖ ≤ 1} < ∞ :=
      lt_of_le_of_lt (le_trans (measure_mono (Set.subset_univ _)) hκfin) ENNReal.one_lt_top
    have hκA : κ {x : JumpVector E | ‖x.val‖ ≤ 1} ≤ 1 :=
      le_trans (measure_mono (Set.subset_univ _)) hκfin
    have hinorm : IntegrableOn (fun x : JumpVector E ↦ x.val)
        {x : JumpVector E | ‖x.val‖ ≤ 1} κ := by
      refine integrableOn_of_norm_le_one hAm hκA_lt ?_ ?_
      · exact (JumpVector.measurable_val (E := E)).aestronglyMeasurable
      · intro x hx; exact hx
    have hnormint : ‖μ.siteMean s‖ ≤
        ∫ x in {x : JumpVector E | ‖x.val‖ ≤ 1}, ‖x.val‖ ∂κ := by
      calc ‖μ.siteMean s‖
          = ‖∫ x in {x : JumpVector E | ‖x.val‖ ≤ 1}, x.val ∂κ‖ := rfl
        _ ≤ ∫ x in {x : JumpVector E | ‖x.val‖ ≤ 1}, ‖x.val‖ ∂κ :=
            norm_integral_le_integral_norm _
    let B1 : Set (JumpVector E) := {x | ‖x.val‖ ≤ ε / 2 ∧ ‖x.val‖ ≤ 1}
    let B2 : Set (JumpVector E) := {x | ε / 2 < ‖x.val‖ ∧ ‖x.val‖ ≤ 1}
    have hB1meas : MeasurableSet B1 :=
      (measurableSet_le hnorm measurable_const).inter hAm
    have hB2meas : MeasurableSet B2 := hBmeas
    have hAunion : {x : JumpVector E | ‖x.val‖ ≤ 1} = B1 ∪ B2 := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union, B1, B2]
      constructor
      · intro hx
        by_cases h : ‖x.val‖ ≤ ε / 2
        · exact Or.inl ⟨h, hx⟩
        · exact Or.inr ⟨lt_of_not_ge h, hx⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩)
        · exact h
        · exact h
    have hdisj : Disjoint B1 B2 := by
      rw [Set.disjoint_left]
      intro x h1 h2
      exact absurd h1.1 (not_le.2 h2.1)
    have hintB1 : IntegrableOn (fun x : JumpVector E ↦ ‖x.val‖) B1 κ := by
      refine integrableOn_of_norm_le_one hB1meas ?_ ?_ ?_
      · exact lt_of_le_of_lt (measure_mono (fun x hx => hx.2)) hκA_lt
      · exact ((measurable_norm.comp JumpVector.measurable_val).aestronglyMeasurable)
      · intro x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hx.2
    have hintB2 : IntegrableOn (fun x : JumpVector E ↦ ‖x.val‖) B2 κ := by
      refine integrableOn_of_norm_le_one hB2meas ?_ ?_ ?_
      · exact lt_of_le_of_lt (measure_mono (fun x hx => hx.2)) hκA_lt
      · exact ((measurable_norm.comp JumpVector.measurable_val).aestronglyMeasurable)
      · intro x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hx.2
    have hsplit : ∫ x in {x : JumpVector E | ‖x.val‖ ≤ 1}, ‖x.val‖ ∂κ =
        (∫ x in B1, ‖x.val‖ ∂κ) + ∫ x in B2, ‖x.val‖ ∂κ := by
      rw [hAunion, setIntegral_union hdisj hB2meas hintB1 hintB2]
    have hB1_ne : κ B1 < ∞ :=
      lt_of_le_of_lt (measure_mono (fun x hx => hx.2)) hκA_lt
    -- bound the integral over B1 by ε/2
    have hconstB1 : IntegrableOn (fun _ : JumpVector E ↦ (ε / 2 : ℝ)) B1 κ :=
      integrableOn_const hB1_ne.ne
    have hboundB1 : ∫ x in B1, ‖x.val‖ ∂κ ≤ ∫ _ in B1, (ε / 2 : ℝ) ∂κ := by
      refine setIntegral_mono_on hintB1 hconstB1 hB1meas ?_
      intro x hx
      exact hx.1
    have hvalB1 : ∫ _ in B1, (ε / 2 : ℝ) ∂κ = (κ B1).toReal * (ε / 2) := by
      rw [setIntegral_const]
      simp [Measure.real, smul_eq_mul]
    have hB1le : (κ B1).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top
        (le_trans (measure_mono (fun x hx => hx.2)) hκA)
    have hwidth_pos : (0 : ℝ) ≤ ε / 2 := by positivity
    have hintB1le : ∫ x in B1, ‖x.val‖ ∂κ ≤ ε / 2 := by
      calc ∫ x in B1, ‖x.val‖ ∂κ
          ≤ ∫ _ in B1, (ε / 2 : ℝ) ∂κ := hboundB1
        _ = (κ B1).toReal * (ε / 2) := hvalB1
        _ ≤ 1 * (ε / 2) := by nlinarith [hB1le, hwidth_pos]
        _ = ε / 2 := by ring
    -- bound the integral over B2 by κ B2
    have hB2_lt : κ B2 < ∞ :=
      lt_of_le_of_lt (measure_mono (fun x hx => hx.2)) hκA_lt
    have hconstB2 : IntegrableOn (fun _ : JumpVector E ↦ (1 : ℝ)) B2 κ :=
      integrableOn_const hB2_lt.ne
    have hboundB2 : ∫ x in B2, ‖x.val‖ ∂κ ≤ ∫ _ in B2, (1 : ℝ) ∂κ := by
      refine setIntegral_mono_on hintB2 hconstB2 hB2meas ?_
      intro x hx
      exact hx.2
    have hvalB2 : ∫ _ in B2, (1 : ℝ) ∂κ = (κ B2).toReal := by
      rw [setIntegral_const]
      simp [Measure.real]
    have hB2le : ∫ x in B2, ‖x.val‖ ∂κ ≤ (κ B2).toReal := by
      rw [← hvalB2]
      exact hboundB2
    have hεlt : ε < ε / 2 + (κ B2).toReal := by
      have h1 : ε < ‖μ.siteMean s‖ := hs.2
      have h2 := hnormint
      rw [hsplit] at h2
      linarith
    have htoReal_gt : ε / 2 < (κ B2).toReal := by linarith
    have hof : ENNReal.ofReal (ε / 2) ≤ κ B2 := by
      have h1 : ENNReal.ofReal (ε / 2) ≤ ENNReal.ofReal ((κ B2).toReal) :=
        ENNReal.ofReal_le_ofReal htoReal_gt.le
      rwa [ENNReal.ofReal_toReal hB2_lt.ne] at h1
    have hmarks : κ B2 = μ ({s} ×ˢ B) :=
      Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable μ hB2meas
    rwa [hmarks] at hof
  by_contra hSfin
  have hSinf : S.Infinite := hSfin
  have : Infinite S := hSinf.to_subtype
  let c : ℝ≥0∞ := ENNReal.ofReal (ε / 2)
  have hc : c ≠ 0 := by
    simp only [c, ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have htop : ∑' _ : S, c = ∞ := ENNReal.tsum_const_eq_top_of_ne_zero hc
  have hle : ∑' s : S, c ≤ ∑' s : S, μ ({s.1} ×ˢ B) := by
    refine ENNReal.tsum_le_tsum fun s => ?_
    exact hkey s.1 s.2
  have hsum_le : ∑' s : S, μ ({s.1} ×ˢ B) ≤ μ (Set.Icc (0 : ℝ≥0) t ×ˢ B) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun F => ?_
    have hdisj : (F : Set S).PairwiseDisjoint fun s : S => ({s.1} ×ˢ B : Set (ℝ≥0 × JumpVector E)) := by
      intro a _ b _ hab
      have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      change Disjoint ({a.1} ×ˢ B) ({b.1} ×ˢ B)
      rw [Set.disjoint_left]
      rintro z ⟨hz1, _⟩ ⟨hz2, _⟩
      exact hab' ((Set.mem_singleton_iff.mp hz1).symm.trans (Set.mem_singleton_iff.mp hz2))
    have hmeas : ∀ s ∈ F, MeasurableSet ({s.1} ×ˢ B : Set (ℝ≥0 × JumpVector E)) := by
      intro s _
      exact (measurableSet_singleton s.1).prod hBmeas
    rw [← measure_biUnion_finset hdisj hmeas]
    refine measure_mono ?_
    intro z hz
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Icc, Set.mem_singleton_iff] at hz ⊢
    obtain ⟨s, _, hzs, hzB⟩ := hz
    refine ⟨⟨?_, hzs ▸ s.2.1⟩, hzB⟩
    exact bot_le
  have hfin_ne : μ (Set.Icc (0 : ℝ≥0) t ×ˢ B) ≠ ∞ := hAfin.ne
  rw [htop] at hle
  exact hfin_ne (top_le_iff.mp (hle.trans hsum_le))

end Basic

section SiteMeanCadlag

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

private lemma exists_cadlag_with_siteMean_jumps
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsExtendedPoissonProcess η P) (hint : (P.bind η).IsJumpIntensity) :
    ∃ b : ℝ≥0 → EuclideanSpace ℝ (Fin d), IsCadlag b ∧ b 0 = 0 ∧
      ∀ s, 0 < s → pathJump b s = (P.bind η).siteMean s := by
  let μ := P.bind η
  have hbf : μ.IsBoundedlyFinite ∧ ∀ s, μ ({s} ×ˢ Set.univ) ≤ 1 :=
    Kallenberg.Internal.PointProcesses.isBoundedlyFinite_and_fibre_le_one_of_isExtendedPoissonProcess hη
  have hj0 : μ.siteMean 0 = 0 := by
    refine siteMean_eq_zero_of_not_mem_fixedSites ?_
    intro hmem
    have hpos : 0 < μ ({0} ×ˢ Set.univ) := hmem
    rw [hint.measure_zero] at hpos
    exact (lt_irrefl (0 : ℝ≥0∞)) hpos
  have hjnorm : ∀ s, ‖μ.siteMean s‖ ≤ 1 := norm_siteMean_le_one hη
  have hfin : ∀ t : ℝ≥0, ∀ ε : ℝ, 0 < ε →
      {s : ℝ≥0 | 0 < s ∧ s ≤ t ∧ ε < ‖μ.siteMean s‖}.Finite := by
    intro t ε hε
    have hfin' := finite_setOf_siteMean_gt (E := EuclideanSpace ℝ (Fin d)) hbf.1 hbf.2 t hε
    exact hfin'.subset (by intro s hs; exact ⟨hs.2.1, hs.2.2⟩)
  exact exists_isCadlag_pathJump_eq hj0 hjnorm hfin

end SiteMeanCadlag

section PathJumpIntegrals

/-- The finite subset of a set of times supported on `D`. -/
private noncomputable def fixedSiteFinset (D : Set ℝ≥0) (F : Finset ℝ≥0) : Finset D := by
  classical
  exact F.subtype (· ∈ D)

/-- Restricting finite sets of times to a fixed subset is cofinal for inclusion. -/
private lemma tendsto_fixedSiteFinset_atTop {D : Set ℝ≥0} :
    Tendsto (fixedSiteFinset D) atTop atTop := by
  classical
  unfold fixedSiteFinset
  refine tendsto_atTop.2 fun G => ?_
  filter_upwards [eventually_ge_atTop (G.image Subtype.val)] with F hF
  intro s hs
  exact Finset.mem_subtype.mpr (hF (Finset.mem_image.mpr ⟨s, hs, rfl⟩))

/-- The large marks at the sites in a finite set, up to a fixed time. -/
private noncomputable def fixedLargeSum {Ω : Type*} {d : ℕ} {D : Set ℝ≥0}
    (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (F : Finset D) (t : ℝ≥0)
    (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ t),
    if 1 < ‖siteMark (d := d) η (s : ℝ≥0) ω‖ then siteMark (d := d) η (s : ℝ≥0) ω else 0

/-- The large fixed-site jumps not yet included in a finite approximation. -/
private noncomputable def fixedLargeTail {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}
    (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
    (F : Finset (P.bind η).fixedSites) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) t ∩
      ((P.bind η).fixedSites ×ˢ Set.univ), p.2.val ∂(η ω)) - fixedLargeSum η F t ω

/-- The large fixed-site tail is measurable. -/
private lemma measurable_fixedLargeTail {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsExtendedPoissonProcess η P) (F : Finset (P.bind η).fixedSites) (t : ℝ≥0) :
    Measurable (fixedLargeTail (P := P) η F t) := by
  classical
  let D := (P.bind η).fixedSites
  have hD : MeasurableSet D :=
    (Kallenberg.Internal.PointProcesses.countable_fixedSites
      hη.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure).measurableSet
  have hA : MeasurableSet (largeJumps (EuclideanSpace ℝ (Fin d)) t ∩ (D ×ˢ Set.univ)) :=
    (measurableSet_largeJumps (EuclideanSpace ℝ (Fin d)) t).inter (hD.prod MeasurableSet.univ)
  have hval : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val :=
    JumpVector.measurable_val.comp measurable_snd
  have htotal : Measurable (fun ω => ∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) t ∩
      (D ×ˢ Set.univ), p.2.val ∂(η ω)) :=
    (Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure hval hA).comp
      hη.isMarkedPointProcess.measurable
  have hsum : Measurable (fixedLargeSum η F t) := by
    apply Finset.measurable_sum
    intro s _
    have hξ : Measurable (siteMark (d := d) η (s : ℝ≥0)) := measurable_siteMark hη _
    exact Measurable.ite (measurableSet_lt measurable_const hξ.norm) hξ measurable_const
  exact htotal.sub hsum

/-- The large fixed-site tail tends to zero in probability as the finite site set increases. -/
private lemma tendstoInMeasure_fixedLargeTail {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsExtendedPoissonProcess η P) (hint : (P.bind η).IsJumpIntensity) (t : ℝ≥0) :
    TendstoInMeasure P (fun F : Finset (P.bind η).fixedSites => fixedLargeTail (P := P) η F t) atTop 0 := by
  classical
  let D := (P.bind η).fixedSites
  have hDcount : D.Countable :=
    Kallenberg.Internal.PointProcesses.countable_fixedSites hη.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure
  have : Countable D := hDcount.to_subtype
  refine tendstoInMeasure_of_ae_tendsto (fun F => (measurable_fixedLargeTail hη F t).aemeasurable) ?_
  filter_upwards [ae_exists_finset_integral_largeJumps_fixedSites hη hint t] with ω hω
  obtain ⟨G, hGchar, hGint⟩ := hω
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop G] with F hFG
  have hsum : fixedLargeSum η F t ω = ∑ s ∈ G, siteMark (d := d) η (s : ℝ≥0) ω := by
    unfold fixedLargeSum
    have hGsub : G ⊆ F.filter (fun s : D => (s : ℝ≥0) ≤ t) := by
      intro s hs
      exact Finset.mem_filter.mpr ⟨hFG hs, ((hGchar s).2 hs).1⟩
    symm
    calc
      (∑ s ∈ G, siteMark (d := d) η (s : ℝ≥0) ω) =
          ∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ t),
            if s ∈ G then siteMark (d := d) η (s : ℝ≥0) ω else 0 := by
        have h := Finset.sum_subset
          (f := fun s : D => if s ∈ G then siteMark (d := d) η (s : ℝ≥0) ω else 0)
          hGsub (fun s _ hsG => by simp [hsG])
        simpa using h
      _ = ∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ t),
            if 1 < ‖siteMark (d := d) η (s : ℝ≥0) ω‖ then
              siteMark (d := d) η (s : ℝ≥0) ω else 0 := by
        apply Finset.sum_congr rfl
        intro s hsF
        have hst : (s : ℝ≥0) ≤ t := (Finset.mem_filter.mp hsF).2
        by_cases hsG : s ∈ G
        · have hlarge := ((hGchar s).2 hsG).2
          simp [hsG, hlarge]
        · have hnot : ¬ 1 < ‖siteMark (d := d) η (s : ℝ≥0) ω‖ := by
            intro hlarge
            exact hsG ((hGchar s).1 ⟨hst, hlarge⟩)
          simp [hsG, hnot]
  simp [fixedLargeTail, hGint, hsum]

/-- The elementary fixed-site and off-site sums differ from the fixed-site series by the large-jump
tail. -/
private lemma compensatedJumpSum_approximatingJumps_eq_add_tail {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsExtendedPoissonProcess η P) (hint : (P.bind η).IsJumpIntensity)
    {ω : Ω} (hptω : (η ω).IsPointMeasure) (hleω : ∀ s : ℝ≥0, η ω ({s} ×ˢ Set.univ) ≤ 1)
    (F : Finset (P.bind η).fixedSites) {r : ℝ} (hr : 0 < r) (t : ℝ≥0)
    (hsmall : (∫ p in fixedSiteSet (d := d) (P.bind η).fixedSites F ∩
        smallJumps (EuclideanSpace ℝ (Fin d)) t, p.2.val ∂(η ω)) =
      ∑ s ∈ F.filter (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t),
        if ‖siteMark (d := d) η (s : ℝ≥0) ω‖ ≤ 1 then siteMark (d := d) η (s : ℝ≥0) ω else 0) :
    compensatedJumpSum (η ω) (P.bind η)
        (approximatingJumps (EuclideanSpace ℝ (Fin d)) (P.bind η).fixedSites
          (F.image Subtype.val) r) t =
      compensatedJumpSum ((η ω).restrict ((P.bind η).fixedSitesᶜ ×ˢ Set.univ))
        ((P.bind η).restrict ((P.bind η).fixedSitesᶜ ×ˢ Set.univ))
        (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t +
      ((∑ s ∈ F.filter (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t),
        (siteMark (d := d) η (s : ℝ≥0) ω - (P.bind η).siteMean (s : ℝ≥0))) +
        fixedLargeTail (P := P) η F t ω) := by
  classical
  rw [compensatedJumpSum_approximatingJumps_eq hη hptω hleω F hr t, hsmall,
    setIntegral_bind_fixedSiteSet_inter_smallJumps hη hint t F]
  let F0 := F.filter (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t)
  let ξ : (P.bind η).fixedSites → EuclideanSpace ℝ (Fin d) := fun s => siteMark (d := d) η (s : ℝ≥0) ω
  let m : (P.bind η).fixedSites → EuclideanSpace ℝ (Fin d) := fun s => (P.bind η).siteMean (s : ℝ≥0)
  let S := ∑ s ∈ F0, if ‖ξ s‖ ≤ 1 then ξ s else 0
  let L := ∑ s ∈ F0, if 1 < ‖ξ s‖ then ξ s else 0
  have hSL : S + L = ∑ s ∈ F0, ξ s := by
    dsimp [S, L]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    by_cases hs : ‖ξ s‖ ≤ 1
    · simp [hs, not_lt_of_ge hs]
    · simp [hs, lt_of_not_ge hs]
  have hsub : (∑ s ∈ F0, ξ s) - ∑ s ∈ F0, m s = ∑ s ∈ F0, (ξ s - m s) :=
    (Finset.sum_sub_distrib (s := F0) (f := ξ) (g := m)).symm
  change _ = _ + ((∑ s ∈ F0, (ξ s - m s)) + (_ - L))
  change _ = _ at hSL
  rw [← hsub, ← hSL]
  abel

/-- Restricting the finite set in `approximatingJumps` to the fixed sites does not change the set.
-/
private lemma approximatingJumps_fixedSiteFinset {d : ℕ} (D : Set ℝ≥0) (F : Finset ℝ≥0) (r : ℝ) :
    approximatingJumps (EuclideanSpace ℝ (Fin d)) D ((fixedSiteFinset D F).image Subtype.val) r =
      approximatingJumps (EuclideanSpace ℝ (Fin d)) D F r := by
  classical
  ext p
  simp [approximatingJumps, fixedSiteFinset] ; tauto

/-- The off-site restriction has zero fibre at a fixed site. -/
private lemma marksOver_restrict_compl_prod_of_mem {E : Type*} [Zero E] [MeasurableSpace E]
    {ρ : Measure (ℝ≥0 × JumpVector E)} {D : Set ℝ≥0} {s : ℝ≥0} (hs : s ∈ D) :
    (ρ.restrict (Dᶜ ×ˢ Set.univ)).marksOver {s} = 0 := by
  ext C hC
  rw [Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable _ hC,
    Measure.restrict_apply ((measurableSet_singleton s).prod hC)]
  have hset : ({s} ×ˢ C) ∩ (Dᶜ ×ˢ (Set.univ : Set (JumpVector E))) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.2
    rintro p ⟨⟨hp1, _⟩, hpD, _⟩
    exact hpD (hp1.symm ▸ hs)
  rw [hset, measure_empty]
  rfl

/-- Away from fixed sites, restriction off the fixed sites does not change a fibre. -/
private lemma marksOver_restrict_compl_prod_of_not_mem {E : Type*} [Zero E] [MeasurableSpace E]
    {ρ : Measure (ℝ≥0 × JumpVector E)} {D : Set ℝ≥0} {s : ℝ≥0} (hs : s ∉ D) :
    (ρ.restrict (Dᶜ ×ˢ Set.univ)).marksOver {s} = ρ.marksOver {s} := by
  ext C hC
  rw [Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable _ hC,
    Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable _ hC,
    Measure.restrict_apply ((measurableSet_singleton s).prod hC)]
  congr 1
  apply Set.Subset.antisymm Set.inter_subset_left
  intro p hp
  have hp1 : p.1 = s := hp.1
  exact ⟨hp, hp1.symm ▸ hs, trivial⟩

/-- Step for [kallenberg2021], Theorem 16.3: every extended Poisson process whose intensity is a
jump intensity has a measurable compensated jump integral, right-continuous with left limits, whose
jump at each `s > 0` is the mark at `s` minus the truncated mean of this mark. -/
private lemma exists_isCompensatedJumpIntegral_with_jumps {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsExtendedPoissonProcess η P) (hint : (P.bind η).IsJumpIntensity) :
    ∃ Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), (∀ t, Measurable (Z t)) ∧
      (∀ ω, IsCadlag fun t => Z t ω) ∧ IsCompensatedJumpIntegral Z η P ∧
      ∀ᵐ ω ∂P, ∀ s, 0 < s → pathJump (fun t => Z t ω) s =
        siteMark (d := d) η s ω - (P.bind η).siteMean s := by
  classical
  let μ := P.bind η
  let D := μ.fixedSites
  let A : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := Dᶜ ×ˢ Set.univ
  let η' : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := fun ω => (η ω).restrict A
  let μ' : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := μ.restrict A
  have hDcount : D.Countable := by
    exact Kallenberg.Internal.PointProcesses.countable_fixedSites
      hη.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure
  have hD0 : (0 : ℝ≥0) ∉ D := by
    intro hmem
    have hpos : 0 < μ ({0} ×ˢ Set.univ) := hmem
    have hzero : μ ({0} ×ˢ Set.univ) = 0 := by simpa [μ] using hint.measure_zero
    rw [hzero] at hpos
    exact (lt_irrefl 0) hpos
  have hμbf : μ.IsBoundedlyFinite := by
    exact (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_and_fibre_le_one_of_isExtendedPoissonProcess hη).1
  have : μ.IsBoundedlyFinite := hμbf
  have : μ'.IsBoundedlyFinite := inferInstance
  have hη' : IsPoissonProcess η' μ' P := by
    simpa [η', μ', A, D, μ] using hη.isPoissonProcess_compl
  have h2 : ∀ t : ℝ≥0, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ' < ∞ := by
    intro t
    change ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂(μ.restrict A) < ∞
    rw [Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ)]
    have hset : (Set.Ioc 0 t ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) ∩ A =
        (Set.Ioc 0 t \ D) ×ˢ Set.univ := by
      ext p
      simp [A, and_assoc]
    rw [hset]
    simpa [D, μ] using hint.lintegral_lt_top t
  obtain ⟨Y, hYm, hYc, hYunif⟩ := exists_isCadlag_tendsto_iSup_compensatedJumpSum hη'
    (inferInstance : μ'.IsBoundedlyFinite) h2
  obtain ⟨Z', hZ'm, hZ'c, hZ'Y⟩ := exists_measurable_eq_of_aemeasurable_isCadlag hYm hYc
  have hZ'unif : ∀ᵐ ω ∂P, ∀ t, Tendsto (fun r : ℝ =>
      ⨆ s ≤ t, ‖compensatedJumpSum (η' ω) μ' (jumpsAbove _ r) s - Z' s ω‖ₑ)
      (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [hYunif, hZ'Y] with ω hω hZY t
    refine (hω t).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _
    exact iSup_congr fun s => iSup_congr fun hs => by rw [hZY s]
  obtain ⟨Z'', hZ''m, hZ''c, hZ''unif, hZ''jump, hZ''prob⟩ :=
    exists_uniform_limit_fixedJumps (P := P) hDcount hD0
      (ξ := fun s : D => siteMark (d := d) η (s : ℝ≥0))
      (fun s => measurable_siteMark hη (s : ℝ≥0))
      (by simpa [D, μ] using iIndepFun_siteMark hη)
      (by simpa [D, μ] using tsum_siteSpread_lt_top hη hint)
  let Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω => Z' t ω + Z'' t ω
  have hZm : ∀ t, Measurable (Z t) := fun t => (hZ'm t).add (hZ''m t)
  have hZc : ∀ ω, IsCadlag fun t => Z t ω := fun ω => (hZ'c ω).add (hZ''c ω)
  have hZint : IsCompensatedJumpIntegral Z η P := by
    refine ⟨.of_forall hZc, fun t => ?_⟩
    have hOff0 : TendstoInMeasure P (fun r ω =>
        compensatedJumpSum (η' ω) μ' (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t)
        (𝓝[>] 0) (Z' t) := by
      refine tendstoInMeasure_of_ae_tendsto
        (fun r => ((measurable_compensatedJumpSum _
          (measurableSet_jumpsAbove _ r) t).comp hη'.measurable).aemeasurable) ?_
      filter_upwards [hZ'unif] with ω hω
      have hbound := hω t
      have hzero : Tendsto (fun r : ℝ =>
          ‖compensatedJumpSum (η' ω) μ' (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) t - Z' t ω‖ₑ)
          (𝓝[>] 0) (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
          (.of_forall fun _ => bot_le) (.of_forall fun r => ?_)
        exact le_iSup₂ (f := fun s (_ : s ≤ t) =>
          ‖compensatedJumpSum (η' ω) μ' (jumpsAbove (EuclideanSpace ℝ (Fin d)) r) s - Z' s ω‖ₑ) t le_rfl
      rw [tendsto_iff_edist_tendsto_0]
      simpa [edist_eq_enorm_sub] using hzero
    have hOff : TendstoInMeasure P (fun (q : Finset ℝ≥0 × ℝ) ω =>
        compensatedJumpSum (η' ω) μ' (jumpsAbove (EuclideanSpace ℝ (Fin d)) q.2) t)
        (atTop ×ˢ 𝓝[>] 0) (Z' t) := by
      simpa [Function.comp_def] using hOff0.comp tendsto_snd
    have hFix0 : TendstoInMeasure P (fun (F : Finset D) ω =>
        ∑ s ∈ F.filter (fun s : D => (s : ℝ≥0) ≤ t),
          (siteMark (d := d) η (s : ℝ≥0) ω - μ.siteMean (s : ℝ≥0))) atTop (Z'' t) := by
      refine TendstoInMeasure.congr (fun F => .of_forall fun ω => ?_) EventuallyEq.rfl (hZ''prob t)
      apply Finset.sum_congr rfl
      intro s _
      rw [show μ.siteMean (s : ℝ≥0) = Kallenberg.truncMeanOf (siteMark (d := d) η (s : ℝ≥0)) P 1 by
        simpa [μ] using siteMean_eq_truncMeanOf hη (s : ℝ≥0)]
    have hmap : Tendsto (fun q : Finset ℝ≥0 × ℝ => fixedSiteFinset D q.1)
        (atTop ×ˢ 𝓝[>] 0) atTop := tendsto_fixedSiteFinset_atTop.comp tendsto_fst
    have hFix : TendstoInMeasure P (fun (q : Finset ℝ≥0 × ℝ) ω =>
        ∑ s ∈ (fixedSiteFinset D q.1).filter (fun s : D => (s : ℝ≥0) ≤ t),
          (siteMark (d := d) η (s : ℝ≥0) ω - μ.siteMean (s : ℝ≥0)))
        (atTop ×ˢ 𝓝[>] 0) (Z'' t) := by
      simpa [Function.comp_def] using hFix0.comp hmap
    have hTail : TendstoInMeasure P (fun (q : Finset ℝ≥0 × ℝ) =>
        fixedLargeTail (P := P) η (fixedSiteFinset D q.1) t) (atTop ×ˢ 𝓝[>] 0) 0 := by
      have h := (tendstoInMeasure_fixedLargeTail hη hint t).comp hmap
      simpa [Function.comp_def, D, μ] using h
    have hconv := tendstoInMeasure_add hOff (tendstoInMeasure_add hFix hTail)
    refine TendstoInMeasure.congr' ?_ (by filter_upwards with ω; simp [Z]) hconv
    filter_upwards [tendsto_snd.eventually self_mem_nhdsWithin] with q hq
    filter_upwards [hη.isMarkedPointProcess.ae_isPointMeasure, hη.isMarkedPointProcess.ae_le_one,
      ae_setIntegral_fixedSiteSet_inter_smallJumps hη hint t] with ω hptω hleω hsmallω
    rw [← approximatingJumps_fixedSiteFinset (d := d) D q.1 q.2]
    have hdecomp := compensatedJumpSum_approximatingJumps_eq_add_tail hη hint hptω hleω
      (fixedSiteFinset D q.1) hq t (hsmallω (fixedSiteFinset D q.1))
    simpa [η', μ', A, D, μ] using hdecomp.symm
  have hAmeas : MeasurableSet A := hDcount.measurableSet.compl.prod MeasurableSet.univ
  have hμ'atom : ∀ s : ℝ≥0, μ' ({s} ×ˢ Set.univ) = 0 := by
    intro s
    by_cases hsD : s ∈ D
    · change (μ.restrict A) ({s} ×ˢ Set.univ) = 0
      rw [Measure.restrict_apply ((measurableSet_singleton s).prod MeasurableSet.univ)]
      have hset : ({s} ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) ∩ A = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.2
        rintro p ⟨hp1, hpD, _⟩
        have hps : p.1 = s := hp1.1
        exact hpD (hps.symm ▸ hsD)
      rw [hset, measure_empty]
    · have hzero : μ ({s} ×ˢ Set.univ) = 0 := by
        by_contra hne
        exact hsD (show 0 < μ ({s} ×ˢ Set.univ) from pos_iff_ne_zero.2 hne)
      change (μ.restrict A) ({s} ×ˢ Set.univ) = 0
      rw [Measure.restrict_apply ((measurableSet_singleton s).prod MeasurableSet.univ)]
      exact measure_mono_null Set.inter_subset_left hzero
  have hOffJump : ∀ᵐ ω ∂P, ∀ s, 0 < s → pathJump (fun t => Z' t ω) s =
      if s ∈ D then 0 else siteMark (d := d) η s ω := by
    let rho : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hrho0 : ∀ n, 0 < rho n := fun n => by positivity
    have hrho1 : ∀ n, rho n ≤ 1 := fun n => by
      have h : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        have := Nat.cast_nonneg (α := ℝ) n
        linarith
      simpa [rho] using one_div_le_one_div_of_le zero_lt_one h
    have hrho_tend : Tendsto rho atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hrho0⟩
      simpa [rho] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    filter_upwards [hZ'unif, ae_marksOver_eq_zero_or_dirac hη,
      hη.isMarkedPointProcess.ae_isPointMeasure] with ω hunif hgood hptω s hs
    let f : ℕ → ℝ≥0 → EuclideanSpace ℝ (Fin d) := fun n t =>
      compensatedJumpSum (η' ω) μ' (jumpsAbove (EuclideanSpace ℝ (Fin d)) (rho n)) t
    have hpt' : (η' ω).IsPointMeasure := isPointMeasure_restrict hptω hAmeas
    have hf_cad : ∀ n, IsCadlag (f n) := fun n =>
      isCadlag_compensatedJumpSum_jumpsAbove hpt' (inferInstance : μ'.IsBoundedlyFinite) (hrho0 n) (hrho1 n)
    have h_unif : Tendsto (fun n => ⨆ u ≤ s, ‖f n u - Z' u ω‖ₑ) atTop (𝓝 0) :=
      (hunif s).comp hrho_tend
    have hpath_tend := tendsto_pathJump_of_tendsto_iSup hf_cad (hZ'c ω) h_unif
    have hpathn : ∀ n, pathJump (f n) s = if s ∈ D then 0 else
        if siteMark (d := d) η s ω ∈ {x : EuclideanSpace ℝ (Fin d) | rho n < ‖x‖} then
          siteMark (d := d) η s ω else 0 := by
      intro n
      rw [pathJump_compensatedJumpSum_jumpsAbove hpt' (inferInstance : μ'.IsBoundedlyFinite)
        (hrho0 n) (hrho1 n) (hμ'atom s) hs]
      let C : Set (EuclideanSpace ℝ (Fin d)) := {x | rho n < ‖x‖}
      have hC : MeasurableSet (JumpVector.val ⁻¹' C) := measurableSet_preimage JumpVector.measurable_val
        (isOpen_lt continuous_const continuous_norm).measurableSet
      have hset : jumpsAbove (EuclideanSpace ℝ (Fin d)) (rho n) ∩ {p | p.1 = s} =
          {s} ×ˢ (JumpVector.val ⁻¹' C) := by
        ext p
        simp [jumpsAbove, C, and_comm]
      change (∫ p in jumpsAbove (EuclideanSpace ℝ (Fin d)) (rho n) ∩ {p | p.1 = s},
        p.2.val ∂((η ω).restrict A)) = _
      rw [hset, setIntegral_prod_singleton_eq_marksOver hC JumpVector.measurable_val.stronglyMeasurable]
      by_cases hsD : s ∈ D
      · change (∫ x in JumpVector.val ⁻¹' C, x.val ∂((η ω).restrict (Dᶜ ×ˢ Set.univ)).marksOver {s}) = _
        rw [marksOver_restrict_compl_prod_of_mem hsD]
        simp [hsD]
      · change (∫ x in JumpVector.val ⁻¹' C, x.val ∂((η ω).restrict (Dᶜ ×ˢ Set.univ)).marksOver {s}) = _
        rw [marksOver_restrict_compl_prod_of_not_mem hsD, integral_marksOver_val_eq (hgood s)]
        simp [hsD, C]
    have hlim : Tendsto (fun n => pathJump (f n) s) atTop
        (𝓝 (if s ∈ D then 0 else siteMark (d := d) η s ω)) := by
      by_cases hsD : s ∈ D
      · have hzero : ∀ n, pathJump (f n) s = 0 := by
          intro n
          rw [hpathn]
          simp [hsD]
        simp only [hsD, ite_true]
        exact tendsto_nhds_of_eventually_eq (.of_forall hzero)
      · simp only [hsD, ite_false]
        by_cases hξ : siteMark (d := d) η s ω = 0
        · rw [hξ]
          have hzero : ∀ n, pathJump (f n) s = 0 := by
            intro n
            rw [hpathn]
            simp [hsD, hξ]
          exact tendsto_nhds_of_eventually_eq (.of_forall hzero)
        · have hev : ∀ᶠ n in atTop, rho n < ‖siteMark (d := d) η s ω‖ :=
            hrho_tend.eventually (nhdsWithin_le_nhds
              (Iio_mem_nhds (norm_pos_iff.mpr hξ)))
          have hev' : ∀ᶠ n in atTop, pathJump (f n) s = siteMark (d := d) η s ω := by
            filter_upwards [hev] with n hn
            rw [hpathn]
            simp [hsD, hn]
          exact tendsto_nhds_of_eventually_eq hev'
    exact tendsto_nhds_unique hpath_tend hlim
  have hZjump : ∀ᵐ ω ∂P, ∀ s, 0 < s → pathJump (fun t => Z t ω) s =
      siteMark (d := d) η s ω - μ.siteMean s := by
    filter_upwards [hOffJump, hZ''jump] with ω hoff hfix s hs
    change pathJump (fun t => Z' t ω + Z'' t ω) s = _
    rw [pathJump_add_of_isCadlag (hZ'c ω) (hZ''c ω), hoff s hs]
    by_cases hsD : s ∈ D
    · rw [hfix.1 ⟨s, hsD⟩, ite_eq_left hsD, zero_add]
      rw [show μ.siteMean s = Kallenberg.truncMeanOf (siteMark (d := d) η s) P 1 by
        simpa [μ] using siteMean_eq_truncMeanOf hη s]
    · rw [hfix.2 s hsD, ite_eq_right hsD, add_zero, siteMean_eq_zero_of_not_mem_fixedSites hsD, sub_zero]
  exact ⟨Z, hZm, hZc, hZint, hZjump⟩

/-- The site mark vanishes when the whole time fibre is null. -/
private lemma siteMark_eq_zero_of_fibre_eq_zero {Ω : Type*} {d : ℕ}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} {s : ℝ≥0} {ω : Ω}
    (hzero : η ω ({s} ×ˢ Set.univ) = 0) : siteMark (d := d) η s ω = 0 := by
  have hmarks : (η ω).marksOver {s} = 0 := by
    ext C hC
    rw [Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable _ hC]
    exact measure_mono_null (Set.prod_subset_prod_right (Set.subset_univ _)) hzero
  exact siteMark_eq_zero_of_marksOver_eq_zero hmarks

/-- A nonzero singleton in a zero-or-Dirac fibre determines the site mark. -/
private lemma siteMark_eq_val_of_singleton_ne_zero {Ω : Type*} {d : ℕ}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} {s : ℝ≥0} {ω : Ω}
    (hgood : (η ω).marksOver {s} = 0 ∨
      ∃ v : JumpVector (EuclideanSpace ℝ (Fin d)), (η ω).marksOver {s} = Measure.dirac v)
    {v : JumpVector (EuclideanSpace ℝ (Fin d))} (hv : η ω {(s, v)} ≠ 0) :
    siteMark (d := d) η s ω = v.val := by
  have hκv : (η ω).marksOver {s} {v} ≠ 0 := by
    rw [Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable _ (measurableSet_singleton v)]
    simpa using hv
  rcases hgood with h0 | ⟨w, hw⟩
  · simp [h0] at hκv
  · have hdirac : (Measure.dirac w) {v} ≠ 0 := by simpa [hw] using hκv
    have hmem : w ∈ ({v} : Set (JumpVector (EuclideanSpace ℝ (Fin d)))) := by
      by_contra hnot
      have hzero : (Measure.dirac w) {v} = 0 := by
        simp [Set.indicator, hnot]
      exact hdirac hzero
    have hvw : v = w := (Set.mem_singleton_iff.mp hmem).symm
    subst w
    exact siteMark_eq_val_of_marksOver_eq_dirac hw

/-- [kallenberg2021], Theorem 16.3: every extended Poisson process whose intensity is a jump
intensity has a measurable càdlàg compensated jump integral. -/
theorem exists_isCompensatedJumpIntegral {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsExtendedPoissonProcess η P) (hint : (P.bind η).IsJumpIntensity) :
    ∃ Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), (∀ t, Measurable (Z t)) ∧
      (∀ ω, IsCadlag fun t => Z t ω) ∧ IsCompensatedJumpIntegral Z η P := by
  obtain ⟨Z, hZm, hZc, hZint, _⟩ := exists_isCompensatedJumpIntegral_with_jumps hη hint
  exact ⟨Z, hZm, hZc, hZint⟩

/-- [kallenberg2021], Theorem 16.3 (i), any choice may occur: let `G` be a continuous, centered
Gaussian process with independent increments, `G_0 = 0`, and let `η` be an extended Poisson process
on `(0, ∞) × (ℝᵈ \ {0})`, independent of `G`, whose intensity satisfies (3). There are functions
`b`, right-continuous with left limits, with `b_0 = 0` and with the jumps `E (ξ_s ; |ξ_s| ≤ 1)`. For
each of them there is a process with the decomposition given by `b`, `G` and `η`. -/
theorem exists_isAdditiveDecomposition_of_indepFun {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
    {G : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hG : IsContinuousGaussianAdditive G P) (hη : IsExtendedPoissonProcess η P)
    (hint : (P.bind η).IsJumpIntensity) (hindep : IndepFun (fun ω t => G t ω) η P) :
    (∃ b : ℝ≥0 → EuclideanSpace ℝ (Fin d), IsCadlag b ∧ b 0 = 0 ∧
      ∀ s, 0 < s → pathJump b s = (P.bind η).siteMean s) ∧
      ∀ b : ℝ≥0 → EuclideanSpace ℝ (Fin d), IsCadlag b → b 0 = 0 →
        (∀ s, 0 < s → pathJump b s = (P.bind η).siteMean s) →
          ∃ X Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), IsAdditiveDecomposition X b G Z η P := by
  refine ⟨exists_cadlag_with_siteMean_jumps hη hint, ?_⟩
  intro b hb hb0 hbj
  obtain ⟨Z, hZm, hZc, hZint, hZjump⟩ := exists_isCompensatedJumpIntegral_with_jumps hη hint
  let X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) := fun t ω => b t + G t ω + Z t ω
  refine ⟨X, Z, ?_⟩
  have hηmeas : Measurable η := hη.isMarkedPointProcess.measurable
  have h0meas : MeasurableSet ({(0 : ℝ≥0)} ×ˢ
    (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) :=
    (measurableSet_singleton 0).prod MeasurableSet.univ
  have h0 : ∀ᵐ ω ∂P, η ω ({0} ×ˢ Set.univ) = 0 :=
    ae_measure_eq_zero_of_bind_eq_zero hηmeas h0meas hint.measure_zero
  refine ⟨hb, hb0, hG, hη, hint, hindep, hZint, .of_forall fun _ _ => rfl, ?_⟩
  filter_upwards [hG.continuous, hZjump, h0, hη.isMarkedPointProcess.ae_isPointMeasure,
    hη.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure.ae_isBoundedlyFinite,
    hη.isMarkedPointProcess.ae_le_one, ae_marksOver_eq_zero_or_dirac hη] with
    ω hGcont hZj h0ω hptω hbfω hleω hgoodω
  have hXcad : IsCadlag fun t => X t ω := (hb.add hGcont.isCadlag).add (hZc ω)
  have hpathX : ∀ s, pathJump (fun t => X t ω) s = pathJump b s + pathJump (fun t => Z t ω) s := by
    intro s
    change pathJump (fun t => (b t + G t ω) + Z t ω) s = _
    calc
      pathJump (fun t => (b t + G t ω) + Z t ω) s =
          pathJump (fun t => b t + G t ω) s + pathJump (fun t => Z t ω) s :=
        pathJump_add_of_isCadlag (hb.add hGcont.isCadlag) (hZc ω) s
      _ = pathJump b s + pathJump (fun t => Z t ω) s := by
        rw [pathJump_add_of_isCadlag hb hGcont.isCadlag, pathJump_eq_zero_of_continuous hGcont,
          add_zero]
  have hpathXpos : ∀ s, 0 < s → pathJump (fun t => X t ω) s = siteMark (d := d) η s ω := by
    intro s hs
    rw [hpathX, hbj s hs, hZj s hs]
    abel
  exact eq_jumpPointMeasure_of_forall_pathJump hptω hbfω h0ω hleω hXcad
    (fun s hs v hv => by rw [hpathXpos s hs, siteMark_eq_val_of_singleton_ne_zero (hgoodω s) hv])
    (fun s _ hzero => by rw [hpathXpos s ‹0 < s›, siteMark_eq_zero_of_fibre_eq_zero hzero])

end PathJumpIntegrals

end Kallenberg.Internal.LevyProcesses
