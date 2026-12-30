/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.FixedSiteJumpIntegrals
public import Kallenberg.Internal.PointProcesses.IndependentMarkedIncrements
public import Kallenberg.PointProcesses.IndependentIncrements
public import Kallenberg.Internal.RandomWalk.Walks
public import Kallenberg.Internal.LevyProcesses.CadlagPaths
public import Kallenberg.Internal.LevyProcesses.JumpIntegrals
public import Kallenberg.Internal.LevyProcesses.JumpSets
public import Mathlib.Order.SuccPred.IntervalSucc
public import Kallenberg.Internal.LevyProcesses.ConvergenceInMeasure

/-! # A process with a decomposition has independent increments; the jumps of the drift

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.IndependentIncrements`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-! ### Measurability of elementary jump sums -/

/-! ### The approximation sequence for fixed sites -/

/-- The fixed sites of an extended Poisson process admit an enumeration. -/
private lemma exists_range_fixedSites {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsExtendedPoissonProcess η P) :
    ∃ e : ℕ → ℝ≥0, (P.bind η).fixedSites ⊆ Set.range e := by
  have hc : (P.bind η).fixedSites.Countable :=
    Kallenberg.Internal.PointProcesses.countable_fixedSites
      hη.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure
  exact (Set.countable_iff_exists_subset_range).1 hc

/-- The finite set of fixed sites used at stage `n`. -/
private noncomputable def approxSites (e : ℕ → ℝ≥0) (n : ℕ) : Finset ℝ≥0 := (Finset.range n).image e

/-- A finite set of real numbers is eventually contained in the enumeration set at its fixed sites.
-/
private lemma eventually_subset_approxSites {e : ℕ → ℝ≥0}
    {D : Set ℝ≥0} (he : D ⊆ Set.range e) (F0 : Finset ℝ≥0) :
    ∀ᶠ n in atTop, ∀ s ∈ F0, s ∈ D → s ∈ approxSites e n := by
  classical
  let S : Finset ℝ≥0 := F0.filter (fun s => s ∈ D)
  have hS : ∀ s ∈ S, ∃ k : ℕ, e k = s := by
    intro s hs
    exact he (Finset.mem_filter.1 hs).2
  choose k hk using hS
  let k' : {s // s ∈ S} → ℕ := fun s => k s.1 s.2
  let N : ℕ := (Finset.univ.sup k') + 1
  refine Filter.eventually_atTop.2 ⟨N, fun n hn s hsF hsD => ?_⟩
  have hsS : s ∈ S := Finset.mem_filter.2 ⟨hsF, hsD⟩
  let sS : {s // s ∈ S} := ⟨s, hsS⟩
  refine Finset.mem_image.2 ⟨k' sS, Finset.mem_range.2 ?_, hk s hsS⟩
  have hle : k' sS ≤ Finset.univ.sup k' :=
    Finset.le_sup (f := k') (Finset.mem_univ sS)
  omega

omit [IsProbabilityMeasure P] in
/-- Convergence in measure along the two-parameter approximation implies convergence along the
enumeration sequence of fixed sites. -/
private lemma tendstoInMeasure_approxSeq
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {e : ℕ → ℝ≥0}
    (he : (P.bind η).fixedSites ⊆ Set.range e) {t : ℝ≥0} {L : Ω → EuclideanSpace ℝ (Fin d)}
    (hT : TendstoInMeasure P
      (fun q : Finset ℝ≥0 × ℝ => fun ω =>
        compensatedJumpSum (η ω) (P.bind η)
          (approximatingJumps (EuclideanSpace ℝ (Fin d)) (P.bind η).fixedSites q.1 q.2) t)
      (atTop ×ˢ 𝓝[>] (0 : ℝ)) L) :
    TendstoInMeasure P
      (fun n => fun ω =>
        compensatedJumpSum (η ω) (P.bind η)
          (approximatingJumps (EuclideanSpace ℝ (Fin d)) (P.bind η).fixedSites
            (approxSites e n) (approxRadius n)) t)
      atTop L := by
  rw [tendstoInMeasure_iff_enorm] at hT ⊢
  intro ε hε hεtop
  have hTε := hT ε hε hεtop
  rw [ENNReal.tendsto_nhds_zero] at hTε ⊢
  intro δ hδ
  obtain ⟨s1, hs1, s2, hs2, hsub⟩ := Filter.eventually_prod_iff.1 (hTε δ hδ)
  obtain ⟨F0, hF0⟩ := Filter.mem_atTop_sets.1 hs1
  obtain ⟨r0, hr0, hr0sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hs2
  filter_upwards [eventually_subset_approxSites he F0,
    (tendsto_approxRadius.eventually (Iio_mem_nhds hr0)),
    Filter.eventually_ge_atTop 0] with n hnsub hnrad _
  have hrad : approxRadius n ∈ Set.Ioo (0 : ℝ) r0 :=
    ⟨approxRadius_pos n, hnrad⟩
  have hmeas : P {x | ε ≤
      ‖compensatedJumpSum (η x) (P.bind η)
          (approximatingJumps (EuclideanSpace ℝ (Fin d)) (P.bind η).fixedSites
            (F0 ∪ approxSites e n) (approxRadius n)) t - L x‖ₑ} ≤ δ :=
    hsub (hF0 (F0 ∪ approxSites e n) Finset.subset_union_left) (hr0sub hrad)
  rw [approximatingJumps_union_eq (h := hnsub)]
  exact hmeas

/-! ### Small strips and integrability of elementary sums -/

/-- The small jumps on a time strip `(s, t]`. -/
private def smallStrip (s t : ℝ≥0) : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) :=
  {p | p.1 ∈ Set.Ioc s t ∧ ‖p.2.val‖ ≤ 1}

/-- The large jumps on a time strip `(s, t]`. -/
private def largeStrip (s t : ℝ≥0) : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) :=
  {p | p.1 ∈ Set.Ioc s t ∧ 1 < ‖p.2.val‖}

private lemma measurableSet_smallStrip (s t : ℝ≥0) :
    MeasurableSet (smallStrip (d := d) s t) := by
  have hnorm : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ ‖p.2.val‖ :=
    measurable_norm.comp (JumpVector.measurable_val.comp measurable_snd)
  exact (measurable_fst measurableSet_Ioc).inter (measurableSet_le hnorm measurable_const)

private lemma measurableSet_largeStrip (s t : ℝ≥0) :
    MeasurableSet (largeStrip (d := d) s t) := by
  have hnorm : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ ‖p.2.val‖ :=
    measurable_norm.comp (JumpVector.measurable_val.comp measurable_snd)
  exact (measurable_fst measurableSet_Ioc).inter (measurableSet_lt measurable_const hnorm)

/-- Integrability of the small-jump integrand over the approximating set. -/
private lemma integrableOn_val_approx_small
    {ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {D : Set ℝ≥0} (hDmeas : MeasurableSet D) {F : Finset ℝ≥0} {r : ℝ} (hr : 0 < r)
    (hfib : ∀ s, ρ ({s} ×ˢ Set.univ) ≤ 1) (hbf : ρ.IsBoundedlyFinite) (t : ℝ≥0) :
    IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val)
      (approximatingJumps (EuclideanSpace ℝ (Fin d)) D F r ∩
        smallJumps (EuclideanSpace ℝ (Fin d)) t) ρ := by
  classical
  let hval : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val :=
    JumpVector.measurable_val.comp measurable_snd
  let hnorm : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => ‖p.2.val‖ :=
    measurable_norm.comp hval
  let U1 : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) :=
    ⋃ s ∈ F.filter (fun s : ℝ≥0 => s ∈ D ∧ s ≤ t),
      ({s} ×ˢ {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1})
  let U2 : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) :=
    {p | p.1 ∈ Dᶜ ∧ p.1 ≤ t ∧ r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1}
  have hsub : approximatingJumps (EuclideanSpace ℝ (Fin d)) D F r ∩
      smallJumps (EuclideanSpace ℝ (Fin d)) t ⊆ U1 ∪ U2 := by
    intro p hp
    rcases hp with ⟨hpA, hpS⟩
    rcases hpA with ⟨hpD, hpF⟩ | ⟨hpDc, hpr⟩
    · left
      simp only [U1, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      refine ⟨p.1, Finset.mem_filter.2 ⟨hpF, hpD, hpS.1.2⟩, rfl, hpS.2⟩
    · right
      exact ⟨hpDc, hpS.1.2, hpr, hpS.2⟩
  have hU1 : IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val) U1 ρ := by
    rw [show U1 = ⋃ s ∈ F.filter (fun s : ℝ≥0 => s ∈ D ∧ s ≤ t),
        ({s} ×ˢ {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1}) from rfl]
    rw [integrableOn_finset_iUnion]
    intro s hs
    have hSet : MeasurableSet ({s} ×ˢ
        {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1}) :=
      (measurableSet_singleton s).prod
        (measurableSet_le (measurable_norm.comp JumpVector.measurable_val) measurable_const)
    have hfin : ρ ({s} ×ˢ {x : JumpVector (EuclideanSpace ℝ (Fin d)) | ‖x.val‖ ≤ 1}) < ∞ := by
      refine (measure_mono (Set.prod_mono (Set.Subset.refl _) (Set.subset_univ _))).trans_lt ?_
      exact lt_of_le_of_lt (hfib s) ENNReal.one_lt_top
    refine integrableOn_of_norm_le_one hSet hfin hval.aestronglyMeasurable ?_
    intro p hp
    exact hp.2
  have hU2 : IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) => p.2.val) U2 ρ := by
    have hTimeMeas : MeasurableSet {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) | p.1 ≤ t} :=
      measurableSet_le measurable_fst measurable_const
    have hSet : MeasurableSet U2 := by
      have h1 : MeasurableSet {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) | p.1 ∈ Dᶜ} :=
        hDmeas.compl.preimage measurable_fst
      have h2 : MeasurableSet {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) | p.1 ≤ t} :=
        hTimeMeas
      have h3 : MeasurableSet {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) | r < ‖p.2.val‖} :=
        measurableSet_lt measurable_const hnorm
      have h4 : MeasurableSet {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) | ‖p.2.val‖ ≤ 1} :=
        measurableSet_le hnorm measurable_const
      rw [show U2 = {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) | p.1 ∈ Dᶜ} ∩
          ({p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) | p.1 ≤ t} ∩
          ({p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) | r < ‖p.2.val‖} ∩
            {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) | ‖p.2.val‖ ≤ 1})) by
        ext p
        simp [U2]]
      exact h1.inter (h2.inter (h3.inter h4))
    have hb_time : Bornology.IsBounded (Set.Iic t : Set ℝ≥0) :=
      (Metric.isBounded_Icc (0 : ℝ≥0) t).subset (by intro x hx; exact ⟨bot_le, hx⟩)
    have hb_mark : Bornology.IsBounded
        {x : JumpVector (EuclideanSpace ℝ (Fin d)) | r < ‖x.val‖ ∧ ‖x.val‖ ≤ 1} := by
      rw [JumpVector_isBounded_iff]
      exact ⟨r, hr, fun x hx => hx.1.le⟩
    have hbU2 : Bornology.IsBounded U2 :=
      (hb_time.prod hb_mark).subset (by
        intro p hp
        exact ⟨hp.2.1, ⟨hp.2.2.1, hp.2.2.2⟩⟩)
    have hfin : ρ U2 < ∞ := hbf.measure_lt_top_of_isBounded hbU2
    refine integrableOn_of_norm_le_one hSet hfin hval.aestronglyMeasurable ?_
    intro p hp
    exact hp.2.2.2
  exact (hU1.union hU2).mono_set hsub

private lemma smallJumps_subset {s t : ℝ≥0} (hst : s ≤ t) :
    smallJumps (EuclideanSpace ℝ (Fin d)) s ⊆ smallJumps (EuclideanSpace ℝ (Fin d)) t := by
  intro p hp
  exact ⟨⟨hp.1.1, hp.1.2.trans hst⟩, hp.2⟩

private lemma largeJumps_subset {s t : ℝ≥0} (hst : s ≤ t) :
    largeJumps (EuclideanSpace ℝ (Fin d)) s ⊆ largeJumps (EuclideanSpace ℝ (Fin d)) t := by
  intro p hp
  exact ⟨⟨hp.1.1, hp.1.2.trans hst⟩, hp.2⟩

private lemma smallJumps_sdiff_eq_smallStrip {s t : ℝ≥0} :
    smallJumps (EuclideanSpace ℝ (Fin d)) t \ smallJumps (EuclideanSpace ℝ (Fin d)) s =
      smallStrip (d := d) s t := by
  ext p
  constructor
  · intro hp
    have hT : p ∈ smallJumps (EuclideanSpace ℝ (Fin d)) t := hp.1
    have hnot : p ∉ smallJumps (EuclideanSpace ℝ (Fin d)) s := hp.2
    simp only [smallJumps, Set.mem_ofPred_eq, Set.mem_Ioc] at hT hnot ⊢
    have h0 : 0 < p.1 := hT.1.1
    have ht : p.1 ≤ t := hT.1.2
    have hnorm : ‖p.2.val‖ ≤ 1 := hT.2
    have hgt : s < p.1 := by
      by_contra hle
      exact hnot ⟨⟨h0, le_of_not_gt hle⟩, hnorm⟩
    exact ⟨⟨hgt, ht⟩, hnorm⟩
  · intro hp
    simp only [smallStrip, Set.mem_ofPred_eq, Set.mem_Ioc] at hp
    simp only [Set.mem_sdiff, smallJumps, Set.mem_ofPred_eq, Set.mem_Ioc]
    exact ⟨⟨⟨lt_of_le_of_lt bot_le hp.1.1, hp.1.2⟩, hp.2⟩, by
      intro hneg
      exact not_le_of_gt hp.1.1 hneg.1.2⟩

private lemma largeJumps_sdiff_eq_largeStrip {s t : ℝ≥0} :
    largeJumps (EuclideanSpace ℝ (Fin d)) t \ largeJumps (EuclideanSpace ℝ (Fin d)) s =
      largeStrip (d := d) s t := by
  ext p
  constructor
  · intro hp
    have hT : p ∈ largeJumps (EuclideanSpace ℝ (Fin d)) t := hp.1
    have hnot : p ∉ largeJumps (EuclideanSpace ℝ (Fin d)) s := hp.2
    simp only [largeJumps, Set.mem_ofPred_eq, Set.mem_Ioc] at hT hnot ⊢
    have h0 : 0 < p.1 := hT.1.1
    have ht : p.1 ≤ t := hT.1.2
    have hnorm : 1 < ‖p.2.val‖ := hT.2
    have hgt : s < p.1 := by
      by_contra hle
      exact hnot ⟨⟨h0, le_of_not_gt hle⟩, hnorm⟩
    exact ⟨⟨hgt, ht⟩, hnorm⟩
  · intro hp
    simp only [largeStrip, Set.mem_ofPred_eq, Set.mem_Ioc] at hp
    simp only [Set.mem_sdiff, largeJumps, Set.mem_ofPred_eq, Set.mem_Ioc]
    exact ⟨⟨⟨lt_of_le_of_lt bot_le hp.1.1, hp.1.2⟩, hp.2⟩, by
      intro hneg
      exact not_le_of_gt hp.1.1 hneg.1.2⟩

/-- The compensated sum over a time strip `(s, t]`. -/
private noncomputable def stripCompensatedSum
    (μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
    (A : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (s t : ℝ≥0)
    (ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) :
    EuclideanSpace ℝ (Fin d) :=
  (∫ p in A ∩ smallStrip (d := d) s t, p.2.val ∂ρ) -
    (∫ p in A ∩ smallStrip (d := d) s t, p.2.val ∂μ) +
    ∫ p in largeStrip (d := d) s t, p.2.val ∂ρ

private lemma measurable_stripCompensatedSum
    {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {A : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hA : MeasurableSet A)
    (s t : ℝ≥0) :
    Measurable fun ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) ↦
      stripCompensatedSum μ A s t ρ := by
  have hval : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val :=
    JumpVector.measurable_val.comp measurable_snd
  have hI1 : Measurable fun ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) ↦
      ∫ p in A ∩ smallStrip (d := d) s t, p.2.val ∂ρ :=
    Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure hval
      (hA.inter (measurableSet_smallStrip s t))
  have hI2 : Measurable fun ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) ↦
      ∫ p in largeStrip (d := d) s t, p.2.val ∂ρ :=
    Kallenberg.Internal.InfinitelyDivisible.measurable_integral_restrict_measure hval
      (measurableSet_largeStrip s t)
  unfold stripCompensatedSum
  exact (hI1.sub_const _).add hI2

/-- The increment of the elementary compensated sum is the compensated sum over the time strip. -/
private lemma compensatedJumpSum_sub_eq_strip
    {ρ μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {D : Set ℝ≥0} (hDmeas : MeasurableSet D) {F : Finset ℝ≥0} {r : ℝ} (hr : 0 < r)
    {s t : ℝ≥0} (hst : s ≤ t)
    (hfib : ∀ x, ρ ({x} ×ˢ Set.univ) ≤ 1) (hbf : ρ.IsBoundedlyFinite)
    (hpt : ρ.IsPointMeasure) (hfibμ : ∀ x, μ ({x} ×ˢ Set.univ) ≤ 1)
    (hbfμ : μ.IsBoundedlyFinite) :
    compensatedJumpSum ρ μ (approximatingJumps (EuclideanSpace ℝ (Fin d)) D F r) t -
        compensatedJumpSum ρ μ (approximatingJumps (EuclideanSpace ℝ (Fin d)) D F r) s =
      stripCompensatedSum μ (approximatingJumps (EuclideanSpace ℝ (Fin d)) D F r) s t ρ := by
  classical
  let A := approximatingJumps (EuclideanSpace ℝ (Fin d)) D F r
  let f : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := fun p => p.2.val
  have hIntρT : IntegrableOn f (A ∩ smallJumps (EuclideanSpace ℝ (Fin d)) t) ρ :=
    integrableOn_val_approx_small hDmeas hr hfib hbf t
  have hIntρS : IntegrableOn f (A ∩ smallJumps (EuclideanSpace ℝ (Fin d)) s) ρ :=
    integrableOn_val_approx_small hDmeas hr hfib hbf s
  have hIntμT : IntegrableOn f (A ∩ smallJumps (EuclideanSpace ℝ (Fin d)) t) μ :=
    integrableOn_val_approx_small hDmeas hr hfibμ hbfμ t
  have hIntμS : IntegrableOn f (A ∩ smallJumps (EuclideanSpace ℝ (Fin d)) s) μ :=
    integrableOn_val_approx_small hDmeas hr hfibμ hbfμ s
  have hIntLT : IntegrableOn f (largeJumps (EuclideanSpace ℝ (Fin d)) t) ρ :=
    integrableOn_jump_of_isPointMeasure hpt (measurableSet_largeJumps _ t)
      (isBounded_largeJumps _ t)
  have hIntLS : IntegrableOn f (largeJumps (EuclideanSpace ℝ (Fin d)) s) ρ :=
    integrableOn_jump_of_isPointMeasure hpt (measurableSet_largeJumps _ s)
      (isBounded_largeJumps _ s)
  have hsetSmall : (A ∩ smallJumps (EuclideanSpace ℝ (Fin d)) t) \
      (A ∩ smallJumps (EuclideanSpace ℝ (Fin d)) s) =
      A ∩ smallStrip (d := d) s t := by
    ext p
    constructor
    · rintro ⟨⟨hA, hT⟩, hnot⟩
      have hdiff : p ∈ smallJumps (EuclideanSpace ℝ (Fin d)) t \
          smallJumps (EuclideanSpace ℝ (Fin d)) s := ⟨hT, fun hS => hnot ⟨hA, hS⟩⟩
      have hmem : p ∈ smallStrip (d := d) s t := by
        rw [← smallJumps_sdiff_eq_smallStrip (d := d)]
        exact hdiff
      exact ⟨hA, hmem⟩
    · rintro ⟨hA, hstrip⟩
      have hdiff : p ∈ smallJumps (EuclideanSpace ℝ (Fin d)) t \
          smallJumps (EuclideanSpace ℝ (Fin d)) s := by
        rw [smallJumps_sdiff_eq_smallStrip (d := d)]
        exact hstrip
      exact ⟨⟨hA, hdiff.1⟩, fun h => hdiff.2 h.2⟩
  have hsetLarge : largeJumps (EuclideanSpace ℝ (Fin d)) t \
      largeJumps (EuclideanSpace ℝ (Fin d)) s = largeStrip (d := d) s t :=
    largeJumps_sdiff_eq_largeStrip (d := d)
  have hsmallρ : (∫ p in A ∩ smallJumps (EuclideanSpace ℝ (Fin d)) t, f p ∂ρ) -
      (∫ p in A ∩ smallJumps (EuclideanSpace ℝ (Fin d)) s, f p ∂ρ) =
      ∫ p in A ∩ smallStrip (d := d) s t, f p ∂ρ := by
    rw [← setIntegral_sdiff
      ((measurableSet_approximatingJumps hDmeas F r).inter (measurableSet_smallJumps _ s))
      hIntρT (Set.inter_subset_inter_right A (smallJumps_subset hst))]
    rw [hsetSmall]
  have hsmallμ : (∫ p in A ∩ smallJumps (EuclideanSpace ℝ (Fin d)) t, f p ∂μ) -
      (∫ p in A ∩ smallJumps (EuclideanSpace ℝ (Fin d)) s, f p ∂μ) =
      ∫ p in A ∩ smallStrip (d := d) s t, f p ∂μ := by
    rw [← setIntegral_sdiff
      ((measurableSet_approximatingJumps hDmeas F r).inter (measurableSet_smallJumps _ s))
      hIntμT (Set.inter_subset_inter_right A (smallJumps_subset hst))]
    rw [hsetSmall]
  have hlargeρ : (∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) t, f p ∂ρ) -
      (∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) s, f p ∂ρ) =
      ∫ p in largeStrip (d := d) s t, f p ∂ρ := by
    rw [← setIntegral_sdiff (measurableSet_largeJumps _ s) hIntLT
      (largeJumps_subset hst)]
    rw [hsetLarge]
  unfold compensatedJumpSum stripCompensatedSum
  calc
    ((∫ p in A ∩ smallJumps (EuclideanSpace ℝ (Fin d)) t, f p ∂ρ) -
          (∫ p in A ∩ smallJumps (EuclideanSpace ℝ (Fin d)) t, f p ∂μ) +
          ∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) t, f p ∂ρ) -
        ((∫ p in A ∩ smallJumps (EuclideanSpace ℝ (Fin d)) s, f p ∂ρ) -
          (∫ p in A ∩ smallJumps (EuclideanSpace ℝ (Fin d)) s, f p ∂μ) +
          ∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) s, f p ∂ρ)
      = ((∫ p in A ∩ smallJumps (EuclideanSpace ℝ (Fin d)) t, f p ∂ρ) -
          (∫ p in A ∩ smallJumps (EuclideanSpace ℝ (Fin d)) s, f p ∂ρ)) -
        ((∫ p in A ∩ smallJumps (EuclideanSpace ℝ (Fin d)) t, f p ∂μ) -
          (∫ p in A ∩ smallJumps (EuclideanSpace ℝ (Fin d)) s, f p ∂μ)) +
        ((∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) t, f p ∂ρ) -
          (∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) s, f p ∂ρ)) := by abel
    _ = (∫ p in A ∩ smallStrip (d := d) s t, f p ∂ρ) -
          (∫ p in A ∩ smallStrip (d := d) s t, f p ∂μ) +
          ∫ p in largeStrip (d := d) s t, f p ∂ρ := by
      rw [hsmallρ, hsmallμ, hlargeρ]

private lemma stripCompensatedSum_restrict
    {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {A : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hA : MeasurableSet A)
    (s t : ℝ≥0) (ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) :
    stripCompensatedSum μ A s t (ρ.restrict (Set.Ioc s t ×ˢ Set.univ)) =
      stripCompensatedSum μ A s t ρ := by
  have hB : MeasurableSet (Set.Ioc s t ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hSm : MeasurableSet (A ∩ smallStrip (d := d) s t) :=
    hA.inter (measurableSet_smallStrip s t)
  have hLg : MeasurableSet (largeStrip (d := d) s t) := measurableSet_largeStrip s t
  have hsubSm : A ∩ smallStrip (d := d) s t ⊆ Set.Ioc s t ×ˢ Set.univ := by
    intro p hp
    exact ⟨hp.2.1, trivial⟩
  have hsubLg : largeStrip (d := d) s t ⊆ Set.Ioc s t ×ˢ Set.univ := by
    intro p hp
    exact ⟨hp.1, trivial⟩
  have h1 : (∫ p in A ∩ smallStrip (d := d) s t, p.2.val
        ∂(ρ.restrict (Set.Ioc s t ×ˢ Set.univ))) =
      ∫ p in A ∩ smallStrip (d := d) s t, p.2.val ∂ρ := by
    rw [setIntegral_restrict_measure hSm, Set.inter_eq_left.2 hsubSm]
  have h2 : (∫ p in largeStrip (d := d) s t, p.2.val
        ∂(ρ.restrict (Set.Ioc s t ×ˢ Set.univ))) =
      ∫ p in largeStrip (d := d) s t, p.2.val ∂ρ := by
    rw [setIntegral_restrict_measure hLg, Set.inter_eq_left.2 hsubLg]
  unfold stripCompensatedSum
  rw [h1, h2]

omit [IsProbabilityMeasure P] in
/-- A limit in measure of measurable functions of a random variable is almost surely a measurable
function of that random variable. -/
private lemma exists_measurable_comp_of_tendstoInMeasure
    {M : Type*} [MeasurableSpace M] {R : Ω → M}
    {h : ℕ → M → EuclideanSpace ℝ (Fin d)} (hh : ∀ n, Measurable (h n))
    {F : Ω → EuclideanSpace ℝ (Fin d)}
    (hT : TendstoInMeasure P (fun n ω => h n (R ω)) atTop F) :
    ∃ H : M → EuclideanSpace ℝ (Fin d), Measurable H ∧
      F =ᵐ[P] fun ω => H (R ω) := by
  obtain ⟨ns, _, hae⟩ := hT.exists_seq_tendsto_ae
  let H : M → EuclideanSpace ℝ (Fin d) := fun x => limUnder atTop (fun k => h (ns k) x)
  have hHstrong : StronglyMeasurable H :=
    StronglyMeasurable.limUnder (f := fun k x => h (ns k) x)
      (fun k => (hh (ns k)).stronglyMeasurable)
  refine ⟨H, hHstrong.measurable, ?_⟩
  filter_upwards [hae] with ω hω
  exact hω.limUnder_eq.symm

/-- The increment of a compensated jump integral depends almost surely only on the restriction of
the point process to the corresponding time strip. -/
private lemma exists_measurable_comp_increment
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsExtendedPoissonProcess η P) {e : ℕ → ℝ≥0}
    (he : (P.bind η).fixedSites ⊆ Set.range e)
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hZ : IsCompensatedJumpIntegral Z η P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∃ H : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d),
      Measurable H ∧ (fun ω => Z t ω - Z s ω) =ᵐ[P]
        fun ω => H ((η ω).restrict (Set.Ioc s t ×ˢ Set.univ)) := by
  classical
  let μ := P.bind η
  let D := μ.fixedSites
  have hDcount : D.Countable :=
    Kallenberg.Internal.PointProcesses.countable_fixedSites
      hη.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure
  have hDmeas : MeasurableSet D := hDcount.measurableSet
  have hμdata := Kallenberg.Internal.PointProcesses.isBoundedlyFinite_and_fibre_le_one_of_isExtendedPoissonProcess hη
  have hμbf : μ.IsBoundedlyFinite := hμdata.1
  have hμfib : ∀ x, μ ({x} ×ˢ Set.univ) ≤ 1 := hμdata.2
  let A : ℕ → Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := fun n =>
    approximatingJumps (EuclideanSpace ℝ (Fin d)) D (approxSites e n) (approxRadius n)
  have hAmeas : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_approximatingJumps hDmeas (approxSites e n) (approxRadius n)
  let hfun : ℕ → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) →
      EuclideanSpace ℝ (Fin d) := fun n ρ =>
    stripCompensatedSum μ (A n) s t ρ
  have hhfun : ∀ n, Measurable (hfun n) := fun n =>
    measurable_stripCompensatedSum (hAmeas n) s t
  have hft : TendstoInMeasure P
      (fun n => fun ω => compensatedJumpSum (η ω) μ
        (approximatingJumps (EuclideanSpace ℝ (Fin d)) D (approxSites e n) (approxRadius n)) t)
      atTop (Z t) :=
    tendstoInMeasure_approxSeq he (hZ.tendstoInMeasure t)
  have hfs : TendstoInMeasure P
      (fun n => fun ω => compensatedJumpSum (η ω) μ
        (approximatingJumps (EuclideanSpace ℝ (Fin d)) D (approxSites e n) (approxRadius n)) s)
      atTop (Z s) :=
    tendstoInMeasure_approxSeq he (hZ.tendstoInMeasure s)
  have hTsub := tendstoInMeasure_sub hft hfs
  let B : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := Set.Ioc s t ×ˢ Set.univ
  have hgood : ∀ᵐ ω ∂P, (η ω).IsPointMeasure ∧ (η ω).IsBoundedlyFinite ∧
      (∀ x, η ω ({x} ×ˢ Set.univ) ≤ 1) := by
    filter_upwards [hη.isMarkedPointProcess.ae_isPointMeasure,
      hη.isMarkedPointProcess.toIsRandomMeasure.ae_isBoundedlyFinite,
      hη.isMarkedPointProcess.ae_le_one] with ω hpt hbf hfib
    exact ⟨hpt, hbf, hfib⟩
  have hEqn : ∀ n, (fun ω => compensatedJumpSum (η ω) μ
        (approximatingJumps (EuclideanSpace ℝ (Fin d)) D (approxSites e n) (approxRadius n)) t -
        compensatedJumpSum (η ω) μ
        (approximatingJumps (EuclideanSpace ℝ (Fin d)) D (approxSites e n) (approxRadius n)) s)
      =ᵐ[P] fun ω => hfun n ((η ω).restrict B) := by
    intro n
    filter_upwards [hgood] with ω hω
    obtain ⟨hpt, hbf, hfib⟩ := hω
    calc
      compensatedJumpSum (η ω) μ (A n) t - compensatedJumpSum (η ω) μ (A n) s
          = stripCompensatedSum μ (A n) s t (η ω) :=
        compensatedJumpSum_sub_eq_strip hDmeas (approxRadius_pos n) hst hfib hbf hpt hμfib hμbf
      _ = stripCompensatedSum μ (A n) s t ((η ω).restrict B) :=
        (stripCompensatedSum_restrict (hAmeas n) s t (η ω)).symm
  have hTrestrict : TendstoInMeasure P
      (fun n ω => hfun n ((η ω).restrict B)) atTop (fun ω => Z t ω - Z s ω) :=
    hTsub.congr_left hEqn
  exact exists_measurable_comp_of_tendstoInMeasure hhfun hTrestrict

/-! ### Jumps, right-continuity, and first properties of compensated jump integrals -/

/-- The elementary compensated sum vanishes at time `0`. -/
private lemma compensatedJumpSum_zero
    {ρ μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (A : Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) :
    compensatedJumpSum ρ μ A 0 = 0 := by
  have hsmall : smallJumps (EuclideanSpace ℝ (Fin d)) 0 = ∅ := by
    ext p
    simp [smallJumps]
  have hlarge : largeJumps (EuclideanSpace ℝ (Fin d)) 0 = ∅ := by
    ext p
    simp [largeJumps]
  simp [compensatedJumpSum, hsmall, hlarge]

omit [IsProbabilityMeasure P] in
/-- A compensated jump integral vanishes at time `0` almost surely. -/
private lemma ae_zero_zero_of_isCompensatedJumpIntegral
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} {e : ℕ → ℝ≥0}
    (he : (P.bind η).fixedSites ⊆ Set.range e)
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hZ : IsCompensatedJumpIntegral Z η P) :
    ∀ᵐ ω ∂P, Z 0 ω = 0 := by
  have hT : TendstoInMeasure P
      (fun n => fun ω => compensatedJumpSum (η ω) (P.bind η)
        (approximatingJumps (EuclideanSpace ℝ (Fin d)) (P.bind η).fixedSites
          (approxSites e n) (approxRadius n)) 0)
      atTop (Z 0) :=
    tendstoInMeasure_approxSeq he (hZ.tendstoInMeasure 0)
  have hT0 : TendstoInMeasure P
      (fun n => fun ω => compensatedJumpSum (η ω) (P.bind η)
        (approximatingJumps (EuclideanSpace ℝ (Fin d)) (P.bind η).fixedSites
          (approxSites e n) (approxRadius n)) 0)
      atTop (fun _ => 0) := by
    have heq : ∀ n, (fun ω => compensatedJumpSum (η ω) (P.bind η)
        (approximatingJumps (EuclideanSpace ℝ (Fin d)) (P.bind η).fixedSites
          (approxSites e n) (approxRadius n)) 0) = fun _ => (0 : EuclideanSpace ℝ (Fin d)) := by
      intro n
      funext ω
      exact compensatedJumpSum_zero _
    have hconst : TendstoInMeasure P (fun _ : ℕ => fun _ => (0 : EuclideanSpace ℝ (Fin d)))
        atTop (fun _ => 0) := by
      intro ε hε
      have hzero : (fun _ : ℕ => P {ω : Ω |
          ε ≤ edist (0 : EuclideanSpace ℝ (Fin d)) 0}) = fun _ => (0 : ℝ≥0∞) := by
        funext n
        simp [edist_self, hε.ne']
      rw [hzero]
      exact tendsto_const_nhds
    refine hconst.congr_left ?_
    intro n
    exact EventuallyEq.of_eq (heq n).symm
  exact tendstoInMeasure_ae_unique hT hT0

/-- A compensated jump integral is almost everywhere measurable at every time. -/
private lemma aemeasurable_of_isCompensatedJumpIntegral
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsExtendedPoissonProcess η P) {e : ℕ → ℝ≥0}
    (he : (P.bind η).fixedSites ⊆ Set.range e)
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hZ : IsCompensatedJumpIntegral Z η P)
    (t : ℝ≥0) : AEMeasurable (Z t) P := by
  classical
  let D := (P.bind η).fixedSites
  have hDcount : D.Countable :=
    Kallenberg.Internal.PointProcesses.countable_fixedSites
      hη.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure
  have hDmeas : MeasurableSet D := hDcount.measurableSet
  have hT : TendstoInMeasure P
      (fun n => fun ω => compensatedJumpSum (η ω) (P.bind η)
        (approximatingJumps (EuclideanSpace ℝ (Fin d)) D
          (approxSites e n) (approxRadius n)) t)
      atTop (Z t) :=
    tendstoInMeasure_approxSeq he (hZ.tendstoInMeasure t)
  refine hT.aemeasurable ?_
  intro n
  have hmeas := measurable_compensatedJumpSum (μ := P.bind η)
    (approximatingJumps (EuclideanSpace ℝ (Fin d)) D (approxSites e n) (approxRadius n))
    (measurableSet_approximatingJumps hDmeas _ _) t
  exact hmeas.comp hη.isMarkedPointProcess.measurable |>.aemeasurable

/-- A compensated jump integral has independent increments. -/
private lemma hasIndepIncrements_of_isCompensatedJumpIntegral
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsExtendedPoissonProcess η P) {e : ℕ → ℝ≥0}
    (he : (P.bind η).fixedSites ⊆ Set.range e)
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hZ : IsCompensatedJumpIntegral Z η P) :
    HasIndepIncrements Z P := by
  rw [hasIndepIncrements_iff_nat]
  intro t ht
  let B : ℕ → Set ℝ≥0 := fun i => Set.Ioc (t i) (t (i + 1))
  have hBmeas : ∀ i, MeasurableSet (B i) := fun _ => measurableSet_Ioc
  have hBdisj : Pairwise (Function.onFun Disjoint B) := Monotone.pairwise_disjoint_on_Ioc_succ ht
  have hmarked : HasIndepMarkedMasses η P :=
    (Kallenberg.hasIndepMarkedMasses_iff_isExtendedPoissonProcess hη.isMarkedPointProcess).mpr hη
  have hindRestr := Kallenberg.Internal.PointProcesses.iIndepFun_restrict_of_hasIndepMarkedMasses
    hη.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure hmarked hBmeas hBdisj
  choose H hHmeas hHeq using fun i =>
    exists_measurable_comp_increment hη he hZ (ht (Nat.le_succ i))
  have hindH : iIndepFun (fun i ω => H i ((η ω).restrict (B i ×ˢ Set.univ))) P :=
    hindRestr.comp H hHmeas
  refine (iIndepFun_congr (f := fun i ω => Z (t (i + 1)) ω - Z (t i) ω)
    (g := fun i ω => H i ((η ω).restrict (B i ×ˢ Set.univ))) ?_).mpr hindH
  intro i
  simpa [B] using hHeq i

/-- The increments of the Gaussian part and of the compensated jump integral are jointly
independent. -/
private lemma iIndepFun_prodMk_increments
    {G Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hG : IsContinuousGaussianAdditive G P) (hη : IsExtendedPoissonProcess η P)
    (hindepGη : IndepFun (fun ω t ↦ G t ω) η P) {e : ℕ → ℝ≥0}
    (he : (P.bind η).fixedSites ⊆ Set.range e)
    (hZ : IsCompensatedJumpIntegral Z η P) {t : ℕ → ℝ≥0} (ht : Monotone t) :
    iIndepFun (fun i ω ↦ (G (t (i + 1)) ω - G (t i) ω, Z (t (i + 1)) ω - Z (t i) ω)) P := by
  classical
  let U : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun i ω => G (t (i + 1)) ω - G (t i) ω
  let V : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun i ω => Z (t (i + 1)) ω - Z (t i) ω
  have hU : iIndepFun U P := hG.hasIndepIncrements.nat ht
  have hZind : HasIndepIncrements Z P :=
    hasIndepIncrements_of_isCompensatedJumpIntegral hη he hZ
  have hV : iIndepFun V P := hZind.nat ht
  let Bn : ℕ → Set ℝ≥0 := fun i => Set.Ioc (t i) (t (i + 1))
  have hBnmeas : ∀ i, MeasurableSet (Bn i) := fun _ => measurableSet_Ioc
  have hBnprod : ∀ i, MeasurableSet (Bn i ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) :=
    fun i => (hBnmeas i).prod MeasurableSet.univ
  choose H hHmeas hHeq using fun i =>
    exists_measurable_comp_increment hη he hZ (ht (Nat.le_succ i))
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun n ω =>
    H n ((η ω).restrict (Bn n ×ˢ Set.univ))
  have hWmeas : ∀ n, Measurable (W n) := fun n =>
    (hHmeas n).comp
      ((Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (hBnprod n)).comp
        hη.isMarkedPointProcess.measurable)
  have hUnmeas : ∀ n, AEMeasurable (U n) P := fun n =>
    (hG.isGaussianProcess.aemeasurable (t (n + 1))).sub
      (hG.isGaussianProcess.aemeasurable (t n))
  have hVnmeas : ∀ n, AEMeasurable (V n) P := fun n =>
    (hWmeas n).aemeasurable.congr (hHeq n).symm
  let fG : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → (ℕ → EuclideanSpace ℝ (Fin d)) :=
    fun g n => g (t (n + 1)) - g (t n)
  have hfG : Measurable fG := by
    refine measurable_pi_iff.2 fun n => ?_
    exact (measurable_pi_apply (t (n + 1))).sub (measurable_pi_apply (t n))
  let fη : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) →
      (ℕ → EuclideanSpace ℝ (Fin d)) :=
    fun ρ n => H n (ρ.restrict (Bn n ×ˢ Set.univ))
  have hfη : Measurable fη := by
    refine measurable_pi_iff.2 fun n => ?_
    exact (hHmeas n).comp (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (hBnprod n))
  have hUVraw : IndepFun (fG ∘ (fun ω t ↦ G t ω)) (fη ∘ η) P :=
    hindepGη.comp hfG hfη
  have hVW : (fun ω n => V n ω) =ᵐ[P] fun ω n => W n ω := by
    filter_upwards [ae_all_iff.2 hHeq] with ω hω
    exact funext hω
  have hUV : IndepFun (fun ω n => U n ω) (fun ω n => V n ω) P := by
    refine hUVraw.congr ?_ ?_
    · filter_upwards with ω
      funext n
      rfl
    · filter_upwards [hVW] with ω hω
      funext n
      exact (congrFun hω n).symm
  exact Kallenberg.Internal.RandomWalk.iIndepFun_prodMk_of_indepFun hUnmeas hVnmeas hU hV hUV

omit [IsProbabilityMeasure P] in
/-- Two compensated jump integrals for the same point process are indistinguishable. -/
private lemma ae_eq_of_isCompensatedJumpIntegral
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} {e : ℕ → ℝ≥0}
    (he : (P.bind η).fixedSites ⊆ Set.range e)
    {Z Z' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : IsCompensatedJumpIntegral Z η P) (hZ' : IsCompensatedJumpIntegral Z' η P) :
    ∀ᵐ ω ∂P, ∀ t, Z t ω = Z' t ω := by
  have hpoint : ∀ t, Z t =ᵐ[P] Z' t := fun t =>
    tendstoInMeasure_ae_unique
      (tendstoInMeasure_approxSeq he (hZ.tendstoInMeasure t))
      (tendstoInMeasure_approxSeq he (hZ'.tendstoInMeasure t))
  exact ae_eq_of_forall_ae_eq_of_isRightContinuous
    (hZ.isCadlag.mono fun ω hω => hω.isRightContinuous)
    (hZ'.isCadlag.mono fun ω hω => hω.isRightContinuous)
    hpoint

/-- The increments of `X = b + G + Z` are independent for an additive decomposition. -/
private lemma hasIndepIncrements_of_decomposition
    {X G Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (h : IsAdditiveDecomposition X b G Z η P) {e : ℕ → ℝ≥0}
    (he : (P.bind η).fixedSites ⊆ Set.range e) : HasIndepIncrements X P := by
  rw [hasIndepIncrements_iff_nat]
  intro t ht
  have hpair : iIndepFun (fun i ω ↦
      (G (t (i + 1)) ω - G (t i) ω, Z (t (i + 1)) ω - Z (t i) ω)) P :=
    iIndepFun_prodMk_increments h.isContinuousGaussianAdditive h.isExtendedPoissonProcess
      h.indepFun he h.isCompensatedJumpIntegral ht
  let phi : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) :=
    fun i p => (b (t (i + 1)) - b (t i)) + (p.1 + p.2)
  have hphi : ∀ i, Measurable (phi i) := fun i =>
    measurable_const.add (measurable_fst.add measurable_snd)
  have hcomb : iIndepFun (fun i ω ↦ phi i
      (G (t (i + 1)) ω - G (t i) ω, Z (t (i + 1)) ω - Z (t i) ω)) P :=
    hpair.comp phi hphi
  refine (iIndepFun_congr (f := fun i ω => X (t (i + 1)) ω - X (t i) ω)
    (g := fun i ω => phi i
      (G (t (i + 1)) ω - G (t i) ω, Z (t (i + 1)) ω - Z (t i) ω)) ?_).mpr hcomb
  intro i
  filter_upwards [h.ae_eq] with ω hω
  rw [hω (t (i + 1)), hω (t i)]
  simp only [phi]
  abel

/-- [kallenberg2021], Theorem 16.3 (i), converse: a process with the decomposition of
`IsAdditiveDecomposition` starts at `0`, has almost surely right-continuous paths with left limits,
and has independent increments. The jumps of the function `b` are determined by `η`: the jump of
`b` at `s` is the truncated mean `E (ξ_s ; |ξ_s| ≤ 1)` of the jump `ξ_s` of `X` at `s`. -/
theorem hasIndepIncrements_of_isAdditiveDecomposition {X G Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (h : IsAdditiveDecomposition X b G Z η P) :
    (∀ᵐ ω ∂P, X 0 ω = 0) ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) ∧ (∀ t, AEMeasurable (X t) P) ∧
      HasIndepIncrements X P ∧
      ∀ s, 0 < s → pathJump b s = (P.bind η).siteMean s := by
  classical
  obtain ⟨e, he⟩ := exists_range_fixedSites h.isExtendedPoissonProcess
  have hZ0 : ∀ᵐ ω ∂P, Z 0 ω = 0 :=
    ae_zero_zero_of_isCompensatedJumpIntegral he
      h.isCompensatedJumpIntegral
  have hX0 : ∀ᵐ ω ∂P, X 0 ω = 0 := by
    filter_upwards [h.ae_eq, hZ0, h.isContinuousGaussianAdditive.zero] with ω hω hz hg
    rw [hω 0, h.drift_zero, hg, hz, add_zero, zero_add]
  have hXcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω := by
    filter_upwards [h.ae_eq, h.isContinuousGaussianAdditive.continuous,
      h.isCompensatedJumpIntegral.isCadlag] with ω hω hg hz
    rw [show (fun t ↦ X t ω) = fun t ↦ b t + G t ω + Z t ω from funext hω]
    exact (h.isCadlag_drift.add hg.isCadlag).add hz
  have hXm : ∀ t, AEMeasurable (X t) P := by
    intro t
    have hZt : AEMeasurable (Z t) P :=
      aemeasurable_of_isCompensatedJumpIntegral h.isExtendedPoissonProcess he
        h.isCompensatedJumpIntegral t
    have hGt : AEMeasurable (G t) P :=
      h.isContinuousGaussianAdditive.isGaussianProcess.aemeasurable t
    have hplus : AEMeasurable (fun ω ↦ b t + G t ω + Z t ω) P :=
      (aemeasurable_const.add hGt).add hZt
    refine hplus.congr ?_
    filter_upwards [h.ae_eq] with ω hω
    exact (hω t).symm
  have hindep : HasIndepIncrements X P :=
    hasIndepIncrements_of_decomposition h he
  have hbjump : ∀ s, 0 < s → pathJump b s = (P.bind η).siteMean s := by
    obtain ⟨⟨b0, hb0cad, hb00, hb0jump⟩, hdec0⟩ :=
      exists_isAdditiveDecomposition_of_indepFun h.isContinuousGaussianAdditive
        h.isExtendedPoissonProcess h.isJumpIntensity h.indepFun
    obtain ⟨X0, Z0, h0⟩ := hdec0 b0 hb0cad hb00 hb0jump
    have hZZ0 : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z0 t ω :=
      ae_eq_of_isCompensatedJumpIntegral he
        h.isCompensatedJumpIntegral h0.isCompensatedJumpIntegral
    intro s hs
    have hgood : ∀ᵐ ω ∂P, pathJump b s = (P.bind η).siteMean s := by
      filter_upwards [h.ae_eq_jumpMeasure, h0.ae_eq_jumpMeasure, h.ae_eq, h0.ae_eq,
        h.isContinuousGaussianAdditive.continuous,
        h.isCompensatedJumpIntegral.isCadlag, h0.isCompensatedJumpIntegral.isCadlag, hZZ0]
        with ω hηX hηX0 hXeq hX0eq hGcont hZcad hZ0cad hZeq
      have hXcadω : IsCadlag fun t ↦ X t ω := by
        rw [show (fun t ↦ X t ω) = fun t ↦ b t + G t ω + Z t ω from funext hXeq]
        exact (h.isCadlag_drift.add hGcont.isCadlag).add hZcad
      have hX0cadω : IsCadlag fun t ↦ X0 t ω := by
        rw [show (fun t ↦ X0 t ω) = fun t ↦ b0 t + G t ω + Z0 t ω from funext hX0eq]
        exact (h0.isCadlag_drift.add hGcont.isCadlag).add hZ0cad
      have hjumpEq : jumpPointMeasure (fun t ↦ X t ω) = jumpPointMeasure (fun t ↦ X0 t ω) := by
        change jumpMeasure X ω = jumpMeasure X0 ω
        rw [← hηX, hηX0]
      have hjumpXeqX0 : pathJump (fun t ↦ X t ω) s = pathJump (fun t ↦ X0 t ω) s :=
        pathJump_eq_of_jumpPointMeasure_eq hXcadω hX0cadω hjumpEq hs
      have hpathX : pathJump (fun t ↦ X t ω) s =
          pathJump b s + pathJump (fun t ↦ Z t ω) s := by
        rw [show (fun t ↦ X t ω) = fun t ↦ b t + G t ω + Z t ω from funext hXeq]
        calc
          pathJump (fun t ↦ (b t + G t ω) + Z t ω) s =
              pathJump (fun t ↦ b t + G t ω) s + pathJump (fun t ↦ Z t ω) s :=
            pathJump_add_of_isCadlag (h.isCadlag_drift.add hGcont.isCadlag) hZcad s
          _ = pathJump b s + pathJump (fun t ↦ Z t ω) s := by
            rw [pathJump_add_of_isCadlag h.isCadlag_drift hGcont.isCadlag s,
              pathJump_eq_zero_of_continuous hGcont s, add_zero]
      have hpathX0 : pathJump (fun t ↦ X0 t ω) s =
          (P.bind η).siteMean s + pathJump (fun t ↦ Z t ω) s := by
        rw [show (fun t ↦ X0 t ω) = fun t ↦ b0 t + G t ω + Z0 t ω from funext hX0eq]
        calc
          pathJump (fun t ↦ (b0 t + G t ω) + Z0 t ω) s =
              pathJump (fun t ↦ b0 t + G t ω) s + pathJump (fun t ↦ Z0 t ω) s :=
            pathJump_add_of_isCadlag (h0.isCadlag_drift.add hGcont.isCadlag) hZ0cad s
          _ = pathJump b0 s + pathJump (fun t ↦ Z0 t ω) s := by
            rw [pathJump_add_of_isCadlag h0.isCadlag_drift hGcont.isCadlag s,
              pathJump_eq_zero_of_continuous hGcont s, add_zero]
          _ = (P.bind η).siteMean s + pathJump (fun t ↦ Z0 t ω) s := by
            rw [hb0jump s hs]
          _ = (P.bind η).siteMean s + pathJump (fun t ↦ Z t ω) s := by
            congr 1
            rw [show (fun t ↦ Z0 t ω) = fun t ↦ Z t ω from funext fun t => (hZeq t).symm]
      have hsum := hpathX.symm.trans (hjumpXeqX0.trans hpathX0)
      exact add_right_cancel hsum
    obtain ⟨ω, hω⟩ := @Filter.Eventually.exists Ω
      (fun _ => pathJump b s = (P.bind η).siteMean s) (ae P)
      (IsProbabilityMeasure.ae_neBot (μ := P)) hgood
    exact hω
  exact ⟨hX0, hXcad, hXm, hindep, hbjump⟩

/-! ### Consequences for one compensated jump integral -/

/-- The increment over `(s, t]` of a compensated jump integral is almost surely a measurable
function of the restriction of the point process to the times in `(s, t]`. -/
theorem exists_measurable_ae_eq_sub_of_isCompensatedJumpIntegral {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsExtendedPoissonProcess η P) {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hZ : IsCompensatedJumpIntegral Z η P)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∃ H : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d), Measurable H ∧
      (fun ω ↦ Z t ω - Z s ω) =ᵐ[P] fun ω ↦ H ((η ω).restrict (Set.Ioc s t ×ˢ Set.univ)) := by
  obtain ⟨e, he⟩ := exists_range_fixedSites hη
  exact exists_measurable_comp_increment hη he hZ hst

/-- A compensated jump integral is almost everywhere measurable at every time, and it has
independent increments. -/
theorem aemeasurable_and_hasIndepIncrements_of_isCompensatedJumpIntegral {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsExtendedPoissonProcess η P) {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hZ : IsCompensatedJumpIntegral Z η P) :
    (∀ t, AEMeasurable (Z t) P) ∧ HasIndepIncrements Z P := by
  obtain ⟨e, he⟩ := exists_range_fixedSites hη
  exact ⟨aemeasurable_of_isCompensatedJumpIntegral hη he hZ, hasIndepIncrements_of_isCompensatedJumpIntegral hη he hZ⟩

/-- Two compensated jump integrals for the same extended Poisson process agree, almost surely at all
times. -/
theorem ae_forall_eq_of_isCompensatedJumpIntegral {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsExtendedPoissonProcess η P) {Z Z' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : IsCompensatedJumpIntegral Z η P) (hZ' : IsCompensatedJumpIntegral Z' η P) : ∀ᵐ ω ∂P, ∀ t, Z t ω = Z' t ω := by
  obtain ⟨e, he⟩ := exists_range_fixedSites hη
  exact ae_eq_of_isCompensatedJumpIntegral he hZ hZ'

end Kallenberg.Internal.LevyProcesses
