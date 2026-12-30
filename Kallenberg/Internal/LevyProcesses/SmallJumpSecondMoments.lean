/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.NonnegativeOrthant
public import Kallenberg.Internal.LevyProcesses.PoissonProcesses
public import Kallenberg.Internal.LevyProcesses.SiteMarks
public import Kallenberg.Internal.LevyProcesses.ConvergenceInMeasure

/-! # Second moments of a compensated jump integral without its large jumps

* `largeJumpIntegral`: the sum of the jumps of norm larger than `1` up to time `t`.
* `memLp_and_integral_zero_sub_largeJumpIntegral`: for an extended Poisson process, the compensated
  jump integral without its large jumps is square integrable with mean zero. The approximating sums,
  without the large jumps, are the sum of a compensated integral of small jumps and of centered
  truncated marks at the fixed sites; both are Cauchy sequences in `L²`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Kallenberg.Internal.LevyProcesses

section LargeJumps

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {d : ℕ} {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}

/-- The sum of the jumps of norm larger than `1` of a jump measure up to time `t`. -/
noncomputable def largeJumpIntegral
    (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) :
    ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) :=
  fun t ω ↦ ∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) t, p.2.val ∂η ω

end LargeJumps

section VarianceSum

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

omit [IsProbabilityMeasure P] in
private lemma evariance_eq_lintegral_sq_of_integral_zero {g : Ω → ℝ}
    (hg : ∫ ω, g ω ∂P = 0) :
    evariance g P = ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂P := by
  simp [evariance, hg]

omit [IsProbabilityMeasure P] in
private lemma integral_coord_eq_zero_of_integral_eq_zero
    {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : Integrable f P)
    (h : ∫ ω, f ω ∂P = 0) (k : Fin d) :
    ∫ ω, f ω k ∂P = 0 := by
  have hh := ContinuousLinearMap.integral_comp_comm (L := (EuclideanSpace.proj (𝕜 := ℝ) k)) hf
  simpa [EuclideanSpace.coe_proj, h] using hh

/-- The square of the `L²` norm of a finite sum of independent centered square-integrable random
vectors is the sum of the squares of their `L²` norms. -/
private lemma lintegral_norm_sum_sq_of_iIndepFun {ι : Type*}
    {f : ι → Ω → EuclideanSpace ℝ (Fin d)} (s : Finset ι)
    (hm : ∀ i, Measurable (f i)) (hind : iIndepFun f P)
    (hmean : ∀ i, ∫ ω, f i ω ∂P = 0) (hL2 : ∀ i, MemLp (f i) 2 P) :
    ∫⁻ ω, ‖∑ i ∈ s, f i ω‖ₑ ^ 2 ∂P =
      ∑ i ∈ s, ∫⁻ ω, ‖f i ω‖ₑ ^ 2 ∂P := by
  have hcoord : ∀ k : Fin d,
      ∫⁻ ω, ‖(∑ i ∈ s, f i ω) k‖ₑ ^ 2 ∂P =
        ∑ i ∈ s, ∫⁻ ω, ‖(f i ω) k‖ₑ ^ 2 ∂P := by
    intro k
    let fk : ι → Ω → ℝ := fun i ω ↦ f i ω k
    have hmk : ∀ i, Measurable (fk i) := fun i ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) k)).continuous.measurable.comp (hm i)
    have hindk : iIndepFun fk P :=
      hind.comp (fun i x ↦ x k) (fun i ↦ ((EuclideanSpace.proj (𝕜 := ℝ) k)).continuous.measurable)
    have hmeank : ∀ i, ∫ ω, fk i ω ∂P = 0 := fun i ↦
      integral_coord_eq_zero_of_integral_eq_zero ((hL2 i).integrable (by norm_num)) (hmean i) k
    have hL2k : ∀ i, MemLp (fk i) 2 P := fun i ↦ by
      simpa [fk, EuclideanSpace.coe_proj] using
        (hL2 i).continuousLinearMap_comp ((EuclideanSpace.proj (𝕜 := ℝ) k))
    have hEv := Kallenberg.Internal.LimitTheorems.evariance_finsetSum (P := P) (ξ := fk) hindk hL2k s
    have hsum_int : ∫ ω, (∑ i ∈ s, fk i ω) ∂P = 0 := by
      rw [integral_finsetSum s (fun i _ ↦ (hL2k i).integrable (by norm_num))]
      simp [hmeank]
    have hLHS : evariance (fun ω ↦ ∑ i ∈ s, fk i ω) P =
        ∫⁻ ω, ‖(∑ i ∈ s, f i ω) k‖ₑ ^ 2 ∂P := by
      rw [evariance_eq_lintegral_sq_of_integral_zero hsum_int]
      congr 1
      funext ω
      simp [fk]
    have hRHS : ∑ i ∈ s, evariance (fk i) P =
        ∑ i ∈ s, ∫⁻ ω, ‖(f i ω) k‖ₑ ^ 2 ∂P := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [evariance_eq_lintegral_sq_of_integral_zero (hmeank i)]
    rw [← hLHS, ← hRHS, hEv]
  have hsum_f_meas : Measurable fun ω ↦ ∑ i ∈ s, f i ω :=
    Finset.measurable_sum s fun i _ ↦ hm i
  have hcoord_meas : ∀ k : Fin d,
      Measurable fun ω ↦ ‖(∑ i ∈ s, f i ω) k‖ₑ ^ 2 := fun k ↦
    (measurable_enorm.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) k)).continuous.measurable.comp hsum_f_meas)).pow_const 2
  calc
    ∫⁻ ω, ‖∑ i ∈ s, f i ω‖ₑ ^ 2 ∂P
        = ∫⁻ ω, ∑ k : Fin d, ‖(∑ i ∈ s, f i ω) k‖ₑ ^ 2 ∂P := by
          refine lintegral_congr fun ω ↦ enorm_sq_eq_sum_coord _
    _ = ∑ k : Fin d, ∫⁻ ω, ‖(∑ i ∈ s, f i ω) k‖ₑ ^ 2 ∂P := by
          rw [lintegral_finsetSum Finset.univ (fun k _ ↦ hcoord_meas k)]
    _ = ∑ k : Fin d, ∑ i ∈ s, ∫⁻ ω, ‖(f i ω) k‖ₑ ^ 2 ∂P := by
          refine Finset.sum_congr rfl fun k _ ↦ hcoord k
    _ = ∑ i ∈ s, ∑ k : Fin d, ∫⁻ ω, ‖(f i ω) k‖ₑ ^ 2 ∂P := Finset.sum_comm
    _ = ∑ i ∈ s, ∫⁻ ω, ‖f i ω‖ₑ ^ 2 ∂P := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          let g : Fin d → Ω → ℝ≥0∞ := fun k ω ↦ ‖(f i ω) k‖ₑ ^ 2
          have hgm : ∀ k ∈ (Finset.univ : Finset (Fin d)), Measurable (g k) := fun k _ ↦ by
            simp only [g]
            exact (measurable_enorm.comp
              ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp (hm i))).pow_const 2
          have hEq : (∑ k : Fin d, ∫⁻ ω, g k ω ∂P) =
              ∫⁻ ω, ∑ k : Fin d, g k ω ∂P :=
            (lintegral_finsetSum Finset.univ hgm).symm
          have hnorm : ∀ ω : Ω, ‖f i ω‖ₑ ^ 2 = ∑ k : Fin d, g k ω := fun ω ↦
            enorm_sq_eq_sum_coord (f i ω)
          simpa [g, hnorm] using hEq

omit [IsProbabilityMeasure P] in
/-- The `L²` norm in terms of the integral of the squared norm. -/
private lemma eLpNorm_two_eq_rpow_lintegral {E : Type*} [NormedAddCommGroup E]
    {f : Ω → E} (hf : AEStronglyMeasurable f P) :
    eLpNorm f 2 P = (∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P) ^ (1 / (2 : ℝ)) := by
  calc
    eLpNorm f 2 P = (∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := by
      simpa [ENNReal.toReal_ofNat] using eLpNorm_eq_lintegral_rpow_enorm_toReal
        (p := (2 : ℝ≥0∞)) (by norm_num) ENNReal.ofNat_ne_top hf
    _ = (∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P) ^ (1 / (2 : ℝ)) := by
      congr 1
      refine lintegral_congr fun ω ↦ ?_
      exact ENNReal.rpow_natCast (‖f ω‖ₑ) 2

end VarianceSum

section ApproxSplit

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

private lemma measure_largeBand_lt_top
    {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hbf : μ.IsBoundedlyFinite) {r : ℝ} (hr0 : 0 < r) (t : ℝ≥0) :
    μ {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) |
      p.1 ∈ Set.Ioc 0 t ∧ r < ‖p.2.val‖} < ∞ := by
  have hb : Bornology.IsBounded
      {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) |
        p.1 ∈ Set.Ioc 0 t ∧ r < ‖p.2.val‖} := by
    have htime : Bornology.IsBounded (Set.Ioc (0 : ℝ≥0) t) := Metric.isBounded_Ioc 0 t
    have hmarks : Bornology.IsBounded {x : JumpVector (EuclideanSpace ℝ (Fin d)) | r < ‖x.val‖} := by
      rw [JumpVector_isBounded_iff]
      exact ⟨r, hr0, fun x hx ↦ le_of_lt hx⟩
    exact (htime.prod hmarks).subset fun p hp ↦ ⟨hp.1, hp.2⟩
  exact hbf.measure_lt_top_of_isBounded hb

/-- The compensated jump sum with approximating sites, after subtracting the large jumps, splits
into its off-site part and its centered truncated fixed-site part. -/
private lemma compensatedJumpSum_sub_largeJump_eq
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsExtendedPoissonProcess η P) (hint : (P.bind η).IsJumpIntensity)
    {F : Finset (P.bind η).fixedSites} {r : ℝ} (hr0 : 0 < r) (t : ℝ≥0)
    {ω : Ω} (hbfω : (η ω).IsBoundedlyFinite)
    (hleω : ∀ s : ℝ≥0, η ω ({s} ×ˢ Set.univ) ≤ 1)
    (hfixEta : ∫ p in fixedSiteSet (P.bind η).fixedSites F ∩
        smallJumps (EuclideanSpace ℝ (Fin d)) t, p.2.val ∂η ω =
      ∑ s ∈ F.filter (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t),
        (if ‖siteMark (d := d) η (s : ℝ≥0) ω‖ ≤ 1 then
          siteMark (d := d) η (s : ℝ≥0) ω else 0))
    (hfixMu : ∫ p in fixedSiteSet (P.bind η).fixedSites F ∩
        smallJumps (EuclideanSpace ℝ (Fin d)) t, p.2.val ∂(P.bind η) =
      ∑ s ∈ F.filter (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t),
        (P.bind η).siteMean (s : ℝ≥0)) :
    compensatedJumpSum (η ω) (P.bind η)
        (approximatingJumps (EuclideanSpace ℝ (Fin d)) (P.bind η).fixedSites
          (F.image Subtype.val) r) t - largeJumpIntegral η t ω
      = (∫ p in {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) |
            p.1 ∈ Set.Ioc 0 t ∧ p.1 ∉ (P.bind η).fixedSites ∧
              r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1}, p.2.val ∂η ω
          - ∫ p in {p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) |
            p.1 ∈ Set.Ioc 0 t ∧ p.1 ∉ (P.bind η).fixedSites ∧
              r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1}, p.2.val ∂(P.bind η))
        + ∑ s ∈ F.filter (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t),
            ((if ‖siteMark (d := d) η (s : ℝ≥0) ω‖ ≤ 1 then
                siteMark (d := d) η (s : ℝ≥0) ω else 0)
              - (P.bind η).siteMean (s : ℝ≥0)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ := P.bind η
  let D := μ.fixedSites
  let A := approximatingJumps E D (F.image Subtype.val) r
  let Boff : Set (ℝ≥0 × JumpVector E) :=
    {p | p.1 ∈ Set.Ioc 0 t ∧ p.1 ∉ D ∧ r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1}
  let Bfix : Set (ℝ≥0 × JumpVector E) := fixedSiteSet D F ∩ smallJumps E t
  have hD0 : (0 : ℝ≥0) ∉ D := by
    intro hmem
    have hpos : 0 < μ ({0} ×ˢ Set.univ) := hmem
    rw [show μ ({0} ×ˢ Set.univ) = 0 from hint.measure_zero] at hpos
    exact (lt_irrefl 0) hpos
  have hAt : A ∩ smallJumps E t = Boff ∪ Bfix := by
    ext p
    have hpAdef : p ∈ A ↔
        (p.1 ∈ D ∧ p.1 ∈ F.image Subtype.val) ∨ (p.1 ∉ D ∧ r < ‖p.2.val‖) := by
      simp [A, approximatingJumps]
    have hpBfix : p ∈ Bfix ↔
        p.1 ∈ F.image Subtype.val ∧ p.1 ∈ Set.Ioc 0 t ∧ ‖p.2.val‖ ≤ 1 := by
      constructor
      · rintro ⟨hfix, hpIoc, hpnorm⟩
        have hfix' := hfix
        unfold fixedSiteSet at hfix'
        rcases Set.mem_iUnion₂.mp hfix' with ⟨s, hsF, hps⟩
        have hp1 : p.1 = (s : ℝ≥0) := by simpa using hps.1
        exact ⟨Finset.mem_image.mpr ⟨s, hsF, hp1.symm⟩, hpIoc, hpnorm⟩
      · rintro ⟨hpF, hpIoc, hpnorm⟩
        refine ⟨?_, hpIoc, hpnorm⟩
        unfold fixedSiteSet
        rcases Finset.mem_image.mp hpF with ⟨s, hsF, hs⟩
        exact Set.mem_iUnion₂.mpr ⟨s, hsF, by simp [hs]⟩
    have hpBoff : p ∈ Boff ↔
        p.1 ∈ Set.Ioc 0 t ∧ p.1 ∉ D ∧ r < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1 := Iff.rfl
    rw [Set.mem_inter_iff, Set.mem_union, hpAdef, hpBoff, hpBfix]
    by_cases hpD : p.1 ∈ D
    · constructor
      · rintro ⟨(⟨_, hpF⟩ | ⟨hpnot, _⟩), hS⟩
        · right
          exact ⟨hpF, hS.1, hS.2⟩
        · exact absurd hpD hpnot
      · rintro (hB | hF)
        · exact absurd hpD hB.2.1
        · exact ⟨Or.inl ⟨hpD, hF.1⟩, ⟨hF.2.1, hF.2.2⟩⟩
    · constructor
      · rintro ⟨(⟨hpD', _⟩ | ⟨hpnot, hr⟩), hS⟩
        · exact absurd hpD' hpD
        · left
          exact ⟨hS.1, hpnot, hr, hS.2⟩
      · rintro (hB | hF)
        · exact ⟨Or.inr ⟨hB.2.1, hB.2.2.1⟩, ⟨hB.1, hB.2.2.2⟩⟩
        · have hpD' : p.1 ∈ D := by
            rcases Finset.mem_image.mp hF.1 with ⟨s, _, hs⟩
            exact hs ▸ s.2
          exact absurd hpD' hpD
  have hdisj : Disjoint Boff Bfix := by
    refine Set.disjoint_left.2 fun p hpB hpF ↦ hpB.2.1 ?_
    have hfix := hpF.1
    unfold fixedSiteSet at hfix
    rcases Set.mem_iUnion₂.mp hfix with ⟨s, _, hps⟩
    have hp1 : p.1 = (s : ℝ≥0) := by simpa using hps.1
    exact hp1 ▸ s.2
  have hDmeas : MeasurableSet D :=
    (Kallenberg.Internal.PointProcesses.countable_fixedSites
      hη.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure).measurableSet
  have hnorm : Measurable fun p : ℝ≥0 × JumpVector E ↦ ‖p.2.val‖ :=
    measurable_norm.comp (JumpVector.measurable_val.comp measurable_snd)
  have hBoff_meas : MeasurableSet Boff := by
    dsimp only [Boff]
    exact (measurableSet_Ioc.preimage measurable_fst).inter
      (((hDmeas.compl).preimage measurable_fst).inter
        ((measurableSet_lt measurable_const hnorm).inter
          (measurableSet_le hnorm measurable_const)))
  have hsmall_meas : MeasurableSet (smallJumps E t) :=
    (measurableSet_Ioc.preimage measurable_fst).inter
      (measurableSet_le hnorm measurable_const)
  have hBfix_meas : MeasurableSet Bfix := by
    dsimp only [Bfix, fixedSiteSet]
    refine (MeasurableSet.biUnion F.countable_toSet fun s _ ↦ ?_).inter hsmall_meas
    exact (measurableSet_singleton (s : ℝ≥0)).prod MeasurableSet.univ
  have hμle : ∀ s : ℝ≥0, μ ({s} ×ˢ Set.univ) ≤ 1 :=
    (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_and_fibre_le_one_of_isExtendedPoissonProcess hη).2
  have hμbf : μ.IsBoundedlyFinite :=
    (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_and_fibre_le_one_of_isExtendedPoissonProcess hη).1
  have hBoff_fin_eta : η ω Boff < ∞ := by
    refine lt_of_le_of_lt (measure_mono ?_) (measure_largeBand_lt_top hbfω hr0 t)
    intro p hp
    exact ⟨hp.1, hp.2.2.1⟩
  have hBoff_fin_mu : μ Boff < ∞ := by
    refine lt_of_le_of_lt (measure_mono ?_) (measure_largeBand_lt_top hμbf hr0 t)
    intro p hp
    exact ⟨hp.1, hp.2.2.1⟩
  have hBfix_fin_eta : η ω Bfix < ∞ := by
    have hle := measure_fixedSiteSet_le_card (ρ := η ω) hleω F
    exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) (lt_of_le_of_lt hle (by simp))
  have hBfix_fin_mu : μ Bfix < ∞ := by
    have hle := measure_fixedSiteSet_le_card (ρ := μ) hμle F
    exact lt_of_le_of_lt (measure_mono Set.inter_subset_left) (lt_of_le_of_lt hle (by simp))
  have hval_meas : AEStronglyMeasurable
      (fun p : ℝ≥0 × JumpVector E ↦ p.2.val) (η ω) :=
    (JumpVector.measurable_val.comp measurable_snd).aestronglyMeasurable
  have hval_meas_mu : AEStronglyMeasurable
      (fun p : ℝ≥0 × JumpVector E ↦ p.2.val) μ :=
    (JumpVector.measurable_val.comp measurable_snd).aestronglyMeasurable
  have hBoff_int_eta : IntegrableOn (fun p : ℝ≥0 × JumpVector E ↦ p.2.val) Boff (η ω) :=
    integrableOn_of_norm_le_one hBoff_meas hBoff_fin_eta hval_meas.restrict
      (fun p hp ↦ hp.2.2.2)
  have hBfix_int_eta : IntegrableOn (fun p : ℝ≥0 × JumpVector E ↦ p.2.val) Bfix (η ω) :=
    integrableOn_of_norm_le_one hBfix_meas hBfix_fin_eta hval_meas.restrict
      (fun p hp ↦ hp.2.2)
  have hBoff_int_mu : IntegrableOn (fun p : ℝ≥0 × JumpVector E ↦ p.2.val) Boff μ :=
    integrableOn_of_norm_le_one hBoff_meas hBoff_fin_mu hval_meas_mu.restrict
      (fun p hp ↦ hp.2.2.2)
  have hBfix_int_mu : IntegrableOn (fun p : ℝ≥0 × JumpVector E ↦ p.2.val) Bfix μ :=
    integrableOn_of_norm_le_one hBfix_meas hBfix_fin_mu hval_meas_mu.restrict
      (fun p hp ↦ hp.2.2)
  have hsplit_eta : ∫ p in A ∩ smallJumps E t, p.2.val ∂η ω =
      (∫ p in Boff, p.2.val ∂η ω) + ∫ p in Bfix, p.2.val ∂η ω := by
    rw [hAt]
    exact setIntegral_union hdisj hBfix_meas hBoff_int_eta hBfix_int_eta
  have hsplit_mu : ∫ p in A ∩ smallJumps E t, p.2.val ∂μ =
      (∫ p in Boff, p.2.val ∂μ) + ∫ p in Bfix, p.2.val ∂μ := by
    rw [hAt]
    exact setIntegral_union hdisj hBfix_meas hBoff_int_mu hBfix_int_mu
  have hcalc : compensatedJumpSum (η ω) μ A t - largeJumpIntegral η t ω =
      (∫ p in A ∩ smallJumps E t, p.2.val ∂η ω) -
        ∫ p in A ∩ smallJumps E t, p.2.val ∂μ := by
    simp only [compensatedJumpSum, largeJumpIntegral, E, A]
    abel
  rw [hcalc, hsplit_eta, hsplit_mu]
  have hfixdiff : (∫ p in Bfix, p.2.val ∂η ω) - ∫ p in Bfix, p.2.val ∂μ =
      ∑ s ∈ F.filter (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t),
        ((if ‖siteMark (d := d) η (s : ℝ≥0) ω‖ ≤ 1 then
            siteMark (d := d) η (s : ℝ≥0) ω else 0) - μ.siteMean (s : ℝ≥0)) := by
    dsimp only [Bfix, D, E]
    rw [hfixEta, hfixMu, Finset.sum_sub_distrib]
  have hgroup : (∫ p in Boff, p.2.val ∂η ω) + ∫ p in Bfix, p.2.val ∂η ω -
        (∫ p in Boff, p.2.val ∂μ + ∫ p in Bfix, p.2.val ∂μ) =
      ((∫ p in Boff, p.2.val ∂η ω) - ∫ p in Boff, p.2.val ∂μ) +
        ((∫ p in Bfix, p.2.val ∂η ω) - ∫ p in Bfix, p.2.val ∂μ) := by
    abel
  rw [hgroup, hfixdiff]

end ApproxSplit

section SmallJumps

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- The jumps of size at most `R` up to time `t`. -/
private def smallBallSet (d : ℕ) (R : ℝ) (t : ℝ≥0) :
    Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) :=
  {p | p.1 ∈ Set.Ioc 0 t ∧ ‖p.2.val‖ ≤ R}

/-- The compensated integral of the small jumps with `r < |x| ≤ 1`. -/
private noncomputable def smallJumpCompensated
    (η' : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
    (μ' : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (r : ℝ) (t : ℝ≥0) :
    Ω → EuclideanSpace ℝ (Fin d) :=
  fun ω ↦ (∫ p in jumpShell (EuclideanSpace ℝ (Fin d)) r t, p.2.val ∂η' ω) -
    ∫ p in jumpShell (EuclideanSpace ℝ (Fin d)) r t, p.2.val ∂μ'

private lemma integrableOn_sq_smallBall
    {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} {t : ℝ≥0}
    (h2 : ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ < ∞)
    {R : ℝ} (hR1 : R ≤ 1) :
    IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ ‖p.2.val‖ ^ 2)
      (smallBallSet d R t) μ :=
  integrableOn_norm_sq_of_norm_le_one h2 fun _ hp ↦ ⟨hp.1, hp.2.trans hR1⟩

omit [IsProbabilityMeasure P] in
private lemma eLpNorm_smallJumpCompensated
    {η' : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {μ' : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη' : IsPoissonProcess η' μ' P) (hμ'bf : μ'.IsBoundedlyFinite)
    (h2 : ∀ t : ℝ≥0, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ' < ∞)
    {r : ℝ} (hr0 : 0 < r) (t : ℝ≥0) :
    eLpNorm (smallJumpCompensated η' μ' r t) 2 P =
      ENNReal.ofReal (Real.sqrt (∫ p in jumpShell (EuclideanSpace ℝ (Fin d)) r t, ‖p.2.val‖ ^ 2 ∂μ')) := by
  have hA : MeasurableSet (jumpShell (EuclideanSpace ℝ (Fin d)) r t) := measurableSet_jumpShell _ r t
  have hμA : μ' (jumpShell (EuclideanSpace ℝ (Fin d)) r t) ≠ ∞ :=
    ne_of_lt (hμ'bf.measure_lt_top_of_isBounded (isBounded_jumpShell _ hr0 t))
  have hval : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val :=
    JumpVector.measurable_val.comp measurable_snd
  have hint := setLIntegral_enorm_sq_lt_top (h2 t) (A := jumpShell (EuclideanSpace ℝ (Fin d)) r t)
    fun _ hp ↦ ⟨hp.1, hp.2.2⟩
  have h := eLpNorm_poissonIntegral_sub_integral hη' hA hμA hval hint
  change eLpNorm (fun ω ↦ (∫ p in jumpShell (EuclideanSpace ℝ (Fin d)) r t, p.2.val ∂η' ω) -
    ∫ p in jumpShell (EuclideanSpace ℝ (Fin d)) r t, p.2.val ∂μ') 2 P = _
  exact h

private lemma integral_smallJumpCompensated_eq_zero
    {η' : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {μ' : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη' : IsPoissonProcess η' μ' P) (hμ'bf : μ'.IsBoundedlyFinite)
    {r : ℝ} (hr0 : 0 < r) (t : ℝ≥0) :
    ∫ ω, smallJumpCompensated η' μ' r t ω ∂P = 0 := by
  let A := jumpShell (EuclideanSpace ℝ (Fin d)) r t
  have hA : MeasurableSet A := measurableSet_jumpShell _ r t
  have hf : IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val) A μ' := by
    refine integrableOn_of_norm_le_one hA
      (hμ'bf.measure_lt_top_of_isBounded (isBounded_jumpShell _ hr0 t))
      ((JumpVector.measurable_val.comp measurable_snd).aestronglyMeasurable.restrict) ?_
    intro p hp
    exact hp.2.2
  have hcomp := integral_setIntegral_poisson hη' hA hf
  have hconst : Integrable (fun _ : Ω ↦ ∫ p in A, p.2.val ∂μ') P := integrable_const _
  have hEq : ∫ ω, smallJumpCompensated η' μ' r t ω ∂P =
      ∫ ω, ((∫ p in A, p.2.val ∂η' ω) - ∫ p in A, p.2.val ∂μ') ∂P := by
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    rfl
  rw [hEq, integral_sub hcomp.1 hconst, hcomp.2]
  simp

private lemma ae_integrableOn_smallJumpSet
    {η' : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {μ' : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη' : IsPoissonProcess η' μ' P) (hμ'bf : μ'.IsBoundedlyFinite)
    {r : ℝ} (hr0 : 0 < r) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, IntegrableOn (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (jumpShell (EuclideanSpace ℝ (Fin d)) r t) (η' ω) := by
  let _ : μ'.IsBoundedlyFinite := hμ'bf
  have hpt : IsPointProcess η' P :=
    Kallenberg.Internal.PointProcesses.isPointProcess_of_isPoissonProcess hη'
  filter_upwards [hpt.ae_isBoundedlyFinite] with ω hbfω
  refine integrableOn_of_norm_le_one (measurableSet_jumpShell _ r t)
    (hbfω.measure_lt_top_of_isBounded (isBounded_jumpShell _ hr0 t))
    ((JumpVector.measurable_val.comp measurable_snd).aestronglyMeasurable.restrict) ?_
  intro p hp
  exact hp.2.2

private lemma eLpNorm_smallJumpCompensated_sub_le
    {η' : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {μ' : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη' : IsPoissonProcess η' μ' P) (hμ'bf : μ'.IsBoundedlyFinite)
    (h2 : ∀ t : ℝ≥0, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ' < ∞)
    {r r' : ℝ} (hr0 : 0 < r) (hrr' : r ≤ r') (hr'1 : r' ≤ 1) (t : ℝ≥0) :
    eLpNorm (smallJumpCompensated η' μ' r t - smallJumpCompensated η' μ' r' t) 2 P ≤
      ENNReal.ofReal (Real.sqrt (∫ p in smallBallSet d r' t, ‖p.2.val‖ ^ 2 ∂μ')) := by
  let A := jumpShell (EuclideanSpace ℝ (Fin d)) r t
  let A' := jumpShell (EuclideanSpace ℝ (Fin d)) r' t
  let B := A \ A'
  have hr'0 : 0 < r' := lt_of_lt_of_le hr0 hrr'
  have hA : MeasurableSet A := measurableSet_jumpShell _ r t
  have hA' : MeasurableSet A' := measurableSet_jumpShell _ r' t
  have hB : MeasurableSet B := hA.diff hA'
  have hsub : A' ⊆ A := by
    intro p hp
    exact ⟨hp.1, lt_of_le_of_lt hrr' hp.2.1, hp.2.2⟩
  have hB_subset : B ⊆ smallBallSet d r' t := by
    intro p hp
    have hpA := hp.1
    have hpnot := hp.2
    have hle : ‖p.2.val‖ ≤ r' := by
      by_contra hgt
      exact hpnot ⟨hpA.1, lt_of_not_ge hgt, hpA.2.2⟩
    exact ⟨hpA.1, hle⟩
  have hInt_mu : ∀ s : ℝ, 0 < s → IntegrableOn
      (fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val)
      (jumpShell (EuclideanSpace ℝ (Fin d)) s t) μ' := by
    intro s hs
    refine integrableOn_of_norm_le_one (measurableSet_jumpShell _ s t)
      (hμ'bf.measure_lt_top_of_isBounded (isBounded_jumpShell _ hs t))
      ((JumpVector.measurable_val.comp measurable_snd).aestronglyMeasurable.restrict) ?_
    intro p hp
    exact hp.2.2
  have hband_eq : (smallJumpCompensated η' μ' r t - smallJumpCompensated η' μ' r' t) =ᵐ[P]
      fun ω ↦ (∫ p in B, p.2.val ∂η' ω) - ∫ p in B, p.2.val ∂μ' := by
    filter_upwards [ae_integrableOn_smallJumpSet hη' hμ'bf hr0 t,
      ae_integrableOn_smallJumpSet hη' hμ'bf hr'0 t] with ω hω hω'
    have hμA := hInt_mu r hr0
    have hμA' := hInt_mu r' hr'0
    have hsdiff_eta : ∫ p in B, p.2.val ∂η' ω =
        (∫ p in A, p.2.val ∂η' ω) - ∫ p in A', p.2.val ∂η' ω :=
      setIntegral_sdiff hA' hω hsub
    have hsdiff_mu : ∫ p in B, p.2.val ∂μ' =
        (∫ p in A, p.2.val ∂μ') - ∫ p in A', p.2.val ∂μ' :=
      setIntegral_sdiff hA' hμA hsub
    change smallJumpCompensated η' μ' r t ω - smallJumpCompensated η' μ' r' t ω =
      (∫ p in B, p.2.val ∂η' ω) - ∫ p in B, p.2.val ∂μ'
    have hL : smallJumpCompensated η' μ' r t ω =
        (∫ p in jumpShell (EuclideanSpace ℝ (Fin d)) r t, p.2.val ∂η' ω) -
          ∫ p in jumpShell (EuclideanSpace ℝ (Fin d)) r t, p.2.val ∂μ' := rfl
    have hR : smallJumpCompensated η' μ' r' t ω =
        (∫ p in jumpShell (EuclideanSpace ℝ (Fin d)) r' t, p.2.val ∂η' ω) -
          ∫ p in jumpShell (EuclideanSpace ℝ (Fin d)) r' t, p.2.val ∂μ' := rfl
    have hB_eq : B = jumpShell (EuclideanSpace ℝ (Fin d)) r t \ jumpShell (EuclideanSpace ℝ (Fin d)) r' t := rfl
    rw [hB_eq, hL, hR, hsdiff_eta, hsdiff_mu]
    abel
  have hBand_eLpNorm : eLpNorm
      (fun ω ↦ (∫ p in B, p.2.val ∂η' ω) - ∫ p in B, p.2.val ∂μ') 2 P =
      ENNReal.ofReal (Real.sqrt (∫ p in B, ‖p.2.val‖ ^ 2 ∂μ')) := by
    have hμB : μ' B ≠ ∞ :=
      ne_of_lt (hμ'bf.measure_lt_top_of_isBounded
        ((isBounded_jumpShell _ hr0 t).subset Set.sdiff_subset))
    have hval : Measurable fun p : ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)) ↦ p.2.val :=
      JumpVector.measurable_val.comp measurable_snd
    have hint : ∫⁻ p in B, ‖p.2.val‖ₑ ^ 2 ∂μ' < ∞ :=
      lt_of_le_of_lt (lintegral_mono_set Set.sdiff_subset)
        (setLIntegral_enorm_sq_lt_top (h2 t) fun _ hp ↦ ⟨hp.1, hp.2.2⟩)
    exact eLpNorm_poissonIntegral_sub_integral hη' hB hμB hval hint
  rw [eLpNorm_congr_ae hband_eq, hBand_eLpNorm]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  exact setIntegral_mono_set (integrableOn_sq_smallBall (d := d) (h2 t) hr'1)
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun p hp ↦ hB_subset hp)

end SmallJumps

section FixedPart

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}

/-- The jump mark at a site, truncated to size at most one. -/
private noncomputable def truncSiteMark
    (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (s : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  if ‖siteMark (d := d) η s ω‖ ≤ 1 then siteMark (d := d) η s ω else 0

omit [IsProbabilityMeasure P] in
private lemma measurable_truncSiteMark (hη : IsExtendedPoissonProcess η P) (s : ℝ≥0) :
    Measurable (truncSiteMark (d := d) η s) := by
  classical
  refine Measurable.ite ?_ (measurable_siteMark hη s) measurable_const
  exact (measurableSet_le (measurable_norm.comp (measurable_siteMark hη s)) measurable_const)

private lemma truncSiteMark_eq_indicator (s : ℝ≥0) :
    truncSiteMark (d := d) η s =
      {ω : Ω | ‖siteMark (d := d) η s ω‖ ≤ 1}.indicator (siteMark (d := d) η s) := by
  classical
  funext ω
  unfold truncSiteMark
  by_cases h : ‖siteMark (d := d) η s ω‖ ≤ 1
  · simp [h, Set.indicator_of_mem]
  · have hnot : ω ∉ {ω : Ω | ‖siteMark (d := d) η s ω‖ ≤ 1} := h
    simp [h, Set.indicator_of_notMem, hnot]

/-- The finite sum of centered truncated jump marks at a finite set of fixed sites. -/
private noncomputable def fixedTruncSum
    (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
    (F : Finset (P.bind η).fixedSites) (t : ℝ≥0) : Ω → EuclideanSpace ℝ (Fin d) :=
  fun ω ↦ ∑ s ∈ F.filter (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t),
    ((if ‖siteMark (d := d) η (s : ℝ≥0) ω‖ ≤ 1 then
        siteMark (d := d) η (s : ℝ≥0) ω else 0)
      - (P.bind η).siteMean (s : ℝ≥0))

omit [IsProbabilityMeasure P] in
private lemma fixedTruncSum_eq_sum_truncSiteMark
    (F : Finset (P.bind η).fixedSites) (t : ℝ≥0) :
    fixedTruncSum (d := d) η F t = fun ω ↦
      ∑ s ∈ F.filter (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t),
        (truncSiteMark (d := d) η (s : ℝ≥0) ω - (P.bind η).siteMean (s : ℝ≥0)) := by
  funext ω
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp [truncSiteMark]

omit [IsProbabilityMeasure P] in
private lemma measurable_fixedTruncSum (hη : IsExtendedPoissonProcess η P)
    (F : Finset (P.bind η).fixedSites) (t : ℝ≥0) :
    Measurable (fixedTruncSum (d := d) η F t) := by
  classical
  refine Finset.measurable_sum _ fun s _ ↦ ?_
  refine Measurable.sub_const ?_ _
  exact Measurable.ite
    (measurableSet_le (measurable_norm.comp (measurable_siteMark hη (s : ℝ≥0))) measurable_const)
    (measurable_siteMark hη (s : ℝ≥0)) measurable_const

private lemma unitTruncVariance_siteMark_eq (hη : IsExtendedPoissonProcess η P) (s : ℝ≥0) :
    unitTruncVariance (siteMark (d := d) η s) P =
      ∫⁻ ω, ‖truncSiteMark (d := d) η s ω - (P.bind η).siteMean s‖ₑ ^ 2 ∂P := by
  rw [unitTruncVariance, ← siteMean_eq_truncMeanOf (η := η) hη s]
  refine lintegral_congr fun ω ↦ ?_
  rw [show ({ω : Ω | ‖siteMark (d := d) η s ω‖ ≤ 1}.indicator (siteMark (d := d) η s) ω) =
      truncSiteMark (d := d) η s ω by
    rw [truncSiteMark_eq_indicator]]

private lemma memLp_and_integral_zero_truncSiteMark_sub (hη : IsExtendedPoissonProcess η P)
    (s : ℝ≥0) (huv : unitTruncVariance (siteMark (d := d) η s) P < ∞) :
    MemLp (fun ω ↦ truncSiteMark (d := d) η s ω - (P.bind η).siteMean s) 2 P ∧
      ∫ ω, (truncSiteMark (d := d) η s ω - (P.bind η).siteMean s) ∂P = 0 := by
  let W : Ω → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ truncSiteMark (d := d) η s ω - (P.bind η).siteMean s
  have hmeasT : Measurable (truncSiteMark (d := d) η s) := measurable_truncSiteMark hη s
  have hmeasW : AEStronglyMeasurable W P := (hmeasT.sub measurable_const).aestronglyMeasurable
  have hlin : ∫⁻ ω, ‖W ω‖ₑ ^ 2 ∂P < ∞ := by
    rw [show (fun ω ↦ ‖W ω‖ₑ ^ 2) =
        fun ω ↦ ‖truncSiteMark (d := d) η s ω - (P.bind η).siteMean s‖ₑ ^ 2 by rfl]
    rw [← unitTruncVariance_siteMark_eq (η := η) hη s]
    exact huv
  have hWlp : MemLp W 2 P := memLp_two_of_lintegral_enorm_sq_lt_top hmeasW hlin
  have hWint : Integrable W P := hWlp.integrable (by norm_num)
  have htrunc_int : Integrable (truncSiteMark (d := d) η s) P := by
    have hEq : truncSiteMark (d := d) η s = fun ω ↦ W ω + (P.bind η).siteMean s := by
      funext ω
      simp [W]
    rw [hEq]
    exact hWint.add (integrable_const _)
  have hmean_trunc : ∫ ω, truncSiteMark (d := d) η s ω ∂P = (P.bind η).siteMean s := by
    have hs : MeasurableSet {ω : Ω | ‖siteMark (d := d) η s ω‖ ≤ 1} :=
      measurableSet_le (measurable_norm.comp (measurable_siteMark hη s)) measurable_const
    have h1 : ∫ ω, truncSiteMark (d := d) η s ω ∂P =
        ∫ ω in {ω : Ω | ‖siteMark (d := d) η s ω‖ ≤ 1}, siteMark (d := d) η s ω ∂P := by
      rw [truncSiteMark_eq_indicator (d := d) (η := η) s]
      exact integral_indicator hs
    rw [h1]
    exact (siteMean_eq_truncMeanOf (η := η) hη s).symm
  have hWzero : ∫ ω, W ω ∂P = 0 := by
    have hsub := integral_sub htrunc_int (integrable_const ((P.bind η).siteMean s) : Integrable (fun _ : Ω ↦ (P.bind η).siteMean s) P)
    have hEq : W = fun ω ↦ truncSiteMark (d := d) η s ω - (P.bind η).siteMean s := rfl
    rw [hEq, integral_sub htrunc_int (integrable_const _), hmean_trunc]
    simp
  exact ⟨hWlp, hWzero⟩

private lemma summable_unitTruncVariance_siteMark (hη : IsExtendedPoissonProcess η P)
    (hint : (P.bind η).IsJumpIntensity) (t : ℝ≥0) :
    ∑' s : {s : (P.bind η).fixedSites // (s : ℝ≥0) ≤ t},
      unitTruncVariance (siteMark (d := d) η (s : ℝ≥0)) P < ∞ := by
  refine lt_of_le_of_lt ?_ (tsum_siteSpread_lt_top (η := η) hη hint t)
  refine ENNReal.tsum_le_tsum fun s ↦ ?_
  simp

end FixedPart

section ScalarHelpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma lintegral_restrict_prod_compl_eq {S : Type*} [MeasurableSpace S]
    {ρ : Measure S} {Dc A : Set S} (hA : MeasurableSet A) (f : S → ℝ≥0∞) :
    ∫⁻ p in A, f p ∂(ρ.restrict Dc) = ∫⁻ p in A ∩ Dc, f p ∂ρ := by
  rw [Measure.restrict_restrict hA]

end ScalarHelpers

section FinsetDApprox

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}

private lemma eventually_subset_fn {D : Set ℝ≥0} {Fn : ℕ → Finset D}
    (hFmono : Monotone Fn) (hFcover : ∀ s : D, ∃ n, s ∈ Fn n) (F0 : Finset ℝ≥0) :
    ∀ᶠ n in atTop, ∀ s ∈ F0, s ∈ D → s ∈ (Fn n).image Subtype.val := by
  classical
  let n0 : {x // x ∈ F0} → ℕ := fun x ↦
    if h : (x : ℝ≥0) ∈ D then (hFcover ⟨x, h⟩).choose else 0
  let N : ℕ := (Finset.univ.sup n0) + 1
  refine Filter.eventually_atTop.2 ⟨N, fun n hn s hsF hsD ↦ ?_⟩
  let x : {x // x ∈ F0} := ⟨s, hsF⟩
  have hx : (x : ℝ≥0) ∈ D := hsD
  have hch := (hFcover ⟨s, hsD⟩).choose_spec
  have hn0 : n0 x = (hFcover ⟨s, hsD⟩).choose := by
    simp [n0, hx]
  have hle : n0 x ≤ Finset.univ.sup n0 :=
    Finset.le_sup (f := n0) (Finset.mem_univ x)
  have hmem : ⟨s, hsD⟩ ∈ Fn (n0 x) := by
    rw [hn0]
    exact hch
  have hsub : (Fn (n0 x)).image Subtype.val ⊆ (Fn n).image Subtype.val :=
    Finset.image_subset_image (hFmono (by omega))
  exact hsub (Finset.mem_image.mpr ⟨⟨s, hsD⟩, hmem, rfl⟩)

omit [IsProbabilityMeasure P] in
private lemma tendstoInMeasure_approxSeq_finsetD
    {Fn : ℕ → Finset (P.bind η).fixedSites}
    (hFmono : Monotone Fn) (hFcover : ∀ s : (P.bind η).fixedSites, ∃ n, s ∈ Fn n)
    {t : ℝ≥0} {L : Ω → EuclideanSpace ℝ (Fin d)}
    (hT : TendstoInMeasure P
      (fun q : Finset ℝ≥0 × ℝ => fun ω =>
        compensatedJumpSum (η ω) (P.bind η)
          (approximatingJumps (EuclideanSpace ℝ (Fin d)) (P.bind η).fixedSites q.1 q.2) t)
      (atTop ×ˢ 𝓝[>] (0 : ℝ)) L) :
    TendstoInMeasure P
      (fun n => fun ω =>
        compensatedJumpSum (η ω) (P.bind η)
          (approximatingJumps (EuclideanSpace ℝ (Fin d)) (P.bind η).fixedSites
            ((Fn n).image Subtype.val) (approxRadius n)) t)
      atTop L := by
  rw [tendstoInMeasure_iff_enorm] at hT ⊢
  intro ε hε hεtop
  have hTε := hT ε hε hεtop
  rw [ENNReal.tendsto_nhds_zero] at hTε ⊢
  intro δ hδ
  obtain ⟨s1, hs1, s2, hs2, hsub⟩ := Filter.eventually_prod_iff.1 (hTε δ hδ)
  obtain ⟨F0, hF0⟩ := Filter.mem_atTop_sets.1 hs1
  obtain ⟨r0, hr0, hr0sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hs2
  filter_upwards [eventually_subset_fn hFmono hFcover F0,
    (tendsto_approxRadius.eventually (Iio_mem_nhds hr0)),
    Filter.eventually_ge_atTop 0] with n hnsub hnrad _
  have hrad : approxRadius n ∈ Set.Ioo (0 : ℝ) r0 :=
    ⟨approxRadius_pos n, hnrad⟩
  have hmeas : P {x | ε ≤
      ‖compensatedJumpSum (η x) (P.bind η)
          (approximatingJumps (EuclideanSpace ℝ (Fin d)) (P.bind η).fixedSites
            (F0 ∪ (Fn n).image Subtype.val) (approxRadius n)) t - L x‖ₑ} ≤ δ :=
    hsub (hF0 (F0 ∪ (Fn n).image Subtype.val) Finset.subset_union_left) (hr0sub hrad)
  rw [approximatingJumps_union_eq (h := hnsub)]
  exact hmeas

private lemma exists_finset_subtype_of_finsetD
    {D : Set ℝ≥0} (Fn : ℕ → Finset D) (hFtop : Tendsto Fn atTop atTop) (t : ℝ≥0) :
    ∃ Ft : ℕ → Finset {s : D // (s : ℝ≥0) ≤ t},
      (∀ n (s : {s : D // (s : ℝ≥0) ≤ t}), s ∈ Ft n ↔ (s.1 : D) ∈ Fn n) ∧
      Tendsto Ft atTop atTop := by
  classical
  let Ft : ℕ → Finset {s : D // (s : ℝ≥0) ≤ t} := fun n =>
    (Fn n).preimage (fun s : {s : D // (s : ℝ≥0) ≤ t} => s.1)
      (fun a _ b _ h ↦ Subtype.ext h)
  refine ⟨Ft, fun n s ↦ Finset.mem_preimage, ?_⟩
  refine tendsto_atTop.2 fun S ↦ ?_
  have hS : ∀ᶠ n in atTop, S.image (fun s : {s : D // (s : ℝ≥0) ≤ t} => s.1) ⊆ Fn n :=
    hFtop.eventually (eventually_ge_atTop (S.image (fun s : {s : D // (s : ℝ≥0) ≤ t} => s.1)))
  filter_upwards [hS] with n hn s hs
  rw [show s ∈ Ft n ↔ (s.1 : D) ∈ Fn n from Finset.mem_preimage]
  exact hn (Finset.mem_image.mpr ⟨s, hs, rfl⟩)

end FinsetDApprox

section VPart

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}

private lemma finset_sum_le_tsum_compl {α : Type*} [DecidableEq α] {f : α → ℝ≥0∞}
    {S T : Finset α} (hdisj : ∀ x, x ∈ S → x ∈ T → False) :
    ∑ x ∈ S, f x ≤ ∑' x : {x // x ∉ T}, f x := by
  classical
  let φ : S → {x // x ∉ T} := fun x ↦
    ⟨x.1, fun hxT ↦ hdisj x.1 x.2 hxT⟩
  have hφ : Function.Injective φ := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : {x // x ∉ T} ↦ (z.1 : α)) h)
  have h1 : ∑ x ∈ S, f x = ∑ y ∈ (Finset.univ : Finset S).image φ, f y.1 := by
    rw [Finset.sum_image (fun x _ y _ h ↦ hφ h)]
    exact (Finset.sum_attach S f).symm
  rw [h1]
  exact ENNReal.sum_le_tsum _

private lemma lintegral_norm_fixedSum_le_tail
    (hη : IsExtendedPoissonProcess η P) (hint : (P.bind η).IsJumpIntensity)
    {Fn : ℕ → Finset (P.bind η).fixedSites}
    {t : ℝ≥0} {Ft : ℕ → Finset {s : (P.bind η).fixedSites // (s : ℝ≥0) ≤ t}}
    (hFt_mem : ∀ n (s : {s : (P.bind η).fixedSites // (s : ℝ≥0) ≤ t}),
      s ∈ Ft n ↔ (s.1 : (P.bind η).fixedSites) ∈ Fn n)
    {m n : ℕ} :
    ∫⁻ ω, ‖∑ s ∈ ((Fn m \ Fn n).filter
        (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t)),
        (truncSiteMark (d := d) η (s : ℝ≥0) ω - (P.bind η).siteMean (s : ℝ≥0))‖ₑ ^ 2 ∂P
      ≤ ∑' x : {s : {s : (P.bind η).fixedSites // (s : ℝ≥0) ≤ t} // s ∉ Ft n},
          unitTruncVariance (siteMark (d := d) η (x.1.1 : ℝ≥0)) P := by
  classical
  let D := (P.bind η).fixedSites
  let μ := P.bind η
  let v : {s : D // (s : ℝ≥0) ≤ t} → ℝ≥0∞ := fun s ↦
    unitTruncVariance (siteMark (d := d) η (s.1 : ℝ≥0)) P
  have hsum_uv : ∑' s : {s : D // (s : ℝ≥0) ≤ t}, v s < ∞ := by
    simpa [v, D] using summable_unitTruncVariance_siteMark (η := η) hη hint t
  have hsite : iIndepFun (fun s : {s : D // (s : ℝ≥0) ≤ t} =>
      siteMark (d := d) η (s.1 : ℝ≥0)) P := by
    exact (iIndepFun_siteMark (η := η) hη).precomp
      (g := fun s : {s : D // (s : ℝ≥0) ≤ t} => s.1) Subtype.val_injective
  have hW_ind : iIndepFun (fun s : {s : D // (s : ℝ≥0) ≤ t} =>
      fun ω ↦ truncSiteMark (d := d) η (s.1 : ℝ≥0) ω - μ.siteMean (s.1 : ℝ≥0)) P := by
    refine (hsite.comp (fun s x ↦ (if ‖x‖ ≤ 1 then x else 0) - μ.siteMean (s.1 : ℝ≥0)) ?_).congr ?_
    · intro s
      refine Measurable.sub_const ?_ _
      exact Measurable.ite
        (measurableSet_le (measurable_norm.comp measurable_id) measurable_const)
        measurable_id measurable_const
    · intro s
      filter_upwards with ω
      simp [truncSiteMark]
  have hW_meas : ∀ s : {s : D // (s : ℝ≥0) ≤ t},
      Measurable (fun ω ↦ truncSiteMark (d := d) η (s.1 : ℝ≥0) ω - μ.siteMean (s.1 : ℝ≥0)) :=
    fun s ↦ (measurable_truncSiteMark (d := d) hη (s.1 : ℝ≥0)).sub_const _
  have hW_data : ∀ s : {s : D // (s : ℝ≥0) ≤ t},
      MemLp (fun ω ↦ truncSiteMark (d := d) η (s.1 : ℝ≥0) ω - μ.siteMean (s.1 : ℝ≥0)) 2 P ∧
        ∫ ω, (truncSiteMark (d := d) η (s.1 : ℝ≥0) ω - μ.siteMean (s.1 : ℝ≥0)) ∂P = 0 := by
    intro s
    have hs : v s < ∞ := (ENNReal.le_tsum s).trans_lt hsum_uv
    exact memLp_and_integral_zero_truncSiteMark_sub (d := d) (η := η) hη (s.1 : ℝ≥0)
      (by simpa [v] using hs)
  have hlin_sum : ∀ S : Finset {s : D // (s : ℝ≥0) ≤ t},
      ∫⁻ ω, ‖∑ s ∈ S, (truncSiteMark (d := d) η (s.1 : ℝ≥0) ω -
          μ.siteMean (s.1 : ℝ≥0))‖ₑ ^ 2 ∂P = ∑ s ∈ S, v s := by
    intro S
    have h := lintegral_norm_sum_sq_of_iIndepFun (P := P) (s := S)
      (f := fun s : {s : D // (s : ℝ≥0) ≤ t} =>
        fun ω ↦ truncSiteMark (d := d) η (s.1 : ℝ≥0) ω - μ.siteMean (s.1 : ℝ≥0))
      hW_meas hW_ind (fun s ↦ (hW_data s).2) (fun s ↦ (hW_data s).1)
    rw [h]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change (∫⁻ ω, ‖truncSiteMark (d := d) η (s.1 : ℝ≥0) ω -
      μ.siteMean (s.1 : ℝ≥0)‖ₑ ^ 2 ∂P) = unitTruncVariance (siteMark (d := d) η (s.1 : ℝ≥0)) P
    exact (unitTruncVariance_siteMark_eq (η := η) hη (s.1 : ℝ≥0)).symm
  let Ssub := Ft m \ Ft n
  have hAeq : ((Fn m \ Fn n).filter (fun s : D => (s : ℝ≥0) ≤ t)) =
      Ssub.image Subtype.val := by
    ext s
    constructor
    · intro hs
      have hs' : s ∈ Fn m ∧ s ∉ Fn n ∧ (s : ℝ≥0) ≤ t := by
        simp only [D] at hs ⊢
        simp only [Finset.mem_filter, Finset.mem_sdiff] at hs
        exact ⟨hs.1.1, hs.1.2, hs.2⟩
      let x : {s : D // (s : ℝ≥0) ≤ t} := ⟨s, hs'.2.2⟩
      have hx : x ∈ Ssub := by
        rw [Finset.mem_sdiff]
        constructor
        · exact (hFt_mem m x).2 hs'.1
        · intro hxT
          exact hs'.2.1 ((hFt_mem n x).1 hxT)
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    · intro hs
      rcases Finset.mem_image.mp hs with ⟨x, hx, rfl⟩
      have hx' := Finset.mem_sdiff.mp hx
      have hxm : x.1 ∈ Fn m := (hFt_mem m x).1 hx'.1
      have hxn : x.1 ∉ Fn n := fun h ↦ hx'.2 ((hFt_mem n x).2 h)
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxm, hxn⟩, x.2⟩
  have hsum_eq : ∀ ω,
      ∑ s ∈ ((Fn m \ Fn n).filter (fun s : D => (s : ℝ≥0) ≤ t)),
        (truncSiteMark (d := d) η (s : ℝ≥0) ω - μ.siteMean (s : ℝ≥0))
      = ∑ s ∈ Ssub, (truncSiteMark (d := d) η (s.1 : ℝ≥0) ω  - μ.siteMean (s.1 : ℝ≥0)) := by
    intro ω
    rw [hAeq]
    exact Finset.sum_image (fun x _ y _ h ↦ Subtype.ext h)
  have hlin_eq : ∫⁻ ω, ‖∑ s ∈ ((Fn m \ Fn n).filter
        (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t)),
        (truncSiteMark (d := d) η (s : ℝ≥0) ω - (P.bind η).siteMean (s : ℝ≥0))‖ₑ ^ 2 ∂P
      = ∑ s ∈ Ssub, v s := by
    have hfun : (fun ω ↦ ‖∑ s ∈ ((Fn m \ Fn n).filter
        (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t)),
        (truncSiteMark (d := d) η (s : ℝ≥0) ω - (P.bind η).siteMean (s : ℝ≥0))‖ₑ ^ 2) =
        fun ω ↦ ‖∑ s ∈ Ssub, (truncSiteMark (d := d) η (s.1 : ℝ≥0) ω -
          μ.siteMean (s.1 : ℝ≥0))‖ₑ ^ 2 := by
      funext ω
      rw [hsum_eq ω]
    rw [hfun, hlin_sum Ssub]
  rw [hlin_eq]
  have hdisj : ∀ x, x ∈ Ssub → x ∈ Ft n → False := by
    intro x hx hxT
    exact (Finset.mem_sdiff.mp hx).2 hxT
  have hle := finset_sum_le_tsum_compl (f := v) (S := Ssub) (T := Ft n) hdisj
  simpa [v] using hle

end VPart

section L2Limit

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

omit [IsProbabilityMeasure P] in
/-- If a sequence of `L²` functions is Cauchy in `L²` and converges in measure to `g`, then `g` is
in `L²` and the sequence converges to `g` in `L²`. -/
private lemma memLp_and_tendsto_eLpNorm_of_cauchy_and_tendstoInMeasure
    {f : ℕ → Ω → E} {g : Ω → E}
    (hf : ∀ n, MemLp (f n) 2 P)
    (hcauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n → eLpNorm (f m - f n) 2 P ≤ ε)
    (hconv : TendstoInMeasure P f atTop g) :
    MemLp g 2 P ∧ Tendsto (fun n ↦ eLpNorm (f n - g) 2 P) atTop (𝓝 0) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let F : ℕ → Lp E 2 P := fun n ↦ (hf n).toLp (f n)
  have hCauchyF : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hδpos : 0 < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr (half_pos hε)
    obtain ⟨N, hN⟩ := hcauchy (ENNReal.ofReal (ε / 2)) hδpos
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist : dist (F m) (F n) = (eLpNorm (f m - f n) 2 P).toReal := by
      rw [Lp.dist_def]
      congr 1
      apply eLpNorm_congr_ae
      filter_upwards [(hf m).coeFn_toLp, (hf n).coeFn_toLp] with ω hω1 hω2
      simp [F, hω1, hω2]
    rw [hdist]
    have hle := hN m n hm hn
    have hfin : eLpNorm (f m - f n) 2 P ≠ ∞ := (hf m).sub (hf n) |>.eLpNorm_ne_top
    calc
      (eLpNorm (f m - f n) 2 P).toReal
          ≤ (ENNReal.ofReal (ε / 2)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
      _ = ε / 2 := ENNReal.toReal_ofReal (half_pos hε).le
      _ < ε := half_lt_self hε
  obtain ⟨G, hFG⟩ := cauchySeq_tendsto_of_complete hCauchyF
  have hG_lp : MemLp (⇑G) 2 P := Lp.memLp G
  have hFG_measure : TendstoInMeasure P (fun n ↦ (F n : Ω → E)) atTop (G : Ω → E) :=
    tendstoInMeasure_of_tendsto_Lp hFG
  have hf_measure_G : TendstoInMeasure P f atTop (G : Ω → E) :=
    TendstoInMeasure.congr (fun n ↦ (hf n).coeFn_toLp) EventuallyEq.rfl hFG_measure
  have hG_eq_g : (G : Ω → E) =ᵐ[P] g := tendstoInMeasure_ae_unique hf_measure_G hconv
  have hg_lp : MemLp g 2 P := MemLp.ae_eq hG_eq_g hG_lp
  refine ⟨hg_lp, ?_⟩
  have hF_tendsto : Tendsto (fun n ↦ eLpNorm (⇑(F n) - ⇑G) 2 P) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' F G).mp hFG
  refine hF_tendsto.congr' ?_
  filter_upwards with n
  apply eLpNorm_congr_ae
  filter_upwards [(hf n).coeFn_toLp, hG_eq_g] with ω hω1 hω2
  simp [F, hω1, hω2]

end L2Limit

section CauchyBounds

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

private lemma tsum_compl_le_of_subset {α : Type*} {f : α → ℝ≥0∞}
    {A B : Finset α} (hAB : A ⊆ B) :
    ∑' x : {x // x ∉ B}, f x ≤ ∑' x : {x // x ∉ A}, f x := by
  let i : {x // x ∉ B} → {x // x ∉ A} := fun x ↦ ⟨x.1, fun h ↦ x.2 (hAB h)⟩
  have hi : Function.Injective i := fun x y h ↦
    Subtype.ext (congrArg (fun z : {x // x ∉ A} ↦ (z.1 : α)) h)
  exact ENNReal.tsum_comp_le_tsum_of_injective hi fun x : {x // x ∉ A} ↦ f x.1

private lemma eLpNorm_smallJumpCompensated_diff_bound
    {η' : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {μ' : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη' : IsPoissonProcess η' μ' P) (hμ'bf : μ'.IsBoundedlyFinite)
    (h2 : ∀ t : ℝ≥0, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ' < ∞)
    {t : ℝ≥0} {N m n : ℕ} (hm : N ≤ m) (hn : N ≤ n) :
    eLpNorm (smallJumpCompensated η' μ' (approxRadius m) t -
        smallJumpCompensated η' μ' (approxRadius n) t) 2 P ≤
      ENNReal.ofReal (Real.sqrt (∫ p in smallBallSet d (approxRadius N) t,
        ‖p.2.val‖ ^ 2 ∂μ')) := by
  wlog hmn : approxRadius m ≤ approxRadius n generalizing m n
  · rw [eLpNorm_sub_comm]
    exact this hn hm (le_of_not_ge hmn)
  refine (eLpNorm_smallJumpCompensated_sub_le hη' hμ'bf h2 (approxRadius_pos m) hmn
    (approxRadius_le_one n) t).trans (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_))
  exact setIntegral_mono_set (integrableOn_sq_smallBall (d := d) (h2 t) (approxRadius_le_one N))
    (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun p hp ↦ ⟨hp.1, hp.2.trans (antitone_approxRadius hn)⟩)

private lemma eLpNorm_fixedTruncSum_diff_le
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hη : IsExtendedPoissonProcess η P) (hint : (P.bind η).IsJumpIntensity)
    {Fn : ℕ → Finset (P.bind η).fixedSites} (hFmono : Monotone Fn)
    {t : ℝ≥0} {Ft : ℕ → Finset {s : (P.bind η).fixedSites // (s : ℝ≥0) ≤ t}}
    (hFt_mem : ∀ n (s : {s : (P.bind η).fixedSites // (s : ℝ≥0) ≤ t}),
      s ∈ Ft n ↔ (s.1 : (P.bind η).fixedSites) ∈ Fn n)
    {N n m : ℕ} (hNn : N ≤ n) (hnm : n ≤ m) :
    eLpNorm (fixedTruncSum (d := d) η (Fn m) t - fixedTruncSum (d := d) η (Fn n) t) 2 P ≤
      (∑' x : {s : {s : (P.bind η).fixedSites // (s : ℝ≥0) ≤ t} // s ∉ Ft N},
          unitTruncVariance (siteMark (d := d) η (x.1.1 : ℝ≥0)) P) ^ (1 / (2 : ℝ)) := by
  classical
  have hdiff : fixedTruncSum (d := d) η (Fn m) t - fixedTruncSum (d := d) η (Fn n) t =
      fun ω ↦ ∑ s ∈ (Fn m \ Fn n).filter (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t),
        (truncSiteMark (d := d) η (s : ℝ≥0) ω - (P.bind η).siteMean (s : ℝ≥0)) := by
    funext ω
    have hset : (Fn m \ Fn n).filter (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t) =
        (Fn m).filter (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t) \
          (Fn n).filter (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      tauto
    rw [hset, Pi.sub_apply, fixedTruncSum_eq_sum_truncSiteMark, fixedTruncSum_eq_sum_truncSiteMark]
    exact (Finset.sum_sdiff_eq_sub (Finset.filter_subset_filter _ (hFmono hnm))).symm
  have hmeas : AEStronglyMeasurable
      (fixedTruncSum (d := d) η (Fn m) t - fixedTruncSum (d := d) η (Fn n) t) P :=
    ((measurable_fixedTruncSum hη (Fn m) t).sub (measurable_fixedTruncSum hη (Fn n) t)).aestronglyMeasurable
  rw [eLpNorm_two_eq_rpow_lintegral hmeas, hdiff]
  have hFtN_le : Ft N ⊆ Ft n := by
    intro s hs
    rw [hFt_mem] at hs ⊢
    exact Finset.mem_of_subset (hFmono hNn) hs
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  exact (lintegral_norm_fixedSum_le_tail (d := d) hη hint hFt_mem).trans
    (tsum_compl_le_of_subset (f := fun s : {s : (P.bind η).fixedSites // (s : ℝ≥0) ≤ t} ↦
      unitTruncVariance (siteMark (d := d) η (s.1.1 : ℝ≥0)) P) hFtN_le)

end CauchyBounds

section SecondMoment

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}

/-- Let `Z` be the compensated jump integral of an extended Poisson process `η`. Then `Z_t` without
the jumps of norm larger than `1` is square integrable with mean zero. -/
lemma memLp_and_integral_zero_sub_largeJumpIntegral
    (hη : IsExtendedPoissonProcess η P) (hint : (P.bind η).IsJumpIntensity)
    {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : IsCompensatedJumpIntegral Z η P) (t : ℝ≥0) :
    MemLp (fun ω ↦ Z t ω - largeJumpIntegral η t ω) 2 P ∧
      ∫ ω, (Z t ω - largeJumpIntegral η t ω) ∂P = 0 := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let μ := P.bind η
  let Drel := μ.fixedSites
  let Dc : Set (ℝ≥0 × JumpVector E) := Drelᶜ ×ˢ Set.univ
  let η' : Ω → Measure (ℝ≥0 × JumpVector E) := fun ω ↦ (η ω).restrict Dc
  let μ' : Measure (ℝ≥0 × JumpVector E) := μ.restrict Dc
  have hDcount : Drel.Countable :=
    Kallenberg.Internal.PointProcesses.countable_fixedSites
      hη.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure
  have hD0 : (0 : ℝ≥0) ∉ Drel := by
    intro hmem
    have hpos : 0 < μ ({0} ×ˢ Set.univ) := hmem
    rw [show μ ({0} ×ˢ Set.univ) = 0 from hint.measure_zero] at hpos
    exact (lt_irrefl 0) hpos
  have hDcmeas : MeasurableSet Dc :=
    (hDcount.measurableSet.compl).prod MeasurableSet.univ
  have hη' : IsPoissonProcess η' μ' P := by
    simpa [η', μ', Dc, Drel, μ] using hη.isPoissonProcess_compl
  have hμbf : μ.IsBoundedlyFinite :=
    (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_and_fibre_le_one_of_isExtendedPoissonProcess hη).1
  let _ : μ.IsBoundedlyFinite := hμbf
  have hμ'bf : μ'.IsBoundedlyFinite := inferInstance
  have h2 : ∀ t : ℝ≥0, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ' < ∞ := by
    intro t
    let A : Set (ℝ≥0 × JumpVector E) := Set.Ioc 0 t ×ˢ Set.univ
    have hA : MeasurableSet A := measurableSet_Ioc.prod MeasurableSet.univ
    have hlint := lintegral_restrict_prod_compl_eq (ρ := μ) (Dc := Dc) (A := A) hA
      (fun p : ℝ≥0 × JumpVector E ↦ min (‖p.2.val‖ₑ ^ 2) 1)
    change ∫⁻ p in A, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ' < ∞
    rw [hlint]
    have hset : A ∩ Dc = (Set.Ioc 0 t \ Drel) ×ˢ Set.univ := by
      ext p
      simp [A, Dc, and_assoc]
    rw [hset]
    simpa [Drel, μ] using hint.lintegral_lt_top t
  have hDrelCount : Countable (P.bind η).fixedSites := hDcount.to_subtype
  obtain ⟨Fn, hFmono, hFtop⟩ :=
    exists_seq_monotone_tendsto_atTop_atTop (Finset (P.bind η).fixedSites)
  have hFcover : ∀ s : (P.bind η).fixedSites, ∃ n, s ∈ Fn n := fun s =>
    (hFtop.eventually (eventually_ge_atTop {s})).exists.imp fun n hn =>
      hn (Finset.mem_singleton_self s)
  obtain ⟨Ft, hFt_mem0, hFt_tendsto⟩ :=
    exists_finset_subtype_of_finsetD (D := (P.bind η).fixedSites) Fn hFtop t
  have hFt_mem : ∀ n (s : {s : (P.bind η).fixedSites // (s : ℝ≥0) ≤ t}),
      s ∈ Ft n ↔ (s.1 : (P.bind η).fixedSites) ∈ Fn n := by
    simpa using hFt_mem0
  let O : ℕ → Ω → E := fun n ↦ smallJumpCompensated η' μ' (approxRadius n) t
  let V : ℕ → Ω → E := fun n ω ↦
    ∑ s ∈ (Fn n).filter (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t),
      ((if ‖siteMark (d := d) η (s : ℝ≥0) ω‖ ≤ 1 then
          siteMark (d := d) η (s : ℝ≥0) ω else 0)
        - (P.bind η).siteMean (s : ℝ≥0))
  let U : ℕ → Ω → E := fun n ω ↦
    compensatedJumpSum (η ω) (P.bind η)
        (approximatingJumps E (P.bind η).fixedSites ((Fn n).image Subtype.val) (approxRadius n)) t
      - largeJumpIntegral η t ω
  have hgood_ae : ∀ᵐ ω ∂P,
      (η ω).IsBoundedlyFinite ∧
      (∀ s : ℝ≥0, η ω ({s} ×ˢ Set.univ) ≤ 1) ∧
      (∀ F : Finset (P.bind η).fixedSites,
        ∫ p in fixedSiteSet (P.bind η).fixedSites F ∩ smallJumps E t, p.2.val ∂η ω =
          ∑ s ∈ F.filter (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t),
            (if ‖siteMark (d := d) η (s : ℝ≥0) ω‖ ≤ 1 then
              siteMark (d := d) η (s : ℝ≥0) ω else 0)) := by
    filter_upwards [hη.isMarkedPointProcess.toIsPointProcess.toIsRandomMeasure.ae_isBoundedlyFinite,
      hη.isMarkedPointProcess.ae_le_one,
      ae_setIntegral_fixedSiteSet_inter_smallJumps (η := η) hη hint t] with ω hbf hle hfix
    exact ⟨hbf, hle, hfix⟩
  have hU_eq : ∀ᵐ ω ∂P, ∀ n, U n ω = O n ω + V n ω := by
    filter_upwards [hgood_ae] with ω hgood
    intro n
    rcases hgood with ⟨hbf, hle, hfix⟩
    have hA := compensatedJumpSum_sub_largeJump_eq (d := d) (η := η) (P := P) hη hint
      (F := Fn n) (r := approxRadius n) (approxRadius_pos n) t
      hbf hle (hfix (Fn n)) (setIntegral_bind_fixedSiteSet_inter_smallJumps (η := η) hη hint t (Fn n))
    let Boff : Set (ℝ≥0 × JumpVector E) :=
      {p | p.1 ∈ Set.Ioc 0 t ∧ p.1 ∉ (P.bind η).fixedSites ∧
        approxRadius n < ‖p.2.val‖ ∧ ‖p.2.val‖ ≤ 1}
    have hBoff_eq : jumpShell (EuclideanSpace ℝ (Fin d)) (approxRadius n) t ∩ Dc = Boff := by
      ext p
      dsimp only [jumpShell, Boff, Dc, Drel, μ]
      rw [Set.mem_inter_iff, Set.mem_prod, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      simp only [Set.mem_univ, and_true]
      tauto
    have hOη : ∫ p in jumpShell (EuclideanSpace ℝ (Fin d)) (approxRadius n) t, p.2.val ∂η' ω =
        ∫ p in Boff, p.2.val ∂η ω := by
      change ∫ p in jumpShell (EuclideanSpace ℝ (Fin d)) (approxRadius n) t, p.2.val ∂((η ω).restrict Dc) = _
      rw [setIntegral_restrict_measure
        (B := Dc) (measurableSet_jumpShell _ (approxRadius n) t)]
      rw [hBoff_eq]
    have hOμ : ∫ p in jumpShell (EuclideanSpace ℝ (Fin d)) (approxRadius n) t, p.2.val ∂μ' =
        ∫ p in Boff, p.2.val ∂(P.bind η) := by
      change ∫ p in jumpShell (EuclideanSpace ℝ (Fin d)) (approxRadius n) t, p.2.val ∂((P.bind η).restrict Dc) = _
      rw [setIntegral_restrict_measure
        (B := Dc) (measurableSet_jumpShell _ (approxRadius n) t)]
      rw [hBoff_eq]
    have hO : O n ω = (∫ p in Boff, p.2.val ∂η ω) -
        ∫ p in Boff, p.2.val ∂(P.bind η) := by
      simp only [O, smallJumpCompensated]
      rw [hOη, hOμ]
    rw [hO]
    have hUV : U n ω = compensatedJumpSum (η ω) (P.bind η)
        (approximatingJumps E (P.bind η).fixedSites ((Fn n).image Subtype.val) (approxRadius n)) t
        - largeJumpIntegral η t ω := rfl
    rw [hUV, hA]
  have hU_conv : TendstoInMeasure P U atTop (fun ω ↦ Z t ω - largeJumpIntegral η t ω) := by
    have hseq := tendstoInMeasure_approxSeq_finsetD (η := η) hFmono hFcover
      (hZ.tendstoInMeasure t)
    have hsub := tendstoInMeasure_sub_const (f := fun n ω ↦ compensatedJumpSum (η ω) (P.bind η)
        (approximatingJumps E (P.bind η).fixedSites ((Fn n).image Subtype.val) (approxRadius n)) t)
      (g := fun ω ↦ Z t ω) (L := fun ω ↦ largeJumpIntegral η t ω) hseq
    simpa [U] using hsub
  have hvar : ∀ s : (P.bind η).fixedSites, (s : ℝ≥0) ≤ t →
      unitTruncVariance (siteMark (d := d) η (s : ℝ≥0)) P < ∞ := fun s hs ↦
    (ENNReal.le_tsum (f := fun x : {s : (P.bind η).fixedSites // (s : ℝ≥0) ≤ t} ↦
      unitTruncVariance (siteMark (d := d) η (x : ℝ≥0)) P) ⟨s, hs⟩).trans_lt
      (summable_unitTruncVariance_siteMark hη hint t)
  have hO_lp : ∀ n, MemLp (O n) 2 P := fun n ↦ by
    rw [memLp_iff, eLpNorm_smallJumpCompensated hη' hμ'bf h2 (approxRadius_pos n) t]
    exact ENNReal.ofReal_lt_top
  have hV_data : ∀ n, ∀ s ∈ (Fn n).filter (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t),
      MemLp (fun ω ↦ truncSiteMark (d := d) η s ω - (P.bind η).siteMean s) 2 P ∧
        ∫ ω, (truncSiteMark (d := d) η s ω - (P.bind η).siteMean s) ∂P = 0 := fun n s hs ↦
    memLp_and_integral_zero_truncSiteMark_sub hη s (hvar s (Finset.mem_filter.1 hs).2)
  have hV_lp : ∀ n, MemLp (V n) 2 P := fun n ↦
    memLp_finsetSum _ fun s hs ↦ (hV_data n s hs).1
  have hV_int : ∀ n, ∫ ω, V n ω ∂P = 0 := fun n ↦
    (integral_finsetSum _ fun s hs ↦ (hV_data n s hs).1.integrable one_le_two).trans
      (Finset.sum_eq_zero fun s hs ↦ (hV_data n s hs).2)
  have hU_ae : ∀ n, U n =ᵐ[P] O n + V n := fun n ↦ hU_eq.mono fun ω h ↦ h n
  have hU_lp : ∀ n, MemLp (U n) 2 P := fun n ↦ ((hO_lp n).add (hV_lp n)).ae_eq (hU_ae n).symm
  have hU_int : ∀ n, ∫ ω, U n ω ∂P = 0 := fun n ↦ by
    rw [integral_congr_ae (hU_ae n)]
    refine (integral_add ((hO_lp n).integrable one_le_two) ((hV_lp n).integrable one_le_two)).trans ?_
    rw [hV_int n, integral_smallJumpCompensated_eq_zero hη' hμ'bf (approxRadius_pos n) t, add_zero]
  let a : ℕ → ℝ≥0∞ := fun N ↦
    ENNReal.ofReal (Real.sqrt (∫ p in smallBallSet d (approxRadius N) t, ‖p.2.val‖ ^ 2 ∂μ'))
  let b : ℕ → ℝ≥0∞ := fun N ↦
    (∑' x : {s : {s : (P.bind η).fixedSites // (s : ℝ≥0) ≤ t} // s ∉ Ft N},
      unitTruncVariance (siteMark (d := d) η (x.1.1 : ℝ≥0)) P) ^ (1 / (2 : ℝ))
  have ha : Tendsto a atTop (𝓝 0) := by
    have h := (tendsto_setIntegral_norm_sq_of_norm_le (h2 t)).comp tendsto_approxRadius_nhdsGT
    simpa [a, Function.comp_def, smallBallSet] using ENNReal.tendsto_ofReal h.sqrt
  have hb : Tendsto b atTop (𝓝 0) := by
    have h := ((ENNReal.tendsto_tsum_compl_atTop_zero
      (summable_unitTruncVariance_siteMark hη hint t).ne).comp hFt_tendsto).ennrpow_const (1 / (2 : ℝ))
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h
    exact h
  have hVb : ∀ N m n, N ≤ m → N ≤ n → eLpNorm (V m - V n) 2 P ≤ b N := by
    intro N m n hm hn
    rcases le_total n m with h | h
    · exact eLpNorm_fixedTruncSum_diff_le hη hint hFmono hFt_mem hn h
    · rw [eLpNorm_sub_comm]
      exact eLpNorm_fixedTruncSum_diff_le hη hint hFmono hFt_mem hm h
  have hcauchy : ∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n → eLpNorm (U m - U n) 2 P ≤ ε := by
    intro ε hε
    have hab : Tendsto (fun N ↦ a N + b N) atTop (𝓝 0) := by simpa using ha.add hb
    obtain ⟨N, hN⟩ := ((ENNReal.tendsto_nhds_zero.1 hab) ε hε).exists
    refine ⟨N, fun m n hm hn ↦ ?_⟩
    have h1 : U m - U n =ᵐ[P] (O m - O n) + (V m - V n) := by
      filter_upwards [hU_ae m, hU_ae n] with ω h1 h2
      simp only [Pi.sub_apply, Pi.add_apply, h1, h2]
      abel
    rw [eLpNorm_congr_ae h1]
    refine (eLpNorm_add_le one_le_two).trans ((add_le_add ?_ (hVb N m n hm hn)).trans hN)
    exact eLpNorm_smallJumpCompensated_diff_bound hη' hμ'bf h2 hm hn
  obtain ⟨hlp, hlim⟩ := memLp_and_tendsto_eLpNorm_of_cauchy_and_tendstoInMeasure hU_lp hcauchy hU_conv
  refine ⟨hlp, ?_⟩
  have hlim1 : Tendsto (fun n ↦ eLpNorm (U n - fun ω ↦ Z t ω - largeJumpIntegral η t ω) 1 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) fun n ↦
      eLpNorm_le_eLpNorm_of_exponent_le one_le_two
  have h := tendsto_integral_of_L1' _ (Eventually.of_forall fun n ↦ (hU_lp n).integrable one_le_two) hlim1
  simp only [hU_int] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

end SecondMoment

end Kallenberg.Internal.LevyProcesses
