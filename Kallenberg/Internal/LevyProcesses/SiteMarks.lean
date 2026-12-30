/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LevyProcesses.JumpIntegrals
public import Kallenberg.Internal.PointProcesses.MarkedMeasureSeries

/-! # Marks of an extended Poisson process at fixed times

The mark `siteMark η s` carried by an extended Poisson process `η` at a time `s`, its law, its
independence over the fixed sites, and the integrals over the fibres above finitely many fixed
sites. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

section

variable {d : ℕ}

/-- The integrand which gives the positive part of the `i`-th coordinate of a single mark. -/
noncomputable def markPos (i : Fin d) (x : JumpVector (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ENNReal.ofReal (max (x.val i) 0 / (1 + ‖x.val‖))

/-- The integrand which gives the negative part of the `i`-th coordinate of a single mark. -/
noncomputable def markNeg (i : Fin d) (x : JumpVector (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ENNReal.ofReal (max (-(x.val i)) 0 / (1 + ‖x.val‖))

/-- The integrand which gives the scale of a single mark. -/
noncomputable def markNormTerm (x : JumpVector (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  ENNReal.ofReal (‖x.val‖ / (1 + ‖x.val‖))

/-- The `i`-th coordinate of the mark `v` if the measure is `Measure.dirac v`, and `0` for the zero
measure. -/
noncomputable def markCoord (i : Fin d)
    (κ : Measure (JumpVector (EuclideanSpace ℝ (Fin d)))) : ℝ :=
  let q := (∫⁻ x, markPos i x ∂κ).toReal - (∫⁻ x, markNeg i x ∂κ).toReal
  let r := (∫⁻ x, markNormTerm x ∂κ).toReal
  if r < 1 then q / (1 - r) else 0

/-- The mark `v` if the measure is `Measure.dirac v`, and `0` for the zero measure. -/
noncomputable def markOfMeasure (κ : Measure (JumpVector (EuclideanSpace ℝ (Fin d)))) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => markCoord i κ)

/-- The function `markPos i` is measurable. -/
lemma measurable_markPos (i : Fin d) : Measurable (markPos (d := d) i) := by
  unfold markPos
  refine ENNReal.measurable_ofReal.comp ?_
  have hx : Measurable fun x : JumpVector (EuclideanSpace ℝ (Fin d)) => x.val i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp JumpVector.measurable_val
  have hnorm : Measurable fun x : JumpVector (EuclideanSpace ℝ (Fin d)) => ‖x.val‖ :=
    measurable_norm.comp JumpVector.measurable_val
  exact (hx.max measurable_const).div (measurable_const.add hnorm)

/-- The function `markNeg i` is measurable. -/
lemma measurable_markNeg (i : Fin d) : Measurable (markNeg (d := d) i) := by
  unfold markNeg
  refine ENNReal.measurable_ofReal.comp ?_
  have hx : Measurable fun x : JumpVector (EuclideanSpace ℝ (Fin d)) => x.val i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp JumpVector.measurable_val
  have hnorm : Measurable fun x : JumpVector (EuclideanSpace ℝ (Fin d)) => ‖x.val‖ :=
    measurable_norm.comp JumpVector.measurable_val
  exact ((hx.neg).max measurable_const).div (measurable_const.add hnorm)

/-- The function `markNormTerm` is measurable. -/
lemma measurable_markNormTerm : Measurable (markNormTerm (d := d)) := by
  unfold markNormTerm
  refine ENNReal.measurable_ofReal.comp ?_
  have hnorm : Measurable fun x : JumpVector (EuclideanSpace ℝ (Fin d)) => ‖x.val‖ :=
    measurable_norm.comp JumpVector.measurable_val
  exact hnorm.div (measurable_const.add hnorm)

/-- The coordinate `markCoord i` is a measurable function of the measure. -/
lemma measurable_markCoord (i : Fin d) : Measurable (markCoord (d := d) i) := by
  unfold markCoord
  have hpos : Measurable fun κ : Measure (JumpVector (EuclideanSpace ℝ (Fin d))) =>
      (∫⁻ x, markPos i x ∂κ).toReal :=
    ENNReal.measurable_toReal.comp (Measure.measurable_lintegral (measurable_markPos i))
  have hneg : Measurable fun κ : Measure (JumpVector (EuclideanSpace ℝ (Fin d))) =>
      (∫⁻ x, markNeg i x ∂κ).toReal :=
    ENNReal.measurable_toReal.comp (Measure.measurable_lintegral (measurable_markNeg i))
  have hr : Measurable fun κ : Measure (JumpVector (EuclideanSpace ℝ (Fin d))) =>
      (∫⁻ x, markNormTerm x ∂κ).toReal :=
    ENNReal.measurable_toReal.comp (Measure.measurable_lintegral measurable_markNormTerm)
  have hq : Measurable fun κ : Measure (JumpVector (EuclideanSpace ℝ (Fin d))) =>
      (∫⁻ x, markPos i x ∂κ).toReal - (∫⁻ x, markNeg i x ∂κ).toReal := hpos.sub hneg
  exact Measurable.ite (measurableSet_lt hr measurable_const) (hq.div (measurable_const.sub hr))
    measurable_const

/-- The mark `markOfMeasure` is a measurable function of the measure. -/
lemma measurable_markOfMeasure :
    Measurable (markOfMeasure (d := d)) := by
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp ?_
  exact measurable_pi_iff.2 fun i => measurable_markCoord i

/-- The coordinates of the mark of the zero measure are zero. -/
lemma markCoord_zero (i : Fin d) : markCoord (d := d) i 0 = 0 := by
  simp [markCoord]

/-- The coordinates of the mark of a Dirac measure are those of its point. -/
lemma markCoord_dirac (i : Fin d) (v : JumpVector (EuclideanSpace ℝ (Fin d))) :
    markCoord (d := d) i (Measure.dirac v) = v.val i := by
  have hpos : (∫⁻ x, markPos (d := d) i x ∂Measure.dirac v).toReal =
      max (v.val i) 0 / (1 + ‖v.val‖) := by
    rw [lintegral_dirac, markPos,
      ENNReal.toReal_ofReal (div_nonneg (le_max_right _ _) (by positivity))]
  have hneg : (∫⁻ x, markNeg (d := d) i x ∂Measure.dirac v).toReal =
      max (-(v.val i)) 0 / (1 + ‖v.val‖) := by
    rw [lintegral_dirac, markNeg,
      ENNReal.toReal_ofReal (div_nonneg (le_max_right _ _) (by positivity))]
  have hr : (∫⁻ x, markNormTerm (d := d) x ∂Measure.dirac v).toReal =
      ‖v.val‖ / (1 + ‖v.val‖) := by
    rw [lintegral_dirac, markNormTerm,
      ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) (by positivity))]
  have hden : 0 < 1 + ‖v.val‖ := by positivity
  have hrlt : ‖v.val‖ / (1 + ‖v.val‖) < 1 := by
    rw [div_lt_one hden]
    linarith [norm_nonneg v.val]
  have h1r : 1 - ‖v.val‖ / (1 + ‖v.val‖) = 1 / (1 + ‖v.val‖) := by
    field_simp [hden.ne']
    ring
  have hq : max (v.val i) 0 / (1 + ‖v.val‖) - max (-(v.val i)) 0 / (1 + ‖v.val‖) =
      v.val i / (1 + ‖v.val‖) := by
    rw [← sub_div]
    have hmax : max (v.val i) 0 - max (-(v.val i)) 0 = v.val i := by
      rcases le_total 0 (v.val i) with h | h
      · rw [max_eq_left h, show max (-(v.val i)) 0 = 0 by
          rw [max_eq_right (by linarith)]]
        ring
      · rw [max_eq_right h, show max (-(v.val i)) 0 = -(v.val i) by
          rw [max_eq_left (by linarith)]]
        ring
    rw [hmax]
  unfold markCoord
  dsimp only
  rw [hpos, hneg, hr, ite_eq_left hrlt, h1r, hq]
  field_simp [hden.ne']

/-- The mark of the zero measure is zero. -/
lemma markOfMeasure_zero : markOfMeasure (d := d) 0 = 0 := by
  refine PiLp.ext ?_
  intro i
  simp [markOfMeasure, markCoord_zero]

/-- The mark of a Dirac measure is its point. -/
lemma markOfMeasure_dirac (v : JumpVector (EuclideanSpace ℝ (Fin d))) :
    markOfMeasure (d := d) (Measure.dirac v) = v.val := by
  refine PiLp.ext ?_
  intro i
  simp [markOfMeasure, markCoord_dirac]

end

section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}

/-- The mark of the jump process `η` at time `s`, or `0` if there is no jump there. -/
noncomputable def siteMark (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
    (s : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  markOfMeasure ((η ω).marksOver {s})

omit [IsProbabilityMeasure P] in
/-- The mark at a fixed time is a random vector. -/
lemma measurable_siteMark (hη : IsExtendedPoissonProcess η P) (s : ℝ≥0) :
    Measurable (siteMark (d := d) η s) := by
  have hηmeas : Measurable η := hη.isMarkedPointProcess.measurable
  exact measurable_markOfMeasure.comp
    ((Kallenberg.Internal.PointProcesses.measurable_marksOver_of_measurableSet (measurableSet_singleton s)).comp hηmeas)

omit [IsProbabilityMeasure P] in
/-- Almost surely, the fibre of an extended Poisson process over every time is zero or a Dirac
measure. -/
lemma ae_marksOver_eq_zero_or_dirac (hη : IsExtendedPoissonProcess η P) :
    ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
      (η ω).marksOver {s} = 0 ∨
        ∃ v : JumpVector (EuclideanSpace ℝ (Fin d)), (η ω).marksOver {s} = Measure.dirac v := by
  filter_upwards [hη.isMarkedPointProcess.ae_isPointMeasure, hη.isMarkedPointProcess.ae_le_one]
    with ω hpt hle
  intro s
  have h01 : IsZeroOneMeasure ((η ω).marksOver {s}) :=
    Kallenberg.Internal.PointProcesses.isZeroOneMeasure_marksOver_singleton hpt (hle s)
  rcases Measure.zero_one ((η ω).marksOver {s}) Set.univ with h0 | h1
  · left
    exact Measure.measure_univ_eq_zero.mp h0
  · right
    have : NeZero ((η ω).marksOver {s}) := ⟨fun h => by simp [h] at h1⟩
    exact IsZeroOneMeasure.exists_eq_dirac

/-- The mark at a time with empty fibre is zero. -/
lemma siteMark_eq_zero_of_marksOver_eq_zero {s : ℝ≥0} {ω : Ω}
    (hκ : (η ω).marksOver {s} = 0) : siteMark (d := d) η s ω = 0 := by
  simp [siteMark, hκ, markOfMeasure_zero]

/-- The mark at a time whose fibre is a Dirac measure is the point of this measure. -/
lemma siteMark_eq_val_of_marksOver_eq_dirac {s : ℝ≥0} {ω : Ω}
    {v : JumpVector (EuclideanSpace ℝ (Fin d))} (hκ : (η ω).marksOver {s} = Measure.dirac v) :
    siteMark (d := d) η s ω = v.val := by
  simp [siteMark, hκ, markOfMeasure_dirac]

omit [IsProbabilityMeasure P] in
/-- Outside zero, the law of the mark at time `s` is the fibre of the intensity over `s`. -/
lemma map_siteMark_restrict_eq (hη : IsExtendedPoissonProcess η P) (s : ℝ≥0) :
    (P.map (siteMark (d := d) η s)).restrict {0}ᶜ =
      (((P.bind η).marksOver {s}).map
        (JumpVector.val : JumpVector (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))) := by
  have hηmeas : Measurable η := hη.isMarkedPointProcess.measurable
  have hξm : Measurable (siteMark (d := d) η s) := measurable_siteMark hη s
  have hgood := ae_marksOver_eq_zero_or_dirac hη
  ext B hB
  rw [Measure.restrict_apply hB]
  have hB₀ : MeasurableSet (B ∩ ({0} : Set (EuclideanSpace ℝ (Fin d)))ᶜ) :=
    hB.inter (measurableSet_singleton 0).compl
  have hL : P.map (siteMark (d := d) η s) (B ∩ {0}ᶜ) =
      P {ω | siteMark (d := d) η s ω ∈ B ∩ {0}ᶜ} :=
    Measure.map_apply hξm hB₀
  rw [hL]
  rw [Measure.map_apply JumpVector.measurable_val hB]
  rw [← Kallenberg.Internal.PointProcesses.bind_marksOver_measurable hηmeas (measurableSet_singleton s)]
  have hpre : MeasurableSet (JumpVector.val ⁻¹' B : Set (JumpVector (EuclideanSpace ℝ (Fin d)))) :=
    measurableSet_preimage JumpVector.measurable_val hB
  have hmeasκ : Measurable fun ω => (η ω).marksOver {s} :=
    (Kallenberg.Internal.PointProcesses.measurable_marksOver_of_measurableSet
      (measurableSet_singleton s)).comp hηmeas
  change P {ω : Ω | siteMark (d := d) η s ω ∈ B ∩ {0}ᶜ} =
    (P.bind (fun ω => (η ω).marksOver {s})) (JumpVector.val ⁻¹' B)
  rw [Measure.bind_apply hpre hmeasκ.aemeasurable]
  have hpre_eq : (JumpVector.val ⁻¹' B : Set (JumpVector (EuclideanSpace ℝ (Fin d)))) =
      JumpVector.val ⁻¹' (B ∩ {0}ᶜ) := by
    ext v
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff]
    constructor
    · intro hv
      exact ⟨hv, v.2⟩
    · exact fun h => h.1
  rw [hpre_eq]
  -- compare the two sides pointwise almost surely
  have hSmeas : MeasurableSet {ω : Ω | siteMark (d := d) η s ω ∈ B ∩ {0}ᶜ} :=
    hB₀.preimage hξm
  have hmeasure : P {ω : Ω | siteMark (d := d) η s ω ∈ B ∩ {0}ᶜ} =
      ∫⁻ ω, ({ω : Ω | siteMark (d := d) η s ω ∈ B ∩ {0}ᶜ}.indicator (fun _ => (1 : ℝ≥0∞))) ω ∂P := by
    rw [lintegral_indicator hSmeas (fun _ => (1 : ℝ≥0∞))]
    simp
  rw [hmeasure]
  refine lintegral_congr_ae ?_
  filter_upwards [hgood] with ω hω
  rcases hω s with h0 | ⟨v, hv⟩
  · have hξ0 : siteMark (d := d) η s ω = 0 := siteMark_eq_zero_of_marksOver_eq_zero h0
    have hnot : siteMark (d := d) η s ω ∉ B ∩ {0}ᶜ := by simp [hξ0]
    have hL : ({ω : Ω | siteMark (d := d) η s ω ∈ B ∩ {0}ᶜ}.indicator
        (fun _ => (1 : ℝ≥0∞))) ω = 0 := by
      have hmem : ω ∉ {ω : Ω | siteMark (d := d) η s ω ∈ B ∩ {0}ᶜ} := hnot
      rw [Set.indicator_of_notMem hmem]
    have hR : ((η ω).marksOver {s}) (JumpVector.val ⁻¹' (B ∩ {0}ᶜ)) = 0 := by
      rw [h0]; simp
    rw [hL, hR]
  · have hξv : siteMark (d := d) η s ω = v.val := siteMark_eq_val_of_marksOver_eq_dirac hv
    by_cases hvb : v.val ∈ B ∩ {0}ᶜ
    · have hset : siteMark (d := d) η s ω ∈ B ∩ {0}ᶜ := by simpa [hξv] using hvb
      have hL : ({ω : Ω | siteMark (d := d) η s ω ∈ B ∩ {0}ᶜ}.indicator
          (fun _ => (1 : ℝ≥0∞))) ω = 1 := by
        have hmem : ω ∈ {ω : Ω | siteMark (d := d) η s ω ∈ B ∩ {0}ᶜ} := hset
        rw [Set.indicator_of_mem hmem]
      have hR : ((η ω).marksOver {s}) (JumpVector.val ⁻¹' (B ∩ {0}ᶜ)) = 1 := by
        have hvpre : v ∈ JumpVector.val ⁻¹' (B ∩ {0}ᶜ) := by simpa using hvb
        rw [hv, Measure.dirac_apply, Set.indicator_of_mem hvpre]
        rfl
      rw [hL, hR]
    · have hset : siteMark (d := d) η s ω ∉ B ∩ {0}ᶜ := by simpa [hξv] using hvb
      have hL : ({ω : Ω | siteMark (d := d) η s ω ∈ B ∩ {0}ᶜ}.indicator
          (fun _ => (1 : ℝ≥0∞))) ω = 0 := by
        have hmem : ω ∉ {ω : Ω | siteMark (d := d) η s ω ∈ B ∩ {0}ᶜ} := hset
        rw [Set.indicator_of_notMem hmem]
      have hR : ((η ω).marksOver {s}) (JumpVector.val ⁻¹' (B ∩ {0}ᶜ)) = 0 := by
        have hvpre : v ∉ JumpVector.val ⁻¹' (B ∩ {0}ᶜ) := by simpa using hvb
        rw [hv, Measure.dirac_apply, Set.indicator_of_notMem hvpre]
      rw [hL, hR]

/-- The mean of the intensity at a time is the truncated mean of the mark. -/
lemma siteMean_eq_truncMeanOf (hη : IsExtendedPoissonProcess η P) (s : ℝ≥0) :
    (P.bind η).siteMean s = Kallenberg.truncMeanOf (siteMark (d := d) η s) P 1 :=
  (siteMean_and_siteSpread_of_law_off_zero (measurable_siteMark hη s)
    (map_siteMark_restrict_eq hη s)).1

/-- The spread of the intensity at a time is the truncated variance of the mark plus the probability
that its norm is larger than `1`. -/
lemma siteSpread_eq (hη : IsExtendedPoissonProcess η P) (s : ℝ≥0) :
    (P.bind η).siteSpread s =
      unitTruncVariance (siteMark (d := d) η s) P +
        P {ω | 1 < ‖siteMark (d := d) η s ω‖} :=
  (siteMean_and_siteSpread_of_law_off_zero (measurable_siteMark hη s)
    (map_siteMark_restrict_eq hη s)).2

omit [IsProbabilityMeasure P] in
/-- The marks at the fixed sites are independent. -/
lemma iIndepFun_siteMark (hη : IsExtendedPoissonProcess η P) :
    iIndepFun (fun s : (P.bind η).fixedSites => siteMark (d := d) η (s : ℝ≥0)) P := by
  classical
  let D := (P.bind η).fixedSites
  let parts : Option D → Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) := fun o ω =>
    (η ω).restrict (o.elim Dᶜ (fun s => {s.1}) ×ˢ Set.univ)
  have hparts : iIndepFun parts P := hη.iIndepFun_parts
  have hsome : iIndepFun (fun s : D => parts (some s)) P :=
    hparts.precomp (g := some) (fun a b h => Option.some.inj h)
  have hcomp := hsome.comp
    (fun s (ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) =>
      markOfMeasure (ρ.marksOver {s.1}))
    (fun s => measurable_markOfMeasure.comp
      (Kallenberg.Internal.PointProcesses.measurable_marksOver_of_measurableSet
        (measurableSet_singleton s.1)))
  refine hcomp.congr ?_
  intro s
  filter_upwards with ω
  have hmarks : (parts (some s) ω).marksOver {s.1} = (η ω).marksOver {s.1} := by
    dsimp [parts, D]
    ext C hC
    rw [Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable _ hC,
      Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable _ hC,
      Measure.restrict_apply ((measurableSet_singleton s.1).prod hC)]
    congr 1
    ext p
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
    tauto
  simp [siteMark, hmarks]

/-- The truncated variances and the tail probabilities of the marks at the fixed sites up to time
`t` have a finite sum. -/
lemma tsum_siteSpread_lt_top (hη : IsExtendedPoissonProcess η P)
    (hint : (P.bind η).IsJumpIntensity) (t : ℝ≥0) :
    ∑' s : {s : (P.bind η).fixedSites // (s : ℝ≥0) ≤ t},
      (unitTruncVariance (siteMark (d := d) η (s : ℝ≥0)) P +
        P {ω | 1 < ‖siteMark (d := d) η (s : ℝ≥0) ω‖}) < ∞ := by
  classical
  let μ := P.bind η
  let D := μ.fixedSites
  have hD0 : (0 : ℝ≥0) ∉ D := by
    intro hmem
    have hpos : 0 < μ ({0} ×ˢ Set.univ) := hmem
    rw [show μ ({0} ×ˢ Set.univ) = 0 from hint.measure_zero] at hpos
    exact (lt_irrefl (0 : ℝ≥0∞)) hpos
  let e : {s : D // (s : ℝ≥0) ≤ t} ≃ ↥(D ∩ Set.Ioc 0 t) :=
    { toFun := fun s =>
        ⟨s.1.1, s.1.2, lt_of_le_of_ne bot_le (Ne.symm fun h => hD0 (h ▸ s.1.2)), s.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2.2⟩
      left_inv := by
        intro s
        rfl
      right_inv := by
        intro x
        rfl }
  have hEq : (∑' s : {s : D // (s : ℝ≥0) ≤ t},
        (unitTruncVariance (siteMark (d := d) η (s : ℝ≥0)) P +
          P {ω | 1 < ‖siteMark (d := d) η (s : ℝ≥0) ω‖})) =
      ∑' x : ↥(D ∩ Set.Ioc 0 t), μ.siteSpread (x : ℝ≥0) := by
    calc (∑' s : {s : D // (s : ℝ≥0) ≤ t},
          (unitTruncVariance (siteMark (d := d) η (s : ℝ≥0)) P +
            P {ω | 1 < ‖siteMark (d := d) η (s : ℝ≥0) ω‖}))
        = ∑' x : ↥(D ∩ Set.Ioc 0 t),
            (unitTruncVariance (siteMark (d := d) η (x : ℝ≥0)) P +
              P {ω | 1 < ‖siteMark (d := d) η (x : ℝ≥0) ω‖}) := by
          let f : ↥(D ∩ Set.Ioc 0 t) → ℝ≥0∞ := fun x =>
            unitTruncVariance (siteMark (d := d) η (x : ℝ≥0)) P +
              P {ω | 1 < ‖siteMark (d := d) η (x : ℝ≥0) ω‖}
          have h := Equiv.tsum_eq e f
          simpa [e, f] using h
      _ = ∑' x : ↥(D ∩ Set.Ioc 0 t), μ.siteSpread (x : ℝ≥0) := by
          refine tsum_congr fun x => ?_
          exact (siteSpread_eq hη (x : ℝ≥0)).symm
  rw [hEq]
  exact hint.tsum_lt_top t

end

section

variable {S T G : Type*} [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace T]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [MeasurableSingletonClass S] in
/-- The image on the marks of the restriction of `ρ` to `{s} ×ˢ C` is the restriction to `C` of the
fibre over `s`. -/
lemma snd_restrict_prod_singleton {ρ : Measure (S × T)} {s : S} {C : Set T}
    (hC : MeasurableSet C) :
    (ρ.restrict ({s} ×ˢ C)).snd = (ρ.marksOver {s}).restrict C := by
  ext B hB
  rw [Measure.snd_apply hB, Measure.restrict_apply (measurable_snd hB)]
  have hR : ((ρ.marksOver {s}).restrict C) B = ρ ({s} ×ˢ (B ∩ C)) := by
    rw [Measure.restrict_apply hB,
      Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable ρ (hB.inter hC)]
  rw [hR]
  congr 1
  ext p
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff]
  tauto

omit [MeasurableSingletonClass S] in
omit [NormedSpace ℝ G] in
/-- A function of the mark is integrable over `{s} ×ˢ C` if and only if it is integrable over `C`
for the fibre over `s`. -/
lemma integrableOn_prod_singleton_iff_marksOver {ρ : Measure (S × T)} {s : S}
    {C : Set T} (hC : MeasurableSet C) {f : T → G} (hf : StronglyMeasurable f) :
    IntegrableOn (fun p : S × T => f p.2) ({s} ×ˢ C) ρ ↔
      IntegrableOn f C (ρ.marksOver {s}) := by
  let ν : Measure (S × T) := ρ.restrict ({s} ×ˢ C)
  have hmap : Measure.map Prod.snd ν = (ρ.marksOver {s}).restrict C :=
    snd_restrict_prod_singleton hC
  change Integrable (fun p : S × T => f (Prod.snd p)) ν ↔ Integrable f ((ρ.marksOver {s}).restrict C)
  rw [← hmap]
  exact (integrable_map_measure hf.aestronglyMeasurable measurable_snd.aemeasurable).symm

omit [MeasurableSingletonClass S] in
/-- The integral of a function of the mark over `{s} ×ˢ C` is its integral over `C` for the fibre
over `s`. -/
lemma setIntegral_prod_singleton_eq_marksOver {ρ : Measure (S × T)} {s : S}
    {C : Set T} (hC : MeasurableSet C) {f : T → G} (hf : StronglyMeasurable f) :
    ∫ p in ({s} ×ˢ C : Set (S × T)), f p.2 ∂ρ =
      ∫ x in C, f x ∂(ρ.marksOver {s}) := by
  let ν : Measure (S × T) := ρ.restrict ({s} ×ˢ C)
  have hmap : Measure.map Prod.snd ν = (ρ.marksOver {s}).restrict C :=
    snd_restrict_prod_singleton hC
  change ∫ p : S × T, f (Prod.snd p) ∂ν = ∫ x : T, f x ∂((ρ.marksOver {s}).restrict C)
  rw [← hmap]
  rw [MeasureTheory.integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]

/-- The integral of a function of the mark over finitely many fibres is the sum of the integrals
over the fibres. -/
lemma integral_iUnion_fibres_finset {ι : Type*} {ρ : Measure (ℝ≥0 × T)}
    (F : Finset ι) (st : ι → ℝ≥0) (hst : Function.Injective st)
    (C : ι → Set T) (hC : ∀ i, MeasurableSet (C i))
    {f : T → G} (hf : StronglyMeasurable f)
    (hIntF : ∀ i, IntegrableOn (fun x : T => f x) (C i) (ρ.marksOver {st i})) :
    ∫ p in (⋃ i ∈ F, ({st i} ×ˢ C i : Set (ℝ≥0 × T))), f p.2 ∂ρ =
      ∑ i ∈ F, ∫ x in C i, f x ∂(ρ.marksOver {st i}) := by
  classical
  have hmeas : ∀ i ∈ F, MeasurableSet ({st i} ×ˢ C i : Set (ℝ≥0 × T)) :=
    fun i _ => (measurableSet_singleton (st i)).prod (hC i)
  have hdisj : (↑F : Set ι).Pairwise (Function.onFun Disjoint fun i => ({st i} ×ˢ C i : Set (ℝ≥0 × T))) := by
    intro a _ b _ hab
    change Disjoint ({st a} ×ˢ C a) ({st b} ×ˢ C b)
    rw [Set.disjoint_left]
    rintro p ⟨hp1, _⟩ ⟨hp2, _⟩
    exact hab (hst (by simpa using hp1.symm.trans hp2))
  rw [integral_biUnion_finset F hmeas hdisj]
  · exact Finset.sum_congr rfl fun i _ => setIntegral_prod_singleton_eq_marksOver (hC i) hf
  · intro i _
    exact (integrableOn_prod_singleton_iff_marksOver (hC i) hf).2 (hIntF i)

end

section

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}

/-- The union of the full fibres over the points of a finite set of fixed sites. -/
def fixedSiteSet (D : Set ℝ≥0) (F : Finset D) :
    Set (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) :=
  ⋃ s ∈ F, ({s.1} ×ˢ Set.univ)

omit [IsProbabilityMeasure P] in
/-- The small jumps up to time `t` over finitely many fixed sites are the small marks over those
sites which are at most `t`. -/
lemma fixedSiteSet_inter_smallJumps (hD0 : (0 : ℝ≥0) ∉ (P.bind η).fixedSites)
    (F : Finset (P.bind η).fixedSites) (t : ℝ≥0) :
    fixedSiteSet (P.bind η).fixedSites F ∩ smallJumps (EuclideanSpace ℝ (Fin d)) t =
      ⋃ s ∈ F.filter (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t),
        ({s.1} ×ˢ (JumpVector.val ⁻¹' {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1})) := by
  ext p
  simp only [fixedSiteSet, smallJumps, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_prod,
    Set.mem_singleton_iff, Set.mem_univ, Set.mem_preimage, Finset.mem_filter,
    Set.mem_Ioc]
  constructor
  · rintro ⟨⟨s, hsF, hp1, -⟩, hpIoc, hnorm⟩
    exact ⟨s, ⟨hsF, hp1 ▸ hpIoc.2⟩, hp1, hnorm⟩
  · rintro ⟨s, ⟨hsF, hst⟩, hp1, hnorm⟩
    have hs0 : (0 : ℝ≥0) < s.1 :=
      lt_of_le_of_ne bot_le (Ne.symm fun h => hD0 (h ▸ s.2))
    refine ⟨⟨s, hsF, hp1, trivial⟩, ⟨?_, hp1 ▸ hst⟩, hnorm⟩
    rw [hp1]
    exact hs0

/-- The marks of norm at most `1` are integrable for a measure of mass at most `1`. -/
lemma integrableOn_val_marksOver_unit
    {κ : Measure (JumpVector (EuclideanSpace ℝ (Fin d)))} (hκ : κ Set.univ ≤ 1) :
    IntegrableOn (fun x : JumpVector (EuclideanSpace ℝ (Fin d)) => x.val)
      (JumpVector.val ⁻¹' {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}) κ := by
  have hC : MeasurableSet (JumpVector.val ⁻¹' {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}) :=
    measurableSet_preimage JumpVector.measurable_val
      (measurableSet_le continuous_norm.measurable measurable_const)
  have hlt : κ (JumpVector.val ⁻¹' {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1}) < ∞ :=
    lt_of_le_of_lt (le_trans (measure_mono (Set.subset_univ _)) hκ) ENNReal.one_lt_top
  refine integrableOn_of_norm_le_one hC hlt ?_ ?_
  · exact JumpVector.measurable_val.aestronglyMeasurable
  · intro x hx
    exact hx

open Classical in
/-- If the fibre over `s` is zero or a Dirac measure, its integral over the marks in `C` is the mark
at `s` if it belongs to `C`, and zero otherwise. -/
lemma integral_marksOver_val_eq {s : ℝ≥0} {ω : Ω}
    (hω : (η ω).marksOver {s} = 0 ∨
      ∃ v : JumpVector (EuclideanSpace ℝ (Fin d)), (η ω).marksOver {s} = Measure.dirac v)
    {C : Set (EuclideanSpace ℝ (Fin d))} :
    ∫ x in (JumpVector.val ⁻¹' C), x.val ∂(η ω).marksOver {s} =
      if siteMark (d := d) η s ω ∈ C then siteMark (d := d) η s ω else 0 := by
  classical
  rcases hω with h0 | ⟨v, hv⟩
  · have hξ0 : siteMark (d := d) η s ω = 0 := siteMark_eq_zero_of_marksOver_eq_zero h0
    rw [h0, hξ0]
    simp
  · have hξv : siteMark (d := d) η s ω = v.val := siteMark_eq_val_of_marksOver_eq_dirac hv
    rw [hv, hξv, setIntegral_dirac]
    simp [Set.mem_preimage]

omit [IsProbabilityMeasure P] in
/-- Almost surely, the integral of an extended Poisson process over the small jumps at finitely many
fixed sites up to time `t` is the sum of the marks of norm at most `1` at these sites. -/
lemma ae_setIntegral_fixedSiteSet_inter_smallJumps (hη : IsExtendedPoissonProcess η P)
    (hint : (P.bind η).IsJumpIntensity) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ F : Finset (P.bind η).fixedSites,
      ∫ p in fixedSiteSet (P.bind η).fixedSites F ∩ smallJumps (EuclideanSpace ℝ (Fin d)) t,
        p.2.val ∂(η ω) =
        ∑ s ∈ F.filter (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t),
          (if ‖siteMark (d := d) η (s : ℝ≥0) ω‖ ≤ 1 then
            siteMark (d := d) η (s : ℝ≥0) ω else 0) := by
  classical
  have hD0 : (0 : ℝ≥0) ∉ (P.bind η).fixedSites := by
    intro hmem
    have hpos : 0 < (P.bind η) ({0} ×ˢ Set.univ) := hmem
    rw [show (P.bind η) ({0} ×ˢ Set.univ) = 0 from hint.measure_zero] at hpos
    exact (lt_irrefl (0 : ℝ≥0∞)) hpos
  have hgood := ae_marksOver_eq_zero_or_dirac hη
  have hle := hη.isMarkedPointProcess.ae_le_one
  filter_upwards [hgood, hle] with ω hω hωle
  intro F
  let F' : Finset (P.bind η).fixedSites := F.filter (fun s => (s : ℝ≥0) ≤ t)
  have hset := fixedSiteSet_inter_smallJumps (η := η) hD0 F t
  rw [hset]
  have hIntF : ∀ s : (P.bind η).fixedSites,
      IntegrableOn (fun x : JumpVector (EuclideanSpace ℝ (Fin d)) => x.val)
        (JumpVector.val ⁻¹' {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1})
        ((η ω).marksOver {(s : ℝ≥0)}) := by
    intro s
    have hκ : (η ω).marksOver {(s : ℝ≥0)} Set.univ ≤ 1 := by
      rw [Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable (η ω) MeasurableSet.univ]
      simpa using hωle (s : ℝ≥0)
    exact integrableOn_val_marksOver_unit hκ
  rw [integral_iUnion_fibres_finset F' (fun s : (P.bind η).fixedSites => (s : ℝ≥0))
    Subtype.val_injective (fun _ => JumpVector.val ⁻¹' {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1})
    (fun _ => measurableSet_preimage JumpVector.measurable_val
      (measurableSet_le continuous_norm.measurable measurable_const))
    (f := fun x : JumpVector (EuclideanSpace ℝ (Fin d)) => x.val)
    JumpVector.measurable_val.stronglyMeasurable (fun s => hIntF s)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_marksOver_val_eq (hω (s : ℝ≥0))]
  by_cases hnorm : ‖siteMark (d := d) η (s : ℝ≥0) ω‖ ≤ 1
  · have hmem : siteMark (d := d) η (s : ℝ≥0) ω ∈ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} := hnorm
    rw [ite_eq_left hmem, ite_eq_left hnorm]
  · have hmem : siteMark (d := d) η (s : ℝ≥0) ω ∉ {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1} := hnorm
    rw [ite_eq_right hmem, ite_eq_right hnorm]

/-- The integral of the intensity over the small jumps at finitely many fixed sites up to time `t`
is the sum of the means at these sites. -/
lemma setIntegral_bind_fixedSiteSet_inter_smallJumps (hη : IsExtendedPoissonProcess η P)
    (hint : (P.bind η).IsJumpIntensity) (t : ℝ≥0) (F : Finset (P.bind η).fixedSites) :
    ∫ p in fixedSiteSet (P.bind η).fixedSites F ∩ smallJumps (EuclideanSpace ℝ (Fin d)) t,
      p.2.val ∂(P.bind η) =
      ∑ s ∈ F.filter (fun s : (P.bind η).fixedSites => (s : ℝ≥0) ≤ t),
        (P.bind η).siteMean (s : ℝ≥0) := by
  classical
  have hD0 : (0 : ℝ≥0) ∉ (P.bind η).fixedSites := by
    intro hmem
    have hpos : 0 < (P.bind η) ({0} ×ˢ Set.univ) := hmem
    rw [show (P.bind η) ({0} ×ˢ Set.univ) = 0 from hint.measure_zero] at hpos
    exact (lt_irrefl (0 : ℝ≥0∞)) hpos
  have hbf := (Kallenberg.Internal.PointProcesses.isBoundedlyFinite_and_fibre_le_one_of_isExtendedPoissonProcess hη).2
  let F' : Finset (P.bind η).fixedSites := F.filter (fun s => (s : ℝ≥0) ≤ t)
  rw [fixedSiteSet_inter_smallJumps (η := η) hD0 F t]
  have hIntF : ∀ s : (P.bind η).fixedSites,
      IntegrableOn (fun x : JumpVector (EuclideanSpace ℝ (Fin d)) => x.val)
        (JumpVector.val ⁻¹' {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1})
        ((P.bind η).marksOver {(s : ℝ≥0)}) := by
    intro s
    have hκ : ((P.bind η).marksOver {(s : ℝ≥0)}) Set.univ ≤ 1 := by
      rw [Kallenberg.Internal.PointProcesses.marksOver_apply_of_measurable (P.bind η) MeasurableSet.univ]
      simpa using hbf (s : ℝ≥0)
    exact integrableOn_val_marksOver_unit hκ
  rw [integral_iUnion_fibres_finset F' (fun s : (P.bind η).fixedSites => (s : ℝ≥0))
    Subtype.val_injective (fun _ => JumpVector.val ⁻¹' {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ≤ 1})
    (fun _ => measurableSet_preimage JumpVector.measurable_val
      (measurableSet_le continuous_norm.measurable measurable_const))
    (f := fun x : JumpVector (EuclideanSpace ℝ (Fin d)) => x.val)
    JumpVector.measurable_val.stronglyMeasurable (fun s => hIntF s)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rfl

/-- A measure whose fibres have mass at most `1` gives the fibres over a finite set of sites at most
the mass of its number of points. -/
lemma measure_fixedSiteSet_le_card {D : Set ℝ≥0}
    {ρ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hle : ∀ s, ρ ({s} ×ˢ Set.univ) ≤ 1) (F : Finset D) :
    ρ (fixedSiteSet (d := d) D F) ≤ (F.card : ℝ≥0∞) := by
  classical
  have hmeas : ∀ s ∈ F, MeasurableSet ({s.1} ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) :=
    fun s _ => (measurableSet_singleton s.1).prod MeasurableSet.univ
  have hdisj : (↑F : Set D).PairwiseDisjoint fun s : D =>
      ({s.1} ×ˢ (Set.univ : Set (JumpVector (EuclideanSpace ℝ (Fin d))))) := by
    intro a _ b _ hab
    change Disjoint ({a.1} ×ˢ _) ({b.1} ×ˢ _)
    rw [Set.disjoint_left]
    rintro p ⟨hp1, _⟩ ⟨hp2, _⟩
    exact hab (Subtype.ext ((Set.mem_singleton_iff.mp hp1).symm.trans (Set.mem_singleton_iff.mp hp2)))
  rw [fixedSiteSet, measure_biUnion_finset (μ := ρ) hdisj hmeas]
  calc ∑ s ∈ F, ρ ({s.1} ×ˢ Set.univ)
      ≤ ∑ _s ∈ F, (1 : ℝ≥0∞) := Finset.sum_le_sum fun s _ => hle s.1
    _ = (F.card : ℝ≥0∞) := by simp

end

end Kallenberg.Internal.LevyProcesses
