/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.CampbellMeasureIntegrals
public import Kallenberg.Internal.PalmMeasures.StationaryLatticeCycles
public import Kallenberg.Internal.PalmMeasures.FirstPointPalmInversion
public import Kallenberg.Internal.PalmMeasures.OrderedPointsVoronoiAtoms
public import Kallenberg.Internal.PalmMeasures.RefinedCampbellFormula

/-! # Auxiliary results: Time-cycle duality for σ-finite measures

Lemmas for the proofs of the statements of `Kallenberg.PalmMeasures.PalmInversion`.

The main tool is the refined Campbell formula from the cycle side,
`lintegral_lintegral_cycleToTime`: a cycle-stationary pseudo-law `Q` is the Palm measure of
`cycleToTime Q`. It gives the stationarity and the σ-finiteness of `cycleToTime Q`, and the formula
`timeToCycle (cycleToTime Q) = Q`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

section Tools

variable {T : Type*} [MeasurableSpace T] [AddAction ℝ T]

/-- The joint shift, applied to the boundedly finite version of the measure. It is jointly
measurable. -/
private noncomputable def shiftVersion (p : ℝ × (Measure ℝ × T)) : Measure ℝ × T :=
  Measure.vaddPair p.1 (boundedlyFinitePair p.2)

private lemma measurable_shiftVersion [MeasurableVAdd₂ ℝ T] : Measurable (shiftVersion (T := T)) :=
  measurable_vaddPair_boundedlyFinitePair

omit [MeasurableSpace T] in
private lemma shiftVersion_eq (r : ℝ) {z : Measure ℝ × T} (hz : z.1.IsBoundedlyFinite) :
    shiftVersion (r, z) = Measure.vaddPair r z := by
  rw [shiftVersion, boundedlyFinitePair_eq_self hz]

omit [AddAction ℝ T] in
/-- The integral over the points is a measurable function of the pair, if one takes the boundedly
finite version. -/
private lemma measurable_lintegral_evalKernelVersion {h : (Measure ℝ × T) × ℝ → ℝ≥0∞} (hh : Measurable h) :
    Measurable fun y : Measure ℝ × T ↦ ∫⁻ x, h (y, x) ∂(evalKernelVersion (S := ℝ) y.1) := by
  let K : Kernel (Measure ℝ × T) ℝ := (evalKernelVersion (S := ℝ)).comap Prod.fst measurable_fst
  have hE : IsSFiniteKernel (evalKernelVersion (S := ℝ)) := isSFiniteKernel_evalKernelVersion
  have hK : IsSFiniteKernel K := Kernel.IsSFiniteKernel.comap (κ := evalKernelVersion (S := ℝ)) (g := Prod.fst) measurable_fst
  exact hh.lintegral_kernel_prod_right' (κ := K)

/-- The measures of the domain of the duality: locally finite, simple, with infinitely many points
on both sides of `0`. -/
private def IsGood (μ : Measure ℝ) : Prop :=
  μ.IsBoundedlyFinite ∧ μ.IsSimplePointMeasure ∧ μ (Set.Ioi 0) = ∞ ∧ μ (Set.Iic 0) = ∞

omit [AddAction ℝ T] in
private lemma measurableSet_isGood : MeasurableSet {z : Measure ℝ × T | IsGood z.1} := by
  have h1 : MeasurableSet {μ : Measure ℝ | μ (Set.Ioi 0) = ∞} :=
    (Measure.measurable_coe measurableSet_Ioi) (measurableSet_singleton ∞)
  have h2 : MeasurableSet {μ : Measure ℝ | μ (Set.Iic 0) = ∞} :=
    (Measure.measurable_coe measurableSet_Iic) (measurableSet_singleton ∞)
  exact measurable_fst ((BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite (S := ℝ)).inter
    ((Kallenberg.Internal.PointProcesses.measurableSet_isSimplePointMeasure (S := ℝ)).inter (h1.inter h2)))

/-- The real points of a good measure. -/
private lemma IsGood.exists_points {μ : Measure ℝ} (h : IsGood μ) :
    ∃ a : ℤ → ℝ, StrictMono a ∧ a 0 ≤ 0 ∧ 0 < a 1 ∧ Tendsto a atTop atTop ∧ Tendsto a atBot atBot ∧
      μ = Measure.sum (fun k ↦ Measure.dirac (a k)) ∧ ∀ n, orderedPoint μ n = (a n : EReal) := by
  obtain ⟨a, ha, h0, h1, ht, hb, hμ⟩ := exists_strictMono_sum_dirac_of_isSimplePointMeasure h.1 h.2.1 h.2.2.1 h.2.2.2
  exact ⟨a, ha, h0, h1, ht, hb, hμ, fun n ↦ by rw [hμ, orderedPoint_sum_dirac ha h0 h1 n]⟩

private lemma lintegral_sum_dirac_real (a : ℤ → ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂(Measure.sum fun k ↦ Measure.dirac (a k)) = ∑' k, f (a k) := by
  rw [lintegral_sum_measure]
  exact tsum_congr fun k ↦ lintegral_dirac _ _

omit [MeasurableSpace T] in
/-- The integral over the points of the shifted measure. -/
private lemma lintegral_vaddPair_fst {z : Measure ℝ × T} {a : ℤ → ℝ} (hz : z.1 = Measure.sum fun k ↦ Measure.dirac (a k))
    (r : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) : ∫⁻ x, f x ∂(Measure.vaddPair r z).1 = ∑' k, f (r + a k) := by
  rw [vaddPair_fst, lintegral_map hf (measurable_const_add r), hz, lintegral_sum_dirac_real]

omit [MeasurableSpace T] in
/-- The good measures are stable under the shifts. -/
private lemma IsGood.vaddPair {z : Measure ℝ × T} (h : IsGood z.1) (r : ℝ) : IsGood (Measure.vaddPair r z).1 := by
  exact ⟨isBoundedlyFinite_map_add_left h.1 r, isSimplePointMeasure_map_add_left h.2.1 r,
    measure_Ioi_map_add_eq_top h.1 r h.2.2.1, measure_Iic_map_add_eq_top h.1 r h.2.2.2⟩

omit [MeasurableSpace T] in
/-- After the shift that moves the `k`-th point to `0`, the points are `a (m + k) - a k`. -/
private lemma orderedPoint_vaddPair_neg {z : Measure ℝ × T} {a : ℤ → ℝ} (ha : StrictMono a)
    (hz : z.1 = Measure.sum fun k ↦ Measure.dirac (a k)) (k m : ℤ) :
    orderedPoint (Measure.vaddPair (-(a k)) z).1 m = ((a (m + k) - a k : ℝ) : EReal) := by
  rw [vaddPair_fst, hz]
  exact orderedPoint_map_add_neg_sum_dirac ha k m

omit [AddAction ℝ T] in
private lemma measurable_toReal_orderedPoint (n : ℤ) : Measurable fun z : Measure ℝ × T ↦ (orderedPoint z.1 n).toReal :=
  measurable_ereal_toReal.comp ((measurable_orderedPoint n).comp measurable_fst)

/-- Two almost everywhere measurable maps with the same integrals of all test functions are
identically distributed. -/
private lemma identDistrib_of_forall_lintegral_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {f g : α → β} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (h : ∀ F : β → ℝ≥0∞, Measurable F → ∫⁻ x, F (f x) ∂μ = ∫⁻ x, F (g x) ∂μ) : IdentDistrib f g μ μ := by
  refine ⟨hf, hg, Measure.ext_of_lintegral _ fun F hF ↦ ?_⟩
  rw [lintegral_map' hF.aemeasurable hf, lintegral_map' hF.aemeasurable hg, h F hF]

/-- The point `t_0` has mass `1`. -/
private lemma IsGood.apply_singleton_orderedPoint_zero {μ : Measure ℝ} (h : IsGood μ) : μ {(orderedPoint μ 0).toReal} = 1 := by
  obtain ⟨a, ha, -, -, -, -, hμ, hord⟩ := h.exists_points
  rw [hord 0, EReal.toReal_coe]
  have h1 := lintegral_sum_dirac_real a (({a 0} : Set ℝ).indicator 1)
  rw [← hμ, lintegral_indicator_one (measurableSet_singleton _)] at h1
  have h2 : ∀ k : ℤ, k ≠ 0 → ({a 0} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞) (a k) = 0 := by
    intro k hk
    have hne : a k ∉ ({a 0} : Set ℝ) := fun h' ↦ hk (ha.injective h')
    exact Set.indicator_of_notMem hne _
  rw [h1, tsum_eq_single 0 h2]
  simp

end Tools

section CycleSide

variable {T : Type*} [MeasurableSpace T] [AddAction ℝ T] [MeasurableVAdd₂ ℝ T] {Q : Measure (Measure ℝ × T)}

/-- Step for Theorem 31.4 of [kallenberg2021]: the refined Campbell formula from the cycle side. A
cycle-stationary pseudo-law `Q` with `ξ {0} = 1` satisfies the formula that characterizes the Palm
measure of the time-stationary pseudo-law `cycleToTime Q`. -/
theorem lintegral_lintegral_cycleToTime (hQ : IsCycleStationaryLaw Q) (h0 : ∀ᵐ z ∂Q, z.1 {0} = 1)
    {h : (Measure ℝ × T) × ℝ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ y, ∫⁻ x, h (y, x) ∂y.1 ∂(cycleToTime Q) = ∫⁻ z, ∫⁻ x, h (Measure.vaddPair x z, x) ∂volume ∂Q := by
  have hgood : ∀ᵐ z ∂Q, IsGood z.1 := by
    filter_upwards [hQ.ae_isBoundedlyFinite, hQ.ae_isSimplePointMeasure, hQ.ae_eq_top] with z h1 h2 h3
    exact ⟨h1, h2, h3.1, h3.2⟩
  let H : Measure ℝ × T → ℝ≥0∞ := fun y ↦ ∫⁻ x, h (y, x) ∂(evalKernelVersion (S := ℝ) y.1)
  have hH : Measurable H := measurable_lintegral_evalKernelVersion hh
  let t : ℤ → Measure ℝ × T → ℝ := fun n z ↦ (orderedPoint z.1 n).toReal
  have ht : ∀ n, Measurable (t n) := measurable_toReal_orderedPoint
  let S : ℤ → Set ((Measure ℝ × T) × ℝ) := fun k ↦ {q | t (-k) q.1 < -q.2 ∧ -q.2 ≤ t (1 - k) q.1}
  have hS : ∀ k, MeasurableSet (S k) := fun k ↦
    (measurableSet_lt ((ht _).comp measurable_fst) measurable_snd.neg).inter
      (measurableSet_le measurable_snd.neg ((ht _).comp measurable_fst))
  let f : (Measure ℝ × T) × ℝ → ℝ≥0∞ := fun q ↦ h (shiftVersion (q.2, q.1), q.2)
  have hf : Measurable f := hh.comp ((measurable_shiftVersion.comp (measurable_snd.prodMk measurable_fst)).prodMk measurable_snd)
  let G : ℤ → Measure ℝ × T → ℝ≥0∞ := fun k z ↦ ∫⁻ x, (S k).indicator f (z, x)
  have hG : ∀ k, Measurable (G k) := fun k ↦ (hf.indicator (hS k)).lintegral_prod_right'
  have hident : ∀ k : ℤ, IdentDistrib (fun z ↦ G k (Measure.vaddPair (-(orderedPoint z.1 k).toReal) z)) (G k) Q Q :=
    fun k ↦ (hQ.identDistrib k).comp (hG k)
  -- the integral over the first interval, split over the points
  have h3 : ∀ᵐ z ∂Q, ∫⁻ r in {r : ℝ | 0 < r ∧ (r : EReal) < orderedPoint z.1 1}, H (Measure.vaddPair (-r) z) =
      ∑' k : ℤ, G k (Measure.vaddPair (-(orderedPoint z.1 k).toReal) z) := by
    filter_upwards [hgood, h0] with z hz hz0
    obtain ⟨a, ha, ha0, ha1, -, -, hμ, hord⟩ := hz.exists_points
    have ha00 : a 0 = 0 := eq_zero_of_sum_dirac_singleton_zero_eq_one ha ha0 ha1 (hμ ▸ hz0)
    have hset : {r : ℝ | 0 < r ∧ (r : EReal) < orderedPoint z.1 1} = Set.Ioo 0 (a 1) := by
      ext r
      simp only [hord 1, EReal.coe_lt_coe_iff, Set.mem_ofPred_eq, Set.mem_Ioo]
    have hHr : ∀ r : ℝ, H (Measure.vaddPair (-r) z) = ∑' k : ℤ, h (shiftVersion (-r, z), a k - r) := by
      intro r
      have hb := (hz.vaddPair (-r)).1
      change ∫⁻ x, h (Measure.vaddPair (-r) z, x) ∂(evalKernelVersion (S := ℝ) (Measure.vaddPair (-r) z).1) = _
      rw [evalKernelVersion_apply_of_isBoundedlyFinite hb,
        lintegral_vaddPair_fst (f := fun x ↦ h (Measure.vaddPair (-r) z, x)) hμ (-r) (hh.comp measurable_prodMk_left)]
      refine tsum_congr fun k ↦ ?_
      rw [shiftVersion_eq (-r) hz.1, neg_add_eq_sub]
    have hterm : ∀ k : ℤ, Measurable fun r : ℝ ↦ h (shiftVersion (-r, z), a k - r) := fun k ↦
      hh.comp ((measurable_shiftVersion.comp (measurable_neg.prodMk measurable_const)).prodMk (measurable_const.sub measurable_id))
    rw [hset]
    simp_rw [hHr]
    rw [lintegral_tsum fun k ↦ (hterm k).aemeasurable]
    refine tsum_congr fun k ↦ ?_
    rw [hord k, EReal.toReal_coe, Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := volume)),
      ← lintegral_indicator measurableSet_Ioc]
    change _ = ∫⁻ x, (S k).indicator f (Measure.vaddPair (-(a k)) z, x)
    rw [← lintegral_sub_left_eq_self (fun x ↦ (S k).indicator f (Measure.vaddPair (-(a k)) z, x)) (a k)]
    refine lintegral_congr fun r ↦ ?_
    have hmem : (Measure.vaddPair (-(a k)) z, a k - r) ∈ S k ↔ r ∈ Set.Ioc 0 (a 1) := by
      simp only [S, t, Set.mem_ofPred_eq, orderedPoint_vaddPair_neg ha hμ, EReal.toReal_coe, Set.mem_Ioc]
      rw [show -k + k = 0 by ring, show 1 - k + k = 1 by ring, ha00]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    by_cases hr : r ∈ Set.Ioc 0 (a 1)
    · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (hmem.2 hr)]
      change _ = h (shiftVersion (a k - r, Measure.vaddPair (-(a k)) z), a k - r)
      rw [shiftVersion_eq _ (hz.vaddPair _).1, vaddPair_add, shiftVersion_eq _ hz.1]
      congr 3
      ring
    · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem fun h' ↦ hr (hmem.1 h')]
  -- the sum of the integrals over the gaps
  have h5 : ∀ᵐ z ∂Q, ∑' k : ℤ, G k z = ∫⁻ x, h (Measure.vaddPair x z, x) := by
    filter_upwards [hgood] with z hz
    obtain ⟨a, ha, ha0, ha1, htop, hbot, hμ, hord⟩ := hz.exists_points
    let E : ℤ → Set ℝ := fun j ↦ (fun x : ℝ ↦ -x) ⁻¹' Set.Ioc (a j) (a (j + 1))
    have hE : ∀ j, MeasurableSet (E j) := fun j ↦ measurable_neg measurableSet_Ioc
    have hEd : Pairwise (Function.onFun Disjoint E) := fun i j hij ↦ (pairwise_disjoint_Ioc_succ ha hij).preimage _
    have hEU : ⋃ j, E j = Set.univ := by
      rw [← Set.preimage_iUnion, iUnion_Ioc_succ_eq_univ ha htop hbot, Set.preimage_univ]
    have hGk : ∀ k : ℤ, G k z = ∫⁻ x in E (-k), h (Measure.vaddPair x z, x) := by
      intro k
      rw [← lintegral_indicator (hE _)]
      refine lintegral_congr fun x ↦ ?_
      have hmem : (z, x) ∈ S k ↔ x ∈ E (-k) := by
        simp only [S, t, E, Set.mem_ofPred_eq, hord, EReal.toReal_coe, Set.mem_preimage, Set.mem_Ioc]
        rw [show 1 - k = -k + 1 by ring]
      by_cases hx : x ∈ E (-k)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.2 hx)]
        change h (shiftVersion (x, z), x) = _
        rw [shiftVersion_eq _ hz.1]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem fun h' ↦ hx (hmem.1 h')]
    simp_rw [hGk]
    refine ((Equiv.neg ℤ).tsum_eq fun j ↦ ∫⁻ x in E j, h (Measure.vaddPair x z, x)).trans ?_
    rw [← lintegral_iUnion hE hEd, hEU, Measure.restrict_univ]
  calc ∫⁻ y, ∫⁻ x, h (y, x) ∂y.1 ∂(cycleToTime Q) = ∫⁻ y, H y ∂(cycleToTime Q) := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_isBoundedlyFinite_cycleToTime hQ] with y hy
        change _ = ∫⁻ x, h (y, x) ∂(evalKernelVersion (S := ℝ) y.1)
        rw [evalKernelVersion_apply_of_isBoundedlyFinite hy]
    _ = ∫⁻ z, ∑' k : ℤ, G k (Measure.vaddPair (-(orderedPoint z.1 k).toReal) z) ∂Q := by
        rw [lintegral_cycleToTime hQ.ae_isBoundedlyFinite hH]
        exact lintegral_congr_ae h3
    _ = ∑' k : ℤ, ∫⁻ z, G k z ∂Q := by
        rw [lintegral_tsum fun k ↦ (hident k).aemeasurable_fst]
        exact tsum_congr fun k ↦ (hident k).lintegral_eq
    _ = ∫⁻ z, ∫⁻ x, h (Measure.vaddPair x z, x) ∂volume ∂Q := by
        rw [← lintegral_tsum fun k ↦ (hG k).aemeasurable]
        exact lintegral_congr_ae h5

private lemma ae_isGood_cycleToTime (hQ : IsCycleStationaryLaw Q) : ∀ᵐ y ∂(cycleToTime Q), IsGood y.1 := by
  filter_upwards [ae_isBoundedlyFinite_cycleToTime hQ, ae_isSimplePointMeasure_cycleToTime hQ, ae_eq_top_cycleToTime hQ] with
    y h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2⟩

/-- Step for Theorem 31.4 of [kallenberg2021]: if `Q` is a cycle-stationary pseudo-law with
`ξ {0} = 1`, then `cycleToTime Q` is a time-stationary pseudo-law. -/
theorem isTimeStationaryLaw_cycleToTime (hQ : IsCycleStationaryLaw Q) (h0 : ∀ᵐ z ∂Q, z.1 {0} = 1) :
    IsTimeStationaryLaw (cycleToTime Q) := by
  refine ⟨ae_isBoundedlyFinite_cycleToTime hQ, ae_isSimplePointMeasure_cycleToTime hQ, fun s ↦ ?_⟩
  have hgoodW := ae_isGood_cycleToTime hQ
  have hsm : ∀ s : ℝ, Measurable fun y : Measure ℝ × T ↦ shiftVersion (s, y) := fun s ↦
    measurable_shiftVersion.comp measurable_prodMk_left
  refine identDistrib_of_forall_lintegral_eq (f := fun y : Measure ℝ × T ↦ Measure.vaddPair s (y.1, y.2)) ?_
    (measurable_fst.prodMk measurable_snd).aemeasurable fun F hF ↦ ?_
  · refine (hsm s).aemeasurable.congr ?_
    filter_upwards [hgoodW] with y hy
    exact shiftVersion_eq s hy.1
  let t : Measure ℝ × T → ℝ := fun z ↦ (orderedPoint z.1 0).toReal
  have ht : Measurable t := measurable_toReal_orderedPoint 0
  let D₁ : Set ((Measure ℝ × T) × ℝ) := {q | q.2 = t q.1}
  let D₂ : Set ((Measure ℝ × T) × ℝ) := {q | q.2 = s + t (shiftVersion (-s, q.1))}
  have hD₁ : MeasurableSet D₁ := measurableSet_eq_fun measurable_snd (ht.comp measurable_fst)
  have hD₂ : MeasurableSet D₂ :=
    measurableSet_eq_fun measurable_snd (measurable_const.add (ht.comp ((hsm (-s)).comp measurable_fst)))
  let h₁ : (Measure ℝ × T) × ℝ → ℝ≥0∞ := fun q ↦ F (shiftVersion (s, q.1)) * D₁.indicator 1 q
  let h₂ : (Measure ℝ × T) × ℝ → ℝ≥0∞ := fun q ↦ F q.1 * D₂.indicator 1 q
  have hh₁ : Measurable h₁ := (hF.comp ((hsm s).comp measurable_fst)).mul (measurable_one.indicator hD₁)
  have hh₂ : Measurable h₂ := (hF.comp measurable_fst).mul (measurable_one.indicator hD₂)
  have e₁ : ∫⁻ y, F (Measure.vaddPair s (y.1, y.2)) ∂(cycleToTime Q) = ∫⁻ y, ∫⁻ x, h₁ (y, x) ∂y.1 ∂(cycleToTime Q) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hgoodW] with y hy
    have h1 : ∀ x : ℝ, h₁ (y, x) = F (Measure.vaddPair s y) * ({t y} : Set ℝ).indicator 1 x := by
      intro x
      change F (shiftVersion (s, y)) * _ = _
      rw [shiftVersion_eq s hy.1]
      rfl
    simp_rw [h1]
    rw [lintegral_const_mul _ (measurable_one.indicator (measurableSet_singleton _)),
      lintegral_indicator_one (measurableSet_singleton _), hy.apply_singleton_orderedPoint_zero, mul_one]
  have e₂ : ∫⁻ y, F (y.1, y.2) ∂(cycleToTime Q) = ∫⁻ y, ∫⁻ x, h₂ (y, x) ∂y.1 ∂(cycleToTime Q) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hgoodW] with y hy
    let c : ℝ := t (Measure.vaddPair (-s) y)
    have h1 : ∀ x : ℝ, h₂ (y, x) = F y * ({s + c} : Set ℝ).indicator 1 x := by
      intro x
      have h2 : D₂.indicator (1 : (Measure ℝ × T) × ℝ → ℝ≥0∞) (y, x) =
          ({s + t (shiftVersion (-s, y))} : Set ℝ).indicator 1 x := rfl
      change F y * _ = _
      rw [h2, shiftVersion_eq (-s) hy.1]
    have h3 : y.1 {s + c} = 1 := by
      have h4 := (hy.vaddPair (-s)).apply_singleton_orderedPoint_zero
      rw [vaddPair_fst, Measure.map_apply (measurable_const_add _) (measurableSet_singleton _)] at h4
      convert h4 using 2
      ext x
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      change x = s + c ↔ -s + x = c
      constructor <;> intro h <;> linarith
    simp_rw [h1]
    rw [lintegral_const_mul _ (measurable_one.indicator (measurableSet_singleton _)),
      lintegral_indicator_one (measurableSet_singleton _), h3, mul_one]
  rw [e₁, e₂, lintegral_lintegral_cycleToTime hQ h0 hh₁, lintegral_lintegral_cycleToTime hQ h0 hh₂]
  refine lintegral_congr_ae ?_
  filter_upwards [hQ.ae_isBoundedlyFinite, hQ.ae_isSimplePointMeasure, hQ.ae_eq_top] with z hz1 hz2 hz3
  have hz : IsGood z.1 := ⟨hz1, hz2, hz3.1, hz3.2⟩
  rw [← lintegral_add_left_eq_self (fun u : ℝ ↦ h₂ (Measure.vaddPair u z, u)) s]
  refine lintegral_congr fun x ↦ ?_
  change F (shiftVersion (s, Measure.vaddPair x z)) * ({t (Measure.vaddPair x z)} : Set ℝ).indicator 1 x =
    F (Measure.vaddPair (s + x) z) *
      ({s + t (shiftVersion (-s, Measure.vaddPair (s + x) z))} : Set ℝ).indicator 1 (s + x)
  rw [shiftVersion_eq _ (hz.vaddPair _).1, shiftVersion_eq _ (hz.vaddPair _).1, vaddPair_add, vaddPair_add,
    neg_add_cancel_left]
  congr 1
  by_cases hx : x = t (Measure.vaddPair x z)
  · rw [Set.indicator_of_mem (show x ∈ ({t (Measure.vaddPair x z)} : Set ℝ) from hx),
      Set.indicator_of_mem (show s + x ∈ ({s + t (Measure.vaddPair x z)} : Set ℝ) from congrArg (s + ·) hx)]
    rfl
  · rw [Set.indicator_of_notMem (show x ∉ ({t (Measure.vaddPair x z)} : Set ℝ) from hx),
      Set.indicator_of_notMem (show s + x ∉ ({s + t (Measure.vaddPair x z)} : Set ℝ) from fun h' ↦ hx (add_left_cancel h'))]

/-- Step for Theorem 31.4 of [kallenberg2021]: `cycleToTime` preserves the σ-finiteness of the
cycle-stationary pseudo-laws with `ξ {0} = 1`. -/
theorem sigmaFinite_cycleToTime [SigmaFinite Q] (hQ : IsCycleStationaryLaw Q) (h0 : ∀ᵐ z ∂Q, z.1 {0} = 1) :
    SigmaFinite (cycleToTime Q) := by
  obtain ⟨w, hw0, hwm, hw⟩ := exists_pos_lintegral_lt_of_sigmaFinite Q one_ne_zero
  obtain ⟨g, hg0, hgm, hg⟩ := exists_pos_lintegral_lt_of_sigmaFinite (volume : Measure ℝ) one_ne_zero
  let h : (Measure ℝ × T) × ℝ → ℝ≥0∞ := fun q ↦ (w (shiftVersion (-q.2, q.1)) : ℝ≥0∞) * g q.2
  have hh : Measurable h :=
    (hwm.coe_nnreal_ennreal.comp (measurable_shiftVersion.comp (measurable_snd.neg.prodMk measurable_fst))).mul
      (hgm.coe_nnreal_ennreal.comp measurable_snd)
  have hpos : ∀ q, 0 < h q := fun q ↦
    ENNReal.mul_pos (ENNReal.coe_pos.2 (hw0 _)).ne' (ENNReal.coe_pos.2 (hg0 _)).ne'
  let N : Set (Measure ℝ × T) := {y | IsGood y.1}ᶜ
  have hN : MeasurableSet N := measurableSet_isGood.compl
  let v : Measure ℝ × T → ℝ≥0∞ := fun y ↦ ∫⁻ x, h (y, x) ∂(evalKernelVersion (S := ℝ) y.1) + N.indicator 1 y
  have hv : Measurable v := (measurable_lintegral_evalKernelVersion hh).add (measurable_one.indicator hN)
  refine sigmaFinite_of_exists_pos_lintegral_lt_top _ v hv (fun y ↦ ?_) ?_
  · by_cases hy : y ∈ N
    · have h1 : N.indicator (1 : Measure ℝ × T → ℝ≥0∞) y = 1 := Set.indicator_of_mem hy _
      change 0 < _ + N.indicator (1 : Measure ℝ × T → ℝ≥0∞) y
      rw [h1]
      exact lt_of_lt_of_le one_pos le_add_self
    · have hy' : IsGood y.1 := not_not.1 hy
      obtain ⟨a, -, -, -, -, -, hμ, -⟩ := hy'.exists_points
      refine lt_of_lt_of_le ?_ le_self_add
      rw [evalKernelVersion_apply_of_isBoundedlyFinite hy'.1, hμ, lintegral_sum_dirac_real a fun x ↦ h (y, x)]
      exact lt_of_lt_of_le (hpos (y, a 0)) (ENNReal.le_tsum (f := fun k ↦ h (y, a k)) 0)
  · have e1 : ∫⁻ y, v y ∂(cycleToTime Q) = ∫⁻ y, ∫⁻ x, h (y, x) ∂y.1 ∂(cycleToTime Q) := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_isGood_cycleToTime hQ] with y hy
      have h1 : N.indicator (1 : Measure ℝ × T → ℝ≥0∞) y = 0 := Set.indicator_of_notMem (not_not.2 hy) _
      change _ + N.indicator (1 : Measure ℝ × T → ℝ≥0∞) y = _
      rw [h1, add_zero, evalKernelVersion_apply_of_isBoundedlyFinite hy.1]
    have e2 : ∫⁻ z, ∫⁻ x, h (Measure.vaddPair x z, x) ∂volume ∂Q = ∫⁻ z, w z * ∫⁻ x, g x ∂volume ∂Q := by
      refine lintegral_congr_ae ?_
      filter_upwards [hQ.ae_isBoundedlyFinite, hQ.ae_isSimplePointMeasure, hQ.ae_eq_top] with z hz1 hz2 hz3
      have hz : IsGood z.1 := ⟨hz1, hz2, hz3.1, hz3.2⟩
      have h1 : ∀ x : ℝ, h (Measure.vaddPair x z, x) = w z * g x := by
        intro x
        change (w (shiftVersion (-x, Measure.vaddPair x z)) : ℝ≥0∞) * _ = _
        rw [shiftVersion_eq _ (hz.vaddPair _).1, vaddPair_neg]
      simp_rw [h1]
      rw [lintegral_const_mul _ hgm.coe_nnreal_ennreal]
    rw [e1, lintegral_lintegral_cycleToTime hQ h0 hh, e2, lintegral_mul_const _ hwm.coe_nnreal_ennreal]
    exact ENNReal.mul_lt_top (hw.trans ENNReal.one_lt_top) (hg.trans ENNReal.one_lt_top)

omit [MeasurableVAdd₂ ℝ T] in
/-- A cycle-stationary pseudo-law with `E t_1(ξ) < ∞` is σ-finite. -/
theorem sigmaFinite_of_lintegral_orderedPoint_ne_top (hQ : IsCycleStationaryLaw Q)
    (h1 : ∫⁻ z, (orderedPoint z.1 1).toENNReal ∂Q ≠ ∞) : SigmaFinite Q := by
  let N : Set (Measure ℝ × T) := {y | IsGood y.1}ᶜ
  have hN : MeasurableSet N := measurableSet_isGood.compl
  have hm : Measurable fun z : Measure ℝ × T ↦ (orderedPoint z.1 1).toENNReal :=
    measurable_ereal_toENNReal.comp ((measurable_orderedPoint 1).comp measurable_fst)
  refine sigmaFinite_of_exists_pos_lintegral_lt_top _ (fun z ↦ (orderedPoint z.1 1).toENNReal + N.indicator 1 z)
    (hm.add (measurable_one.indicator hN)) (fun z ↦ ?_) ?_
  · by_cases hz : z ∈ N
    · rw [Set.indicator_of_mem hz]
      exact lt_of_lt_of_le one_pos le_add_self
    · have hz' : IsGood z.1 := not_not.1 hz
      obtain ⟨a, -, -, ha1, -, -, -, hord⟩ := hz'.exists_points
      refine lt_of_lt_of_le ?_ le_self_add
      rw [hord 1, EReal.toENNReal_pos_iff]
      exact_mod_cast ha1
  · refine lt_of_le_of_lt (le_of_eq (lintegral_congr_ae ?_)) h1.lt_top
    filter_upwards [hQ.ae_isBoundedlyFinite, hQ.ae_isSimplePointMeasure, hQ.ae_eq_top] with z hz1 hz2 hz3
    have hz : z ∉ N := not_not.2 ⟨hz1, hz2, hz3.1, hz3.2⟩
    rw [Set.indicator_of_notMem hz, add_zero]

end CycleSide

section TimeSide

variable {T : Type*} [MeasurableSpace T] [AddAction ℝ T] [MeasurableVAdd₂ ℝ T] {Q : Measure (Measure ℝ × T)}

omit [MeasurableVAdd₂ ℝ T] in
private lemma isRandomMeasure_fst (hQ : IsTimeStationaryLaw Q) : IsRandomMeasure (Prod.fst : Measure ℝ × T → Measure ℝ) Q :=
  ⟨measurable_fst, hQ.ae_isBoundedlyFinite⟩

private lemma ae_isBoundedlyFinite_timeToCycle (hQ : IsTimeStationaryLaw Q) : ∀ᵐ z ∂(timeToCycle Q), z.1.IsBoundedlyFinite :=
  ae_isBoundedlyFinite_palmMeasureOn (isRandomMeasure_fst hQ) measurable_snd (fun a _ hB ↦ isBounded_image_add_left a hB) measurableSet_Ico

/-- The refined Campbell formula for the map `timeToCycle`. -/
theorem lintegral_lintegral_timeToCycle [SFinite Q] (hQ : IsTimeStationaryLaw Q) {h : (Measure ℝ × T) × ℝ → ℝ≥0∞}
    (hh : Measurable h) :
    ∫⁻ z, ∫⁻ x, h (Measure.vaddPair x z, x) ∂volume ∂(timeToCycle Q) = ∫⁻ y, ∫⁻ x, h (y, x) ∂y.1 ∂Q :=
  lintegral_palmMeasure_vaddPair_real (isRandomMeasure_fst hQ) measurable_snd hQ.isStationary hh

private lemma lintegral_timeToCycle_shiftVersion [SFinite Q] (hQ : IsTimeStationaryLaw Q) {F : Measure ℝ × T → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ z, F z ∂(timeToCycle Q) =
      ∫⁻ y, ∫⁻ x, (Set.Ico (0 : ℝ) 1).indicator 1 x * F (shiftVersion (-x, y)) ∂y.1 ∂Q := by
  let h : (Measure ℝ × T) × ℝ → ℝ≥0∞ := fun q ↦ (Set.Ico (0 : ℝ) 1).indicator 1 q.2 * F (shiftVersion (-q.2, q.1))
  have hh : Measurable h := ((measurable_one.indicator measurableSet_Ico).comp measurable_snd).mul
    (hF.comp (measurable_shiftVersion.comp (measurable_snd.neg.prodMk measurable_fst)))
  refine Eq.trans ?_ (lintegral_lintegral_timeToCycle hQ hh)
  refine lintegral_congr_ae ?_
  filter_upwards [ae_isBoundedlyFinite_timeToCycle hQ] with z hz
  have hx : ∀ x : ℝ, h (Measure.vaddPair x z, x) = (Set.Ico (0 : ℝ) 1).indicator 1 x * F z := by
    intro x
    have hb : (Measure.vaddPair x z).1.IsBoundedlyFinite := isBoundedlyFinite_map_add_left hz x
    change _ * F (shiftVersion (-x, Measure.vaddPair x z)) = _
    rw [shiftVersion_eq _ hb, vaddPair_neg]
  simp_rw [hx]
  rw [lintegral_mul_const _ (measurable_one.indicator measurableSet_Ico), lintegral_indicator_one measurableSet_Ico]
  simp

omit [MeasurableVAdd₂ ℝ T] in
private lemma ae_isGood_of_ae_eq_top (hQ : IsTimeStationaryLaw Q)
    (htop : ∀ᵐ z ∂Q, z.1 (Set.Ioi 0) = ∞ ∧ z.1 (Set.Iic 0) = ∞) : ∀ᵐ z ∂Q, IsGood z.1 := by
  filter_upwards [hQ.ae_isBoundedlyFinite, hQ.ae_isSimplePointMeasure, htop] with z h1 h2 h3
  exact ⟨h1, h2, h3.1, h3.2⟩

private lemma ae_isGood_timeToCycle [SFinite Q] (hQ : IsTimeStationaryLaw Q)
    (htop : ∀ᵐ z ∂Q, z.1 (Set.Ioi 0) = ∞ ∧ z.1 (Set.Iic 0) = ∞) :
    ∀ᵐ z ∂(timeToCycle Q), IsGood z.1 ∧ z.1 {0} = 1 := by
  let C : Set (Measure ℝ × T) := {z | IsGood z.1 ∧ z.1 {0} = 1}
  have hC : MeasurableSet C := measurableSet_isGood.inter
    (((Measure.measurable_coe (measurableSet_singleton (0 : ℝ))).comp measurable_fst) (measurableSet_singleton 1))
  rw [ae_iff]
  change timeToCycle Q Cᶜ = 0
  rw [← lintegral_indicator_one hC.compl, lintegral_timeToCycle_shiftVersion hQ (measurable_one.indicator hC.compl)]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_isGood_of_ae_eq_top hQ htop] with y hy
  obtain ⟨a, ha, -, -, -, -, hμ, -⟩ := hy.exists_points
  change ∫⁻ x, (Set.Ico (0 : ℝ) 1).indicator 1 x * Cᶜ.indicator 1 (shiftVersion (-x, y)) ∂y.1 = 0
  rw [hμ, lintegral_sum_dirac_real, ENNReal.tsum_eq_zero]
  intro k
  have hmem : shiftVersion (-(a k), y) ∈ C := by
    rw [shiftVersion_eq _ hy.1]
    refine ⟨hy.vaddPair _, ?_⟩
    have h1 := (hy.vaddPair (-(a k))).apply_singleton_orderedPoint_zero
    rw [orderedPoint_vaddPair_neg ha hμ, EReal.toReal_coe, zero_add, sub_self] at h1
    exact h1
  have hmem' : shiftVersion (-(a k), y) ∉ Cᶜ := not_not.2 hmem
  rw [Set.indicator_of_notMem hmem', mul_zero]

/-- Step for Theorem 31.4 of [kallenberg2021]: for a time-stationary pseudo-law with infinitely many
points on both sides of `0`, the Palm measure `timeToCycle Q` gives full measure to `ξ {0} = 1`. -/
theorem ae_apply_singleton_zero_timeToCycle [SFinite Q] (hQ : IsTimeStationaryLaw Q)
    (htop : ∀ᵐ z ∂Q, z.1 (Set.Ioi 0) = ∞ ∧ z.1 (Set.Iic 0) = ∞) : ∀ᵐ z ∂(timeToCycle Q), z.1 {0} = 1 :=
  (ae_isGood_timeToCycle hQ htop).mono fun _ hz ↦ hz.2

/-- Step for Theorem 31.4 of [kallenberg2021]: the Palm measure `timeToCycle Q` of a time-stationary
pseudo-law with infinitely many points on both sides of `0` is cycle-stationary. -/
theorem isCycleStationaryLaw_timeToCycle [SFinite Q] (hQ : IsTimeStationaryLaw Q)
    (htop : ∀ᵐ z ∂Q, z.1 (Set.Ioi 0) = ∞ ∧ z.1 (Set.Iic 0) = ∞) : IsCycleStationaryLaw (timeToCycle Q) := by
  have hgoodM := ae_isGood_timeToCycle hQ htop
  refine ⟨hgoodM.mono fun _ hz ↦ hz.1.1, hgoodM.mono fun _ hz ↦ hz.1.2.1, hgoodM.mono fun _ hz ↦ hz.1.2.2, fun n ↦ ?_⟩
  let t : Measure ℝ × T → ℝ := fun z ↦ (orderedPoint z.1 n).toReal
  have ht : Measurable t := measurable_toReal_orderedPoint n
  refine identDistrib_of_forall_lintegral_eq ?_ aemeasurable_id fun F hF ↦ ?_
  · refine (measurable_shiftVersion.comp (ht.neg.prodMk measurable_id)).aemeasurable.congr ?_
    filter_upwards [hgoodM] with z hz
    exact shiftVersion_eq _ hz.1.1
  let I : ℝ → ℝ≥0∞ := (Set.Ico (0 : ℝ) 1).indicator 1
  have hI : Measurable I := measurable_one.indicator measurableSet_Ico
  let p : (Measure ℝ × T) × ℝ → ℝ := fun q ↦ q.2 + t (shiftVersion (-q.2, q.1))
  have hp : Measurable p :=
    measurable_snd.add (ht.comp (measurable_shiftVersion.comp (measurable_snd.neg.prodMk measurable_fst)))
  let h : (Measure ℝ × T) × ℝ → ℝ≥0∞ := fun q ↦ I (p q) * F (shiftVersion (-(p q), q.1))
  have hh : Measurable h := (hI.comp hp).mul (hF.comp (measurable_shiftVersion.comp (hp.neg.prodMk measurable_fst)))
  have e₁ : ∫⁻ z, F (Measure.vaddPair (-(orderedPoint z.1 n).toReal) z) ∂(timeToCycle Q) =
      ∫⁻ z, ∫⁻ x, h (Measure.vaddPair x z, x) ∂volume ∂(timeToCycle Q) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hgoodM] with z hz
    have hx : ∀ x : ℝ, h (Measure.vaddPair x z, x) = I (x + t z) * F (Measure.vaddPair (-(t z)) z) := by
      intro x
      have hpx : p (Measure.vaddPair x z, x) = x + t z := by
        change x + t (shiftVersion (-x, Measure.vaddPair x z)) = _
        rw [shiftVersion_eq _ (hz.1.vaddPair _).1, vaddPair_neg]
      change I (p (Measure.vaddPair x z, x)) * F (shiftVersion (-(p (Measure.vaddPair x z, x)), Measure.vaddPair x z)) = _
      rw [hpx, shiftVersion_eq _ (hz.1.vaddPair _).1, vaddPair_add]
      congr 3
      ring
    simp_rw [hx]
    have hIt : Measurable fun x : ℝ ↦ I (x + t z) := hI.comp (measurable_add_const _)
    rw [lintegral_mul_const _ hIt, lintegral_add_right_eq_self I (t z),
      lintegral_indicator_one measurableSet_Ico]
    simp [t]
  rw [e₁, lintegral_lintegral_timeToCycle hQ hh]
  refine Eq.trans ?_ (lintegral_timeToCycle_shiftVersion hQ hF).symm
  refine lintegral_congr_ae ?_
  filter_upwards [ae_isGood_of_ae_eq_top hQ htop] with y hy
  obtain ⟨a, ha, -, -, -, -, hμ, -⟩ := hy.exists_points
  rw [hμ, lintegral_sum_dirac_real, lintegral_sum_dirac_real]
  have hk : ∀ k : ℤ, h (y, a k) = I (a (k + n)) * F (shiftVersion (-(a (k + n)), y)) := by
    intro k
    have hpk : p (y, a k) = a (k + n) := by
      change a k + (orderedPoint (shiftVersion (-(a k), y)).1 n).toReal = _
      rw [shiftVersion_eq _ hy.1, orderedPoint_vaddPair_neg ha hμ, EReal.toReal_coe, add_comm n k]
      ring
    change I (p (y, a k)) * F (shiftVersion (-(p (y, a k)), y)) = _
    rw [hpk]
  simp_rw [hk]
  exact (Equiv.addRight n).tsum_eq fun k ↦ I (a k) * F (shiftVersion (-(a k), y))

/-- Step for Theorem 31.4 of [kallenberg2021]: the Palm measure of a σ-finite time-stationary
pseudo-law is σ-finite. -/
theorem sigmaFinite_timeToCycle [SigmaFinite Q] (hQ : IsTimeStationaryLaw Q) : SigmaFinite (timeToCycle Q) := by
  obtain ⟨w, hw0, hwm, hw⟩ := exists_pos_lintegral_lt_of_sigmaFinite Q one_ne_zero
  obtain ⟨ε, hε0, hε⟩ := ENNReal.exists_pos_sum_of_countable (one_ne_zero (α := ℝ≥0∞)) ℕ
  let J : ℕ → Set ℝ := fun n ↦ Set.Icc (-(n : ℝ)) n
  have hJ : ∀ n, MeasurableSet (J n) := fun n ↦ measurableSet_Icc
  let V : ℕ → Measure ℝ × T → ℝ≥0∞ := fun n y ↦ evalKernelVersion (S := ℝ) y.1 (J n)
  have hV : ∀ n, Measurable (V n) := fun n ↦ (Kernel.measurable_coe _ (hJ n)).comp measurable_fst
  have hVtop : ∀ n y, V n y ≠ ∞ := fun n y ↦
    ((y.1.boundedlyFiniteVersion).2.measure_lt_top_of_isBounded (Metric.isBounded_Icc _ _)).ne
  let ρ : (Measure ℝ × T) × ℝ → ℝ≥0∞ := fun q ↦ ∑' n, ((ε n : ℝ≥0∞) / (1 + V n q.1)) * (J n).indicator 1 q.2
  have hρ : Measurable ρ := Measurable.tsum fun n ↦
    (measurable_const.div (measurable_const.add ((hV n).comp measurable_fst))).mul
      ((measurable_one.indicator (hJ n)).comp measurable_snd)
  have hρ0 : ∀ q, 0 < ρ q := by
    intro q
    obtain ⟨n, hn⟩ := exists_nat_ge |q.2|
    have hmem : q.2 ∈ J n := abs_le.1 hn
    refine lt_of_lt_of_le ?_ (ENNReal.le_tsum n)
    rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    exact ENNReal.div_pos (ENNReal.coe_pos.2 (hε0 n)).ne' (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hVtop n _⟩)
  let h : (Measure ℝ × T) × ℝ → ℝ≥0∞ := fun q ↦ (w q.1 : ℝ≥0∞) * ρ q
  have hh : Measurable h := (hwm.coe_nnreal_ennreal.comp measurable_fst).mul hρ
  have hh0 : ∀ q, 0 < h q := fun q ↦ ENNReal.mul_pos (ENNReal.coe_pos.2 (hw0 _)).ne' (hρ0 q).ne'
  have hm : Measurable fun q : (Measure ℝ × T) × ℝ ↦ h (shiftVersion (q.2, q.1), q.2) :=
    hh.comp ((measurable_shiftVersion.comp (measurable_snd.prodMk measurable_fst)).prodMk measurable_snd)
  refine sigmaFinite_of_exists_pos_lintegral_lt_top _ (fun z ↦ ∫⁻ x, h (shiftVersion (x, z), x)) hm.lintegral_prod_right'
    (fun z ↦ ?_) ?_
  · have hmz : Measurable fun x : ℝ ↦ h (shiftVersion (x, z), x) := hm.comp measurable_prodMk_left
    rw [lintegral_pos_iff_support hmz]
    have hs : Function.support (fun x : ℝ ↦ h (shiftVersion (x, z), x)) = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ (hh0 _).ne'
    rw [hs]
    simp
  · have e1 : ∫⁻ z, ∫⁻ x, h (shiftVersion (x, z), x) ∂volume ∂(timeToCycle Q) = ∫⁻ y, ∫⁻ x, h (y, x) ∂y.1 ∂Q := by
      rw [← lintegral_lintegral_timeToCycle hQ hh]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_isBoundedlyFinite_timeToCycle hQ] with z hz
      exact lintegral_congr fun x ↦ by rw [shiftVersion_eq _ hz]
    rw [e1]
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hw.trans ENNReal.one_lt_top)
    filter_upwards [hQ.ae_isBoundedlyFinite] with y hy
    change ∫⁻ x, (w y : ℝ≥0∞) * ρ (y, x) ∂y.1 ≤ w y
    have hρy : Measurable fun x : ℝ ↦ ρ (y, x) := hρ.comp measurable_prodMk_left
    rw [lintegral_const_mul _ hρy]
    refine mul_le_of_le_one_right zero_le ?_
    change ∫⁻ x, ∑' n, ((ε n : ℝ≥0∞) / (1 + V n y)) * (J n).indicator 1 x ∂y.1 ≤ 1
    have hJm : ∀ n : ℕ, Measurable fun x : ℝ ↦ ((ε n : ℝ≥0∞) / (1 + V n y)) * (J n).indicator 1 x := fun n ↦
      measurable_const.mul (measurable_one.indicator (hJ n))
    rw [lintegral_tsum fun n ↦ (hJm n).aemeasurable]
    refine le_trans (ENNReal.tsum_le_tsum fun n ↦ ?_) hε.le
    rw [lintegral_const_mul _ (measurable_one.indicator (hJ n)), lintegral_indicator_one (hJ n)]
    have hVn : y.1 (J n) = V n y := by
      change _ = evalKernelVersion (S := ℝ) y.1 (J n)
      rw [evalKernelVersion_apply_of_isBoundedlyFinite hy]
    rw [hVn]
    calc (ε n : ℝ≥0∞) / (1 + V n y) * V n y ≤ (ε n : ℝ≥0∞) / (1 + V n y) * (1 + V n y) := by gcongr; exact le_add_self
      _ = ε n := ENNReal.div_mul_cancel (lt_of_lt_of_le one_pos le_self_add).ne'
          (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hVtop n y⟩)

/-- Step for Theorem 31.4 of [kallenberg2021]: `cycleToTime (timeToCycle Q) = Q` for a
time-stationary pseudo-law with infinitely many points on both sides of `0`. -/
theorem cycleToTime_timeToCycle [SFinite Q] (hQ : IsTimeStationaryLaw Q)
    (htop : ∀ᵐ z ∂Q, z.1 (Set.Ioi 0) = ∞ ∧ z.1 (Set.Iic 0) = ∞) : cycleToTime (timeToCycle Q) = Q := by
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  have hpp : IsPointProcess (Prod.fst : Measure ℝ × T → Measure ℝ) Q :=
    ⟨isRandomMeasure_fst hQ, hQ.ae_isSimplePointMeasure.mono fun _ h ↦ h.1⟩
  have h1 := setLIntegral_ne_zero_eq_lintegral_orderedPoint_of_ae_eq_top hpp hQ.ae_isSimplePointMeasure measurable_snd
    hQ.isStationary (htop.mono fun _ h _ ↦ h.1) (htop.mono fun _ h _ ↦ h.2) hF
  rw [lintegral_cycleToTime (ae_isBoundedlyFinite_timeToCycle hQ) hF]
  refine h1.symm.trans ?_
  have hne : ∀ᵐ z ∂Q, z ∈ {z : Measure ℝ × T | z.1 ≠ 0} := by
    filter_upwards [htop] with z hz h0
    rw [h0] at hz
    simp at hz
  rw [Measure.restrict_eq_self_of_ae_mem hne]

end TimeSide

section Duality

variable {T : Type*} [MeasurableSpace T] [AddAction ℝ T] [MeasurableVAdd₂ ℝ T]

/-- Step for Theorem 31.4 of [kallenberg2021]: `timeToCycle (cycleToTime Q) = Q` for a
cycle-stationary pseudo-law with `ξ {0} = 1`. The hypothesis on `cycleToTime Q` holds if `Q` is
σ-finite, see `sigmaFinite_cycleToTime`. -/
theorem timeToCycle_cycleToTime {Q : Measure (Measure ℝ × T)} [SFinite (cycleToTime Q)] (hQ : IsCycleStationaryLaw Q)
    (h0 : ∀ᵐ z ∂Q, z.1 {0} = 1) : timeToCycle (cycleToTime Q) = Q := by
  refine Measure.ext_of_lintegral _ fun F hF ↦ ?_
  let h : (Measure ℝ × T) × ℝ → ℝ≥0∞ := fun q ↦ (Set.Ico (0 : ℝ) 1).indicator 1 q.2 * F (shiftVersion (-q.2, q.1))
  have hh : Measurable h := ((measurable_one.indicator measurableSet_Ico).comp measurable_snd).mul
    (hF.comp (measurable_shiftVersion.comp (measurable_snd.neg.prodMk measurable_fst)))
  rw [lintegral_timeToCycle_shiftVersion (isTimeStationaryLaw_cycleToTime hQ h0) hF]
  refine (lintegral_lintegral_cycleToTime hQ h0 hh).trans (lintegral_congr_ae ?_)
  filter_upwards [hQ.ae_isBoundedlyFinite, hQ.ae_isSimplePointMeasure, hQ.ae_eq_top] with z hz1 hz2 hz3
  have hz : IsGood z.1 := ⟨hz1, hz2, hz3.1, hz3.2⟩
  have hx : ∀ x : ℝ, h (Measure.vaddPair x z, x) = (Set.Ico (0 : ℝ) 1).indicator 1 x * F z := by
    intro x
    change _ * F (shiftVersion (-x, Measure.vaddPair x z)) = _
    rw [shiftVersion_eq _ (hz.vaddPair _).1, vaddPair_neg]
  simp_rw [hx]
  rw [lintegral_mul_const _ (measurable_one.indicator measurableSet_Ico), lintegral_indicator_one measurableSet_Ico]
  simp

/-- [kallenberg2021], Theorem 31.4, for σ-finite measures: formulas (i) and (ii) are inverse
bijections between the σ-finite time-stationary pseudo-laws with infinitely many points on both
sides of `0`, and the σ-finite cycle-stationary pseudo-laws with `ξ {0} = 1` almost everywhere. The
mass on the time side is `E t_1(ξ)` on the cycle side. -/
theorem bijOn_timeToCycle_and_invOn_cycleToTime_sigmaFinite :
    let A : Set (Measure (Measure ℝ × T)) :=
      {Q | SigmaFinite Q ∧ IsTimeStationaryLaw Q ∧ ∀ᵐ z ∂Q, z.1 (Set.Ioi 0) = ∞ ∧ z.1 (Set.Iic 0) = ∞}
    let B : Set (Measure (Measure ℝ × T)) := {Q | SigmaFinite Q ∧ IsCycleStationaryLaw Q ∧ ∀ᵐ z ∂Q, z.1 {0} = 1}
    Set.BijOn timeToCycle A B ∧ Set.InvOn cycleToTime timeToCycle A B ∧
      ∀ Q ∈ B, cycleToTime Q Set.univ = ∫⁻ z, (orderedPoint z.1 1).toENNReal ∂Q := by
  intro A B
  have hAB : Set.MapsTo timeToCycle A B := by
    rintro Q ⟨hσ, hQ, htop⟩
    exact ⟨sigmaFinite_timeToCycle hQ, isCycleStationaryLaw_timeToCycle hQ htop, ae_apply_singleton_zero_timeToCycle hQ htop⟩
  have hBA : Set.MapsTo cycleToTime B A := by
    rintro Q ⟨hσ, hQ, h0⟩
    exact ⟨sigmaFinite_cycleToTime hQ h0, isTimeStationaryLaw_cycleToTime hQ h0, ae_eq_top_cycleToTime hQ⟩
  have hinv : Set.InvOn cycleToTime timeToCycle A B := by
    refine ⟨?_, ?_⟩
    · rintro Q ⟨hσ, hQ, htop⟩
      exact cycleToTime_timeToCycle hQ htop
    · rintro Q ⟨hσ, hQ, h0⟩
      have hσ' : SigmaFinite (cycleToTime Q) := sigmaFinite_cycleToTime hQ h0
      exact timeToCycle_cycleToTime hQ h0
  exact ⟨hinv.bijOn hAB hBA, hinv, fun Q hQ ↦ cycleToTime_univ_eq_lintegral_orderedPoint hQ.2.1.ae_isBoundedlyFinite⟩

end Duality

end Kallenberg.Internal.PalmMeasures
