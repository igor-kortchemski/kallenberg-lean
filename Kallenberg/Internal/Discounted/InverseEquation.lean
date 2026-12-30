/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.Internal.Discounted.Hazard
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Auxiliary results: Theorem 10.24

Lemmas for the proofs of the statements of `Kallenberg.Compensator.Discounted`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Discounted

section InvLinearSolution

variable {a : Measure ℝ≥0} [IsFiniteMeasure a] {z : ℝ≥0 → ℝ} {t : ℝ≥0}

omit [IsFiniteMeasure a] in
private lemma nodeHazInv_z_zero (hz_eq : ∀ t, z t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim z s ∂a) :
    z 0 = 1 := by
  simpa using hz_eq 0

private lemma nodeHazInv_pos_of_le (hanti : Antitone z) (ht : 0 < z t) {s : ℝ≥0} (hst : s ≤ t) :
    0 < z s :=
  lt_of_lt_of_le ht (hanti hst)

private lemma nodeHazInv_leftLim_pos (hanti : Antitone z) (ht : 0 < z t) {s : ℝ≥0} (hst : s ≤ t) :
    0 < Function.leftLim z s :=
  lt_of_lt_of_le (nodeHazInv_pos_of_le hanti ht hst) (hanti.le_leftLim le_rfl)

omit [IsFiniteMeasure a] in
private lemma nodeHazInv_leftLim_le_one (hz_eq : ∀ t, z t = 1 - ∫ s in Set.Ioc 0 t,
      Function.leftLim z s ∂a) (hanti : Antitone z) {s : ℝ≥0} (hs : 0 < s) :
    Function.leftLim z s ≤ 1 := by
  have h := hanti.leftLim_le (x := 0) (y := s) hs
  rw [nodeHazInv_z_zero hz_eq] at h
  exact h

private lemma nodeHazInv_measurable (hanti : Antitone z) : Measurable z :=
  hanti.measurable

private lemma nodeHazInv_leftLim_measurable (hanti : Antitone z) :
    Measurable (Function.leftLim z) :=
  hanti.leftLim.measurable

private lemma nodeHazInv_integrableOn_inv (hanti : Antitone z) (ht : 0 < z t) :
    IntegrableOn (fun s => (z s)⁻¹) (Set.Ioc 0 t) a := by
  refine IntegrableOn.of_bound (measure_lt_top a _) ?_ ((z t)⁻¹) ?_
  · exact (nodeHazInv_measurable hanti).inv.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hzs : z t ≤ z s := hanti hs.2
    have hpos : 0 < z s := lt_of_lt_of_le ht hzs
    have hinv : (z s)⁻¹ ≤ (z t)⁻¹ := inv_le_inv₀ hpos ht |>.2 hzs
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    exact hinv

private lemma nodeHazInv_integrableOn_leftLim (hz_eq : ∀ t, z t = 1 - ∫ s in Set.Ioc 0 t,
      Function.leftLim z s ∂a) (hanti : Antitone z) (ht : 0 < z t) :
    IntegrableOn (Function.leftLim z) (Set.Ioc 0 t) a := by
  refine IntegrableOn.of_bound (measure_lt_top a _) ?_ 1 ?_
  · exact (nodeHazInv_leftLim_measurable hanti).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hpos : 0 < Function.leftLim z s :=
      nodeHazInv_leftLim_pos hanti ht hs.2
    have hle : Function.leftLim z s ≤ 1 :=
      nodeHazInv_leftLim_le_one hz_eq hanti hs.1
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    exact hle

private noncomputable def nodeHazInv_leftSeq (t : ℝ≥0) (n : ℕ) : ℝ≥0 :=
  t - t * (1 / ((n : ℝ≥0) + 1))

private lemma nodeHazInv_leftSeq_tendsto (t : ℝ≥0) :
    Tendsto (nodeHazInv_leftSeq t) atTop (𝓝 t) := by
  have hzero' : Tendsto (fun n : ℕ => t * (1 / ((n : ℝ≥0) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  change Tendsto (fun n : ℕ => t - t * (1 / ((n : ℝ≥0) + 1))) atTop (𝓝 t)
  simpa using tendsto_const_nhds.sub hzero'

private lemma nodeHazInv_leftSeq_lt {t : ℝ≥0} (ht : 0 < t) (n : ℕ) :
    nodeHazInv_leftSeq t n < t := by
  unfold nodeHazInv_leftSeq
  have hpos : (0 : ℝ≥0) < t * (1 / ((n : ℝ≥0) + 1)) := by
    have h1 : (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := by
      have : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
      positivity
    exact mul_pos ht h1
  exact tsub_lt_self ht hpos

private lemma nodeHazInv_leftSeq_union {t : ℝ≥0} (ht : 0 < t) :
    (⋃ n, Set.Ioc 0 (nodeHazInv_leftSeq t n)) = Set.Ioo 0 t := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioo, nodeHazInv_leftSeq]
  constructor
  · rintro ⟨n, h0x, hxt⟩
    exact ⟨h0x, lt_of_le_of_lt hxt (nodeHazInv_leftSeq_lt ht n)⟩
  · rintro ⟨h0x, hxt⟩
    have hev : ∀ᶠ n in atTop, x < nodeHazInv_leftSeq t n :=
      (nodeHazInv_leftSeq_tendsto t).eventually (Ioi_mem_nhds hxt)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    exact ⟨N, h0x, (hN N le_rfl).le⟩

omit [IsFiniteMeasure a] in
private lemma nodeHazInv_tendsto_setIntegral_Ioc_left (f : ℝ≥0 → ℝ) {t : ℝ≥0} (ht : 0 < t)
    (hf : IntegrableOn f (Set.Ioc 0 t) a) :
    Tendsto (fun n => ∫ s in Set.Ioc 0 (nodeHazInv_leftSeq t n), f s ∂a) atTop
      (𝓝 (∫ s in Set.Ioo 0 t, f s ∂a)) := by
  have hmono : Monotone (nodeHazInv_leftSeq t) := by
    intro m n hmn
    unfold nodeHazInv_leftSeq
    exact tsub_le_tsub_left
      (mul_le_mul_of_nonneg_left (antitone_one_div_natCast_add_one hmn) bot_le) t
  have hmonoIoc : Monotone (fun n => Set.Ioc 0 (nodeHazInv_leftSeq t n)) :=
    fun m n hmn => Set.Ioc_subset_Ioc_right (hmono hmn)
  have hfi : IntegrableOn f (⋃ n, Set.Ioc 0 (nodeHazInv_leftSeq t n)) a := by
    rw [nodeHazInv_leftSeq_union ht]
    exact hf.mono_set Set.Ioo_subset_Ioc_self
  have h := tendsto_setIntegral_of_monotone
    (μ := a) (f := f) (s := fun n => Set.Ioc 0 (nodeHazInv_leftSeq t n))
    (fun n => measurableSet_Ioc) hmonoIoc hfi
  rwa [nodeHazInv_leftSeq_union ht] at h

omit [IsFiniteMeasure a] in
private lemma nodeHazInv_leftLim_eq_of_setIntegral (f : ℝ≥0 → ℝ) (c : ℝ) {z : ℝ≥0 → ℝ}
    {t : ℝ≥0} (ht : 0 < t) (hf : IntegrableOn f (Set.Ioc 0 t) a)
    (hleft : ∀ r, r ≤ t → z r = c - ∫ s in Set.Ioc 0 r, f s ∂a)
    (hz_left : Tendsto z (𝓝[<] t) (𝓝 (Function.leftLim z t))) :
    Function.leftLim z t = c - ∫ s in Set.Ioo 0 t, f s ∂a := by
  have hseq_lt : ∀ n, nodeHazInv_leftSeq t n < t := nodeHazInv_leftSeq_lt ht
  have hseq_within : Tendsto (nodeHazInv_leftSeq t) atTop (𝓝[<] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (nodeHazInv_leftSeq_tendsto t) (Eventually.of_forall hseq_lt)
  have hz_seq : Tendsto (fun n => z (nodeHazInv_leftSeq t n)) atTop
      (𝓝 (Function.leftLim z t)) := hz_left.comp hseq_within
  have hint_seq := nodeHazInv_tendsto_setIntegral_Ioc_left (a := a) f ht hf
  have hEq_seq : ∀ n, z (nodeHazInv_leftSeq t n) =
      c - ∫ s in Set.Ioc 0 (nodeHazInv_leftSeq t n), f s ∂a :=
    fun n => hleft _ (hseq_lt n).le
  have hz_seq' : Tendsto (fun n => c - ∫ s in Set.Ioc 0 (nodeHazInv_leftSeq t n), f s ∂a)
      atTop (𝓝 (Function.leftLim z t)) :=
    hz_seq.congr hEq_seq
  have hlim : Tendsto (fun n => c - ∫ s in Set.Ioc 0 (nodeHazInv_leftSeq t n), f s ∂a)
      atTop (𝓝 (c - ∫ s in Set.Ioo 0 t, f s ∂a)) :=
    tendsto_const_nhds.sub hint_seq
  exact tendsto_nhds_unique hz_seq' hlim

private lemma nodeHazInv_leftLim_eq_Ioo (hz : IsCadlag z) (hanti : Antitone z)
    (hz_eq : ∀ t, z t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim z s ∂a)
    (ht : 0 < z t) {s : ℝ≥0} (hst : s ≤ t) :
    Function.leftLim z s = 1 - ∫ u in Set.Ioo 0 s, Function.leftLim z u ∂a := by
  by_cases hs0 : s = 0
  · subst hs0
    have hbot : IsBot (0 : ℝ≥0) := fun b => bot_le
    rw [leftLim_eq_of_isBot hbot]
    simpa using nodeHazInv_z_zero hz_eq
  · have hs : 0 < s := lt_of_le_of_ne bot_le (Ne.symm hs0)
    have hf : IntegrableOn (Function.leftLim z) (Set.Ioc 0 s) a :=
      (nodeHazInv_integrableOn_leftLim hz_eq hanti ht).mono_set
        (Set.Ioc_subset_Ioc_right hst)
    exact nodeHazInv_leftLim_eq_of_setIntegral (a := a) (f := Function.leftLim z) (c := 1)
      (z := z) hs hf (fun r _ => hz_eq r) (hz.tendsto_nhdsLT_leftLim s)

omit [IsFiniteMeasure a] in
private lemma nodeHazInv_cumulative_props (f : ℝ≥0 → ℝ) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hf : Integrable f a) :
    Monotone (fun s => ∫ v in Set.Ioc 0 s, f v ∂a) ∧
      (∀ s, 0 ≤ ∫ v in Set.Ioc 0 s, f v ∂a) ∧
      (∀ s, ∫ v in Set.Ioc 0 s, f v ∂a ≤ ∫ v, f v ∂a) := by
  have hmono : Monotone (fun s => ∫ v in Set.Ioc 0 s, f v ∂a) := by
    intro s t hst
    refine setIntegral_mono_set hf.integrableOn ?_ ?_
    · exact ae_of_all _ (fun x => hf_nonneg x)
    · exact ae_of_all _ (fun x hx => Set.Ioc_subset_Ioc_right hst hx)
  refine ⟨hmono, ?_, ?_⟩
  · intro s
    exact setIntegral_nonneg measurableSet_Ioc (fun x _ => hf_nonneg x)
  · intro s
    exact setIntegral_le_integral hf (ae_of_all _ hf_nonneg)

private lemma nodeHazInv_mul_setIntegral_Ioc_eq_tail (f u : ℝ≥0 → ℝ) {r : ℝ≥0}
    (hf : IntegrableOn f (Set.Ioc 0 r) a) (hu : IntegrableOn u (Set.Ioc 0 r) a) :
    (∫ s in Set.Ioc 0 r, f s ∂a) * (∫ s in Set.Ioc 0 r, u s ∂a) =
      (∫ s in Set.Ioc 0 r, f s * (∫ v in Set.Ioc 0 s, u v ∂a) ∂a) +
        (∫ t in Set.Ioc 0 r, u t * (∫ s in Set.Ioo 0 t, f s ∂a) ∂a) := by
  classical
  let S : Set ℝ≥0 := Set.Ioc 0 r
  let F : ℝ≥0 × ℝ≥0 → ℝ := fun p => f p.1 * u p.2
  have hS_meas : MeasurableSet S := measurableSet_Ioc
  have hprod : Integrable F ((a.prod a).restrict (S ×ˢ S)) := by
    have h := hf.mul_prod hu
    rw [Measure.prod_restrict] at h
    exact h
  have hLHS : (∫ p in S ×ˢ S, F p ∂(a.prod a)) =
      (∫ s in S, f s ∂a) * (∫ s in S, u s ∂a) :=
    setIntegral_prod_mul (μ := a) (ν := a) f u S S
  rw [← hLHS]
  let A1 : Set (ℝ≥0 × ℝ≥0) := {p | p.1 < p.2}
  have hA1_meas : MeasurableSet A1 := measurableSet_lt'
  let R1 := (S ×ˢ S) ∩ A1
  let R2 := (S ×ˢ S) ∩ A1ᶜ
  have hR1_meas : MeasurableSet R1 := (hS_meas.prod hS_meas).inter hA1_meas
  have hR2_meas : MeasurableSet R2 := (hS_meas.prod hS_meas).inter hA1_meas.compl
  have hdisj : Disjoint R1 R2 := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact hx2.2 hx1.2
  have hunion : R1 ∪ R2 = S ×ˢ S := by
    ext x
    simp only [R1, R2, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
    tauto
  have hF_R1 : IntegrableOn F R1 (a.prod a) :=
    (show IntegrableOn F (S ×ˢ S) (a.prod a) from hprod).mono_set Set.inter_subset_left
  have hF_R2 : IntegrableOn F R2 (a.prod a) :=
    (show IntegrableOn F (S ×ˢ S) (a.prod a) from hprod).mono_set Set.inter_subset_left
  have hsplit : (∫ p in S ×ˢ S, F p ∂(a.prod a)) =
      (∫ p in R1, F p ∂(a.prod a)) + (∫ p in R2, F p ∂(a.prod a)) := by
    have h := setIntegral_union hdisj hR2_meas hF_R1 hF_R2
    rw [hunion] at h
    exact h
  rw [hsplit]
  -- Compute the integral over R1.
  have hR1_eq : (∫ p in R1, F p ∂(a.prod a)) =
      ∫ p in S ×ˢ S, A1.indicator F p ∂(a.prod a) := by
    rw [show R1 = (S ×ˢ S) ∩ A1 from rfl]
    exact (setIntegral_indicator (μ := a.prod a) (s := S ×ˢ S) (f := F) hA1_meas).symm
  have hG1_int : IntegrableOn (A1.indicator F) (S ×ˢ S) (a.prod a) :=
    hprod.indicator hA1_meas
  have hG1_swap_int : IntegrableOn (fun z : ℝ≥0 × ℝ≥0 => (A1.indicator F) z.swap)
      (S ×ˢ S) (a.prod a) := hG1_int.swap
  have hR1_prod : (∫ p in S ×ˢ S, A1.indicator F p ∂(a.prod a)) =
      ∫ t in S, u t * (∫ s in Set.Ioo 0 t, f s ∂a) ∂a := by
    rw [← setIntegral_prod_swap (μ := a) (ν := a) (s := S) (t := S)
      (f := A1.indicator F)]
    rw [setIntegral_prod (μ := a) (ν := a) (s := S) (t := S)
      (f := fun z : ℝ≥0 × ℝ≥0 => (A1.indicator F) z.swap) hG1_swap_int]
    refine setIntegral_congr_fun hS_meas (fun t ht => ?_)
    have hInter : S ∩ Set.Iio t = Set.Ioo 0 t := by
      ext x
      simp only [S, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
      constructor
      · rintro ⟨⟨h0x, -⟩, hxt⟩
        exact ⟨h0x, hxt⟩
      · rintro ⟨h0x, hxt⟩
        exact ⟨⟨h0x, hxt.le.trans ht.2⟩, hxt⟩
    have hfun : (fun s => (A1.indicator F) (Prod.swap (t, s))) =
        (Set.Iio t).indicator (fun s => f s * u t) := by
      funext s
      simp [A1, F, Set.indicator]
    rw [hfun, setIntegral_indicator (μ := a) measurableSet_Iio, hInter,
      integral_mul_const, mul_comm]
  -- Compute the integral over R2.
  have hR2_eq : (∫ p in R2, F p ∂(a.prod a)) =
      ∫ p in S ×ˢ S, A1ᶜ.indicator F p ∂(a.prod a) := by
    rw [show R2 = (S ×ˢ S) ∩ A1ᶜ from rfl]
    exact (setIntegral_indicator (μ := a.prod a) (s := S ×ˢ S) (f := F) hA1_meas.compl).symm
  have hG2_int : IntegrableOn (A1ᶜ.indicator F) (S ×ˢ S) (a.prod a) :=
    hprod.indicator hA1_meas.compl
  have hR2_prod : (∫ p in S ×ˢ S, A1ᶜ.indicator F p ∂(a.prod a)) =
      ∫ s in S, f s * (∫ v in Set.Ioc 0 s, u v ∂a) ∂a := by
    rw [setIntegral_prod (μ := a) (ν := a) (s := S) (t := S)
      (f := A1ᶜ.indicator F) hG2_int]
    refine setIntegral_congr_fun hS_meas (fun s hs => ?_)
    have hInter : S ∩ Set.Iic s = Set.Ioc 0 s := by
      ext x
      simp only [S, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]
      constructor
      · rintro ⟨⟨h0x, -⟩, hxs⟩
        exact ⟨h0x, hxs⟩
      · rintro ⟨h0x, hxs⟩
        exact ⟨⟨h0x, hxs.trans hs.2⟩, hxs⟩
    have hfun : (fun t => A1ᶜ.indicator F (s, t)) =
        (Set.Iic s).indicator (fun t => f s * u t) := by
      funext t
      simp [A1, F, Set.indicator]
    rw [hfun, setIntegral_indicator (μ := a) measurableSet_Iic, hInter,
      integral_const_mul]
  rw [hR1_eq, hR2_eq, hR1_prod, hR2_prod, add_comm]

private lemma nodeHazInv_integrableOn_mul_cumulative (f u : ℝ≥0 → ℝ) {r : ℝ≥0} {Cf : ℝ}
    (hu_nonneg : ∀ s ∈ Set.Ioc 0 r, 0 ≤ u s) (hfm : Measurable f)
    (hu : IntegrableOn u (Set.Ioc 0 r) a)
    (hf_bdd : ∀ s ∈ Set.Ioc 0 r, |f s| ≤ Cf) (hCf : 0 ≤ Cf) :
    IntegrableOn (fun s => f s * (∫ v in Set.Ioc 0 s, u v ∂a)) (Set.Ioc 0 r) a := by
  let S : Set ℝ≥0 := Set.Ioc 0 r
  let uE : ℝ≥0 → ℝ := S.indicator u
  have huE_nonneg : ∀ x, 0 ≤ uE x := by
    intro x
    by_cases hx : x ∈ S
    · simp [uE, Set.indicator_of_mem hx, hu_nonneg x hx]
    · simp [uE, Set.indicator_of_notMem hx]
  have huE_int : Integrable uE a := hu.integrable_indicator measurableSet_Ioc
  let Uc : ℝ≥0 → ℝ := fun s => ∫ v in Set.Ioc 0 s, uE v ∂a
  have hprops := nodeHazInv_cumulative_props (a := a) uE huE_nonneg huE_int
  have hUc_meas : Measurable Uc := hprops.1.measurable
  have hUc_nonneg : ∀ s, 0 ≤ Uc s := hprops.2.1
  have hUc_le : ∀ s, Uc s ≤ ∫ v, uE v ∂a := hprops.2.2
  have hMu_nonneg : 0 ≤ ∫ v, uE v ∂a := integral_nonneg huE_nonneg
  have hUc_eq : ∀ s ∈ S, Uc s = ∫ v in Set.Ioc 0 s, u v ∂a := by
    intro s hs
    refine setIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
    have hxS : x ∈ S := ⟨hx.1, hx.2.trans hs.2⟩
    simp [uE, Set.indicator_of_mem hxS]
  have hprod_int : IntegrableOn (fun s => f s * Uc s) S a := by
    refine IntegrableOn.of_bound (measure_lt_top a S) ?_ (Cf * ∫ v, uE v ∂a) ?_
    · exact hfm.mul hUc_meas |>.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hUc_abs : |Uc s| ≤ ∫ v, uE v ∂a := by
        rw [abs_of_nonneg (hUc_nonneg s)]
        exact hUc_le s
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hf_bdd s hs) hUc_abs (abs_nonneg _) hCf
  refine hprod_int.congr_fun ?_ measurableSet_Ioc
  intro s hs
  dsimp only
  rw [hUc_eq s hs]

private lemma nodeHazInv_mul_integrals_eq (hz : IsCadlag z) (hanti : Antitone z)
    (hz_eq : ∀ t, z t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim z s ∂a)
    (ht : 0 < z t) {r : ℝ≥0} (hr : r ≤ t) :
    (∫ s in Set.Ioc 0 r, Function.leftLim z s ∂a) *
        (∫ s in Set.Ioc 0 r, (z s)⁻¹ ∂a) =
      (∫ s in Set.Ioc 0 r, Function.leftLim z s *
          (∫ v in Set.Ioc 0 s, (z v)⁻¹ ∂a) ∂a) +
        (∫ s in Set.Ioc 0 r, (z s)⁻¹ ∂a) -
        (∫ s in Set.Ioc 0 r, Function.leftLim z s * (z s)⁻¹ ∂a) := by
  let S : Set ℝ≥0 := Set.Ioc 0 r
  have hf_t : IntegrableOn (Function.leftLim z) (Set.Ioc 0 t) a :=
    nodeHazInv_integrableOn_leftLim hz_eq hanti ht
  have hu_t : IntegrableOn (fun s => (z s)⁻¹) (Set.Ioc 0 t) a :=
    nodeHazInv_integrableOn_inv hanti ht
  have hf : IntegrableOn (Function.leftLim z) S a :=
    hf_t.mono_set (Set.Ioc_subset_Ioc_right hr)
  have hu : IntegrableOn (fun s => (z s)⁻¹) S a :=
    hu_t.mono_set (Set.Ioc_subset_Ioc_right hr)
  have hFub := nodeHazInv_mul_setIntegral_Ioc_eq_tail (a := a)
    (f := Function.leftLim z) (u := fun s => (z s)⁻¹) hf hu
  have htail : (∫ s in S, (z s)⁻¹ * (∫ v in Set.Ioo 0 s, Function.leftLim z v ∂a) ∂a) =
      ∫ s in S, (z s)⁻¹ * (1 - Function.leftLim z s) ∂a := by
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
    have hlim : Function.leftLim z s =
        1 - ∫ v in Set.Ioo 0 s, Function.leftLim z v ∂a :=
      nodeHazInv_leftLim_eq_Ioo hz hanti hz_eq ht (hs.2.trans hr)
    have hint : ∫ v in Set.Ioo 0 s, Function.leftLim z v ∂a =
        1 - Function.leftLim z s := by linarith
    rw [hint]
  have hfu : IntegrableOn (fun s => Function.leftLim z s * (z s)⁻¹) S a := by
    refine hf.mul_bdd (c := (z t)⁻¹)
      (nodeHazInv_measurable hanti).inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hzs : z t ≤ z s := hanti (hs.2.trans hr)
    have hpos : 0 < z s := lt_of_lt_of_le ht hzs
    have hinv : (z s)⁻¹ ≤ (z t)⁻¹ := (inv_le_inv₀ hpos ht).2 hzs
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    exact hinv
  have hsub : (∫ s in S, (z s)⁻¹ * (1 - Function.leftLim z s) ∂a) =
      (∫ s in S, (z s)⁻¹ ∂a) -
        (∫ s in S, Function.leftLim z s * (z s)⁻¹ ∂a) := by
    have hEq : Set.EqOn (fun s => (z s)⁻¹ * (1 - Function.leftLim z s))
        (fun s => (z s)⁻¹ - Function.leftLim z s * (z s)⁻¹) S := by
      intro s _
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hEq]
    exact integral_sub hu hfu
  rw [hFub, htail, hsub]
  ring

private lemma nodeHazInv_w_equation (hz : IsCadlag z) (hanti : Antitone z)
    (hz_eq : ∀ t, z t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim z s ∂a)
    (ht : 0 < z t) {r : ℝ≥0} (hr : r ≤ t) :
    z r * (1 + ∫ s in Set.Ioc 0 r, (z s)⁻¹ ∂a) - 1 =
      - ∫ s in Set.Ioc 0 r, (Function.leftLim z s / z s) *
          (z s * (1 + ∫ v in Set.Ioc 0 s, (z v)⁻¹ ∂a) - 1) ∂a := by
  classical
  let S : Set ℝ≥0 := Set.Ioc 0 r
  let f : ℝ≥0 → ℝ := Function.leftLim z
  let Uc : ℝ≥0 → ℝ := fun s => ∫ v in Set.Ioc 0 s, (z v)⁻¹ ∂a
  let I1 : ℝ := ∫ s in S, f s ∂a
  let I2 : ℝ := ∫ s in S, (z s)⁻¹ ∂a
  let J2 : ℝ := ∫ s in S, f s * Uc s ∂a
  let J1 : ℝ := ∫ s in S, f s * (z s)⁻¹ ∂a
  have hf_t : IntegrableOn f (Set.Ioc 0 t) a :=
    nodeHazInv_integrableOn_leftLim hz_eq hanti ht
  have hu_t : IntegrableOn (fun s => (z s)⁻¹) (Set.Ioc 0 t) a :=
    nodeHazInv_integrableOn_inv hanti ht
  have hf : IntegrableOn f S a := hf_t.mono_set (Set.Ioc_subset_Ioc_right hr)
  have hu : IntegrableOn (fun s => (z s)⁻¹) S a :=
    hu_t.mono_set (Set.Ioc_subset_Ioc_right hr)
  have hUcInt : IntegrableOn (fun s => f s * Uc s) S a := by
    refine nodeHazInv_integrableOn_mul_cumulative (a := a) (f := f)
      (u := fun s => (z s)⁻¹) (r := r) (Cf := 1) ?_ ?_ hu ?_ ?_
    · intro s hs
      have hzs : z t ≤ z s := hanti (hs.2.trans hr)
      exact le_of_lt (inv_pos.mpr (lt_of_lt_of_le ht hzs))
    · exact (nodeHazInv_leftLim_measurable hanti)
    · intro s hs
      have hpos : 0 < f s := nodeHazInv_leftLim_pos hanti ht (hs.2.trans hr)
      have hle : f s ≤ 1 := nodeHazInv_leftLim_le_one hz_eq hanti hs.1
      rw [abs_of_pos hpos]
      exact hle
    · exact zero_le_one
  have hfu : IntegrableOn (fun s => f s * (z s)⁻¹) S a := by
    refine hf.mul_bdd (c := (z t)⁻¹)
      (nodeHazInv_measurable hanti).inv.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hzs : z t ≤ z s := hanti (hs.2.trans hr)
    have hpos : 0 < z s := lt_of_lt_of_le ht hzs
    have hinv : (z s)⁻¹ ≤ (z t)⁻¹ := (inv_le_inv₀ hpos ht).2 hzs
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
    exact hinv
  have hInt : (∫ s in S, (f s / z s) *
      (z s * (1 + Uc s) - 1) ∂a) = I1 + J2 - J1 := by
    have hEq : Set.EqOn (fun s => (f s / z s) * (z s * (1 + Uc s) - 1))
        (fun s => f s + f s * Uc s - f s * (z s)⁻¹) S := by
      intro s hs
      have hzs : z s ≠ 0 := by
        have hpos : 0 < z s := lt_of_lt_of_le ht (hanti (hs.2.trans hr))
        exact ne_of_gt hpos
      have hzinv : (z s)⁻¹ * z s = 1 := inv_mul_cancel₀ hzs
      calc
        (f s / z s) * (z s * (1 + Uc s) - 1)
            = (f s * (z s)⁻¹) * (z s * (1 + Uc s) - 1) := by rw [div_eq_mul_inv]
        _ = f s * ((z s)⁻¹ * z s) * (1 + Uc s) - f s * (z s)⁻¹ := by ring
        _ = f s * (1 + Uc s) - f s * (z s)⁻¹ := by rw [hzinv, mul_one]
        _ = f s + f s * Uc s - f s * (z s)⁻¹ := by ring
    rw [setIntegral_congr_fun measurableSet_Ioc hEq]
    dsimp [S, I1, J2, J1]
    rw [integral_sub (f := fun s => f s + f s * Uc s)
      (g := fun s => f s * (z s)⁻¹) (hf.add hUcInt) hfu]
    rw [integral_add (f := f) (g := fun s => f s * Uc s) hf hUcInt]
  have hMul := nodeHazInv_mul_integrals_eq (a := a) hz hanti hz_eq ht hr
  have hMul' : I1 * I2 = J2 + I2 - J1 := by
    simpa [I1, I2, J2, J1, S, f, Uc] using hMul
  have hI1 : I1 = 1 - z r := by
    dsimp [I1, S, f]
    linarith [hz_eq r]
  have hw_val : z r * (1 + I2) - 1 = J1 - I1 - J2 := by
    have hzr : z r = 1 - I1 := by linarith
    calc
      z r * (1 + I2) - 1 = I2 - I1 - I1 * I2 := by
        rw [hzr]
        ring
      _ = J1 - I1 - J2 := by
        rw [hMul']
        ring
  calc
    z r * (1 + ∫ s in Set.Ioc 0 r, (z s)⁻¹ ∂a) - 1 = J1 - I1 - J2 := by
      simpa [I2, S] using hw_val
    _ = -(I1 + J2 - J1) := by ring
    _ = - ∫ s in Set.Ioc 0 r, (Function.leftLim z s / z s) *
        (z s * (1 + ∫ v in Set.Ioc 0 s, (z v)⁻¹ ∂a) - 1) ∂a := by
      rw [show (∫ s in Set.Ioc 0 r, (Function.leftLim z s / z s) *
          (z s * (1 + ∫ v in Set.Ioc 0 s, (z v)⁻¹ ∂a) - 1) ∂a) = I1 + J2 - J1 by
            simpa [I1, J2, J1, S, f, Uc] using hInt]

private lemma nodeHazInv_exists_Ioc_measure_le {T : ℝ≥0} {c : ℝ} (hc : 0 < c) :
    ∃ ε : ℝ≥0, 0 < ε ∧ a (Set.Ioc T (T + ε)) ≤ ENNReal.ofReal (1 / (2 * c)) := by
  let e : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
  have he_pos : ∀ n, 0 < e n := by
    intro n
    dsimp [e]
    have : (0 : ℝ≥0) < (n : ℝ≥0) + 1 := by positivity
    positivity
  have he_anti : Antitone e := antitone_one_div_natCast_add_one
  have he_lim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
  have hanti : Antitone fun n => Set.Ioc T (T + e n) := fun m n hmn =>
    Set.Ioc_subset_Ioc_right (add_le_add_right (he_anti hmn) T)
  have hinter : (⋂ n, Set.Ioc T (T + e n)) = ∅ := by
    ext y
    simp only [Set.mem_iInter, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
    intro hy
    have hTy : T < y := (hy 0).1
    have hlim : Tendsto (fun n => T + e n) atTop (𝓝 T) := by
      simpa using tendsto_const_nhds.add he_lim
    have hev : ∀ᶠ n in atTop, T + e n < y := hlim.eventually (Iio_mem_nhds hTy)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    exact not_lt_of_ge (hy N).2 (hN N le_rfl)
  have hmeas_lim : Tendsto (fun n => a (Set.Ioc T (T + e n))) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := a)
      (s := fun n => Set.Ioc T (T + e n))
      (fun n => measurableSet_Ioc.nullMeasurableSet) hanti ⟨0, measure_ne_top a _⟩
    simpa [Function.comp_def, hinter] using h
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / (2 * c)) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  have hev : ∀ᶠ n in atTop, a (Set.Ioc T (T + e n)) < ENNReal.ofReal (1 / (2 * c)) :=
    hmeas_lim.eventually (Iio_mem_nhds hpos)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨e N, he_pos N, le_of_lt (hN N le_rfl)⟩

private lemma nodeHazInv_unique_on_le (hanti : Antitone z)
    (hz_eq : ∀ t, z t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim z s ∂a)
    (ht : 0 < z t) {w : ℝ≥0 → ℝ}
    (hw_eq : ∀ r, r ≤ t → w r =
      - ∫ s in Set.Ioc 0 r, (Function.leftLim z s / z s) * w s ∂a)
    (hw_bound : ∃ Cw : ℝ, ∀ r ∈ Set.Icc 0 t, |w r| ≤ Cw) :
    ∀ r, r ≤ t → w r = 0 := by
  classical
  intro r0 hr0
  let A : Set ℝ≥0 := {r | r ≤ t ∧ w r ≠ 0}
  by_contra hwne
  have hAne : A.Nonempty := ⟨r0, hr0, hwne⟩
  let T : ℝ≥0 := sInf A
  rcases hAne with ⟨a0, ha0⟩
  have hAne' : A.Nonempty := ⟨a0, ha0⟩
  have hTle : T ≤ t := (csInf_le' ha0).trans ha0.1
  have hzero_lt_T : ∀ r, r < T → w r = 0 := by
    intro r hrT
    by_contra hwr
    have hrle : r ≤ t := le_of_lt (lt_of_lt_of_le hrT hTle)
    have hmem : r ∈ A := ⟨hrle, hwr⟩
    exact not_lt_of_ge (csInf_le' hmem) hrT
  have hT_eq_zero : w T = 0 := by
    by_cases hT0 : T = 0
    · rw [hT0]
      have h := hw_eq 0 (hT0 ▸ hTle)
      simpa using h
    · have hTpos : 0 < T := lt_of_le_of_ne bot_le (Ne.symm hT0)
      let c : ℝ≥0 → ℝ := fun s => Function.leftLim z s / z s
      have hI_eq : (∫ s in Set.Ioc 0 T, c s * w s ∂a) = c T * w T * a.real {T} := by
        have hEq : Set.EqOn (fun s => c s * w s)
            (({T} : Set ℝ≥0).indicator (fun _ => c T * w T)) (Set.Ioc 0 T) := by
          intro s hs
          by_cases hsT : s = T
          · subst hsT
            simp only [Set.indicator_of_mem (Set.mem_singleton T)]
          · have hlt : s < T := lt_of_le_of_ne hs.2 hsT
            have hzero : w s = 0 := hzero_lt_T s hlt
            rw [Set.indicator_of_notMem (by simpa using hsT)]
            show c s * w s = 0
            rw [hzero, mul_zero]
        rw [setIntegral_congr_fun measurableSet_Ioc hEq]
        rw [setIntegral_indicator (μ := a) (s := Set.Ioc 0 T) (t := {T})
          (f := fun _ => c T * w T) (measurableSet_singleton T)]
        have hInter : Set.Ioc 0 T ∩ {T} = {T} := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_singleton_iff]
          constructor
          · rintro ⟨⟨_, _⟩, rfl⟩
            rfl
          · rintro rfl
            exact ⟨⟨hTpos, le_rfl⟩, rfl⟩
        rw [hInter, setIntegral_const]
        simp only [smul_eq_mul]
        ring
      have hcpos : 0 < c T := by
        have hzT : 0 < z T := nodeHazInv_pos_of_le hanti ht hTle
        have hfT : 0 < Function.leftLim z T := nodeHazInv_leftLim_pos hanti ht hTle
        exact div_pos hfT hzT
      have hfac : 0 < 1 + c T * a.real {T} := by
        have ha_nonneg : 0 ≤ a.real {T} := measureReal_nonneg
        have hmul : 0 ≤ c T * a.real {T} := mul_nonneg hcpos.le ha_nonneg
        linarith
      have hwT := hw_eq T hTle
      change w T = - ∫ s in Set.Ioc 0 T, c s * w s ∂a at hwT
      rw [hI_eq] at hwT
      have hprod : w T * (1 + c T * a.real {T}) = 0 := by
        calc
          w T * (1 + c T * a.real {T})
              = w T + c T * w T * a.real {T} := by ring
          _ = 0 := by linarith
      exact (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hfac)
  have hTm_A : T ∉ A := fun hmem => hmem.2 hT_eq_zero
  let hC : ℝ := (z t)⁻¹
  have hC_pos : 0 < hC := by
    change 0 < (z t)⁻¹
    exact inv_pos.mpr ht
  have hC_nonneg : 0 ≤ hC := le_of_lt hC_pos
  obtain ⟨ε, hεpos, hεmeasure⟩ := nodeHazInv_exists_Ioc_measure_le (a := a) (T := T) hC_pos
  have hT_lt_t : T < t := by
    by_contra hnotlt
    have hle : t ≤ T := le_of_not_gt hnotlt
    have hTeq : T = t := le_antisymm hTle hle
    rcases hAne' with ⟨a1, ha1⟩
    have hTle_a1 : T ≤ a1 := csInf_le' ha1
    have ha1le_t : a1 ≤ t := ha1.1
    have ha1eq : a1 = T := le_antisymm (hTeq ▸ ha1le_t) hTle_a1
    exact hTm_A (ha1eq ▸ ha1)
  let sEnd : ℝ≥0 := min (T + ε) t
  have hT_lt_s : T < sEnd := by
    refine lt_min ?_ hT_lt_t
    exact lt_add_of_pos_right T hεpos
  have hs_le_t : sEnd ≤ t := min_le_right _ _
  rcases hw_bound with ⟨Cw, hCw⟩
  let B : Set ℝ := {x : ℝ | ∃ r ∈ Set.Icc T sEnd, x = |w r|}
  have hB_bdd : BddAbove B := by
    refine ⟨Cw, ?_⟩
    rintro x ⟨r, hr, rfl⟩
    exact hCw r ⟨bot_le.trans hr.1, hr.2.trans hs_le_t⟩
  have hBnonempty : B.Nonempty := ⟨|w T|, T, ⟨le_rfl, hT_lt_s.le⟩, rfl⟩
  let M : ℝ := sSup B
  have hM_ub : ∀ r ∈ Set.Icc T sEnd, |w r| ≤ M := by
    intro r hr
    exact le_csSup hB_bdd ⟨r, hr, rfl⟩
  have hM_nonneg : 0 ≤ M := by
    have h := hM_ub T ⟨le_rfl, hT_lt_s.le⟩
    exact (abs_nonneg _).trans h
  have hIoc_eq : ∀ r ∈ Set.Icc T sEnd,
      (∫ u in Set.Ioc 0 r, (Function.leftLim z u / z u) * w u ∂a) =
        ∫ u in Set.Ioc T r, (Function.leftLim z u / z u) * w u ∂a := by
    intro r hr
    have hcongr : ∀ x ∈ Set.Ioc 0 r,
        (Function.leftLim z x / z x) * w x =
          (Set.Ioc T r).indicator (fun u => (Function.leftLim z u / z u) * w u) x := by
      intro x hx
      by_cases hxT : x ≤ T
      · have hx0T : x ∈ Set.Ioc 0 T := ⟨hx.1, hxT⟩
        have hnot : x ∉ Set.Ioc T r := by
          simp only [Set.mem_Ioc]
          exact fun h => not_lt_of_ge hxT h.1
        have hzero : w x = 0 := by
          rcases lt_or_eq_of_le hxT with hlt | hEq
          · exact hzero_lt_T x hlt
          · subst hEq
            exact hT_eq_zero
        simp [Set.indicator_of_notMem hnot, hzero]
      · have hxT' : T < x := lt_of_not_ge hxT
        have hmem : x ∈ Set.Ioc T r := ⟨hxT', hx.2⟩
        simp [Set.indicator_of_mem hmem]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
    rw [← integral_indicator measurableSet_Ioc,
      ← integral_indicator measurableSet_Ioc]
    have hfun : (Set.Ioc 0 r).indicator ((Set.Ioc T r).indicator
        (fun u => (Function.leftLim z u / z u) * w u)) =
        (Set.Ioc T r).indicator (fun u => (Function.leftLim z u / z u) * w u) := by
      funext x
      by_cases hx : x ∈ Set.Ioc T r
      · have hx0 : x ∈ Set.Ioc 0 r := ⟨bot_le.trans_lt hx.1, hx.2⟩
        simp [Set.indicator_of_mem hx0, Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    rw [hfun, integral_indicator measurableSet_Ioc]
  have hreal_le_half : ∀ r ∈ Set.Icc T sEnd,
      hC * a.real (Set.Ioc T r) ≤ 1 / 2 := by
    intro r hr
    have hsub : a (Set.Ioc T r) ≤ a (Set.Ioc T (T + ε)) :=
      measure_mono (Set.Ioc_subset_Ioc_right (hr.2.trans (min_le_left _ _)))
    have h1 : a.real (Set.Ioc T r) ≤ a.real (Set.Ioc T (T + ε)) := by
      exact (ENNReal.toReal_le_toReal (measure_ne_top a _) (measure_ne_top a _)).mpr hsub
    have h2 : hC * a.real (Set.Ioc T (T + ε)) ≤ 1 / 2 := by
      have hne_top : ENNReal.ofReal (1 / (2 * hC)) ≠ ∞ := ENNReal.ofReal_ne_top
      have h3 := (ENNReal.toReal_le_toReal (measure_ne_top a _) hne_top).mpr hεmeasure
      have h3' : a.real (Set.Ioc T (T + ε)) ≤ 1 / (2 * hC) := by
        change (a (Set.Ioc T (T + ε))).toReal ≤ 1 / (2 * hC)
        exact h3.trans_eq (ENNReal.toReal_ofReal (by positivity))
      have := mul_le_mul_of_nonneg_left h3' hC_nonneg
      have hCne : hC ≠ 0 := ne_of_gt hC_pos
      field_simp [hCne] at this
      linarith
    have hmul : hC * a.real (Set.Ioc T r) ≤ hC * a.real (Set.Ioc T (T + ε)) :=
      mul_le_mul_of_nonneg_left h1 hC_nonneg
    exact hmul.trans h2
  have hM_le_half : M ≤ M / 2 := by
    apply csSup_le hBnonempty
    rintro x ⟨r, hr, rfl⟩
    have hwr : w r = - ∫ u in Set.Ioc T r, (Function.leftLim z u / z u) * w u ∂a := by
      rw [hw_eq r (hr.2.trans hs_le_t), hIoc_eq r hr]
    have hnorm : |w r| =
        ‖∫ u in Set.Ioc T r, (Function.leftLim z u / z u) * w u ∂a‖ := by
      rw [hwr, abs_neg, Real.norm_eq_abs]
    have hfin : a (Set.Ioc T r) < ∞ := measure_lt_top a _
    have hbound : ∀ u ∈ Set.Ioc T r,
        ‖(Function.leftLim z u / z u) * w u‖ ≤ hC * M := by
      intro u hu
      have hu_ts : u ≤ t := hu.2.trans (hr.2.trans hs_le_t)
      have hzu : z t ≤ z u := hanti hu_ts
      have hposu : 0 < z u := lt_of_lt_of_le ht hzu
      have hposf : 0 < Function.leftLim z u := nodeHazInv_leftLim_pos hanti ht hu_ts
      have hf_le : Function.leftLim z u ≤ 1 :=
        nodeHazInv_leftLim_le_one hz_eq hanti (lt_of_le_of_lt bot_le hu.1)
      have hc_le : Function.leftLim z u / z u ≤ hC := by
        rw [div_eq_mul_inv]
        have hinv_le : (z u)⁻¹ ≤ (z t)⁻¹ := (inv_le_inv₀ hposu ht).2 hzu
        calc
          Function.leftLim z u * (z u)⁻¹ ≤ 1 * (z u)⁻¹ := by
            gcongr
          _ = (z u)⁻¹ := by rw [one_mul]
          _ ≤ hC := by simpa [hC] using hinv_le
      have hc_nonneg : 0 ≤ Function.leftLim z u / z u := le_of_lt (div_pos hposf hposu)
      have hw_le_M : |w u| ≤ M := by
        have huIcc : u ∈ Set.Icc T sEnd := by
          refine ⟨hu.1.le, ?_⟩
          exact hu.2.trans hr.2
        exact hM_ub u huIcc
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hc_nonneg]
      exact mul_le_mul hc_le hw_le_M (abs_nonneg _) hC_nonneg
    have hle1 : |w r| ≤ (hC * M) * a.real (Set.Ioc T r) := by
      rw [hnorm]
      exact norm_setIntegral_le_of_norm_le_const hfin hbound
    have hreal := hreal_le_half r hr
    have h1 : (hC * M) * a.real (Set.Ioc T r) ≤ M / 2 := by
      calc
        (hC * M) * a.real (Set.Ioc T r) = M * (hC * a.real (Set.Ioc T r)) := by ring
        _ ≤ M * (1 / 2) := mul_le_mul_of_nonneg_left hreal hM_nonneg
        _ = M / 2 := by ring
    exact hle1.trans h1
  have hM_zero : M = 0 := by linarith
  have hzero_Icc : ∀ r ∈ Set.Icc T sEnd, w r = 0 := by
    intro r hr
    have h := hM_ub r hr
    rw [hM_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  have hex_lt : ∃ a1 ∈ A, a1 < T + ε := by
    by_contra hno
    have hlb : ∀ x ∈ A, T + ε ≤ x := by
      intro x hx
      by_contra hlt
      exact hno ⟨x, hx, lt_of_not_ge hlt⟩
    have hle : T + ε ≤ T := le_csInf hAne' hlb
    exact (not_lt_of_ge hle) (lt_add_of_pos_right T hεpos)
  rcases hex_lt with ⟨a1, ha1A, ha1_lt⟩
  have ha1_Icc : a1 ∈ Set.Icc T sEnd := by
    refine ⟨csInf_le' ha1A, ?_⟩
    exact le_min ha1_lt.le ha1A.1
  exact ha1A.2 (hzero_Icc a1 ha1_Icc)

private lemma nodeHazInv_w_bound (hz : IsCadlag z) (hanti : Antitone z)
    (ht : 0 < z t) :
    ∃ Cw : ℝ, ∀ r ∈ Set.Icc 0 t,
      |z r * (1 + ∫ s in Set.Ioc 0 r, (z s)⁻¹ ∂a) - 1| ≤ Cw := by
  have hcomp : IsCompact (Set.Icc 0 t) := isCompact_Icc
  have hb : Bornology.IsBounded (z '' Set.Icc 0 t) :=
    isBounded_image_of_isCadlag_of_isCompact hz hcomp
  rcases (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hb with ⟨Cz, hCz⟩
  have hz_le : ∀ r ∈ Set.Icc 0 t, |z r| ≤ Cz := by
    intro r hr
    have hx : z r ∈ Metric.closedBall (0 : ℝ) Cz := hCz ⟨r, hr, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx
    exact hx
  have hCz_nonneg : 0 ≤ Cz := (abs_nonneg _).trans (hz_le 0 ⟨le_rfl, bot_le⟩)
  let I2t : ℝ := ∫ s in Set.Ioc 0 t, (z s)⁻¹ ∂a
  have hu_t : IntegrableOn (fun s => (z s)⁻¹) (Set.Ioc 0 t) a :=
    nodeHazInv_integrableOn_inv hanti ht
  have hu_nonneg : ∀ s ∈ Set.Ioc 0 t, 0 ≤ (z s)⁻¹ := by
    intro s hs
    have hzs : z t ≤ z s := hanti hs.2
    exact le_of_lt (inv_pos.mpr (lt_of_lt_of_le ht hzs))
  have hI2t_nonneg : 0 ≤ I2t := setIntegral_nonneg measurableSet_Ioc hu_nonneg
  refine ⟨Cz * (1 + I2t) + 1, ?_⟩
  intro r hr
  have hsub : Set.Ioc 0 r ⊆ Set.Ioc 0 t := Set.Ioc_subset_Ioc_right hr.2
  have hnonneg_ae : ∀ᵐ x ∂a.restrict (Set.Ioc 0 t), 0 ≤ (z x)⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hu_nonneg x hx
  have hUc_le : (∫ s in Set.Ioc 0 r, (z s)⁻¹ ∂a) ≤ I2t := by
    refine setIntegral_mono_set hu_t hnonneg_ae ?_
    exact ae_of_all _ (fun x hx => hsub hx)
  have hUc_nonneg : 0 ≤ (∫ s in Set.Ioc 0 r, (z s)⁻¹ ∂a) := by
    exact setIntegral_nonneg measurableSet_Ioc (fun x hx => hu_nonneg x (hsub hx))
  have hUc_abs : |∫ s in Set.Ioc 0 r, (z s)⁻¹ ∂a| ≤ I2t := by
    rw [abs_of_nonneg hUc_nonneg]
    exact hUc_le
  calc
    |z r * (1 + ∫ s in Set.Ioc 0 r, (z s)⁻¹ ∂a) - 1|
        ≤ |z r * (1 + ∫ s in Set.Ioc 0 r, (z s)⁻¹ ∂a)| + 1 := by
          simpa [abs_one] using abs_sub (z r * (1 + ∫ s in Set.Ioc 0 r, (z s)⁻¹ ∂a)) 1
    _ = |z r| * |1 + ∫ s in Set.Ioc 0 r, (z s)⁻¹ ∂a| + 1 := by
          rw [abs_mul]
    _ ≤ |z r| * (1 + I2t) + 1 := by
          gcongr
          calc
            |1 + ∫ s in Set.Ioc 0 r, (z s)⁻¹ ∂a|
                ≤ |(1 : ℝ)| + |∫ s in Set.Ioc 0 r, (z s)⁻¹ ∂a| := abs_add_le _ _
            _ = 1 + |∫ s in Set.Ioc 0 r, (z s)⁻¹ ∂a| := by rw [abs_one]
            _ ≤ 1 + I2t := by linarith
    _ ≤ Cz * (1 + I2t) + 1 := by
          gcongr
          exact hz_le r hr

/-- [kallenberg2021], Theorem 10.24: if `z` is càdlàg, nonincreasing, positive at `t`, and satisfies
`z r = 1 - ∫_{(0, r]} z_{s-} da_s`, then the inverse `1 / z` is integrable on `(0, t]` and satisfies
the reciprocal renewal equation there. -/
theorem inv_linearSolution_eq (hz : IsCadlag z) (hanti : Antitone z)
    (hz_eq : ∀ t, z t = 1 - ∫ s in Set.Ioc 0 t, Function.leftLim z s ∂a) {t : ℝ≥0} (ht : 0 < z t) :
    IntegrableOn (fun s ↦ (z s)⁻¹) (Set.Ioc 0 t) a ∧
      (z t)⁻¹ = 1 + ∫ s in Set.Ioc 0 t, (z s)⁻¹ ∂a := by
  have hint := nodeHazInv_integrableOn_inv (a := a) hanti ht
  have hw_eq : ∀ r, r ≤ t →
      z r * (1 + ∫ s in Set.Ioc 0 r, (z s)⁻¹ ∂a) - 1 =
        - ∫ s in Set.Ioc 0 r, (Function.leftLim z s / z s) *
            (z s * (1 + ∫ v in Set.Ioc 0 s, (z v)⁻¹ ∂a) - 1) ∂a :=
    fun r hr => nodeHazInv_w_equation (a := a) hz hanti hz_eq ht hr
  have hw_bound := nodeHazInv_w_bound (a := a) hz hanti ht
  have hzero := nodeHazInv_unique_on_le (a := a) hanti hz_eq ht hw_eq hw_bound
  have hw0 := hzero t le_rfl
  have hmul : z t * (1 + ∫ s in Set.Ioc 0 t, (z s)⁻¹ ∂a) = 1 := by linarith
  have hz0 : z t ≠ 0 := ne_of_gt ht
  have hinv : (z t)⁻¹ = 1 + ∫ s in Set.Ioc 0 t, (z s)⁻¹ ∂a := by
    calc
      (z t)⁻¹ = (z t)⁻¹ * (z t * (1 + ∫ s in Set.Ioc 0 t, (z s)⁻¹ ∂a)) := by
        rw [hmul, mul_one]
      _ = ((z t)⁻¹ * z t) * (1 + ∫ s in Set.Ioc 0 t, (z s)⁻¹ ∂a) := by ring
      _ = 1 + ∫ s in Set.Ioc 0 t, (z s)⁻¹ ∂a := by
        rw [inv_mul_cancel₀ hz0, one_mul]
  exact ⟨hint, hinv⟩

end InvLinearSolution

end Kallenberg.Internal.Discounted
