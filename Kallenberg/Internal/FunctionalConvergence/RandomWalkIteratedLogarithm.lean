/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.DefinitionsEmbedding
public import Kallenberg.Internal.FunctionalConvergence.RandomWalkBrownianApproximation
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Kallenberg.Internal.FunctionalConvergence.IteratedLogarithm

/-! # Auxiliary results: law of the iterated logarithm for random walks

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.WalkApproximation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.FunctionalConvergence

/-- For a real-valued sequence, its upper limit in `EReal` is `a` exactly when every real bound
strictly above `a` holds eventually and every real bound strictly below `a` holds frequently. -/
theorem limsup_coe_eq_iff_forall_eventually_frequently {ι : Type*} {f : Filter ι} {u : ι → ℝ} {a : ℝ} :
    limsup (fun x ↦ (u x : EReal)) f = a ↔
      (∀ c : ℝ, a < c → ∀ᶠ x in f, u x ≤ c) ∧
        (∀ c : ℝ, c < a → ∃ᶠ x in f, c ≤ u x) := by
  constructor
  · intro h
    constructor
    · intro c hc
      have hlt : limsup (fun x ↦ (u x : EReal)) f < (c : EReal) := by
        rw [h]
        exact EReal.coe_lt_coe_iff.2 hc
      exact (eventually_lt_of_limsup_lt hlt).mono fun x hx ↦
        (EReal.coe_lt_coe_iff.1 hx).le
    · intro c hc
      have hlt : (c : EReal) < limsup (fun x ↦ (u x : EReal)) f := by
        rw [h]
        exact EReal.coe_lt_coe_iff.2 hc
      exact (frequently_lt_of_lt_limsup (h := hlt)).mono fun x hx ↦
        (EReal.coe_lt_coe_iff.1 hx).le
  · rintro ⟨hu, hl⟩
    apply le_antisymm
    · rw [limsup_le_iff']
      intro y hy
      obtain ⟨c, hac, hcy⟩ := EReal.lt_iff_exists_real_btwn.1 hy
      have hac' : a < c := EReal.coe_lt_coe_iff.1 hac
      exact (hu c hac').mono fun x hx ↦
        (EReal.coe_le_coe_iff.2 hx).trans hcy.le
    · rw [le_limsup_iff']
      intro y hy
      obtain ⟨c, hyc, hca⟩ := EReal.lt_iff_exists_real_btwn.1 hy
      have hca' : c < a := EReal.coe_lt_coe_iff.1 hca
      exact (hl c hca').mono fun x hx ↦ hyc.le.trans (EReal.coe_le_coe_iff.2 hx)

private lemma tendsto_natFloor_coe_atTop : Tendsto (fun t : ℝ≥0 ↦ (⌊(t : ℝ)⌋₊ : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (NNReal.tendsto_coe_atTop.2 tendsto_id))

private lemma tendsto_lilNorm_natFloor_div :
    Tendsto (fun t : ℝ≥0 ↦ lilNorm (⌊(t : ℝ)⌋₊ : ℝ) / lilNorm (t : ℝ)) atTop (𝓝 1) :=
  have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  tendsto_lilNorm_div_of_tendsto_div hcoe ((tendsto_nat_floor_div_atTop (R := ℝ)).comp hcoe)
    (tendsto_natFloor_coe_atTop.eventually_gt_atTop 0) (hcoe.eventually_gt_atTop 0)

private lemma mul_le_div_of_le_div_of_le_div {a H K e q : ℝ}
    (hH : 0 < H) (hK : 0 < K) (he : 0 ≤ e)
    (ha : e ≤ a / H) (hr : q ≤ H / K) : e * q ≤ a / K := by
  apply (le_div_iff₀ hK).2
  have ha' := (le_div_iff₀ hH).1 ha
  have hr' := (le_div_iff₀ hK).1 hr
  calc
    e * q * K = e * (q * K) := by ring
    _ ≤ e * H := mul_le_mul_of_nonneg_left hr' he
    _ ≤ a := ha'

private lemma ae_limsup_brownian_nat {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, limsup (fun n : ℕ ↦ ((B n ω / lilNorm n : ℝ) : EReal)) atTop = 1 := by
  let θ : ℝ≥0 → Ω → ℝ≥0 := fun t _ ↦ ⌊(t : ℝ)⌋₊
  have hθmono : ∀ᵐ ω ∂P, Monotone fun t ↦ θ t ω := by
    apply ae_of_all
    intro ω s t hst
    change (⌊(s : ℝ)⌋₊ : ℝ≥0) ≤ (⌊(t : ℝ)⌋₊ : ℝ≥0)
    have h := Nat.floor_mono (show (s : ℝ) ≤ (t : ℝ) by exact_mod_cast hst)
    exact_mod_cast h
  have hθrat : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ (θ t ω : ℝ) / (t : ℝ)) atTop (𝓝 1) := by
    apply ae_of_all
    intro ω
    exact (tendsto_nat_floor_div_atTop (R := ℝ)).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)
  have hreal : ∀ᵐ ω ∂P, limsup (fun t : ℝ≥0 ↦
      ((B t ω / lilNorm (t : ℝ) : ℝ) : EReal)) atTop = 1 := by
    filter_upwards [Kallenberg.ae_limsup_div_sqrt_log_log_eq_one hB] with ω hω
    simpa only [lilNorm] using hω.2
  have hclock : ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦
      (B (θ t ω) ω - B t ω) / lilNorm (t : ℝ)) atTop (𝓝 0) := by
    simpa only [θ, lilNorm] using ae_tendsto_clock hB hθmono hθrat
  filter_upwards [hreal, hclock] with ω hrealω hclockω
  apply limsup_coe_eq_iff_forall_eventually_frequently.2
  constructor
  · intro c hc
    have hev := (limsup_coe_eq_iff_forall_eventually_frequently.1 hrealω).1 c hc
    exact (tendsto_natCast_atTop_atTop (R := ℝ≥0)).eventually hev
  · intro c hc
    let C : ℝ := max c 0
    let d : ℝ := (C + 1) / 2
    let e : ℝ := (C + d) / 2
    let q : ℝ := C / e
    have hC0 : 0 ≤ C := le_max_right _ _
    have hC1 : C < 1 := max_lt hc zero_lt_one
    have hCd : C < d := by dsimp [d]; linarith
    have hd1 : d < 1 := by dsimp [d]; linarith
    have hCe : C < e := by dsimp [e]; linarith
    have hed : e < d := by dsimp [e]; linarith
    have he0 : 0 < e := hC0.trans_lt hCe
    have hq1 : q < 1 := (div_lt_one he0).2 hCe
    have hfreq := (limsup_coe_eq_iff_forall_eventually_frequently.1 hrealω).2 d hd1
    have hclock_ev : ∀ᶠ t : ℝ≥0 in atTop,
        |(B (θ t ω) ω - B t ω) / lilNorm (t : ℝ)| < d - e := by
      have hδ : 0 < d - e := by linarith
      have h := Metric.tendsto_nhds.mp hclockω (d - e) hδ
      filter_upwards [h] with t ht
      simpa only [Real.dist_eq, sub_zero] using ht
    have hratio_inv : Tendsto (fun t : ℝ≥0 ↦
        lilNorm (t : ℝ) / lilNorm (⌊(t : ℝ)⌋₊ : ℝ)) atTop (𝓝 1) := by
      have h := tendsto_lilNorm_natFloor_div.inv₀ one_ne_zero
      simp only [inv_one] at h
      change Tendsto (fun t : ℝ≥0 ↦
        (lilNorm (⌊(t : ℝ)⌋₊ : ℝ) / lilNorm (t : ℝ))⁻¹) atTop (𝓝 1) at h
      simpa only [inv_div] using h
    have hratio : ∀ᶠ t : ℝ≥0 in atTop,
        q ≤ lilNorm (t : ℝ) / lilNorm (⌊(t : ℝ)⌋₊ : ℝ) :=
      ((tendsto_order.1 hratio_inv).1 q hq1).mono fun t ht ↦ ht.le
    have hev : ∀ᶠ t : ℝ≥0 in atTop,
        q ≤ lilNorm (t : ℝ) / lilNorm (⌊(t : ℝ)⌋₊ : ℝ) ∧
          0 < lilNorm (t : ℝ) ∧ 0 < lilNorm (⌊(t : ℝ)⌋₊ : ℝ) ∧
            |(B (θ t ω) ω - B t ω) / lilNorm (t : ℝ)| < d - e := by
      filter_upwards [hratio, eventually_lilNorm_coe_pos,
        tendsto_natFloor_coe_atTop.eventually eventually_lilNorm_pos, hclock_ev] with t h1 h2 h3 h4
      exact ⟨h1, h2, h3, h4⟩
    have hfreqT : ∃ᶠ t : ℝ≥0 in atTop, c ≤ B (θ t ω) ω / lilNorm (⌊(t : ℝ)⌋₊ : ℝ) := by
      refine (hfreq.and_eventually hev).mono fun t ht ↦ ?_
      rcases ht with ⟨htd, hr, hH, hK, hclock⟩
      have hid : B (θ t ω) ω / lilNorm (t : ℝ) =
          B t ω / lilNorm (t : ℝ) +
            (B (θ t ω) ω - B t ω) / lilNorm (t : ℝ) := by ring
      have hediv : e ≤ B (θ t ω) ω / lilNorm (t : ℝ) := by
        rw [hid]
        have hlow := (abs_lt.1 hclock).1
        linarith
      have hmul := mul_le_div_of_le_div_of_le_div hH hK he0.le hediv hr
      have heq : e * q = C := by
        dsimp [q]
        field_simp
      rw [heq] at hmul
      exact (le_max_left c 0).trans hmul
    rw [frequently_atTop]
    intro N
    have hN : ∀ᶠ t : ℝ≥0 in atTop, N ≤ ⌊(t : ℝ)⌋₊ :=
      (tendsto_nat_floor_atTop.comp (NNReal.tendsto_coe_atTop.2 tendsto_id)).eventually
        (eventually_ge_atTop N)
    obtain ⟨t, ht, hNt⟩ := (hfreqT.and_eventually hN).exists
    exact ⟨⌊(t : ℝ)⌋₊, hNt, ht⟩

private lemma limsup_eq_one_of_add_tendsto_zero {x b e : ℕ → ℝ}
    (hx : ∀ n, x n = b n + e n) (hb : limsup (fun n ↦ (b n : EReal)) atTop = 1)
    (he : Tendsto e atTop (𝓝 0)) : limsup (fun n ↦ (x n : EReal)) atTop = 1 := by
  apply limsup_coe_eq_iff_forall_eventually_frequently.2
  constructor
  · intro c hc
    let d : ℝ := (1 + c) / 2
    have hd : 1 < d := by dsimp [d]; linarith
    have hcd : d < c := by dsimp [d]; linarith
    have hbev := (limsup_coe_eq_iff_forall_eventually_frequently.1 hb).1 d hd
    have heev : ∀ᶠ n in atTop, |e n| < c - d := by
      have hδ : 0 < c - d := by linarith
      have h := Metric.tendsto_nhds.mp he (c - d) hδ
      filter_upwards [h] with n hn
      simpa only [Real.dist_eq, sub_zero] using hn
    filter_upwards [hbev, heev] with n hbn hen
    rw [hx n]
    have helt := (abs_lt.1 hen).2
    linarith
  · intro c hc
    let d : ℝ := (c + 1) / 2
    have hcd : c < d := by dsimp [d]; linarith
    have hd : d < 1 := by dsimp [d]; linarith
    have hbfreq := (limsup_coe_eq_iff_forall_eventually_frequently.1 hb).2 d hd
    have heev : ∀ᶠ n in atTop, |e n| < d - c := by
      have hδ : 0 < d - c := by linarith
      have h := Metric.tendsto_nhds.mp he (d - c) hδ
      filter_upwards [h] with n hn
      simpa only [Real.dist_eq, sub_zero] using hn
    refine (hbfreq.and_eventually heev).mono fun n hn ↦ ?_
    rcases hn with ⟨hbn, hen⟩
    rw [hx n]
    have helow := (abs_lt.1 hen).1
    linarith

/-- [kallenberg2021], Corollary 22.8 (Hartman, Wintner): for an independent identically distributed
sequence with mean `0` and variance `1`, the upper limit of its normalized partial sums is almost
surely `1`. -/
theorem ae_limsup_sum_range_div_sqrt_mul_log_log_eq_one {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : ℕ → Ω → ℝ} (hind : iIndepFun ξ P)
    (hid : ∀ n, IdentDistrib (ξ n) (ξ 0) P P) (hmean : ∫ ω, ξ 0 ω ∂P = 0)
    (hvar : ∫ ω, ξ 0 ω ^ 2 ∂P = 1) :
    ∀ᵐ ω ∂P, limsup (fun n : ℕ ↦
      (((∑ k ∈ Finset.range n, ξ k ω) / √(2 * n * Real.log (Real.log n)) : ℝ) : EReal)) atTop = 1 := by
  let hPprob : IsProbabilityMeasure P := hind.isProbabilityMeasure
  let ξ' : ℕ → Ω → ℝ := fun n ↦ (hid n).aemeasurable_fst.mk (ξ n)
  have hξ'm : ∀ n, Measurable (ξ' n) := fun n ↦ (hid n).aemeasurable_fst.measurable_mk
  have hξ'ae : ∀ n, ξ' n =ᵐ[P] ξ n := fun n ↦ (hid n).aemeasurable_fst.ae_eq_mk.symm
  have hind' : iIndepFun ξ' P :=
    (iIndepFun_congr (f := ξ) (g := ξ') (fun n ↦ (hξ'ae n).symm)).1 hind
  have hid' : ∀ n, IdentDistrib (ξ' n) (ξ' 0) P P := by
    intro n
    exact ((IdentDistrib.of_ae_eq (hξ'm n).aemeasurable (hξ'ae n)).trans (hid n)).trans
      (IdentDistrib.of_ae_eq (hid 0).aemeasurable_fst (hξ'ae 0).symm)
  have hmean' : ∫ ω, ξ' 0 ω ∂P = 0 := (integral_congr_ae (hξ'ae 0)).trans hmean
  have hvar' : ∫ ω, ξ' 0 ω ^ 2 ∂P = 1 := by
    calc
      ∫ ω, ξ' 0 ω ^ 2 ∂P = ∫ ω, ξ 0 ω ^ 2 ∂P := by
        apply integral_congr_ae
        filter_upwards [hξ'ae 0] with ω hω
        rw [hω]
      _ = 1 := hvar
  obtain ⟨Ω', m', P', π, B, hP', hπ, hsurj, hB, hinprob, herr⟩ :=
    exists_isBrownianReal_tendstoInMeasure_and_ae_tendsto_sum_range hind' hid' hmean' hvar'
  let hP'prob : IsProbabilityMeasure P' := hP'
  let S : Set Ω := {ω | limsup (fun n : ℕ ↦
    (((∑ k ∈ Finset.range n, ξ' k ω) / √(2 * n * Real.log (Real.log n)) : ℝ) : EReal)) atTop = 1}
  have hterm (n : ℕ) : Measurable (fun ω ↦
      (((∑ k ∈ Finset.range n, ξ' k ω) / √(2 * n * Real.log (Real.log n)) : ℝ) : EReal)) := by
    have hsum : Measurable (fun ω ↦ ∑ k ∈ Finset.range n, ξ' k ω) :=
      Finset.measurable_sum _ fun k _ ↦ hξ'm k
    exact (hsum.div_const _).coe_real_ereal
  have hS : MeasurableSet S := measurableSet_eq_fun (Measurable.limsup hterm) measurable_const
  have hpre : ∀ᵐ ω ∂P', π ω ∈ S := by
    filter_upwards [herr, ae_limsup_brownian_nat hB] with ω herrω hBω
    have herrNat : Tendsto (fun n : ℕ ↦
        ((∑ k ∈ Finset.range n, ξ' k (π ω)) - B n ω) / lilNorm n) atTop (𝓝 0) := by
      have h := herrω.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))
      simpa only [Function.comp_def, Nat.floor_natCast, NNReal.coe_natCast, lilNorm] using h
    have hWalk : limsup (fun n : ℕ ↦
        (((∑ k ∈ Finset.range n, ξ' k (π ω)) / lilNorm n : ℝ) : EReal)) atTop = 1 := by
      apply limsup_eq_one_of_add_tendsto_zero (b := fun n : ℕ ↦ B n ω / lilNorm n)
        (e := fun n : ℕ ↦
          ((∑ k ∈ Finset.range n, ξ' k (π ω)) - B n ω) / lilNorm n) ?_ hBω herrNat
      intro n
      ring
    change limsup (fun n : ℕ ↦
      (((∑ k ∈ Finset.range n, ξ' k (π ω)) /
        √(2 * n * Real.log (Real.log n)) : ℝ) : EReal)) atTop = 1
    simpa only [lilNorm] using hWalk
  have hpreMeasure : P' (π ⁻¹' S) = 1 := by
    change P' {a | π a ∈ S} = 1
    have h := (ae_iff_measure_eq (hπ.measurable hS).nullMeasurableSet).1 hpre
    simpa only [hP'.measure_univ] using h
  have hSmeasure : P S = 1 := by
    rw [← hπ.measure_preimage hS.nullMeasurableSet]
    exact hpreMeasure
  have haeS : ∀ᵐ ω ∂P, ω ∈ S := by
    apply (ae_iff_measure_eq hS.nullMeasurableSet).2
    simpa only [measure_univ] using hSmeasure
  have hξ'ae_all : ∀ᵐ ω ∂P, ∀ n, ξ' n ω = ξ n ω := ae_all_iff.2 hξ'ae
  filter_upwards [haeS, hξ'ae_all] with ω hω hξeq
  change limsup (fun n : ℕ ↦
    (((∑ k ∈ Finset.range n, ξ' k ω) / √(2 * n * Real.log (Real.log n)) : ℝ) : EReal)) atTop = 1 at hω
  simpa only [hξeq] using hω

end Kallenberg.Internal.FunctionalConvergence
