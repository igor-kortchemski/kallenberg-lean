/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Renewal.RenewalMeasure
public import Kallenberg.Compensator.DiscountedDefinitions
public import Kallenberg.RandomWalk.WienerHopfDefinitions
public import Kallenberg.Internal.Renewal.Baxter
public import Kallenberg.RandomWalk.LadderTimes
public import Kallenberg.RandomWalk.Fluctuations

/-! # Auxiliary results ([kallenberg2021], 12.18)

Lemmas for the proofs of the statements of `Kallenberg.RandomWalk.WienerHopf`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Renewal

/-! ### Deterministic facts on the first ladder time -/

/-- The first ladder time is infinite iff no positive index is in relation with the initial term. -/
private lemma ladderTime_one_eq_top_iff {S : Type*} (r : S → S → Prop) (x : ℕ → S) :
    ladderTime r x 1 = ⊤ ↔ ∀ k, 0 < k → ¬ r (x 0) (x k) := by
  constructor
  · intro h k hk hr
    have hle : ladderTime r x 1 ≤ (k : ℕ∞) := by
      refine iInf₂_le k ⟨?_, hr⟩
      rw [ladderTime]
      exact ENat.natCast_lt_natCast.2 hk
    rw [h] at hle
    exact (not_lt_of_ge hle) (ENat.natCast_lt_top k)
  · intro h
    by_contra hne
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hne
    obtain ⟨h1, h2, -⟩ := (Kallenberg.Internal.RandomWalk.ladderTime_one_eq_coe_iff r x k).1 hk.symm
    exact h k h1 h2

/-! ### Exponential series -/

section ExponentialSeries

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- The sequence `s_N = 1 - 1/(N + 1)` used for the Abel limit. -/
private noncomputable def abelSequence (N : ℕ) : ℝ := 1 - 1 / ((N : ℝ) + 1)

private lemma abelSequence_nonneg (N : ℕ) : 0 ≤ abelSequence N := by
  unfold abelSequence
  have h : (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  linarith

private lemma abelSequence_lt_one (N : ℕ) : abelSequence N < 1 := by
  unfold abelSequence
  have h : 0 < (1 : ℝ) / ((N : ℝ) + 1) := by positivity
  linarith

private lemma abelSequence_abs_lt_one (N : ℕ) : |abelSequence N| < 1 := by
  rw [abs_of_nonneg (abelSequence_nonneg N)]
  exact abelSequence_lt_one N

private lemma abelSequence_mono : Monotone abelSequence := by
  intro N M hNM
  unfold abelSequence
  have hNM' : (N : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hNM 1
  have h : (1 : ℝ) / ((M : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) hNM'
  linarith

private lemma abelSequence_tendsto : Tendsto abelSequence atTop (𝓝 1) := by
  have h : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  unfold abelSequence
  simpa using tendsto_const_nhds.sub h

/-- In `[0, ∞]`, the Abel series `∑_n s_N^{n+1}/(n+1) q_n` tends to `∑_n q_n/(n+1)` as `s_N ↑ 1`. -/
private lemma tendsto_ofReal_tsum_pow (q : ℕ → ℝ≥0∞) (hq : ∀ n, q n ≠ ∞) (hq1 : ∀ n, q n ≤ 1) :
    Tendsto (fun N : ℕ => ENNReal.ofReal
        (∑' n : ℕ, abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal))
      atTop (𝓝 (∑' n : ℕ, q n / (n + 1))) := by
  set r : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal (abelSequence N) with hr
  set b : ℕ → ℕ → ℝ≥0∞ := fun N n => r N ^ (n + 1) / (n + 1) * q n with hb
  have hterm (N n : ℕ) :
      ENNReal.ofReal (abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal) = b N n := by
    have hpow : 0 ≤ abelSequence N ^ (n + 1) := pow_nonneg (abelSequence_nonneg N) _
    rw [show abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal
        = abelSequence N ^ (n + 1) * ((n + 1 : ℕ) : ℝ)⁻¹ * (q n).toReal by
          rw [div_eq_mul_inv, Nat.cast_add, Nat.cast_one]]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hpow,
      ENNReal.ofReal_pow (abelSequence_nonneg N), ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_toReal (hq n)]
    simp only [hb, hr]
    rw [div_eq_mul_inv]
    simp only [Nat.cast_add, Nat.cast_one]
  have hsumm (N : ℕ) :
      Summable fun n : ℕ => abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal := by
    have hgeo : Summable fun n : ℕ => abelSequence N ^ (n + 1) := by
      have h := summable_geometric_of_lt_one (abelSequence_nonneg N) (abelSequence_lt_one N)
      simpa [pow_succ] using h.mul_right (abelSequence N)
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hgeo
    · have h1 := abelSequence_nonneg N
      have h2 : 0 ≤ (q n).toReal := ENNReal.toReal_nonneg
      positivity
    · have hqr : (q n).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono (a := q n) (b := 1) (by simp) (hq1 n)
      have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ (by positivity)]
        linarith
      have hpow : 0 ≤ abelSequence N ^ (n + 1) := pow_nonneg (abelSequence_nonneg N) _
      calc abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal
          = abelSequence N ^ (n + 1) * ((n : ℝ) + 1)⁻¹ * (q n).toReal := by
            rw [div_eq_mul_inv]
        _ ≤ abelSequence N ^ (n + 1) * 1 * 1 := by gcongr
        _ = abelSequence N ^ (n + 1) := by ring
  have hofN (N : ℕ) :
      ENNReal.ofReal (∑' n : ℕ, abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal)
        = ∑' n : ℕ, b N n := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => ?_) (hsumm N)]
    · exact tsum_congr (hterm N)
    · have h1 := abelSequence_nonneg N
      have h2 : 0 ≤ (q n).toReal := ENNReal.toReal_nonneg
      positivity
  have hb_mono : Monotone b := by
    intro N M hNM n
    simp only [hb]
    gcongr
    · exact ENNReal.ofReal_le_ofReal (abelSequence_mono hNM)
  have hr_mono : Monotone r := fun N M hNM =>
    ENNReal.ofReal_le_ofReal (abelSequence_mono hNM)
  have hr_tend : Tendsto r atTop (𝓝 1) := by
    have h := (ENNReal.continuous_ofReal.tendsto 1).comp abelSequence_tendsto
    simpa [hr, Function.comp_def] using h
  have hb_iSup (n : ℕ) : ⨆ N, b N n = q n / (n + 1) := by
    have hpow_mono : Monotone fun N => r N ^ (n + 1) := fun N M hNM =>
      pow_le_pow_left₀ zero_le (hr_mono hNM) _
    have hpow_tend : Tendsto (fun N => r N ^ (n + 1)) atTop (𝓝 1) := by
      have h := (ENNReal.continuous_pow (n + 1)).tendsto (1 : ℝ≥0∞)
      have h' := h.comp hr_tend
      simpa [Function.comp_def] using h'
    have hpow_iSup : ⨆ N, r N ^ (n + 1) = 1 :=
      iSup_eq_of_tendsto hpow_mono hpow_tend
    have h1 : (⨆ N, b N n) = (⨆ N, r N ^ (n + 1) / (n + 1)) * q n := by
      simp only [hb]
      exact (ENNReal.iSup_mul (fun N => r N ^ (n + 1) / (n + 1)) (q n)).symm
    rw [h1, ← ENNReal.iSup_div, hpow_iSup]
    simp [div_eq_mul_inv, mul_comm]
  have hMCT : ∫⁻ n, ⨆ N, b N n ∂(Measure.count : Measure ℕ) =
      ⨆ N, ∫⁻ n, b N n ∂(Measure.count : Measure ℕ) := by
    refine lintegral_iSup' (fun N => Measurable.of_discrete.aemeasurable) ?_
    exact ae_of_all _ fun n => fun N M hNM => hb_mono hNM n
  simp only [lintegral_count' (Measurable.of_discrete)] at hMCT
  have hS_eq : (∑' n : ℕ, q n / (n + 1)) = ⨆ N, ∑' n : ℕ, b N n := by
    conv_lhs => rw [← tsum_congr hb_iSup]
    exact hMCT
  have hmono_tsum : Monotone fun N => ∑' n : ℕ, b N n := by
    intro N M hNM
    exact ENNReal.tsum_le_tsum fun n => hb_mono hNM n
  have ht := tendsto_atTop_ciSup hmono_tsum (OrderTop.bddAbove _)
  have hfun : (fun N : ℕ => ENNReal.ofReal
      (∑' n : ℕ, abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal)) = fun N => ∑' n, b N n :=
    funext hofN
  rw [hfun, hS_eq]
  exact ht

/-- Replacing the integral of `s_N^T` by its limit: `1 - ∫_{T<⊤} s_N^T → P{T = ⊤}`. -/
private lemma tendsto_one_sub_integral_pow {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℕ∞} (hT : AEMeasurable T P) :
    Tendsto (fun N : ℕ => 1 - ∫ ω in {ω | T ω < ⊤}, abelSequence N ^ (T ω).toNat ∂P)
      atTop (𝓝 (P {ω | T ω = ⊤}).toReal) := by
  set A : Set Ω := {ω | T ω < ⊤} with hA
  set B : Set Ω := {ω | T ω = ⊤} with hB
  have hAeq : A = Bᶜ := by
    ext ω
    simp [A, B, lt_top_iff_ne_top]
  have hBnull : NullMeasurableSet B P := by
    have h : NullMeasurableSet (T ⁻¹' {⊤}) P := hT.nullMeasurableSet_preimage (MeasurableSet.of_discrete)
    have hBeq : B = T ⁻¹' {⊤} := by ext ω; simp [B]
    rw [hBeq]
    exact h
  have hAnull : NullMeasurableSet A P := by
    rw [hAeq]; exact hBnull.compl
  have hBne : P B ≠ ∞ := measure_ne_top P B
  have hBle : P B ≤ 1 := by
    simpa using prob_le_one (μ := P) (s := B)
  have hAreal : (P A).toReal = 1 - (P B).toReal := by
    have h1 : P A = 1 - P B := by
      rw [hAeq, measure_compl₀ hBnull hBne, measure_univ]
    rw [h1]
    have := ENNReal.toReal_sub_of_le (a := 1) (b := P B) hBle (by simp)
    simpa using this
  have hBreal : 1 - (P A).toReal = (P B).toReal := by
    rw [hAreal]; ring
  have hconst_int : Integrable (fun _ : Ω => (1 : ℝ)) (P.restrict A) :=
    Integrable.of_bound aestronglyMeasurable_const 1 (ae_of_all _ fun _ => by simp)
  have hf_meas (N : ℕ) : AEMeasurable (fun ω => abelSequence N ^ (T ω).toNat) P :=
    (Measurable.of_discrete (f := fun t : ℕ∞ => abelSequence N ^ t.toNat)).comp_aemeasurable hT
  have hf_int (N : ℕ) :
      Integrable (fun ω => abelSequence N ^ (T ω).toNat) (P.restrict A) := by
    refine Integrable.of_bound ((hf_meas N).mono_measure Measure.restrict_le_self).aestronglyMeasurable 1 ?_
    refine ae_of_all _ fun ω => ?_
    have h1 := abelSequence_nonneg N
    have h2 : abelSequence N ^ (T ω).toNat ≤ 1 := by
      rw [← one_pow (T ω).toNat]
      exact pow_le_pow_left₀ h1 (abelSequence_lt_one N).le _
    have h3 : 0 ≤ abelSequence N ^ (T ω).toNat := pow_nonneg h1 _
    rw [Real.norm_eq_abs, abs_of_nonneg h3]
    exact h2
  have hdecomp (N : ℕ) :
      1 - ∫ ω in A, abelSequence N ^ (T ω).toNat ∂P =
        (P B).toReal + ∫ ω in A, (1 - abelSequence N ^ (T ω).toNat) ∂P := by
    have hsub : ∫ ω in A, (1 - abelSequence N ^ (T ω).toNat) ∂P =
        (P A).toReal - ∫ ω in A, abelSequence N ^ (T ω).toNat ∂P := by
      rw [integral_sub hconst_int (hf_int N), setIntegral_const, Measure.real_def]
      simp
    rw [hsub, hAreal]
    ring
  have hmeasN (N : ℕ) :
      AEStronglyMeasurable (fun ω => 1 - abelSequence N ^ (T ω).toNat) (P.restrict A) := by
    have h : AEMeasurable (fun ω => 1 - abelSequence N ^ (T ω).toNat) P :=
      (Measurable.of_discrete (f := fun t : ℕ∞ => 1 - abelSequence N ^ t.toNat)).comp_aemeasurable hT
    exact (h.mono_measure Measure.restrict_le_self).aestronglyMeasurable
  have hbound (N : ℕ) :
      ∀ᵐ ω ∂(P.restrict A), ‖1 - abelSequence N ^ (T ω).toNat‖ ≤ 1 := by
    refine ae_of_all _ fun ω => ?_
    have h1 := abelSequence_nonneg N
    have h2 : abelSequence N ^ (T ω).toNat ≤ 1 := by
      rw [← one_pow (T ω).toNat]
      exact pow_le_pow_left₀ h1 (abelSequence_lt_one N).le _
    have h3 : 0 ≤ abelSequence N ^ (T ω).toNat := pow_nonneg h1 _
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hlimpt :
      ∀ᵐ ω ∂(P.restrict A), Tendsto (fun N => 1 - abelSequence N ^ (T ω).toNat) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem₀ hAnull] with ω hω
    have hlt : T ω < ⊤ := by simpa [hA] using hω
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt hlt)
    rw [← hk]
    simp only [ENat.toNat_natCast]
    have hpow : Tendsto (fun N => abelSequence N ^ k) atTop (𝓝 (1 : ℝ)) := by
      have h := ((continuous_pow k).tendsto (1 : ℝ)).comp abelSequence_tendsto
      simpa [Function.comp_def] using h
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) := tendsto_const_nhds
    simpa using hconst.sub hpow
  have hlim : Tendsto (fun N => ∫ ω in A, (1 - abelSequence N ^ (T ω).toNat) ∂P)
      atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := P.restrict A)
      (F := fun N ω => 1 - abelSequence N ^ (T ω).toNat) (f := fun _ => (0 : ℝ))
      (bound := fun _ => (1 : ℝ)) hmeasN hconst_int hbound hlimpt
    simpa using h
  have hfun : (fun N : ℕ => 1 - ∫ ω in A, abelSequence N ^ (T ω).toNat ∂P) =
      fun N => (P B).toReal + ∫ ω in A, (1 - abelSequence N ^ (T ω).toNat) ∂P := funext hdecomp
  rw [hfun]
  simpa using tendsto_const_nhds.add hlim

/-- The exponential formula for the probability that a ladder time is infinite, from the Abel
transform. -/
private lemma ladder_eq_top_eq_exp {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Ω → ℕ∞} (hT : AEMeasurable T P)
    (q : ℕ → ℝ≥0∞) (hq : ∀ n, q n ≠ ∞) (hq1 : ∀ n, q n ≤ 1)
    (htransform : ∀ N : ℕ, 1 - ∫ ω in {ω | T ω < ⊤}, abelSequence N ^ (T ω).toNat ∂P =
        Real.exp (-∑' n : ℕ, abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal)) :
    P {ω | T ω = ⊤} = EReal.exp (-((∑' n : ℕ, q n / (n + 1) : ℝ≥0∞) : EReal)) := by
  set S : ℝ≥0∞ := ∑' n : ℕ, q n / (n + 1) with hS
  set p : ℝ≥0∞ := P {ω | T ω = ⊤} with hp
  have h1 : Tendsto (fun N : ℕ => Real.exp
        (-∑' n : ℕ, abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal)) atTop (𝓝 p.toReal) := by
    have h := tendsto_one_sub_integral_pow hT
    have hfun : (fun N : ℕ => 1 - ∫ ω in {ω | T ω < ⊤}, abelSequence N ^ (T ω).toNat ∂P) =
        fun N => Real.exp (-∑' n : ℕ, abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal) :=
      funext htransform
    rw [hfun] at h
    simpa [hp] using h
  have h2 : Tendsto (fun N : ℕ => ENNReal.ofReal
        (∑' n : ℕ, abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal)) atTop (𝓝 S) :=
    tendsto_ofReal_tsum_pow q hq hq1
  have hp_ne : p ≠ ∞ := measure_ne_top P _
  by_cases hSinf : S = ∞
  · have hTatTop : Tendsto (fun N : ℕ => ∑' n : ℕ,
        abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal) atTop atTop := by
      refine tendsto_atTop.2 fun M => ?_
      rw [hSinf] at h2
      have hev : ∀ᶠ N : ℕ in atTop, ENNReal.ofReal (max M 0) < ENNReal.ofReal
          (∑' n : ℕ, abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal) :=
        h2.eventually (ENNReal.nhds_top_basis.mem_iff.2
          ⟨ENNReal.ofReal (max M 0), ENNReal.ofReal_lt_top, fun _ hx => hx⟩)
      filter_upwards [hev] with N hN
      have hnn : 0 ≤ ∑' n : ℕ, abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal :=
        tsum_nonneg fun n => by
          have h1 := abelSequence_nonneg N
          have h2 : 0 ≤ (q n).toReal := ENNReal.toReal_nonneg
          positivity
      have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_max_right M 0)).1 hN
      exact le_trans (le_max_left M 0) this.le
    have hneg : Tendsto (fun N : ℕ => -∑' n : ℕ,
        abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hTatTop
    have hexp : Tendsto (fun N : ℕ => Real.exp
        (-∑' n : ℕ, abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    have hpzero : p.toReal = 0 := tendsto_nhds_unique h1 hexp
    have hp0 : p = 0 := by
      rw [← ENNReal.ofReal_toReal hp_ne, hpzero]
      simp
    rw [hp0]
    simp [hSinf]
  · have htoReal : Tendsto (fun N : ℕ => (ENNReal.ofReal
        (∑' n : ℕ, abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal)).toReal)
        atTop (𝓝 S.toReal) := (ENNReal.tendsto_toReal hSinf).comp h2
    have hTend : Tendsto (fun N : ℕ => ∑' n : ℕ,
        abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal) atTop (𝓝 S.toReal) := by
      have hfun : (fun N : ℕ => (ENNReal.ofReal
          (∑' n : ℕ, abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal)).toReal) =
          fun N => ∑' n : ℕ, abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal := by
        funext N
        exact ENNReal.toReal_ofReal (tsum_nonneg fun n => by
          have h1 := abelSequence_nonneg N
          have h2 : 0 ≤ (q n).toReal := ENNReal.toReal_nonneg
          positivity)
      rw [hfun] at htoReal
      exact htoReal
    have hexp : Tendsto (fun N : ℕ => Real.exp
        (-∑' n : ℕ, abelSequence N ^ (n + 1) / (n + 1) * (q n).toReal)) atTop
        (𝓝 (Real.exp (-S.toReal))) := by
      have h := Real.continuous_exp.tendsto (-S.toReal)
      have h' := h.comp hTend.neg
      simpa [Function.comp_def] using h'
    have hpeq : p.toReal = Real.exp (-S.toReal) := tendsto_nhds_unique h1 hexp
    have hpval : p = ENNReal.ofReal (Real.exp (-S.toReal)) := by
      rw [← ENNReal.ofReal_toReal hp_ne, hpeq]
    rw [hpval, ereal_exp_neg_coe]
    simp [hSinf]

end ExponentialSeries

/-! ### Measurability and the transform at `u = 0` -/

section TransformZero

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- A process almost surely equal to a random walk is a random walk. -/
private lemma isRandomWalk_congr {Y : ℕ → Ω → ℝ} (h : IsRandomWalk X P)
    (hXY : ∀ᵐ ω ∂P, ∀ n, X n ω = Y n ω) : IsRandomWalk Y P := by
  have hs (n : ℕ) : (fun ω ↦ X (n + 1) ω - X n ω) =ᵐ[P] fun ω ↦ Y (n + 1) ω - Y n ω :=
    hXY.mono fun ω hω ↦ by simp only [hω]
  refine ⟨?_, h.iIndepFun_step.congr hs, fun n ↦ Kallenberg.Internal.RandomWalk.identDistrib_congr_ae (h.identDistrib_step n) (hs n) (hs 0)⟩
  filter_upwards [h.zero_ae, hXY] with ω h0 hω
  rw [← hω, h0]

/-- A random walk is almost surely equal to a random walk with measurable variables. -/
private lemma exists_measurable_isRandomWalk (hX : IsRandomWalk X P) :
    ∃ Y : ℕ → Ω → ℝ, (∀ n, Measurable (Y n)) ∧ (∀ᵐ ω ∂P, ∀ n, X n ω = Y n ω) ∧ IsRandomWalk Y P := by
  have hm := fun n ↦ Kallenberg.Internal.RandomWalk.aemeasurable_of_isRandomWalk hX n
  have h : ∀ᵐ ω ∂P, ∀ n, X n ω = (hm n).mk (X n) ω := ae_all_iff.2 fun n ↦ (hm n).ae_eq_mk
  exact ⟨fun n ↦ (hm n).mk (X n), fun n ↦ (hm n).measurable_mk, h, isRandomWalk_congr hX h⟩

/-- For a random walk, the first ladder time is measurable up to null sets. -/
private lemma aemeasurable_ladderTime_one (hX : IsRandomWalk X P) {r : ℝ → ℝ → Prop}
    (hr : MeasurableSet {p : ℝ × ℝ | r p.1 p.2}) :
    AEMeasurable (fun ω => ladderTime r (fun k => X k ω) 1) P := by
  obtain ⟨Y, hYm, hXY, _⟩ := exists_measurable_isRandomWalk hX
  have h1 : AEMeasurable (fun ω => ladderTime r (fun k => Y k ω) 1) P :=
    (measurable_ladderTime_one hr hYm).aemeasurable
  refine h1.congr ?_
  filter_upwards [hXY] with ω hω
  exact Kallenberg.Internal.RandomWalk.ladderTime_congr (fun i j => by simp only [hω i, hω j]) 1

/-- The integral of `1` over a set is the real value of its measure. -/
private lemma setIntegral_one_eq_toReal [IsFiniteMeasure P] {s : Set Ω} :
    ∫ _ in s, (1 : ℝ) ∂P = (P s).toReal := by
  rw [setIntegral_const, Measure.real_def]
  simp

/-- The transform of 12.17 at `u = 0` for the first strict ascending ladder time, in Abel form. -/
private lemma strict_transform_zero (hX : IsRandomWalk X P) (N : ℕ) :
    1 - ∫ ω in {ω | strictAscTime X 1 ω < ⊤}, abelSequence N ^ (strictAscTime X 1 ω).toNat ∂P =
      Real.exp (-∑' n : ℕ, abelSequence N ^ (n + 1) / (n + 1) *
        (P {ω | 0 < X (n + 1) ω}).toReal) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  have h := (integral_strictAscTime_transform hX (s := abelSequence N) (u := 0)
    (abelSequence_abs_lt_one N) le_rfl).2
  have htsum : (∑' n : ℕ, abelSequence N ^ (n + 1) / (n + 1) *
        ∫ ω in {ω | 0 < X (n + 1) ω}, Real.exp (-0 * X (n + 1) ω) ∂P) =
      ∑' n : ℕ, abelSequence N ^ (n + 1) / (n + 1) * (P {ω | 0 < X (n + 1) ω}).toReal := by
    refine tsum_congr fun n => ?_
    congr 1
    simpa using setIntegral_one_eq_toReal (P := P) (s := {ω | 0 < X (n + 1) ω})
  rw [htsum] at h
  simp at h
  rw [h]
  ring

/-- The transform of 12.17 at `u = 0` for the first weak ascending ladder time, in Abel form. -/
private lemma weak_transform_zero (hX : IsRandomWalk X P) (N : ℕ) :
    1 - ∫ ω in {ω | weakAscTime X 1 ω < ⊤}, abelSequence N ^ (weakAscTime X 1 ω).toNat ∂P =
      Real.exp (-∑' n : ℕ, abelSequence N ^ (n + 1) / (n + 1) *
        (P {ω | 0 ≤ X (n + 1) ω}).toReal) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  have h := (integral_weakAscTime_transform hX (s := abelSequence N) (u := 0)
    (abelSequence_abs_lt_one N) le_rfl).2
  have htsum : (∑' n : ℕ, abelSequence N ^ (n + 1) / (n + 1) *
        ∫ ω in {ω | 0 ≤ X (n + 1) ω}, Real.exp (-0 * X (n + 1) ω) ∂P) =
      ∑' n : ℕ, abelSequence N ^ (n + 1) / (n + 1) * (P {ω | 0 ≤ X (n + 1) ω}).toReal := by
    refine tsum_congr fun n => ?_
    congr 1
    simpa using setIntegral_one_eq_toReal (P := P) (s := {ω | 0 ≤ X (n + 1) ω})
  rw [htsum] at h
  simp at h
  rw [h]
  ring

end TransformZero

/-! ### The exponential formulas of 12.18 -/

section ExponentialFormulas

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- [kallenberg2021], Corollary 12.18 (i), exponential form. -/
private lemma strict_eq_top_eq_exp (hX : IsRandomWalk X P) :
    P {ω | strictAscTime X 1 ω = ⊤} =
      EReal.exp (-((∑' n : ℕ, P {ω | 0 < X (n + 1) ω} / (n + 1) : ℝ≥0∞) : EReal)) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  refine ladder_eq_top_eq_exp (aemeasurable_ladderTime_one hX measurableSet_lt')
    (fun n => P {ω | 0 < X (n + 1) ω}) (fun n => measure_ne_top P _)
    (fun n => prob_le_one) (fun N => strict_transform_zero hX N)

/-- [kallenberg2021], Corollary 12.18 (ii), exponential form. -/
private lemma weak_eq_top_eq_exp (hX : IsRandomWalk X P) :
    P {ω | weakAscTime X 1 ω = ⊤} =
      EReal.exp (-((∑' n : ℕ, P {ω | 0 ≤ X (n + 1) ω} / (n + 1) : ℝ≥0∞) : EReal)) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  refine ladder_eq_top_eq_exp (aemeasurable_ladderTime_one hX measurableSet_le')
    (fun n => P {ω | 0 ≤ X (n + 1) ω}) (fun n => measure_ne_top P _)
    (fun n => prob_le_one) (fun N => weak_transform_zero hX N)

end ExponentialFormulas

/-! ### The tail-sum formula for `ℕ∞`-valued variables -/

section TailSum

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- For `t ∈ ℕ∞`, `t` is the sum over `n` of the indicators of `n < t`. -/
private lemma enat_coe_eq_tsum_lt (t : ℕ∞) :
    (t : ℝ≥0∞) = ∑' n : ℕ, if (n : ℕ∞) < t then (1 : ℝ≥0∞) else 0 := by
  induction t using ENat.recTopCoe with
  | top =>
    simp only [ENat.toENNReal_top, ENat.natCast_lt_top, ite_true]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := 1) (by norm_num)).symm
  | coe k =>
    simp only [ENat.toENNReal_coe]
    rw [tsum_eq_sum (s := Finset.range k)]
    · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))]
      · simp
      · intro b hb
        have hlt : (b : ℕ∞) < (k : ℕ∞) := by
          exact_mod_cast Finset.mem_range.1 hb
        simp [hlt]
    · intro b hb
      rw [Finset.mem_range, not_lt] at hb
      have hnot : ¬ ((b : ℕ∞) < (k : ℕ∞)) := by
        rw [ENat.natCast_lt_natCast]
        exact not_lt.2 hb
      simp [hnot]

/-- The tail-sum formula: for a `ℕ∞`-valued variable, the integral in `[0, ∞]` of its value is the
sum of the probabilities that it is at least `n + 1`. -/
private lemma lintegral_enat_coe_eq_tsum_measure {T : Ω → ℕ∞} (hT : AEMeasurable T P) :
    (∫⁻ ω, (T ω : ℝ≥0∞) ∂P) = ∑' n : ℕ, P {ω | (n : ℕ∞) < T ω} := by
  have hnull (n : ℕ) : NullMeasurableSet {ω | (n : ℕ∞) < T ω} P :=
    hT.nullMeasurableSet_preimage (MeasurableSet.of_discrete)
  have hmeas (n : ℕ) :
      AEMeasurable (fun ω => ({ω | (n : ℕ∞) < T ω}.indicator (1 : Ω → ℝ≥0∞)) ω) P :=
    (aemeasurable_const.indicator₀ (hnull n))
  have hkey : ∀ ω : Ω, (T ω : ℝ≥0∞) = ∑' n : ℕ,
      ({ω | (n : ℕ∞) < T ω}.indicator (1 : Ω → ℝ≥0∞)) ω := by
    intro ω
    rw [enat_coe_eq_tsum_lt (T ω)]
    refine tsum_congr fun n => ?_
    by_cases h : (n : ℕ∞) < T ω <;> simp [h]
  calc (∫⁻ ω, (T ω : ℝ≥0∞) ∂P)
      = ∫⁻ ω, ∑' n : ℕ, ({ω | (n : ℕ∞) < T ω}.indicator (1 : Ω → ℝ≥0∞)) ω ∂P :=
        lintegral_congr hkey
    _ = ∑' n : ℕ, ∫⁻ ω, ({ω | (n : ℕ∞) < T ω}.indicator (1 : Ω → ℝ≥0∞)) ω ∂P :=
        lintegral_tsum hmeas
    _ = ∑' n : ℕ, P {ω | (n : ℕ∞) < T ω} :=
        tsum_congr fun n => lintegral_indicator_one₀ (hnull n)

end TailSum

/-! ### The geometric-series identity of Theorem 12.16 at `u = 0` -/

section GeometricIdentity

/-- Pointwise geometric-series identity: for `0 ≤ s < 1` and `t ∈ ℕ∞`,
`1 - (s^{t} if t < ⊤ else 0) = (1 - s) ∑_{n < t} s^n`. -/
private lemma one_sub_indicator_pow_eq_mul_tsum {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) (t : ℕ∞) :
    1 - (if t < ⊤ then s ^ t.toNat else 0) =
      (1 - s) * ∑' n : ℕ, s ^ n * (if (n : ℕ∞) < t then (1 : ℝ) else 0) := by
  by_cases ht : t < ⊤
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_of_lt ht)
    rw [ite_eq_left ht, ← hk, ENat.toNat_natCast]
    have hsum : (∑' n : ℕ, s ^ n * (if (n : ℕ∞) < (k : ℕ∞) then (1 : ℝ) else 0)) =
        ∑ n ∈ Finset.range k, s ^ n := by
      rw [tsum_eq_sum (s := Finset.range k)]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hlt : (n : ℕ∞) < (k : ℕ∞) := by exact_mod_cast Finset.mem_range.1 hn
        simp [hlt]
      · intro n hn
        rw [Finset.mem_range, not_lt] at hn
        have hnot : ¬ ((n : ℕ∞) < (k : ℕ∞)) := by
          rw [ENat.natCast_lt_natCast]
          exact not_lt.2 hn
        simp [hnot]
    rw [hsum, mul_comm]
    exact (geom_sum_mul_neg s k).symm
  · have htop : t = ⊤ := top_le_iff.1 (not_lt.1 ht)
    rw [ite_eq_right ht, htop]
    have hsum : (∑' n : ℕ, s ^ n * (if (n : ℕ∞) < (⊤ : ℕ∞) then (1 : ℝ) else 0)) =
        ∑' n : ℕ, s ^ n := by
      refine tsum_congr fun n => ?_
      simp
    have hne : 1 - s ≠ 0 := ne_of_gt (sub_pos.2 hs1)
    rw [hsum, tsum_geometric_of_lt_one hs0 hs1, mul_inv_cancel₀ hne]
    norm_num

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- For a `ℕ∞`-valued variable `T` and `0 ≤ s < 1`,
`1 - ∫_{T < ⊤} s^T = (1 - s) ∑_n s^n P(T > n)`. -/
private lemma one_sub_integral_pow_eq_mul_tsum [IsProbabilityMeasure P] {T : Ω → ℕ∞}
    (hT : AEMeasurable T P) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    1 - ∫ ω in {ω | T ω < ⊤}, s ^ (T ω).toNat ∂P =
      (1 - s) * ∑' n : ℕ, s ^ n * (P {ω | (n : ℕ∞) < T ω}).toReal := by
  set u : Ω → ℝ := fun ω => if T ω < ⊤ then s ^ (T ω).toNat else 0 with hu
  set f : ℕ → Ω → ℝ := fun n ω => s ^ n * (if (n : ℕ∞) < T ω then (1 : ℝ) else 0) with hf
  have hTnull : NullMeasurableSet {ω | T ω < ⊤} P :=
    hT.nullMeasurableSet_preimage (s := {t : ℕ∞ | t < ⊤}) MeasurableSet.of_discrete
  have hnull (n : ℕ) : NullMeasurableSet {ω | (n : ℕ∞) < T ω} P :=
    hT.nullMeasurableSet_preimage (s := {t : ℕ∞ | (n : ℕ∞) < t}) MeasurableSet.of_discrete
  have hu_meas : AEMeasurable u P := by
    have hg : Measurable (fun t : ℕ∞ => if t < ⊤ then s ^ t.toNat else (0 : ℝ)) :=
      Measurable.of_discrete
    simpa [hu, Function.comp_def] using hg.comp_aemeasurable hT
  have hf_meas (n : ℕ) : AEMeasurable (f n) P := by
    have hind : (f n) = fun ω => s ^ n * ({ω | (n : ℕ∞) < T ω}.indicator (fun _ => (1 : ℝ))) ω := by
      funext ω
      by_cases h : (n : ℕ∞) < T ω <;> simp [hf, h, Set.indicator]
    rw [hind]
    exact aemeasurable_const.mul (aemeasurable_const.indicator₀ (hnull n))
  have hkey : ∀ ω : Ω, 1 - u ω = (1 - s) * ∑' n : ℕ, f n ω := by
    intro ω
    exact one_sub_indicator_pow_eq_mul_tsum hs0 hs1 (T ω)
  have hu_int : ∫ ω, u ω ∂P = ∫ ω in {ω | T ω < ⊤}, s ^ (T ω).toNat ∂P := by
    have hind : u = fun ω => ({ω | T ω < ⊤}.indicator (fun ω => s ^ (T ω).toNat)) ω := by
      funext ω
      simp [hu, Set.indicator]
    rw [hind, integral_indicator₀ hTnull]
  have h1int : Integrable (fun _ : Ω => (1 : ℝ)) P :=
    Integrable.of_bound aestronglyMeasurable_const 1 (ae_of_all _ fun _ => by simp)
  have hu_intble : Integrable u P := by
    refine Integrable.of_bound hu_meas.aestronglyMeasurable 1 ?_
    refine ae_of_all _ fun ω => ?_
    simp only [hu]
    split_ifs with ht
    · have hpow_le : s ^ (T ω).toNat ≤ 1 := by
        rw [← one_pow (T ω).toNat]
        exact pow_le_pow_left₀ hs0 hs1.le _
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs0 _)]
      exact hpow_le
    · simp
  have hf_int (n : ℕ) : ∫ ω, f n ω ∂P = s ^ n * (P {ω | (n : ℕ∞) < T ω}).toReal := by
    have hind : (f n) = fun ω => s ^ n * ({ω | (n : ℕ∞) < T ω}.indicator (fun _ => (1 : ℝ))) ω := by
      funext ω
      by_cases h : (n : ℕ∞) < T ω <;> simp [hf, h, Set.indicator]
    rw [hind, integral_const_mul, integral_indicator₀ (hnull n)]
    congr 1
    exact setIntegral_one_eq_toReal
  have hnorm_le (n : ℕ) : ∫⁻ ω, ‖f n ω‖ₑ ∂P ≤ ENNReal.ofReal (s ^ n) := by
    have hle : ∀ ω, ‖f n ω‖ₑ ≤ ENNReal.ofReal (s ^ n) := by
      intro ω
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [hf]
      have hsn : 0 ≤ s ^ n := pow_nonneg hs0 n
      have hind0 : 0 ≤ (if (n : ℕ∞) < T ω then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have hind1 : (if (n : ℕ∞) < T ω then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hsn hind0)]
      exact mul_le_of_le_one_right hsn hind1
    calc ∫⁻ ω, ‖f n ω‖ₑ ∂P ≤ ∫⁻ ω, ENNReal.ofReal (s ^ n) ∂P := lintegral_mono hle
      _ = ENNReal.ofReal (s ^ n) := by
        rw [lintegral_const, measure_univ, mul_one]
  have hsum_norm : (∑' n : ℕ, ∫⁻ ω, ‖f n ω‖ₑ ∂P) ≠ ∞ := by
    have hle : (∑' n : ℕ, ∫⁻ ω, ‖f n ω‖ₑ ∂P) ≤ ∑' n : ℕ, ENNReal.ofReal (s ^ n) :=
      ENNReal.tsum_le_tsum hnorm_le
    have hgeo : Summable fun n : ℕ => s ^ n := summable_geometric_of_lt_one hs0 hs1
    have hfin : (∑' n : ℕ, ENNReal.ofReal (s ^ n)) = ENNReal.ofReal (∑' n : ℕ, s ^ n) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hs0 n) hgeo).symm
    rw [hfin] at hle
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hinter : ∫ ω, ∑' n : ℕ, f n ω ∂P = ∑' n : ℕ, ∫ ω, f n ω ∂P :=
    integral_tsum (fun n => (hf_meas n).aestronglyMeasurable) hsum_norm
  have hleft : ∫ ω, (1 - u ω) ∂P = 1 - ∫ ω, u ω ∂P := by
    rw [integral_sub h1int hu_intble, integral_const]
    simp
  calc 1 - ∫ ω in {ω | T ω < ⊤}, s ^ (T ω).toNat ∂P
      = 1 - ∫ ω, u ω ∂P := by rw [hu_int]
    _ = ∫ ω, (1 - u ω) ∂P := hleft.symm
    _ = ∫ ω, (1 - s) * (∑' n : ℕ, f n ω) ∂P := by
        rw [show (fun ω => 1 - u ω) = fun ω => (1 - s) * ∑' n : ℕ, f n ω from funext hkey]
    _ = (1 - s) * ∫ ω, ∑' n : ℕ, f n ω ∂P := integral_const_mul (1 - s) _
    _ = (1 - s) * ∑' n : ℕ, ∫ ω, f n ω ∂P := by rw [hinter]
    _ = (1 - s) * ∑' n : ℕ, s ^ n * (P {ω | (n : ℕ∞) < T ω}).toReal := by
        rw [tsum_congr hf_int]

end GeometricIdentity

/-- The Abel limit in `[0, ∞]` for a series `∑_n s_N^n c_n`. -/
private lemma tendsto_ofReal_tsum_pow_mul (c : ℕ → ℝ≥0∞) (hc : ∀ n, c n ≠ ∞) (hc1 : ∀ n, c n ≤ 1) :
    Tendsto (fun N : ℕ => ENNReal.ofReal
        (∑' n : ℕ, abelSequence N ^ n * (c n).toReal)) atTop (𝓝 (∑' n : ℕ, c n)) := by
  set r : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal (abelSequence N) with hr
  set b : ℕ → ℕ → ℝ≥0∞ := fun N n => r N ^ n * c n with hb
  have hterm (N n : ℕ) :
      ENNReal.ofReal (abelSequence N ^ n * (c n).toReal) = b N n := by
    rw [ENNReal.ofReal_mul (pow_nonneg (abelSequence_nonneg N) n),
      ENNReal.ofReal_pow (abelSequence_nonneg N), ENNReal.ofReal_toReal (hc n)]
  have hsumm (N : ℕ) :
      Summable fun n : ℕ => abelSequence N ^ n * (c n).toReal := by
    have hgeo : Summable fun n : ℕ => abelSequence N ^ n :=
      summable_geometric_of_lt_one (abelSequence_nonneg N) (abelSequence_lt_one N)
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hgeo
    · have h1 := abelSequence_nonneg N
      have h2 : 0 ≤ (c n).toReal := ENNReal.toReal_nonneg
      positivity
    · have hcr : (c n).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono (a := c n) (b := 1) (by simp) (hc1 n)
      have hpow : 0 ≤ abelSequence N ^ n := pow_nonneg (abelSequence_nonneg N) _
      calc abelSequence N ^ n * (c n).toReal ≤ abelSequence N ^ n * 1 := by gcongr
        _ = abelSequence N ^ n := by ring
  have hofN (N : ℕ) :
      ENNReal.ofReal (∑' n : ℕ, abelSequence N ^ n * (c n).toReal) = ∑' n : ℕ, b N n := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => ?_) (hsumm N)]
    · exact tsum_congr (hterm N)
    · have h1 := abelSequence_nonneg N
      have h2 : 0 ≤ (c n).toReal := ENNReal.toReal_nonneg
      positivity
  have hb_mono : Monotone b := by
    intro N M hNM n
    simp only [hb]
    gcongr
    · exact ENNReal.ofReal_le_ofReal (abelSequence_mono hNM)
  have hr_mono : Monotone r := fun N M hNM =>
    ENNReal.ofReal_le_ofReal (abelSequence_mono hNM)
  have hr_tend : Tendsto r atTop (𝓝 1) := by
    have h := (ENNReal.continuous_ofReal.tendsto 1).comp abelSequence_tendsto
    simpa [hr, Function.comp_def] using h
  have hb_iSup (n : ℕ) : ⨆ N, b N n = c n := by
    have hpow_mono : Monotone fun N => r N ^ n := fun N M hNM =>
      pow_le_pow_left₀ zero_le (hr_mono hNM) _
    have hpow_tend : Tendsto (fun N => r N ^ n) atTop (𝓝 1) := by
      have h := (ENNReal.continuous_pow n).tendsto (1 : ℝ≥0∞)
      have h' := h.comp hr_tend
      simpa [Function.comp_def] using h'
    have hpow_iSup : ⨆ N, r N ^ n = 1 :=
      iSup_eq_of_tendsto hpow_mono hpow_tend
    have h1 : (⨆ N, b N n) = (⨆ N, r N ^ n) * c n := by
      simp only [hb]
      exact (ENNReal.iSup_mul (fun N => r N ^ n) (c n)).symm
    rw [h1, hpow_iSup, one_mul]
  have hMCT : ∫⁻ n, ⨆ N, b N n ∂(Measure.count : Measure ℕ) =
      ⨆ N, ∫⁻ n, b N n ∂(Measure.count : Measure ℕ) := by
    refine lintegral_iSup' (fun N => Measurable.of_discrete.aemeasurable) ?_
    exact ae_of_all _ fun n => fun N M hNM => hb_mono hNM n
  simp only [lintegral_count' (Measurable.of_discrete)] at hMCT
  have hS_eq : (∑' n : ℕ, c n) = ⨆ N, ∑' n : ℕ, b N n := by
    conv_lhs => rw [← tsum_congr hb_iSup]
    exact hMCT
  have hmono_tsum : Monotone fun N => ∑' n : ℕ, b N n := by
    intro N M hNM
    exact ENNReal.tsum_le_tsum fun n => hb_mono hNM n
  have ht := tendsto_atTop_ciSup hmono_tsum (OrderTop.bddAbove _)
  have hfun : (fun N : ℕ => ENNReal.ofReal
      (∑' n : ℕ, abelSequence N ^ n * (c n).toReal)) = fun N => ∑' n : ℕ, b N n :=
    funext hofN
  rw [hfun, hS_eq]
  exact ht

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- The decomposition of `1 - ∫_{T < ⊤} s^T` into the atom at `⊤` and an integral of `1 - s^T`. -/
private lemma one_sub_integral_eq_prob_add_integral [IsProbabilityMeasure P] {T : Ω → ℕ∞}
    (hT : AEMeasurable T P) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    1 - ∫ ω in {ω | T ω < ⊤}, s ^ (T ω).toNat ∂P =
      (P {ω | T ω = ⊤}).toReal +
        ∫ ω in {ω | T ω < ⊤}, (1 - s ^ (T ω).toNat) ∂P := by
  set A : Set Ω := {ω | T ω < ⊤} with hA
  set B : Set Ω := {ω | T ω = ⊤} with hB
  have hAeq : A = Bᶜ := by
    ext ω
    simp [A, B, lt_top_iff_ne_top]
  have hBnull : NullMeasurableSet B P := by
    have h : NullMeasurableSet (T ⁻¹' {⊤}) P := hT.nullMeasurableSet_preimage (MeasurableSet.of_discrete)
    have hBeq : B = T ⁻¹' {⊤} := by ext ω; simp [B]
    rw [hBeq]
    exact h
  have hAnull : NullMeasurableSet A P := by
    rw [hAeq]; exact hBnull.compl
  have hBne : P B ≠ ∞ := measure_ne_top P B
  have hBle : P B ≤ 1 := by simpa using prob_le_one (μ := P) (s := B)
  have hAreal : (P A).toReal = 1 - (P B).toReal := by
    have h1 : P A = 1 - P B := by
      rw [hAeq, measure_compl₀ hBnull hBne, measure_univ]
    rw [h1]
    have := ENNReal.toReal_sub_of_le (a := 1) (b := P B) hBle (by simp)
    simpa using this
  have hconst_int : Integrable (fun _ : Ω => (1 : ℝ)) (P.restrict A) :=
    Integrable.of_bound aestronglyMeasurable_const 1 (ae_of_all _ fun _ => by simp)
  have hf_meas : AEMeasurable (fun ω => s ^ (T ω).toNat) P :=
    (Measurable.of_discrete (f := fun t : ℕ∞ => s ^ t.toNat)).comp_aemeasurable hT
  have hsle : s ≤ 1 := hs1.le
  have hf_int : Integrable (fun ω => s ^ (T ω).toNat) (P.restrict A) := by
    refine Integrable.of_bound (hf_meas.mono_measure Measure.restrict_le_self).aestronglyMeasurable 1 ?_
    refine ae_of_all _ fun ω => ?_
    have h2 : s ^ (T ω).toNat ≤ 1 := by
      rw [← one_pow (T ω).toNat]
      exact pow_le_pow_left₀ hs0 hsle _
    have h3 : 0 ≤ s ^ (T ω).toNat := pow_nonneg hs0 _
    rw [Real.norm_eq_abs, abs_of_nonneg h3]
    exact h2
  have hsub : ∫ ω in A, (1 - s ^ (T ω).toNat) ∂P =
      (P A).toReal - ∫ ω in A, s ^ (T ω).toNat ∂P := by
    rw [integral_sub hconst_int hf_int, setIntegral_const, Measure.real_def]
    simp
  rw [hsub, hAreal]
  ring

/-! ### The reciprocal mean formulas of 12.18 -/

section ReciprocalMean

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- If the ladder transforms satisfy the Wiener–Hopf factorization at `u = 0`, then
`P(T₁ = ⊤) = (∫⁻ T₂)⁻¹`. -/
private lemma reciprocal_mean_of_transform [IsProbabilityMeasure P] {T₁ T₂ : Ω → ℕ∞}
    (hT₁ : AEMeasurable T₁ P) (hT₂ : AEMeasurable T₂ P)
    (htrans : ∀ s : ℝ, 0 ≤ s → s < 1 →
      1 - s = (1 - ∫ ω in {ω | T₁ ω < ⊤}, s ^ (T₁ ω).toNat ∂P) *
              (1 - ∫ ω in {ω | T₂ ω < ⊤}, s ^ (T₂ ω).toNat ∂P)) :
    P {ω | T₁ ω = ⊤} = (∫⁻ ω, (T₂ ω : ℝ≥0∞) ∂P)⁻¹ := by
  set p : ℝ≥0∞ := P {ω | T₁ ω = ⊤} with hp
  set M : ℝ≥0∞ := ∑' n : ℕ, P {ω | (n : ℕ∞) < T₂ ω} with hMdef
  have hM : M = ∫⁻ ω, (T₂ ω : ℝ≥0∞) ∂P :=
    (lintegral_enat_coe_eq_tsum_measure hT₂).symm
  set A : ℕ → ℝ := fun N => 1 - ∫ ω in {ω | T₁ ω < ⊤}, abelSequence N ^ (T₁ ω).toNat ∂P with hAdef
  set C : ℕ → ℝ := fun N => ∑' n : ℕ, abelSequence N ^ n * (P {ω | (n : ℕ∞) < T₂ ω}).toReal with hCdef
  have hAC : ∀ N, A N * C N = 1 := by
    intro N
    have hs0 := abelSequence_nonneg N
    have hs1 := abelSequence_lt_one N
    have htransN := htrans (abelSequence N) hs0 hs1
    have hB := one_sub_integral_pow_eq_mul_tsum hT₂ hs0 hs1
    have hne : 1 - abelSequence N ≠ 0 := ne_of_gt (sub_pos.2 hs1)
    apply mul_left_cancel₀ hne
    calc (1 - abelSequence N) * (A N * C N)
        = A N * ((1 - abelSequence N) * C N) := by ring
      _ = A N * (1 - ∫ ω in {ω | T₂ ω < ⊤}, abelSequence N ^ (T₂ ω).toNat ∂P) := by
          rw [hB]
      _ = 1 - abelSequence N := htransN.symm
      _ = (1 - abelSequence N) * 1 := by ring
  have hA_tend : Tendsto A atTop (𝓝 p.toReal) := tendsto_one_sub_integral_pow hT₁
  have hC_tend : Tendsto (fun N => ENNReal.ofReal (C N)) atTop (𝓝 M) :=
    tendsto_ofReal_tsum_pow_mul (fun n => P {ω | (n : ℕ∞) < T₂ ω})
      (fun n => measure_ne_top P _) (fun n => prob_le_one)
  have hA_ge : ∀ N, p.toReal ≤ A N := by
    intro N
    have hdec := one_sub_integral_eq_prob_add_integral hT₁ (abelSequence_nonneg N)
      (abelSequence_lt_one N)
    have hnn : 0 ≤ ∫ ω in {ω | T₁ ω < ⊤}, (1 - abelSequence N ^ (T₁ ω).toNat) ∂P := by
      refine integral_nonneg fun ω => ?_
      simp only [Pi.zero_apply]
      have hpow : abelSequence N ^ (T₁ ω).toNat ≤ 1 := by
        rw [← one_pow (T₁ ω).toNat]
        exact pow_le_pow_left₀ (abelSequence_nonneg N) (abelSequence_lt_one N).le _
      linarith
    have hdec' : 1 - ∫ ω in {ω | T₁ ω < ⊤}, abelSequence N ^ (T₁ ω).toNat ∂P =
        p.toReal + ∫ ω in {ω | T₁ ω < ⊤}, (1 - abelSequence N ^ (T₁ ω).toNat) ∂P := by
      simpa [hp, hAdef] using hdec
    linarith
  have hp_ne : p ≠ ∞ := measure_ne_top P _
  have hC_eq_inv : ∀ N, C N = (A N)⁻¹ := by
    intro N
    exact eq_inv_of_mul_eq_one_right (hAC N)
  by_cases hp0 : p = 0
  · have hA0 : Tendsto A atTop (𝓝 0) := by simpa [hp0] using hA_tend
    have hApos : ∀ N, 0 < A N := by
      intro N
      have h1 := hAC N
      have hne : A N ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h1; exact one_ne_zero h1.symm
      have h2 : 0 ≤ A N := le_trans (by simp [hp0]) (hA_ge N)
      exact lt_of_le_of_ne h2 (Ne.symm hne)
    have hC_atTop : Tendsto C atTop atTop := by
      have hwithin : Tendsto A atTop (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within A hA0
          (Eventually.of_forall fun N => hApos N)
      have hinv : Tendsto (fun N => (A N)⁻¹) atTop atTop :=
        hwithin.inv_tendsto_nhdsGT_zero
      exact hinv.congr' (Eventually.of_forall fun N => (hC_eq_inv N).symm)
    have hC_inf : Tendsto (fun N => ENNReal.ofReal (C N)) atTop (𝓝 ∞) := by
      refine ENNReal.tendsto_nhds_top fun n => ?_
      filter_upwards [tendsto_atTop.1 hC_atTop ((n : ℝ) + 1)] with N hN
      have hlt : (n : ℝ) < C N := by linarith
      have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnn).2 hlt
      simpa using this
    have hMinf : M = ∞ := tendsto_nhds_unique hC_tend hC_inf
    rw [← hM, hMinf, hp0]
    simp
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_ne
    have hC_le : ∀ N, C N ≤ (p.toReal)⁻¹ := by
      intro N
      rw [hC_eq_inv N]
      exact inv_anti₀ hp_pos (hA_ge N)
    have hM_le : M ≤ ENNReal.ofReal ((p.toReal)⁻¹) :=
      le_of_tendsto hC_tend (Eventually.of_forall fun N => ENNReal.ofReal_le_ofReal (hC_le N))
    have hM_ne : M ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM_le
    have hC_tend_real : Tendsto C atTop (𝓝 M.toReal) := by
      have h := (ENNReal.tendsto_toReal hM_ne).comp hC_tend
      have hfun : (ENNReal.toReal ∘ fun N => ENNReal.ofReal (C N)) = C := by
        funext N
        exact ENNReal.toReal_ofReal (tsum_nonneg fun n => by
          have h1 := abelSequence_nonneg N
          have h2 : 0 ≤ (P {ω | (n : ℕ∞) < T₂ ω}).toReal := ENNReal.toReal_nonneg
          positivity)
      rwa [hfun] at h
    have hprod : Tendsto (fun N => A N * C N) atTop (𝓝 (p.toReal * M.toReal)) :=
      hA_tend.mul hC_tend_real
    have hone : Tendsto (fun N => A N * C N) atTop (𝓝 1) := by
      simp only [hAC]
      exact tendsto_const_nhds
    have hmul : p.toReal * M.toReal = 1 := tendsto_nhds_unique hprod hone
    have hMinv : M.toReal = (p.toReal)⁻¹ := eq_inv_of_mul_eq_one_right hmul
    have hMval : M = ENNReal.ofReal ((p.toReal)⁻¹) := by
      rw [← ENNReal.ofReal_toReal hM_ne, hMinv]
    calc p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hp_ne).symm
      _ = (ENNReal.ofReal ((p.toReal)⁻¹))⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos hp_pos, inv_inv]
      _ = (∫⁻ ω, (T₂ ω : ℝ≥0∞) ∂P)⁻¹ := by rw [← hM, ← hMval]

end ReciprocalMean

section ReciprocalFormulas

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- [kallenberg2021], Corollary 12.18 (i), reciprocal mean form. -/
private lemma strict_eq_top_eq_inv_mean (hX : IsRandomWalk X P) :
    P {ω | strictAscTime X 1 ω = ⊤} =
      (∫⁻ ω, (weakDescTime X 1 ω : ℝ≥0∞) ∂P)⁻¹ := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  refine reciprocal_mean_of_transform
    (aemeasurable_ladderTime_one hX measurableSet_lt')
    (aemeasurable_ladderTime_one hX
      (show MeasurableSet {p : ℝ × ℝ | p.1 ≥ p.2} from measurableSet_le measurable_snd measurable_fst))
    ?_
  intro s hs0 hs1
  exact one_sub_eq_strictAscTime_mul_weakDescTime_transform hX (by
    rw [abs_of_nonneg hs0]; exact hs1)

/-- [kallenberg2021], Corollary 12.18 (ii), reciprocal mean form. -/
private lemma weak_eq_top_eq_inv_mean (hX : IsRandomWalk X P) :
    P {ω | weakAscTime X 1 ω = ⊤} =
      (∫⁻ ω, (strictDescTime X 1 ω : ℝ≥0∞) ∂P)⁻¹ := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  refine reciprocal_mean_of_transform
    (aemeasurable_ladderTime_one hX measurableSet_le')
    (aemeasurable_ladderTime_one hX
      (show MeasurableSet {p : ℝ × ℝ | p.1 > p.2} from measurableSet_lt measurable_snd measurable_fst))
    ?_
  intro s hs0 hs1
  exact one_sub_eq_weakAscTime_mul_strictDescTime_transform hX (by
    rw [abs_of_nonneg hs0]; exact hs1)

end ReciprocalFormulas

/-! ### Infinitely many ladder times when the first is almost surely finite -/

section LadderRecurrence

/-- If all ladder times are finite, then `x 0` is in relation with terms of arbitrarily large index.
-/
private lemma exists_rel_of_forall_ladderTime_lt_top {S : Type*} {r : S → S → Prop}
    (htrans : ∀ a b c, r a b → r b c → r a c) (hneg : ∀ a b c, ¬ r a b → r a c → r b c) {x : ℕ → S}
    (h : ∀ n, ladderTime r x n < ⊤) (N : ℕ) : ∃ k ≥ N, r (x 0) (x k) := by
  choose f hf using fun n ↦ ENat.ne_top_iff_exists.1 (h n).ne
  have hmono : StrictMono f := fun l n hln ↦ by
    obtain ⟨j, hj, hjk⟩ := Kallenberg.Internal.RandomWalk.exists_ladderTime_eq_lt_of_lt r x hln (hf n).symm
    rwa [Nat.cast_injective (R := ℕ∞) ((hf l).trans hj)]
  have hN : N + 1 ≤ f (N + 1) := hmono.le_apply
  exact ⟨f (N + 1), by omega, (Kallenberg.Internal.RandomWalk.exists_ladderTime_eq_coe_iff_forall htrans hneg x _).1
    ⟨N + 1, (hf _).symm⟩ 0 (by omega)⟩

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- The renewal property of ladder times: the probability that the `n`-th ladder time is finite is
the `n`-th power of the probability that the first ladder time is finite. -/
private lemma prob_ladderTime_lt_top_eq_pow [IsProbabilityMeasure P] {𝓕 : Filtration ℕ m}
    (hX : IsRandomWalkFor X 𝓕 P) {r : ℝ → ℝ → Prop}
    (hr : MeasurableSet {p : ℝ × ℝ | r p.1 p.2})
    (hr_add : ∀ a b c, r (a + c) (b + c) ↔ r a b) (n : ℕ) :
    P {ω | ladderTime r (fun k => X k ω) n < ⊤} =
      P {ω | ladderTime r (fun k => X k ω) 1 < ⊤} ^ n := by
  have hT (n : ℕ) : IsStoppingTime 𝓕 (fun ω => ladderTime r (fun k => X k ω) n) :=
    Kallenberg.Internal.RandomWalk.isStoppingTime_ladderTime hX.adapted hr n
  induction n with
  | zero =>
    have h0 : {ω | ladderTime r (fun k => X k ω) 0 < ⊤} = Set.univ := by
      ext ω
      simp [ladderTime]
    rw [h0, measure_univ, pow_zero]
  | succ n ih =>
    have h := Kallenberg.Internal.RandomWalk.measure_inter_ladder_step_mem hX (r := r) hr hr_add n
      (T := fun n ω => ladderTime r (fun k => X k ω) n) (fun _ _ => rfl) (hT n)
      (G := Set.univ) MeasurableSet.univ (A := Set.univ) MeasurableSet.univ
    simp only [Set.univ_inter, Set.mem_univ, and_true] at h
    rw [pow_succ, ← ih]
    exact h

/-- If the first ladder time is almost surely finite, then almost surely there are ladder times of
arbitrarily large index. -/
private lemma ae_exists_rel_of_prob_ladderTime_eq_top_zero (hX : IsRandomWalk X P)
    {r : ℝ → ℝ → Prop}
    (hr : MeasurableSet {p : ℝ × ℝ | r p.1 p.2})
    (hr_add : ∀ a b c, r (a + c) (b + c) ↔ r a b)
    (htrans : ∀ a b c, r a b → r b c → r a c)
    (hneg : ∀ a b c, ¬ r a b → r a c → r b c)
    (hprob : P {ω | ladderTime r (fun k => X k ω) 1 = ⊤} = 0) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ k ≥ N, r (X 0 ω) (X k ω) := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  obtain ⟨Y, hYm, hXY, hY⟩ := exists_measurable_isRandomWalk hX
  have hYfor : IsRandomWalkFor Y (Filtration.induced Y hYm) P :=
    Kallenberg.Internal.RandomWalk.isRandomWalkFor_induced hYm hY
  have hTmeas (n : ℕ) : IsStoppingTime (Filtration.induced Y hYm)
      (fun ω => ladderTime r (fun k => Y k ω) n) :=
    Kallenberg.Internal.RandomWalk.isStoppingTime_ladderTime hYfor.adapted hr n
  have hlt_meas : MeasurableSet {ω | ladderTime r (fun k => Y k ω) 1 < ⊤} := by
    have e : {ω | ladderTime r (fun k => Y k ω) 1 < ⊤} =
        ⋃ k : ℕ, {ω | ladderTime r (fun k => Y k ω) 1 = (k : ℕ∞)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun h ↦ (ENat.ne_top_iff_exists.1 h.ne).imp fun _ h ↦ h.symm,
        fun ⟨k, hk⟩ ↦ hk ▸ ENat.natCast_lt_top k⟩
    rw [e]
    exact MeasurableSet.iUnion fun k => ((Filtration.induced Y hYm).le k) _ ((hTmeas 1).measurableSet_eq_of_countable k)
  have htop_eq : P {ω | ladderTime r (fun k => Y k ω) 1 = ⊤} = 0 := by
    have heq_top : {ω | ladderTime r (fun k => Y k ω) 1 = ⊤} =ᵐ[P]
        {ω | ladderTime r (fun k => X k ω) 1 = ⊤} := by
      filter_upwards [hXY] with ω hω
      have hT : ladderTime r (fun k => Y k ω) 1 = ladderTime r (fun k => X k ω) 1 :=
        Kallenberg.Internal.RandomWalk.ladderTime_congr (fun i j => by simp only [hω i, hω j]) 1
      rw [hT]
    rw [measure_congr heq_top]
    exact hprob
  have htop_meas : MeasurableSet {ω | ladderTime r (fun k => Y k ω) 1 = ⊤} := by
    have h : {ω | ladderTime r (fun k => Y k ω) 1 = ⊤} =
        {ω | ladderTime r (fun k => Y k ω) 1 < ⊤}ᶜ := by
      ext ω
      simp [lt_top_iff_ne_top]
    rw [h]
    exact hlt_meas.compl
  have hY1 : P {ω | ladderTime r (fun k => Y k ω) 1 < ⊤} = 1 := by
    have hcompl : {ω | ladderTime r (fun k => Y k ω) 1 < ⊤} =
        {ω | ladderTime r (fun k => Y k ω) 1 = ⊤}ᶜ := by
      ext ω
      simp [lt_top_iff_ne_top]
    rw [hcompl, measure_compl₀ htop_meas.nullMeasurableSet (measure_ne_top P _),
      measure_univ, htop_eq, tsub_zero]
  have hall (n : ℕ) : P {ω | ladderTime r (fun k => Y k ω) n < ⊤} = 1 := by
    rw [prob_ladderTime_lt_top_eq_pow hYfor hr hr_add n, hY1, one_pow]
  have hae_meas (n : ℕ) : MeasurableSet {ω | ladderTime r (fun k => Y k ω) n < ⊤} := by
    have e : {ω | ladderTime r (fun k => Y k ω) n < ⊤} =
        ⋃ k : ℕ, {ω | ladderTime r (fun k => Y k ω) n = (k : ℕ∞)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun h ↦ (ENat.ne_top_iff_exists.1 h.ne).imp fun _ h ↦ h.symm,
        fun ⟨k, hk⟩ ↦ hk ▸ ENat.natCast_lt_top k⟩
    rw [e]
    exact MeasurableSet.iUnion fun k => ((Filtration.induced Y hYm).le k) _ ((hTmeas n).measurableSet_eq_of_countable k)
  have hae : ∀ᵐ ω ∂P, ∀ n, ladderTime r (fun k => Y k ω) n < ⊤ :=
    ae_all_iff.2 fun n => (mem_ae_iff_prob_eq_one (hae_meas n)).2 (hall n)
  have hae' : ∀ᵐ ω ∂P, ∀ N : ℕ, ∃ k ≥ N, r (Y 0 ω) (Y k ω) := by
    filter_upwards [hae] with ω hω
    intro N
    exact exists_rel_of_forall_ladderTime_lt_top htrans hneg (fun n => hω n) N
  filter_upwards [hae', hXY] with ω h1 h2
  intro N
  obtain ⟨k, hk, hrk⟩ := h1 N
  refine ⟨k, hk, ?_⟩
  rw [h2 0, h2 k]
  exact hrk

end LadderRecurrence

/-! ### Targets of Corollary 12.18 -/

section Targets

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- [kallenberg2021], before Corollary 12.18: `τ₁ = ⊤` means that the walk stays nonpositive, and
`σ₁ = ⊤` that it stays negative from time `1` on, up to null sets. -/
theorem measure_ascTime_eq_top (hX : IsRandomWalk X P) :
    P {ω | strictAscTime X 1 ω = ⊤} = P {ω | ∀ n, 0 < n → X n ω ≤ 0} ∧
      P {ω | weakAscTime X 1 ω = ⊤} = P {ω | ∀ n, 0 < n → X n ω < 0} := by
  constructor
  · refine measure_congr ?_
    filter_upwards [hX.zero_ae] with ω hω
    rw [strictAscTime, ladderTime_one_eq_top_iff]
    apply propext
    constructor
    · intro h n hn
      simpa [hω] using h n hn
    · intro h n hn
      rw [hω]
      exact not_lt.2 (h n hn)
  · refine measure_congr ?_
    filter_upwards [hX.zero_ae] with ω hω
    rw [weakAscTime, ladderTime_one_eq_top_iff]
    apply propext
    constructor
    · intro h n hn
      have := h n hn
      rw [hω] at this
      exact not_le.1 this
    · intro h n hn
      rw [hω]
      exact not_le.2 (h n hn)

/-- [kallenberg2021], Corollary 12.18 (i): for a real random walk,
`P(τ₁ = ∞) = 1 / E σ₁⁻ = exp(-∑_{n ≥ 1} P(X_n > 0) / n)`. The mean and the series are in `[0, ∞]`,
with `1 / ∞ = 0` and `exp(-∞) = 0`; `EReal.exp` is the exponential from `[-∞, ∞]` to `[0, ∞]`. The
term of index `n` is the term `n + 1` of the series. -/
theorem measure_strictAscTime_eq_top (hX : IsRandomWalk X P) :
    P {ω | strictAscTime X 1 ω = ⊤} = (∫⁻ ω, (weakDescTime X 1 ω : ℝ≥0∞) ∂P)⁻¹ ∧
      P {ω | strictAscTime X 1 ω = ⊤} =
        EReal.exp (-((∑' n : ℕ, P {ω | 0 < X (n + 1) ω} / (n + 1) : ℝ≥0∞) : EReal)) :=
  ⟨strict_eq_top_eq_inv_mean hX, strict_eq_top_eq_exp hX⟩

/-- [kallenberg2021], Corollary 12.18 (ii): for a real random walk,
`P(σ₁ = ∞) = 1 / E τ₁⁻ = exp(-∑_{n ≥ 1} P(X_n ≥ 0) / n)`, with the conventions of
`measure_strictAscTime_eq_top`. -/
theorem measure_weakAscTime_eq_top (hX : IsRandomWalk X P) :
    P {ω | weakAscTime X 1 ω = ⊤} = (∫⁻ ω, (strictDescTime X 1 ω : ℝ≥0∞) ∂P)⁻¹ ∧
      P {ω | weakAscTime X 1 ω = ⊤} =
        EReal.exp (-((∑' n : ℕ, P {ω | 0 ≤ X (n + 1) ω} / (n + 1) : ℝ≥0∞) : EReal)) :=
  ⟨weak_eq_top_eq_inv_mean hX, weak_eq_top_eq_exp hX⟩

/-- A walk whose first step is almost surely `0` is almost surely `0` at all times. -/
private lemma ae_eq_zero_of_step_eq_zero (hX : IsRandomWalk X P) (h0 : X 1 =ᵐ[P] 0) :
    ∀ n : ℕ, X n =ᵐ[P] 0 := by
  intro n
  induction n with
  | zero =>
    filter_upwards [hX.zero_ae] with ω hω
    simpa using hω
  | succ n ih =>
    have hstep : (fun ω => X (n + 1) ω - X n ω) =ᵐ[P] 0 :=
      (Kallenberg.Internal.RandomWalk.identDistrib_step_one hX n).symm.ae_snd
        (measurableSet_singleton 0) h0
    filter_upwards [ih, hstep] with ω h1 h2
    simp only [Pi.zero_apply] at h1 h2 ⊢
    linarith

/-- The case excluded in `ae_tendsto_atBot_iff_tsum_pos_lt_top`: for a walk whose steps are almost
surely `0`, the first series of Corollary 12.18 is `0` and the second is `∞`, and almost surely
`X_n` does not tend to `-∞`. -/
theorem tsum_and_not_tendsto_of_ae_eq_zero (hX : IsRandomWalk X P) (h0 : X 1 =ᵐ[P] 0) :
    ∑' n : ℕ, P {ω | 0 < X (n + 1) ω} / (n + 1) = 0 ∧
      ∑' n : ℕ, P {ω | 0 ≤ X (n + 1) ω} / (n + 1) = ∞ ∧
      ∀ᵐ ω ∂P, ¬ Tendsto (fun n ↦ X n ω) atTop atBot := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  have hXn := ae_eq_zero_of_step_eq_zero hX h0
  have hpos_zero (n : ℕ) : P {ω | 0 < X (n + 1) ω} = 0 := by
    have h := hXn (n + 1)
    have hc : {ω | 0 < X (n + 1) ω} =ᵐ[P] {ω | 0 < (0 : ℝ)} := by
      filter_upwards [h] with ω hω
      simp [hω]
    rw [measure_congr hc]
    simp
  have hnonneg_one (n : ℕ) : P {ω | 0 ≤ X (n + 1) ω} = 1 := by
    have h := hXn (n + 1)
    have hc : {ω | 0 ≤ X (n + 1) ω} =ᵐ[P] {ω | 0 ≤ (0 : ℝ)} := by
      filter_upwards [h] with ω hω
      simp [hω]
    rw [measure_congr hc]
    simp
  refine ⟨?_, ?_, ?_⟩
  · apply ENNReal.tsum_eq_zero.2
    intro n
    rw [hpos_zero n]
    simp
  · have hsum : (∑' n : ℕ, P {ω | 0 ≤ X (n + 1) ω} / (n + 1)) =
        ∑' n : ℕ, (1 : ℝ≥0∞) / (n + 1) := by
      refine tsum_congr fun n => ?_
      rw [hnonneg_one n]
    rw [hsum]
    by_contra hne
    have hsumm : Summable fun n : ℕ => ((1 : ℝ≥0∞) / ((n : ℕ) + 1)).toReal :=
      ENNReal.summable_toReal hne
    have hval : ∀ n : ℕ, ((1 : ℝ≥0∞) / ((n : ℕ) + 1)).toReal = 1 / ((n + 1 : ℕ) : ℝ) := by
      intro n
      rw [ENNReal.toReal_div, ENNReal.toReal_one]
      have hcast : ((n : ℝ≥0∞) + 1) = ((n + 1 : ℕ) : ℝ≥0∞) := by push_cast; ring
      rw [hcast, ENNReal.toReal_natCast]
    have hsumm2 : Summable fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) :=
      hsumm.congr hval
    have hsumm3 : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
      refine (summable_nat_add_iff (f := fun n : ℕ => (1 : ℝ) / (n : ℝ)) 1).1 ?_
      simpa [Nat.cast_add, Nat.cast_one] using hsumm2
    exact Real.not_summable_one_div_natCast hsumm3
  · filter_upwards [ae_all_iff.2 hXn] with ω hω ht
    simp only [Pi.zero_apply] at hω
    have hev : ∀ᶠ n in atTop, X n ω < -1 := ht.eventually_lt_atBot (-1)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    have h1 := hN N le_rfl
    rw [hω N] at h1
    linarith

end Targets

section DivergenceCriteria

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℕ → Ω → ℝ}

/-- An event of positive measure and an almost sure property have a common point. -/
private lemma exists_of_measure_pos_and_ae {E : Set Ω} {Q : Ω → Prop}
    (hE : 0 < P E) (hQ : ∀ᵐ ω ∂P, Q ω) : ∃ ω, ω ∈ E ∧ Q ω := by
  have hcongr : P (E ∩ {ω | Q ω}) = P E := by
    refine measure_congr ?_
    filter_upwards [hQ] with ω hω
    simp [hω]
  have hpos : 0 < P (E ∩ {ω | Q ω}) := by rw [hcongr]; exact hE
  by_contra h
  have hempty : E ∩ {ω | Q ω} ⊆ ∅ := fun ω hω => (h ⟨ω, hω⟩).elim
  have hzero : P (E ∩ {ω | Q ω}) = 0 := measure_mono_null hempty measure_empty
  rw [hzero] at hpos
  exact lt_irrefl _ hpos

/-- A walk that stays nonpositive on an event of positive probability does not tend to `+∞` almost
surely. -/
private lemma not_tendsto_atTop_of_pos_measure_stay_le {E : Set Ω}
    (hE : ∀ ω ∈ E, ∀ n, 0 < n → X n ω ≤ 0) (hEpos : 0 < P E) :
    ¬ (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atTop) := by
  intro hlim
  obtain ⟨ω, hωE, hωlim⟩ := exists_of_measure_pos_and_ae hEpos hlim
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hωlim.eventually_gt_atTop 1)
  have hle := hE ω hωE (max N 1) (by omega)
  have hgt := hN (max N 1) (le_max_left _ _)
  linarith

/-- A walk that stays nonpositive on an event of positive probability has upper limit at most `0`
there, so it does not have upper limit `+∞` almost surely. -/
private lemma not_limsup_eq_top_of_pos_measure_stay_le {E : Set Ω}
    (hE : ∀ ω ∈ E, ∀ n, 0 < n → X n ω ≤ 0) (hEpos : 0 < P E) :
    ¬ (∀ᵐ ω ∂P, limsup (fun n ↦ (X n ω : EReal)) atTop = ⊤) := by
  intro hlim
  obtain ⟨ω, hωE, hωlim⟩ := exists_of_measure_pos_and_ae hEpos hlim
  have hev : ∀ᶠ k : ℕ in atTop, (X k ω : EReal) ≤ 0 := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    have := hE ω hωE k (by omega)
    exact_mod_cast this
  have hle : limsup (fun n ↦ (X n ω : EReal)) atTop ≤ 0 := limsup_le_of_le (by isBoundedDefault) hev
  rw [hωlim] at hle
  exact absurd hle (not_le_of_gt (EReal.coe_lt_top (0 : ℝ)))

/-- From the exponential formula: the strict series is finite iff the strict ascending ladder time
is infinite with positive probability. -/
private lemma strict_tsum_lt_top_iff (hX : IsRandomWalk X P) :
    (∑' n : ℕ, P {ω | 0 < X (n + 1) ω} / (n + 1)) < ∞ ↔
      0 < P {ω | strictAscTime X 1 ω = ⊤} := by
  rw [strict_eq_top_eq_exp hX]
  set S : ℝ≥0∞ := ∑' n : ℕ, P {ω | 0 < X (n + 1) ω} / (n + 1) with hS
  constructor
  · intro hSlt
    have hSne : S ≠ ∞ := ne_of_lt hSlt
    rw [EReal.zero_lt_exp_iff]
    refine lt_of_le_of_ne bot_le ?_
    intro hbot
    have hEq : (S : EReal) = ⊤ := EReal.neg_eq_bot_iff.1 hbot.symm
    exact hSne (by simpa using hEq)
  · intro hpos
    have hne0 : -(S : EReal) ≠ ⊥ := by
      intro h
      exact ne_of_gt hpos (by rw [EReal.exp_eq_zero_iff]; exact h)
    have hSne : (S : EReal) ≠ ⊤ := fun h => hne0 (EReal.neg_eq_bot_iff.2 h)
    exact lt_top_iff_ne_top.2 (by simpa using hSne)

/-- From the exponential formula: the weak series is finite iff the weak ascending ladder time is
infinite with positive probability. -/
private lemma weak_tsum_lt_top_iff (hX : IsRandomWalk X P) :
    (∑' n : ℕ, P {ω | 0 ≤ X (n + 1) ω} / (n + 1)) < ∞ ↔
      0 < P {ω | weakAscTime X 1 ω = ⊤} := by
  rw [weak_eq_top_eq_exp hX]
  set S : ℝ≥0∞ := ∑' n : ℕ, P {ω | 0 ≤ X (n + 1) ω} / (n + 1) with hS
  constructor
  · intro hSlt
    have hSne : S ≠ ∞ := ne_of_lt hSlt
    rw [EReal.zero_lt_exp_iff]
    refine lt_of_le_of_ne bot_le ?_
    intro hbot
    have hEq : (S : EReal) = ⊤ := EReal.neg_eq_bot_iff.1 hbot.symm
    exact hSne (by simpa using hEq)
  · intro hpos
    have hne0 : -(S : EReal) ≠ ⊥ := by
      intro h
      exact ne_of_gt hpos (by rw [EReal.exp_eq_zero_iff]; exact h)
    have hSne : (S : EReal) ≠ ⊤ := fun h => hne0 (EReal.neg_eq_bot_iff.2 h)
    exact lt_top_iff_ne_top.2 (by simpa using hSne)

/-- [kallenberg2021], Corollary 12.18, last assertion, second condition: for every real random walk,
`X_n → -∞` almost surely iff `∑_{n ≥ 1} P(X_n ≥ 0) / n < ∞`. The walk with steps `0` is allowed:
both sides are then false. -/
theorem ae_tendsto_atBot_iff_tsum_nonneg_lt_top (hX : IsRandomWalk X P) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atBot) ↔
      ∑' n : ℕ, P {ω | 0 ≤ X (n + 1) ω} / (n + 1) < ∞ := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  set E : Set Ω := {ω | ∀ n, 0 < n → X n ω < 0} with hE
  have hE_meas : P {ω | weakAscTime X 1 ω = ⊤} = P E := (measure_ascTime_eq_top hX).2
  have hEsub : ∀ ω ∈ E, ∀ n, 0 < n → X n ω ≤ 0 := fun ω hω n hn => (hω n hn).le
  have hS_iff : (∑' n : ℕ, P {ω | 0 ≤ X (n + 1) ω} / (n + 1)) < ∞ ↔ 0 < P E := by
    rw [← hE_meas]
    exact weak_tsum_lt_top_iff hX
  constructor
  · intro hbot
    rw [hS_iff]
    by_contra hnot
    have hE0 : P E = 0 := le_antisymm (le_of_not_gt hnot) zero_le
    have hprob : P {ω | ladderTime (· ≤ ·) (fun k => X k ω) 1 = ⊤} = 0 := by
      have h' : P {ω | weakAscTime X 1 ω = ⊤} = 0 := by rw [hE_meas, hE0]
      simpa [weakAscTime] using h' 
    have hinf := ae_exists_rel_of_prob_ladderTime_eq_top_zero hX
      (r := (· ≤ ·)) measurableSet_le' (fun _ _ _ => add_le_add_iff_right _)
      (fun _ _ _ => le_trans) (fun _ _ _ h h' => (not_le.1 h).le.trans h') hprob
    have hcontra : ∀ᵐ ω ∂P, False := by
      filter_upwards [hbot, hinf, hX.zero_ae] with ω hbotω hinfω h0ω
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hbotω.eventually_lt_atBot (-1))
      obtain ⟨k, hk, hrk⟩ := hinfω N
      have hkn := hN k hk
      linarith
    have hzero : P Set.univ = 0 := by simpa using (ae_iff.1 hcontra)
    rw [measure_univ] at hzero
    exact one_ne_zero hzero
  · intro hSfin
    have hEpos : 0 < P E := hS_iff.1 hSfin
    have hnd : ¬ X 1 =ᵐ[P] 0 := by
      intro h0
      have hXn := ae_eq_zero_of_step_eq_zero hX h0
      have hall : ∀ᵐ ω ∂P, ∀ n, X n ω = 0 := by
        filter_upwards [ae_all_iff.2 hXn] with ω hω
        intro n
        simpa using hω n
      have hc : E =ᵐ[P] ∅ := by
        filter_upwards [hall] with ω hω
        apply propext
        simp only [hE, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hmem
        have := hmem 1 (by norm_num)
        rw [hω 1] at this
        linarith
      have hE0 : P E = 0 := by rw [measure_congr hc, measure_empty]
      rw [hE0] at hEpos
      exact lt_irrefl _ hEpos
    obtain ⟨i, hi, -⟩ := existsUnique_fluctuation_case hX hnd
    have hP0 : ¬ ((∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atTop) ∧
        ∫⁻ ω, (strictAscTime X 1 ω : ℝ≥0∞) ∂P < ∞) :=
      fun h => not_tendsto_atTop_of_pos_measure_stay_le hEsub hEpos h.1
    have hP2 : ¬ ((∀ᵐ ω ∂P, limsup (fun n ↦ (X n ω : EReal)) atTop = ⊤ ∧
          limsup (fun n ↦ ((-X n ω : ℝ) : EReal)) atTop = ⊤) ∧
        ∫⁻ ω, (weakAscTime X 1 ω : ℝ≥0∞) ∂P = ∞ ∧ ∫⁻ ω, (weakDescTime X 1 ω : ℝ≥0∞) ∂P = ∞) :=
      fun h => not_limsup_eq_top_of_pos_measure_stay_le hEsub hEpos (h.1.mono fun ω hω => hω.1)
    fin_cases i
    · exact (hP0 (by simpa using hi)).elim
    · simpa using hi.1
    · exact (hP2 (by simpa using hi)).elim

/-- [kallenberg2021], Corollary 12.18, last assertion, first condition: for a real random walk whose
steps are not almost surely `0`, `X_n → -∞` almost surely iff `∑_{n ≥ 1} P(X_n > 0) / n < ∞`. For
the walk with steps `0`, the equivalence fails: see `tsum_and_not_tendsto_of_ae_eq_zero`. -/
theorem ae_tendsto_atBot_iff_tsum_pos_lt_top (hX : IsRandomWalk X P) (hnd : ¬ X 1 =ᵐ[P] 0) :
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atBot) ↔
      ∑' n : ℕ, P {ω | 0 < X (n + 1) ω} / (n + 1) < ∞ := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_isRandomWalk hX
  set E : Set Ω := {ω | ∀ n, 0 < n → X n ω ≤ 0} with hE
  have hE_meas : P {ω | strictAscTime X 1 ω = ⊤} = P E := (measure_ascTime_eq_top hX).1
  have hS_iff : (∑' n : ℕ, P {ω | 0 < X (n + 1) ω} / (n + 1)) < ∞ ↔ 0 < P E := by
    rw [← hE_meas]
    exact strict_tsum_lt_top_iff hX
  constructor
  · intro hbot
    rw [hS_iff]
    by_contra hnot
    have hE0 : P E = 0 := le_antisymm (le_of_not_gt hnot) zero_le
    have hprob : P {ω | ladderTime (· < ·) (fun k => X k ω) 1 = ⊤} = 0 := by
      have h' : P {ω | strictAscTime X 1 ω = ⊤} = 0 := by rw [hE_meas, hE0]
      simpa [strictAscTime] using h' 
    have hinf := ae_exists_rel_of_prob_ladderTime_eq_top_zero hX
      (r := (· < ·)) measurableSet_lt' (fun _ _ _ => add_lt_add_iff_right _)
      (fun _ _ _ => lt_trans) (fun _ _ _ h h' => (not_lt.1 h).trans_lt h') hprob
    have hcontra : ∀ᵐ ω ∂P, False := by
      filter_upwards [hbot, hinf, hX.zero_ae] with ω hbotω hinfω h0ω
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hbotω.eventually_lt_atBot (-1))
      obtain ⟨k, hk, hrk⟩ := hinfω N
      have hkn := hN k hk
      linarith
    have hzero : P Set.univ = 0 := by simpa using (ae_iff.1 hcontra)
    rw [measure_univ] at hzero
    exact one_ne_zero hzero
  · intro hSfin
    have hEpos : 0 < P E := hS_iff.1 hSfin
    obtain ⟨i, hi, -⟩ := existsUnique_fluctuation_case hX hnd
    have hP0 : ¬ ((∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop atTop) ∧
        ∫⁻ ω, (strictAscTime X 1 ω : ℝ≥0∞) ∂P < ∞) :=
      fun h => not_tendsto_atTop_of_pos_measure_stay_le (fun ω hω => hω) hEpos h.1
    have hP2 : ¬ ((∀ᵐ ω ∂P, limsup (fun n ↦ (X n ω : EReal)) atTop = ⊤ ∧
          limsup (fun n ↦ ((-X n ω : ℝ) : EReal)) atTop = ⊤) ∧
        ∫⁻ ω, (weakAscTime X 1 ω : ℝ≥0∞) ∂P = ∞ ∧ ∫⁻ ω, (weakDescTime X 1 ω : ℝ≥0∞) ∂P = ∞) :=
      fun h => not_limsup_eq_top_of_pos_measure_stay_le (fun ω hω => hω) hEpos (h.1.mono fun ω hω => hω.1)
    fin_cases i
    · exact (hP0 (by simpa using hi)).elim
    · simpa using hi.1
    · exact (hP2 (by simpa using hi)).elim

end DivergenceCriteria
