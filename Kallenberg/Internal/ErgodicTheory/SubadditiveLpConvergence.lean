/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.BirkhoffLpConvergence
public import Kallenberg.Internal.ErgodicTheory.ExtendedIntegralChecks
public import Kallenberg.Internal.ErgodicTheory.StationarySequenceChecks
public import Kallenberg.Internal.ErgodicTheory.StationarySubadditiveMinorant
public import Kallenberg.Internal.ErgodicTheory.SubadditiveArrayBounds

/-! # Auxiliary results ([kallenberg2021], 25.20 (ii): the sub-additive ergodic theorem when c > -∞)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SubadditiveProcesses`.

* `tendsto_eLpNorm_sub_of_tendsto_integral`: Scheffé's lemma, for nonnegative integrable functions.
* `exists_real_eq_iInf_extIntegral_div`: if `c = inf_{n ≥ 1} E ξ_{0,n} / n` is not `-∞`, it is real
  and the first row is integrable.
* `integrable_toReal_liminf_div`: the lower bound for `liminf ξ_{0,n} / n`, from the stationary
  minorant.
* `exists_integrable_tendsto_eLpNorm_div_of_isStationarySubadditiveArray`: the sub-additive ergodic
  theorem when `c > -∞`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Scheffé's lemma: if the integrable functions `X n ≥ 0` converge almost everywhere to an
integrable `Y`, and their integrals converge to the integral of `Y`, then `X n` converges to `Y` in
`L¹`. -/
theorem tendsto_eLpNorm_sub_of_tendsto_integral {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hX : ∀ n, Integrable (X n) P) (hY : Integrable Y P)
    (h0 : ∀ n, ∀ᵐ ω ∂P, 0 ≤ X n ω) (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω)))
    (hint : Tendsto (fun n ↦ ∫ ω, X n ω ∂P) atTop (𝓝 (∫ ω, Y ω ∂P))) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ X n ω - Y ω) 1 P) atTop (𝓝 0) := by
  have hi : ∀ n, Integrable (fun ω ↦ max (Y ω - X n ω) 0) P := fun n ↦ (hY.sub (hX n)).pos_part
  have hs : ∀ n, Integrable (fun ω ↦ X n ω - Y ω) P := fun n ↦ (hX n).sub hY
  have h1 : Tendsto (fun n ↦ ∫ ω, max (Y ω - X n ω) 0 ∂P) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := P) (F := fun n ω ↦ max (Y ω - X n ω) 0) (f := fun _ ↦ (0 : ℝ))
      (fun ω ↦ |Y ω|) (fun n ↦ (hi n).aestronglyMeasurable) hY.abs
      (fun n ↦ by
        filter_upwards [h0 n] with ω hω
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le ((sub_le_self _ hω).trans (le_abs_self _)) (abs_nonneg _))
      (by
        filter_upwards [hlim] with ω hω
        simpa using (hω.const_sub (Y ω)).max (tendsto_const_nhds (x := (0 : ℝ))))
    simpa using h
  have h2 : ∀ n, ∫ ω, |X n ω - Y ω| ∂P = ((∫ ω, X n ω ∂P) - ∫ ω, Y ω ∂P) + 2 * ∫ ω, max (Y ω - X n ω) 0 ∂P := by
    intro n
    have h3 : ∀ ω, |X n ω - Y ω| = (X n ω - Y ω) + 2 * max (Y ω - X n ω) 0 := fun ω ↦ by
      rcases le_total (X n ω) (Y ω) with h | h
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    simp_rw [h3]
    rw [integral_add (hs n) ((hi n).const_mul 2), integral_sub (hX n) hY, integral_const_mul]
  have h4 : Tendsto (fun n ↦ ∫ ω, |X n ω - Y ω| ∂P) atTop (𝓝 0) := by
    simp_rw [h2]
    simpa using (hint.sub_const (∫ ω, Y ω ∂P)).add (h1.const_mul 2)
  have h5 : ∀ n, eLpNorm (fun ω ↦ X n ω - Y ω) 1 P = ENNReal.ofReal (∫ ω, |X n ω - Y ω| ∂P) := fun n ↦ by
    rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hs n)]
    · rfl
    · exact (hs n).aestronglyMeasurable
  simp_rw [h5]
  simpa using ENNReal.tendsto_ofReal h4

section Array

variable [IsProbabilityMeasure P] {ξ : ℕ → ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
/-- Step for [kallenberg2021], Theorem 25.20: for a sub-additive array with `E ξ_{0,1}⁺ < ∞`, if
`c = inf_{n ≥ 1} E ξ_{0,n} / n` is not `-∞`, then `c` is real, the variables `ξ_{0,n}`, `n ≥ 1`, are
integrable, and `c` is the infimum of the real numbers `E ξ_{0,n} / n`. -/
theorem exists_real_eq_iInf_extIntegral_div (hξ : IsStationarySubadditiveArray ξ P) (hpos : ∫⁻ ω, ENNReal.ofReal (ξ 0 1 ω) ∂P < ∞)
    (hc : ⊥ < ⨅ (n : ℕ) (_ : 1 ≤ n), extIntegral (fun ω ↦ (ξ 0 n ω : EReal)) P / (n : EReal)) :
    ∃ c : ℝ, (∀ n, 1 ≤ n → Integrable (ξ 0 n) P) ∧ (∀ n : ℕ, 1 ≤ n → c * n ≤ ∫ ω, ξ 0 n ω ∂P) ∧
      (c : EReal) = ⨅ (n : ℕ) (_ : 1 ≤ n), extIntegral (fun ω ↦ (ξ 0 n ω : EReal)) P / (n : EReal) ∧
      (c : EReal) = ⨅ (n : ℕ) (_ : 1 ≤ n), (((∫ ω, ξ 0 n ω ∂P) / n : ℝ) : EReal) := by
  have hint : ∀ n, 1 ≤ n → Integrable (ξ 0 n) P := by
    intro n hn
    refine integrable_of_bot_lt_extIntegral (aemeasurable_row hξ hn)
      ((lintegral_ofReal_row_le hξ hn).trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) hpos)) fun hbot ↦ ?_
    have h := hc.trans_le (iInf₂_le n hn)
    rw [hbot, EReal.bot_div_of_pos_ne_top (by exact_mod_cast hn) (EReal.natCast_ne_top n)] at h
    exact lt_irrefl _ h
  have heq : (⨅ (n : ℕ) (_ : 1 ≤ n), extIntegral (fun ω ↦ (ξ 0 n ω : EReal)) P / (n : EReal)) =
      ⨅ (n : ℕ) (_ : 1 ≤ n), (((∫ ω, ξ 0 n ω ∂P) / n : ℝ) : EReal) := by
    refine iInf_congr fun n ↦ iInf_congr fun hn ↦ ?_
    rw [extIntegral_coe_eq_integral_and_eq_extMean.1 (hint n hn), EReal.coe_div, EReal.coe_natCast]
  rw [heq] at hc ⊢
  have htop : (⨅ (n : ℕ) (_ : 1 ≤ n), (((∫ ω, ξ 0 n ω ∂P) / n : ℝ) : EReal)) ≠ ⊤ :=
    ((iInf₂_le 1 le_rfl).trans_lt (EReal.coe_lt_top _)).ne
  have hcoe := EReal.coe_toReal htop hc.ne'
  refine ⟨_, hint, fun n hn ↦ ?_, hcoe, hcoe⟩
  have h : ((EReal.toReal (⨅ (n : ℕ) (_ : 1 ≤ n), (((∫ ω, ξ 0 n ω ∂P) / n : ℝ) : EReal)) : ℝ) : EReal) ≤
      (((∫ ω, ξ 0 n ω ∂P) / n : ℝ) : EReal) := hcoe.trans_le (iInf₂_le n hn)
  exact (le_div_iff₀ (Nat.cast_pos.2 hn)).1 (EReal.coe_le_coe_iff.1 h)

/-- The functional `x ↦ liminf x_n / (n + 1)` on real sequences, with values in `[-∞, ∞]`. -/
private noncomputable def liminfDiv (x : ℕ → ℝ) : EReal := liminf (fun n : ℕ ↦ ((x n / (n + 1 : ℕ) : ℝ) : EReal)) atTop

private theorem measurable_liminfDiv : Measurable liminfDiv :=
  Measurable.liminf fun n ↦ ((measurable_pi_apply n).div_const _).coe_real_ereal

/-- Step for [kallenberg2021], Theorem 25.20, the lower bound: if the first row of the sub-additive
array `ξ` is integrable, with `E ξ_{0,n} ≥ c n` for `n ≥ 1`, and if `liminf ξ_{0,n} / n` is at most
an integrable `Z`, then this lower limit is almost surely finite and integrable, with mean at least
`c`. -/
theorem integrable_toReal_liminf_div (hξ : IsStationarySubadditiveArray ξ P) (hint : ∀ n, 1 ≤ n → Integrable (ξ 0 n) P) {c : ℝ}
    (hc : ∀ n : ℕ, 1 ≤ n → c * n ≤ ∫ ω, ξ 0 n ω ∂P) {Z : Ω → ℝ} (hZ : Integrable Z P)
    (hle : ∀ᵐ ω ∂P, liminf (fun n : ℕ ↦ ((ξ 0 n ω / n : ℝ) : EReal)) atTop ≤ (Z ω : EReal)) :
    (∀ᵐ ω ∂P, liminf (fun n : ℕ ↦ ((ξ 0 n ω / n : ℝ) : EReal)) atTop ≠ ⊥) ∧
      Integrable (fun ω ↦ (liminf (fun n : ℕ ↦ ((ξ 0 n ω / n : ℝ) : EReal)) atTop).toReal) P ∧
      c ≤ ∫ ω, (liminf (fun n : ℕ ↦ ((ξ 0 n ω / n : ℝ) : EReal)) atTop).toReal ∂P := by
  obtain ⟨Q, hQ, hfst, hsnd, hi, hmean, hsum⟩ := exists_stationary_minorant hξ hint hc
  set L : Ω → EReal := fun ω ↦ liminf (fun n : ℕ ↦ ((ξ 0 n ω / n : ℝ) : EReal)) atTop with hL
  -- the law of the lower limit
  have hrow : AEMeasurable (fun ω (n : ℕ) ↦ ξ 0 (n + 1) ω) P := (hξ.identDistrib_row 1 le_rfl).aemeasurable_snd
  have hLrow : ∀ ω, liminfDiv (fun n ↦ ξ 0 (n + 1) ω) = L ω := fun ω ↦
    liminf_nat_add (fun n : ℕ ↦ ((ξ 0 n ω / n : ℝ) : EReal)) 1
  have hid : IdentDistrib (fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦ liminfDiv z.1) L Q P := by
    have h : IdentDistrib (Prod.fst : (ℕ → ℝ) × (ℕ → ℝ) → ℕ → ℝ) (fun ω (n : ℕ) ↦ ξ 0 (n + 1) ω) Q P :=
      ⟨measurable_fst.aemeasurable, hrow, hfst⟩
    have h2 := h.comp measurable_liminfDiv
    rwa [show liminfDiv ∘ (fun ω (n : ℕ) ↦ ξ 0 (n + 1) ω) = L from funext hLrow] at h2
  -- the averages of the stationary minorant
  have hstat : IsStationaryProcess (fun k (z : (ℕ → ℝ) × (ℕ → ℝ)) ↦ z.2 k) Q := by
    refine isStationaryProcess_iff_identDistrib_succ.2 ⟨?_, measurable_snd.aemeasurable, ?_⟩
    · exact (hsnd.measurable.comp measurable_snd).aemeasurable
    · have h := hsnd.map_eq
      rw [Measure.map_map hsnd.measurable measurable_snd] at h
      exact h
  obtain ⟨W, hWi, hWm, hW, -, -⟩ := IsStationaryProcess.exists_tendsto_average hstat measurable_id hi
  have hWle : ∀ᵐ z ∂Q, (W z : EReal) ≤ liminfDiv z.1 := by
    filter_upwards [hW, hsum] with z hz hs
    have h1 := (continuous_coe_real_ereal.tendsto _).comp (hz.comp (tendsto_add_atTop_nat 1))
    rw [← h1.liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun n ↦ EReal.coe_le_coe_iff.2 ?_)
    simp only [Function.comp_apply, id_eq]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hs n) (by positivity)
  have hLbot : ∀ᵐ ω ∂P, L ω ≠ ⊥ := by
    refine (hid.ae_mem_snd (t := {⊥}ᶜ) (measurableSet_singleton _).compl ?_)
    filter_upwards [hWle] with z hz h
    rw [Set.mem_singleton_iff.1 h] at hz
    exact EReal.coe_ne_bot _ (le_bot_iff.1 hz)
  have hLtop : ∀ᵐ ω ∂P, L ω ≠ ⊤ := by
    filter_upwards [hle] with ω hω
    exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hω
  have hΛtop : ∀ᵐ z ∂Q, liminfDiv z.1 ≠ ⊤ :=
    hid.symm.ae_mem_snd (t := {⊤}ᶜ) (measurableSet_singleton _).compl hLtop
  have hWle' : ∀ᵐ z ∂Q, W z ≤ (liminfDiv z.1).toReal := by
    filter_upwards [hWle, hΛtop] with z hz ht
    simpa using EReal.toReal_le_toReal hz (EReal.coe_ne_bot _) ht
  have hid' : IdentDistrib (fun z : (ℕ → ℝ) × (ℕ → ℝ) ↦ (liminfDiv z.1).toReal) (fun ω ↦ (L ω).toReal) Q P :=
    hid.comp measurable_ereal_toReal
  have hup : ∫⁻ ω, ENNReal.ofReal (L ω).toReal ∂P < ∞ := by
    refine (lintegral_mono_ae ?_).trans_lt hZ.lintegral_lt_top
    filter_upwards [hle, hLbot] with ω h1 h2
    exact ENNReal.ofReal_le_ofReal (by simpa using EReal.toReal_le_toReal h1 h2 (EReal.coe_ne_top _))
  have hlow : ∫⁻ ω, ENNReal.ofReal (-(L ω).toReal) ∂P < ∞ := by
    have h1 := (hid'.comp (measurable_neg.ennreal_ofReal)).lintegral_eq
    simp only [Function.comp_def] at h1
    rw [← h1]
    refine (lintegral_mono_ae ?_).trans_lt hWi.neg.lintegral_lt_top
    filter_upwards [hWle'] with z hz
    exact ENNReal.ofReal_le_ofReal (neg_le_neg hz)
  have hLi : Integrable (fun ω ↦ (L ω).toReal) P := by
    refine integrable_of_bot_lt_extIntegral hid'.aemeasurable_snd hup ?_
    exact (extIntegral_ne_bot_iff (f := fun ω ↦ ((L ω).toReal : EReal)) (by simpa using hup)).2 (by simpa [← EReal.coe_neg] using hlow)
  refine ⟨hLbot, hLi, ?_⟩
  calc c ≤ ∫ z, z.2 0 ∂Q := hmean
    _ = ∫ z, W z ∂Q := hWm.symm
    _ ≤ ∫ z, (liminfDiv z.1).toReal ∂Q := integral_mono_ae hWi (hid'.integrable_iff.2 hLi) hWle'
    _ = ∫ ω, (L ω).toReal ∂P := hid'.integral_eq

/-- The means `E (X ∨ (-K))` tend to `E X` as `K → ∞`. -/
theorem tendsto_integral_max_neg {X : Ω → ℝ} (hX : Integrable X P) :
    Tendsto (fun K : ℕ ↦ ∫ ω, max (X ω) (-(K : ℝ)) ∂P) atTop (𝓝 (∫ ω, X ω ∂P)) := by
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ |X ω|) (fun K ↦ (hX.sup (integrable_const _)).aestronglyMeasurable) hX.abs
    (fun K ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_)
  · have hK : (0 : ℝ) ≤ K := K.cast_nonneg
    rw [Real.norm_eq_abs]
    refine abs_le.2 ⟨(neg_abs_le _).trans (le_max_left _ _), max_le (le_abs_self _) ?_⟩
    linarith [abs_nonneg (X ω)]
  · obtain ⟨N, hN⟩ := exists_nat_ge (-X ω)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with K hK
    have : (N : ℝ) ≤ K := Nat.cast_le.2 hK
    exact (max_eq_left (by linarith)).symm

omit [IsProbabilityMeasure P] in
/-- Almost surely, for all `n ≥ 1`, the variable `ξ_{0,n}` of a sub-additive array is at most the
sum of the first `n` unit steps. -/
theorem ae_forall_le_sum_step (hξ : IsStationarySubadditiveArray ξ P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n → ξ 0 n ω ≤ ∑ i ∈ Finset.range n, ξ i (i + 1) ω := by
  have h : ∀ᵐ ω ∂P, ∀ m n, 0 < m → m < n → ξ 0 n ω ≤ ξ 0 m ω + ξ m n ω := by
    simpa only [ae_all_iff] using hξ.ae_le_add
  filter_upwards [h] with ω hω n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_range_succ]
    exact (hω n (n + 1) hn n.lt_succ_self).trans (add_le_add_left ih _)

omit [IsProbabilityMeasure P] in
/-- The means `E ξ_{0,n}` of a sub-additive array with an integrable first row are sub-additive. -/
theorem integral_row_add_le (hξ : IsStationarySubadditiveArray ξ P) (hint : ∀ n, 1 ≤ n → Integrable (ξ 0 n) P) {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) : ∫ ω, ξ 0 (k + n) ω ∂P ≤ (∫ ω, ξ 0 k ω ∂P) + ∫ ω, ξ 0 n ω ∂P := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hrow : IdentDistrib (ξ k (k + (n + 1))) (ξ 0 (n + 1)) P P := (hξ.identDistrib_row k hk).comp (measurable_pi_apply n)
  have hi : Integrable (ξ k (k + (n + 1))) P := hrow.integrable_iff.2 (hint _ hn)
  rw [← hrow.integral_eq, ← integral_add (hint k hk) hi]
  exact integral_mono_ae (hint _ (by omega)) ((hint k hk).add hi) (hξ.ae_le_add k (k + (n + 1)) (by omega) (by omega))

/-- [kallenberg2021], Theorem 25.20 (ii): if moreover the number `c = inf_{n ≥ 1} E ξ_{0,n} / n` is
not `-∞`, then the limit is an integrable real variable with mean `c`, and the convergence also
holds in `L¹`. -/
theorem exists_integrable_tendsto_eLpNorm_div_of_isStationarySubadditiveArray {ξ : ℕ → ℕ → Ω → ℝ}
    (hξ : IsStationarySubadditiveArray ξ P) (hpos : ∫⁻ ω, ENNReal.ofReal (ξ 0 1 ω) ∂P < ∞)
    (hc : ⊥ < ⨅ (n : ℕ) (_ : 1 ≤ n), extIntegral (fun ω ↦ (ξ 0 n ω : EReal)) P / (n : EReal)) :
    ∃ η : Ω → ℝ, Integrable η P ∧ (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ξ 0 n ω / n) atTop (𝓝 (η ω))) ∧
      Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ ξ 0 n ω / n - η ω) 1 P) atTop (𝓝 0) ∧
      ((∫ ω, η ω ∂P : ℝ) : EReal) = ⨅ (n : ℕ) (_ : 1 ≤ n), extIntegral (fun ω ↦ (ξ 0 n ω : EReal)) P / (n : EReal) := by
  obtain ⟨c, hint, hcn, hc1, hc2⟩ := exists_real_eq_iInf_extIntegral_div hξ hpos hc
  rw [← hc1]
  have hdivi : ∀ n : ℕ, Integrable (fun ω ↦ ξ 0 n ω / n) P := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (hint n hn).div_const _
  set L : Ω → EReal := fun ω ↦ liminf (fun n : ℕ ↦ ((ξ 0 n ω / n : ℝ) : EReal)) atTop with hL
  set U : Ω → EReal := fun ω ↦ limsup (fun n : ℕ ↦ ((ξ 0 n ω / n : ℝ) : EReal)) atTop with hU
  have hLU : ∀ ω, L ω ≤ U ω := fun ω ↦ liminf_le_limsup
  obtain ⟨Z, hZi, -, hZ, -⟩ := exists_integrable_limsup_div_le hξ hpos le_rfl 0
  obtain ⟨hLbot, hLi, hLc⟩ := integrable_toReal_liminf_div hξ hint hcn hZi (hZ.mono fun ω hω ↦ (hLU ω).trans hω)
  have hUbot : ∀ᵐ ω ∂P, U ω ≠ ⊥ := hLbot.mono fun ω hω ↦ ne_bot_of_le_ne_bot hω (hLU ω)
  have hUtop : ∀ᵐ ω ∂P, U ω ≠ ⊤ := hZ.mono fun ω hω ↦ ne_top_of_le_ne_top (EReal.coe_ne_top _) hω
  have hLU' : ∀ᵐ ω ∂P, (L ω).toReal ≤ (U ω).toReal := by
    filter_upwards [hLbot, hUtop] with ω h1 h2 using EReal.toReal_le_toReal (hLU ω) h1 h2
  have hUm : AEMeasurable U P := AEMeasurable.limsup fun n ↦ (hdivi n).aemeasurable.coe_real_ereal
  have hUi : Integrable (fun ω ↦ (U ω).toReal) P := by
    refine integrable_of_le_of_le hUm.ereal_toReal.aestronglyMeasurable hLU' ?_ hLi hZi
    filter_upwards [hZ, hUbot] with ω h1 h2
    simpa using EReal.toReal_le_toReal h1 h2 (EReal.coe_ne_top _)
  -- the upper bound for the mean of the upper limit
  have hUk : ∀ k : ℕ, 1 ≤ k → ∫ ω, (U ω).toReal ∂P ≤ (∫ ω, ξ 0 k ω ∂P) / k := by
    intro k hk
    rw [div_eq_inv_mul]
    refine ge_of_tendsto' ((tendsto_integral_max_neg (hint k hk)).const_mul (k : ℝ)⁻¹) fun K ↦ ?_
    obtain ⟨Z', hZi', hZm', hZ', -⟩ := exists_integrable_limsup_div_le hξ hpos hk (K : ℝ)
    rw [← hZm']
    refine integral_mono_ae hUi hZi' ?_
    filter_upwards [hZ', hUbot] with ω h1 h2
    simpa using EReal.toReal_le_toReal h1 h2 (EReal.coe_ne_top _)
  have hUc : ∫ ω, (U ω).toReal ∂P ≤ c := by
    rw [← EReal.coe_le_coe_iff, hc2]
    exact le_iInf₂ fun k hk ↦ EReal.coe_le_coe_iff.2 (hUk k hk)
  have hLUi : ∫ ω, (L ω).toReal ∂P ≤ ∫ ω, (U ω).toReal ∂P := integral_mono_ae hLi hUi hLU'
  have hηm : ∫ ω, (U ω).toReal ∂P = c := le_antisymm hUc (hLc.trans hLUi)
  have hae : ∀ᵐ ω ∂P, (L ω).toReal = (U ω).toReal :=
    (integral_eq_iff_of_ae_le hLi hUi hLU').1 (le_antisymm hLUi (hUc.trans hLc))
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ξ 0 n ω / n) atTop (𝓝 (U ω).toReal) := by
    filter_upwards [hae, hLbot, hUbot, hUtop] with ω h1 h2 h3 h4
    have h5 : L ω = U ω := by
      rw [← EReal.coe_toReal (ne_top_of_le_ne_top h4 (hLU ω)) h2, h1, EReal.coe_toReal h4 h3]
    rw [← EReal.tendsto_coe, EReal.coe_toReal h4 h3]
    exact tendsto_of_liminf_eq_limsup h5 rfl
  refine ⟨fun ω ↦ (U ω).toReal, hUi, hlim, ?_, by rw [hηm]⟩
  -- the averages of the unit steps
  have hstep := isStationaryProcess_step hξ
  have hYid : ∀ i, IdentDistrib (fun ω ↦ ξ i (i + 1) ω) (ξ 0 1) P P := IsStationaryProcess.identDistrib_apply_zero hstep
  have hYi : ∀ i, Integrable (fun ω ↦ ξ i (i + 1) ω) P := fun i ↦ (hYid i).integrable_iff.2 (hint 1 le_rfl)
  obtain ⟨V, hVi, hVm, hV, hV1, -⟩ := IsStationaryProcess.exists_tendsto_average hstep measurable_id (hYi 0)
  simp only [id_eq, zero_add] at hVm hV hV1
  have hSi : ∀ n : ℕ, Integrable (fun ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ξ k (k + 1) ω) P := fun n ↦
    (integrable_finsetSum _ fun i _ ↦ hYi i).const_mul _
  have hSm : ∀ n : ℕ, 1 ≤ n → ∫ ω, (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ξ k (k + 1) ω ∂P = ∫ ω, ξ 0 1 ω ∂P := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hYi i, Finset.sum_congr rfl fun i _ ↦ (hYid i).integral_eq,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ hn0]
  -- the means of the ratios
  have hmean : Tendsto (fun n : ℕ ↦ (∫ ω, ξ 0 n ω ∂P) / n) atTop (𝓝 c) := by
    have h := (tendsto_div_iInf_of_subadditive (c := fun n ↦ ∫ ω, ξ 0 n ω ∂P)
      fun k n hk hn ↦ integral_row_add_le hξ hint hk hn).1
    rw [← hc2] at h
    exact EReal.tendsto_coe.1 h
  -- the differences are nonnegative and converge in `L¹`
  have hX := tendsto_eLpNorm_sub_of_tendsto_integral (P := P)
    (X := fun n ω ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ξ k (k + 1) ω - ξ 0 n ω / n) (Y := fun ω ↦ V ω - (U ω).toReal)
    (fun n ↦ (hSi n).sub (hdivi n)) (hVi.sub hUi)
    (fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      filter_upwards [ae_forall_le_sum_step hξ] with ω hω
      rw [div_eq_inv_mul, ← mul_sub]
      exact mul_nonneg (by positivity) (sub_nonneg.2 (hω n hn)))
    (by filter_upwards [hV, hlim] with ω h1 h2 using h1.sub h2)
    (by
      rw [integral_sub hVi hUi, hVm, hηm]
      refine (hmean.const_sub (∫ ω, ξ 0 1 ω ∂P)).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [integral_sub (hSi n) (hdivi n), hSm n hn, integral_div])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hV1.add hX) (fun _ ↦ zero_le) fun n ↦ ?_
  refine le_trans (le_of_eq ?_) (eLpNorm_sub_le le_rfl)
  congr 1
  funext ω
  simp only [Pi.sub_apply]
  ring

end Array

end Kallenberg.Internal.ErgodicTheory
