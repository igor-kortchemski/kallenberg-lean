/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.ExtendedIntegralChecks
public import Kallenberg.Internal.ErgodicTheory.SubadditiveLpConvergence
public import Kallenberg.Internal.ErgodicTheory.SubadditiveArrayBounds

/-! # Auxiliary results ([kallenberg2021], 25.20 (i) and (iii): the case c = -∞, and ergodic arrays)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.SubadditiveProcesses`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Truncating an array from below -/

/-- The array `ξ` truncated from below by `-r (k - j)`. -/
private noncomputable def truncArray (ξ : ℕ → ℕ → Ω → ℝ) (r j k : ℕ) (ω : Ω) : ℝ :=
  max (ξ j k ω) (-(r : ℝ) * ((k - j : ℕ) : ℝ))

private theorem truncArray_apply (ξ : ℕ → ℕ → Ω → ℝ) (r j k : ℕ) (ω : Ω) :
    truncArray ξ r j k ω = max (ξ j k ω) (-(r : ℝ) * ((k - j : ℕ) : ℝ)) := rfl

private theorem truncArray_isStationarySubadditiveArray {ξ : ℕ → ℕ → Ω → ℝ}
    (hξ : IsStationarySubadditiveArray ξ P) (r : ℕ) :
    IsStationarySubadditiveArray (truncArray ξ r) P where
  identDistrib_diagonal k hk := by
    have hmeas : Measurable fun (x : ℕ → ℝ) (j : ℕ) ↦ max (x j) (-(r : ℝ) * (k : ℝ)) :=
      Measurable.of_eval fun j ↦ (measurable_pi_apply j).max measurable_const
    have h := (hξ.identDistrib_diagonal k hk).comp hmeas
    have h1 : (fun ω (j : ℕ) ↦ truncArray ξ r ((j + 1) * k) ((j + 2) * k) ω) =
        (fun (x : ℕ → ℝ) (j : ℕ) ↦ max (x j) (-(r : ℝ) * (k : ℝ))) ∘
          (fun ω (j : ℕ) ↦ ξ ((j + 1) * k) ((j + 2) * k) ω) := by
      funext ω j
      rw [Function.comp_apply, truncArray_apply]
      congr 2
      have : (j + 2) * k = (j + 1) * k + k := by ring
      rw [this, Nat.add_sub_cancel_left]
    have h2 : (fun ω (j : ℕ) ↦ truncArray ξ r (j * k) ((j + 1) * k) ω) =
        (fun (x : ℕ → ℝ) (j : ℕ) ↦ max (x j) (-(r : ℝ) * (k : ℝ))) ∘
          (fun ω (j : ℕ) ↦ ξ (j * k) ((j + 1) * k) ω) := by
      funext ω j
      rw [Function.comp_apply, truncArray_apply]
      congr 2
      have : (j + 1) * k = j * k + k := by ring
      rw [this, Nat.add_sub_cancel_left]
    rw [h1, h2]
    exact h
  identDistrib_row k hk := by
    have hmeas : Measurable fun (x : ℕ → ℝ) (n : ℕ) ↦ max (x n) (-(r : ℝ) * ((n + 1 : ℕ) : ℝ)) :=
      Measurable.of_eval fun n ↦ (measurable_pi_apply n).max measurable_const
    have h := (hξ.identDistrib_row k hk).comp hmeas
    have h1 : (fun ω (n : ℕ) ↦ truncArray ξ r k (k + (n + 1)) ω) =
        (fun (x : ℕ → ℝ) (n : ℕ) ↦ max (x n) (-(r : ℝ) * ((n + 1 : ℕ) : ℝ))) ∘
          (fun ω (n : ℕ) ↦ ξ k (k + (n + 1)) ω) := by
      funext ω n
      rw [Function.comp_apply, truncArray_apply]
      congr 2
      rw [Nat.add_sub_cancel_left]
    have h2 : (fun ω (n : ℕ) ↦ truncArray ξ r 0 (n + 1) ω) =
        (fun (x : ℕ → ℝ) (n : ℕ) ↦ max (x n) (-(r : ℝ) * ((n + 1 : ℕ) : ℝ))) ∘
          (fun ω (n : ℕ) ↦ ξ 0 (n + 1) ω) := by
      funext ω n
      rw [Function.comp_apply, truncArray_apply]
      rfl
    rw [h1, h2]
    exact h
  ae_le_add m n hm hmn := by
    filter_upwards [hξ.ae_le_add m n hm hmn] with ω hω
    rw [truncArray_apply, truncArray_apply, truncArray_apply, Nat.sub_zero, Nat.sub_zero]
    have hc : -(r : ℝ) * (n : ℝ) = -(r : ℝ) * (m : ℝ) + -(r : ℝ) * ((n - m : ℕ) : ℝ) := by
      have : (n : ℝ) = (m : ℝ) + ((n - m : ℕ) : ℝ) := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hmn.le]
      rw [this, mul_add]
    rw [hc]
    refine max_le (hω.trans ?_) ?_
    · exact add_le_add (le_max_left _ _) (le_max_left _ _)
    · exact add_le_add (le_max_right _ _) (le_max_right _ _)

/-! ### Sequences in `[-∞, ∞]` with convergent lower truncations -/

/-- If all lower truncations `max x_n (-r)` of a sequence in `[-∞, ∞]` converge, then the sequence
converges to its upper limit. -/
private theorem tendsto_of_exists_tendsto_max_neg {x : ℕ → EReal}
    (h : ∀ r : ℕ, ∃ y : EReal, Tendsto (fun n : ℕ ↦ max (x n) (-(r : EReal))) atTop (𝓝 y)) :
    Tendsto x atTop (𝓝 (limsup x atTop)) := by
  set L : EReal := liminf x atTop with hL
  set U : EReal := limsup x atTop with hU
  have hLUle : L ≤ U := liminf_le_limsup
  have hEq : ∀ r : ℕ, max L (-(r : EReal)) = max U (-(r : EReal)) := by
    intro r
    obtain ⟨y, hy⟩ := h r
    have hfmono : Monotone fun t : EReal ↦ max t (-(r : EReal)) := fun a b hab ↦
      max_le (hab.trans (le_max_left _ _)) (le_max_right _ _)
    have hfcont : Continuous fun t : EReal ↦ max t (-(r : EReal)) :=
      continuous_id.max continuous_const
    have hLr : max L (-(r : EReal)) = y := by
      rw [hL, hfmono.map_liminf_of_continuousAt x hfcont.continuousAt]
      exact hy.liminf_eq
    have hUr : max U (-(r : EReal)) = y := by
      rw [hU, hfmono.map_limsup_of_continuousAt x hfcont.continuousAt]
      exact hy.limsup_eq
    rw [hLr, hUr]
  have hLUeq : L = U := by
    by_contra hneLU
    have hLU : L < U := lt_of_le_of_ne hLUle hneLU
    have hLlt : ∀ r : ℕ, (-(r : EReal) < U) → L < (-(r : EReal)) := by
      intro r hr
      have hEqr := hEq r
      rw [max_eq_left hr.le] at hEqr
      by_contra hcon
      have hle : (-(r : EReal)) ≤ L := le_of_not_gt hcon
      rw [max_eq_left hle] at hEqr
      exact hneLU hEqr
    have hLbot : L = ⊥ := by
      by_contra hLne
      have hbotL : (⊥ : EReal) < L := bot_lt_iff_ne_bot.2 hLne
      obtain ⟨s, -, hsL⟩ := EReal.lt_iff_exists_real_btwn.1 hbotL
      obtain ⟨r, hr⟩ := exists_nat_gt (-s)
      have hcs : (-(r : EReal)) < (s : EReal) := by
        rw [← neg_neg (s : EReal), EReal.neg_lt_neg_iff]
        exact EReal.coe_lt_coe_iff.2 hr
      have hcL : (-(r : EReal)) ≤ L := hcs.le.trans hsL.le
      have hcU : (-(r : EReal)) < U := hcL.trans_lt hLU
      exact (not_lt_of_ge hcL) (hLlt r hcU)
    have hbotU : (⊥ : EReal) < U := bot_le.trans_lt hLU
    obtain ⟨x0, -, hx0U⟩ := EReal.lt_iff_exists_real_btwn.1 hbotU
    obtain ⟨r0, hr0⟩ := exists_nat_gt (-x0)
    have hc0x : (-(r0 : EReal)) < (x0 : EReal) := by
      rw [← neg_neg (x0 : EReal), EReal.neg_lt_neg_iff]
      exact EReal.coe_lt_coe_iff.2 hr0
    have hc0U : (-(r0 : EReal)) < U := hc0x.trans hx0U
    have hEq0 := hEq r0
    rw [max_eq_left hc0U.le, hLbot, max_eq_right bot_le] at hEq0
    have hc1c0 : (-((r0 + 1 : ℕ) : EReal)) < (-(r0 : EReal)) := by
      rw [EReal.neg_lt_neg_iff, EReal.natCast_lt_iff]
      exact Nat.lt_succ_self r0
    have hc1U : (-((r0 + 1 : ℕ) : EReal)) < U := hc1c0.trans hc0U
    have hEq1 := hEq (r0 + 1)
    rw [max_eq_left hc1U.le, hLbot, max_eq_right bot_le] at hEq1
    have hthis : (-(r0 : EReal)) = (-((r0 + 1 : ℕ) : EReal)) := hEq0.trans hEq1.symm
    have hcoe : ((r0 : ℝ) : EReal) = (((r0 + 1 : ℕ) : ℝ) : EReal) := by
      rw [EReal.coe_coe_eq_natCast r0, EReal.coe_coe_eq_natCast (r0 + 1)]
      exact neg_injective hthis
    rw [EReal.coe_eq_coe_iff] at hcoe
    push_cast at hcoe
    linarith
  have hinf : liminf x atTop = U := by rw [← hL]; exact hLUeq
  have hsup : limsup x atTop = U := by rw [← hU]
  exact tendsto_of_liminf_eq_limsup hinf hsup

/-! ### Integrals of lower truncations -/

private theorem extIntegral_coe_eq_sub_lintegral_neg (X : Ω → ℝ) :
    extIntegral (fun ω ↦ (X ω : EReal)) P =
      ((∫⁻ ω, ENNReal.ofReal (max (X ω) 0) ∂P : ℝ≥0∞) : EReal) -
        ((∫⁻ ω, ENNReal.ofReal (max (-X ω) 0) ∂P : ℝ≥0∞) : EReal) := by
  unfold extIntegral
  congr 1
  · congr 1
    refine lintegral_congr fun ω ↦ ?_
    rw [EReal.real_coe_toENNReal]
    simp [ENNReal.ofReal_max]
  · congr 1
    refine lintegral_congr fun ω ↦ ?_
    rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
    simp [ENNReal.ofReal_max]

private theorem max_neg_eq_max_zero_sub_min (x : ℝ) {K : ℕ} :
    max x (-(K : ℝ)) = max x 0 - min (max (-x) 0) (K : ℝ) := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  rcases le_total 0 x with hx | hx
  · have hXp : max x 0 = x := max_eq_left hx
    have hXm : max (-x) 0 = 0 := max_eq_right (by linarith)
    rw [hXp, hXm, min_eq_left hK]
    have : max x (-(K : ℝ)) = x := max_eq_left (by linarith [hK, hx])
    rw [this, sub_zero]
  · have hXp : max x 0 = 0 := max_eq_right hx
    have hXm : max (-x) 0 = -x := max_eq_left (by linarith)
    rw [hXp, hXm, zero_sub]
    rcases le_total (-x) (K : ℝ) with hle | hle
    · have hmin : min (-x) (K : ℝ) = -x := min_eq_left hle
      rw [hmin]
      have : max x (-(K : ℝ)) = x := max_eq_left (by linarith)
      rw [this, neg_neg]
    · have hmin : min (-x) (K : ℝ) = K := min_eq_right hle
      rw [hmin]
      have : max x (-(K : ℝ)) = -(K : ℝ) := max_eq_right (by linarith)
      rw [this]

private theorem tendsto_ereal_sub_of_tendsto_coe_ennreal {A : ℝ} {b : ℕ → ℝ≥0∞} {B : ℝ≥0∞}
    (hb : Tendsto (fun K ↦ (b K : EReal)) atTop (𝓝 (B : EReal))) :
    Tendsto (fun K ↦ ((A : ℝ) : EReal) - (b K : EReal)) atTop
      (𝓝 (((A : ℝ) : EReal) - (B : EReal))) := by
  have hneg : Tendsto (fun K ↦ -(b K : EReal)) atTop (𝓝 (-(B : EReal))) :=
    (continuous_neg.tendsto (B : EReal)).comp hb
  have hpairs : Tendsto (fun K : ℕ ↦ (((A : ℝ) : EReal), -(b K : EReal))) atTop
      (𝓝 (((A : ℝ) : EReal), -(B : EReal))) :=
    (tendsto_const_nhds (x := ((A : ℝ) : EReal))).prodMk_nhds hneg
  have hcont : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
      (((A : ℝ) : EReal), -(B : EReal)) :=
    EReal.continuousAt_add (p := (((A : ℝ) : EReal), -(B : EReal)))
      (Or.inl (EReal.coe_ne_top A)) (Or.inl (EReal.coe_ne_bot A))
  have h := hcont.tendsto.comp hpairs
  have h' : Tendsto (fun K : ℕ ↦ ((A : ℝ) : EReal) + (-(b K : EReal))) atTop
      (𝓝 (((A : ℝ) : EReal) + (-(B : EReal)))) := by
    refine h.congr' (Eventually.of_forall fun K => ?_)
    rfl
  simpa only [sub_eq_add_neg] using h' 

private theorem tendsto_integral_max_neg_ereal [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hXpos : ∫⁻ ω, ENNReal.ofReal (X ω) ∂P < ∞) :
    Tendsto (fun K : ℕ ↦ ((∫ ω, max (X ω) (-(K : ℝ)) ∂P : ℝ) : EReal)) atTop
      (𝓝 (extIntegral (fun ω ↦ (X ω : EReal)) P)) := by
  set Xp : Ω → ℝ := fun ω => max (X ω) 0 with hXp
  set Xm : Ω → ℝ := fun ω => max (-X ω) 0 with hXm
  have hXm_meas : AEMeasurable Xm P := hX.neg.max aemeasurable_const
  have hXp_int : Integrable Xp P := by
    have hmeas : AEMeasurable Xp P := hX.max aemeasurable_const
    have hnonneg : 0 ≤ᵐ[P] Xp := ae_of_all _ fun _ => le_max_right _ _
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnonneg]
    have hlint_eq : ∫⁻ ω, ENNReal.ofReal (Xp ω) ∂P = ∫⁻ ω, ENNReal.ofReal (X ω) ∂P :=
      lintegral_congr fun ω => by simp [Xp, ENNReal.ofReal_max]
    rw [hlint_eq]
    exact hXpos
  set A : ℝ := ∫ ω, Xp ω ∂P with hA
  have hb_tendsto : Tendsto
      (fun K : ℕ ↦ ((∫⁻ ω, ENNReal.ofReal (min (Xm ω) (K : ℝ)) ∂P : ℝ≥0∞) : EReal)) atTop
      (𝓝 ((∫⁻ ω, ENNReal.ofReal (Xm ω) ∂P : ℝ≥0∞) : EReal)) := by
    refine EReal.tendsto_coe_ennreal.2 ?_
    refine lintegral_tendsto_of_tendsto_of_monotone (F := fun ω => ENNReal.ofReal (Xm ω)) ?_ ?_ ?_
    · intro K
      exact ENNReal.measurable_ofReal.comp_aemeasurable (hXm_meas.min aemeasurable_const)
    · exact ae_of_all _ fun ω i j hij => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.2 hij))
    · filter_upwards with ω
      have hreal : Tendsto (fun K : ℕ => min (Xm ω) (K : ℝ)) atTop (𝓝 (Xm ω)) := by
        obtain ⟨N, hN⟩ := exists_nat_ge (Xm ω)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with K hK
        exact (min_eq_left (hN.trans (Nat.cast_le.2 hK))).symm
      exact ENNReal.tendsto_ofReal hreal
  have hlimit : Tendsto
      (fun K : ℕ ↦ ((A : ℝ) : EReal) - ((∫⁻ ω, ENNReal.ofReal (min (Xm ω) (K : ℝ)) ∂P : ℝ≥0∞) : EReal))
      atTop (𝓝 (((A : ℝ) : EReal) - ((∫⁻ ω, ENNReal.ofReal (Xm ω) ∂P : ℝ≥0∞) : EReal))) :=
    tendsto_ereal_sub_of_tendsto_coe_ennreal hb_tendsto
  have heq_fun : ∀ K : ℕ, ((∫ ω, max (X ω) (-(K : ℝ)) ∂P : ℝ) : EReal) =
      ((A : ℝ) : EReal) - ((∫⁻ ω, ENNReal.ofReal (min (Xm ω) (K : ℝ)) ∂P : ℝ≥0∞) : EReal) := by
    intro K
    have hmin_nonneg : ∀ ω, 0 ≤ min (Xm ω) (K : ℝ) :=
      fun ω => le_min (le_max_right _ _) (Nat.cast_nonneg K)
    have hmin_int : Integrable (fun ω => min (Xm ω) (K : ℝ)) P := by
      refine (integrable_const (K : ℝ)).mono'
        (hXm_meas.min aemeasurable_const).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      have hnn : 0 ≤ min (Xm ω) (K : ℝ) := hmin_nonneg ω
      rw [Real.norm_of_nonneg hnn]
      exact min_le_right _ _
    have hsub : ∫ ω, max (X ω) (-(K : ℝ)) ∂P = A - ∫ ω, min (Xm ω) (K : ℝ) ∂P := by
      have hfun : (fun ω => max (X ω) (-(K : ℝ))) =
          (fun ω => Xp ω - min (Xm ω) (K : ℝ)) := funext fun ω => max_neg_eq_max_zero_sub_min (X ω)
      rw [hfun]
      exact integral_sub hXp_int hmin_int
    have hb_eq : ((∫ ω, min (Xm ω) (K : ℝ) ∂P : ℝ) : EReal) =
        ((∫⁻ ω, ENNReal.ofReal (min (Xm ω) (K : ℝ)) ∂P : ℝ≥0∞) : EReal) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hmin_int (ae_of_all _ hmin_nonneg)]
      rw [EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg hmin_nonneg)]
    rw [hsub, EReal.coe_sub, hb_eq]
  have hA_eq : ((∫⁻ ω, ENNReal.ofReal (Xp ω) ∂P : ℝ≥0∞) : EReal) = ((A : ℝ) : EReal) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hXp_int (ae_of_all _ fun ω => le_max_right _ _)]
    rw [EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg fun ω => le_max_right (X ω) 0)]
  have hfinal : Tendsto (fun K : ℕ ↦ ((A : ℝ) : EReal) -
      ((∫⁻ ω, ENNReal.ofReal (min (Xm ω) (K : ℝ)) ∂P : ℝ≥0∞) : EReal)) atTop
      (𝓝 (extIntegral (fun ω ↦ (X ω : EReal)) P)) := by
    rw [extIntegral_coe_eq_sub_lintegral_neg, hA_eq]
    exact hlimit
  exact hfinal.congr' (Eventually.of_forall fun K => (heq_fun K).symm)

/-! ### The truncated array and its ratios -/

private theorem neg_natCast_le_zero (r : ℕ) : (-(r : EReal)) ≤ 0 := by
  rw [EReal.neg_le_zero, ← EReal.coe_coe_eq_natCast r]
  exact EReal.coe_nonneg.2 (Nat.cast_nonneg r)

private theorem truncArray_div_eq_max (ξ : ℕ → ℕ → Ω → ℝ) (r n : ℕ) (ω : Ω) :
    ((truncArray ξ r 0 n ω / n : ℝ) : EReal) =
      max (((ξ 0 n ω / n : ℝ) : EReal)) (-(r : EReal)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, div_zero, truncArray_apply, Nat.sub_zero, EReal.coe_zero]
    refine (max_eq_left (neg_natCast_le_zero r)).symm
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hreal : truncArray ξ r 0 n ω / (n : ℝ) =
        max (ξ 0 n ω / (n : ℝ)) (-(r : ℝ)) := by
      rw [truncArray_apply, Nat.sub_zero, ← max_div_div_right (Nat.cast_nonneg n)]
      congr 1
      field_simp [hnR]
    rw [hreal, EReal.coe_strictMono.monotone.map_max]
    rw [show (((-(r : ℝ)) : ℝ) : EReal) = -(r : EReal) from by simp]

private theorem lintegral_ofReal_truncArray_lt_top {ξ : ℕ → ℕ → Ω → ℝ}
    (hpos : ∫⁻ ω, ENNReal.ofReal (ξ 0 1 ω) ∂P < ∞) (r : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (truncArray ξ r 0 1 ω) ∂P < ∞ := by
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hpos
  rw [truncArray_apply, Nat.sub_zero, Nat.cast_one, mul_one]
  simp [ENNReal.ofReal_max, ENNReal.ofReal_of_nonpos (neg_nonpos.2 (Nat.cast_nonneg (α := ℝ) r))]

private theorem le_extIntegral_truncArray_div [IsProbabilityMeasure P] {ξ : ℕ → ℕ → Ω → ℝ}
    (hξ : IsStationarySubadditiveArray ξ P) (hpos : ∫⁻ ω, ENNReal.ofReal (ξ 0 1 ω) ∂P < ∞) (r : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    ((-(r : ℝ) : ℝ) : EReal) ≤ extIntegral (fun ω ↦ (truncArray ξ r 0 n ω : EReal)) P / (n : EReal) := by
  have hInt : Integrable (fun ω => truncArray ξ r 0 n ω) P := by
    have h := integrable_max_row hξ hpos hn ((r : ℝ) * (n : ℝ))
    refine h.congr (ae_of_all _ fun ω => ?_)
    show max (ξ 0 n ω) (-((r : ℝ) * (n : ℝ))) = truncArray ξ r 0 n ω
    rw [truncArray_apply, Nat.sub_zero]
    congr 2
    ring
  have hge : ((-((r : ℝ) * (n : ℝ)) : ℝ) : EReal) ≤
      extIntegral (fun ω ↦ (truncArray ξ r 0 n ω : EReal)) P := by
    rw [extIntegral_coe_eq_integral_and_eq_extMean.1 hInt, EReal.coe_le_coe_iff]
    have hconst : ∫ ω, (-((r : ℝ) * (n : ℝ))) ∂P = -((r : ℝ) * (n : ℝ)) := by
      rw [integral_const, probReal_univ, one_smul]
    rw [← hconst]
    refine integral_mono_ae (integrable_const _) hInt (ae_of_all _ fun ω => ?_)
    rw [truncArray_apply, Nat.sub_zero]
    have : -(r : ℝ) * (n : ℝ) = -((r : ℝ) * (n : ℝ)) := by ring
    rw [this]
    exact le_max_right _ _
  have hnpos : (0 : EReal) < (n : EReal) := by
    rw [← EReal.coe_coe_eq_natCast n]
    exact EReal.coe_pos.2 (Nat.cast_pos.2 hn)
  have hdiv := EReal.div_le_div_right_of_nonneg hnpos.le hge
  have hleft : (((-((r : ℝ) * (n : ℝ)) : ℝ) : EReal) / (n : EReal)) =
      ((-(r : ℝ) : ℝ) : EReal) := by
    rw [(EReal.coe_coe_eq_natCast n).symm, ← EReal.coe_div, EReal.coe_eq_coe_iff]
    have hn0 : n ≠ 0 := by omega
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    field_simp [hnR]
  simpa only [hleft] using hdiv

private theorem bot_lt_iInf_extIntegral_truncArray_div [IsProbabilityMeasure P]
    {ξ : ℕ → ℕ → Ω → ℝ} (hξ : IsStationarySubadditiveArray ξ P)
    (hpos : ∫⁻ ω, ENNReal.ofReal (ξ 0 1 ω) ∂P < ∞) (r : ℕ) :
    ⊥ < ⨅ (n : ℕ) (_ : 1 ≤ n),
      extIntegral (fun ω ↦ (truncArray ξ r 0 n ω : EReal)) P / (n : EReal) := by
  have hle : ((-(r : ℝ) : ℝ) : EReal) ≤
      ⨅ (n : ℕ) (_ : 1 ≤ n), extIntegral (fun ω ↦ (truncArray ξ r 0 n ω : EReal)) P / (n : EReal) :=
    le_iInf₂ fun n hn => le_extIntegral_truncArray_div hξ hpos r hn
  exact (EReal.bot_lt_coe _).trans_le hle

/-! ### Measurable versions of the first row -/

private noncomputable def measRow {ξ : ℕ → ℕ → Ω → ℝ} (hξ : IsStationarySubadditiveArray ξ P)
    (n : ℕ) : Ω → ℝ :=
  if hn : 1 ≤ n then AEMeasurable.mk (ξ 0 n) (aemeasurable_row hξ hn) else 0

private theorem measurable_measRow {ξ : ℕ → ℕ → Ω → ℝ} (hξ : IsStationarySubadditiveArray ξ P)
    (n : ℕ) : Measurable (measRow hξ n) := by
  unfold measRow
  split_ifs with hn
  · exact (aemeasurable_row hξ hn).measurable_mk
  · exact measurable_const

private theorem measRow_ae_eq {ξ : ℕ → ℕ → Ω → ℝ} (hξ : IsStationarySubadditiveArray ξ P)
    {n : ℕ} (hn : 1 ≤ n) : measRow hξ n =ᵐ[P] ξ 0 n := by
  have h : measRow hξ n = AEMeasurable.mk (ξ 0 n) (aemeasurable_row hξ hn) := by
    unfold measRow
    simp [hn]
  rw [h]
  exact (aemeasurable_row hξ hn).ae_eq_mk.symm

private noncomputable def measLimsup {ξ : ℕ → ℕ → Ω → ℝ} (hξ : IsStationarySubadditiveArray ξ P) :
    Ω → EReal :=
  fun ω => limsup (fun n : ℕ => ((measRow hξ n ω / n : ℝ) : EReal)) atTop

private theorem measurable_measLimsup {ξ : ℕ → ℕ → Ω → ℝ} (hξ : IsStationarySubadditiveArray ξ P) :
    Measurable (measLimsup hξ) :=
  Measurable.limsup fun n =>
    ((measurable_measRow hξ n).div_const (n : ℝ)).coe_real_ereal

private theorem measLimsup_ae_eq_limsup {ξ : ℕ → ℕ → Ω → ℝ} (hξ : IsStationarySubadditiveArray ξ P) :
    measLimsup hξ =ᵐ[P] fun ω =>
      limsup (fun n : ℕ => ((ξ 0 n ω / n : ℝ) : EReal)) atTop := by
  have hrow : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n → measRow hξ n ω = ξ 0 n ω := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 1 ≤ n
    · filter_upwards [measRow_ae_eq hξ hn] with ω hω
      intro _
      exact hω
    · exact ae_of_all _ fun ω h => (hn h).elim
  filter_upwards [hrow] with ω hω
  unfold measLimsup
  congr 1
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [hω n hn]

private theorem extIntegral_congr_ae {f g : Ω → EReal} (h : f =ᵐ[P] g) :
    extIntegral f P = extIntegral g P := by
  have h1 : ∫⁻ ω, (f ω).toENNReal ∂P = ∫⁻ ω, (g ω).toENNReal ∂P :=
    lintegral_congr_ae (h.mono fun ω (hω : f ω = g ω) => congrArg EReal.toENNReal hω)
  have h2 : ∫⁻ ω, (-f ω).toENNReal ∂P = ∫⁻ ω, (-g ω).toENNReal ∂P :=
    lintegral_congr_ae (h.mono fun ω (hω : f ω = g ω) =>
      congrArg EReal.toENNReal (congrArg Neg.neg hω))
  unfold extIntegral
  rw [h1, h2]

/-! ### Theorem 25.20 (i) -/

section Probability

variable [IsProbabilityMeasure P]

/-- [kallenberg2021], Theorem 25.20 (i) (Kingman, Liggett): let the array `ξ` satisfy the conditions
(5) to (7), and let `E ξ_{0,1}⁺ < ∞`. Then `ξ_{0,n} / n` converges almost surely to a variable `η`
with values in `[-∞, ∞)`, and `E η = inf_{n ≥ 1} E ξ_{0,n} / n`. -/
theorem exists_ae_tendsto_div_of_isStationarySubadditiveArray {ξ : ℕ → ℕ → Ω → ℝ}
    (hξ : IsStationarySubadditiveArray ξ P)
    (hpos : ∫⁻ ω, ENNReal.ofReal (ξ 0 1 ω) ∂P < ∞) :
    ∃ η : Ω → EReal, Measurable η ∧ (∀ᵐ ω ∂P, η ω < ⊤) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((ξ 0 n ω / n : ℝ) : EReal)) atTop (𝓝 (η ω))) ∧
      ∫⁻ ω, (η ω).toENNReal ∂P < ∞ ∧
      extIntegral η P = ⨅ (n : ℕ) (_ : 1 ≤ n), extIntegral (fun ω ↦ (ξ 0 n ω : EReal)) P / (n : EReal) := by
  have hrowpos : ∀ k : ℕ, 1 ≤ k → ∫⁻ ω, ENNReal.ofReal (ξ 0 k ω) ∂P < ∞ := by
    intro k hk
    refine (lintegral_ofReal_row_le hξ hk).trans_lt ?_
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top k) hpos
  -- convergence of every lower truncation of the ratios
  have h_trunc : ∀ r : ℕ, ∃ y : Ω → ℝ,
      ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => max (((ξ 0 n ω / n : ℝ) : EReal)) (-(r : EReal)))
        atTop (𝓝 ((y ω : ℝ) : EReal)) := by
    intro r
    have hξr := truncArray_isStationarySubadditiveArray hξ r
    have hposr := lintegral_ofReal_truncArray_lt_top (P := P) hpos r
    have hc := bot_lt_iInf_extIntegral_truncArray_div hξ hpos r
    obtain ⟨y, -, hYlim, -⟩ :=
      exists_integrable_tendsto_eLpNorm_div_of_isStationarySubadditiveArray hξr hposr hc
    refine ⟨y, ?_⟩
    filter_upwards [hYlim] with ω hω
    refine ((continuous_coe_real_ereal.tendsto (y ω)).comp hω).congr' ?_
    exact Eventually.of_forall fun n => truncArray_div_eq_max ξ r n ω
  choose y hy_lim using h_trunc
  have h_trunc_all : ∀ᵐ ω ∂P, ∀ r : ℕ,
      Tendsto (fun n : ℕ => max (((ξ 0 n ω / n : ℝ) : EReal)) (-(r : EReal)))
        atTop (𝓝 ((y r ω : ℝ) : EReal)) := ae_all_iff.2 hy_lim
  have hrow : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n → measRow hξ n ω = ξ 0 n ω := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 1 ≤ n
    · filter_upwards [measRow_ae_eq hξ hn] with ω hω
      intro _
      exact hω
    · exact ae_of_all _ fun ω h => (hn h).elim
  set η : Ω → EReal := measLimsup hξ with hη
  have hη_meas : Measurable η := measurable_measLimsup hξ
  have hη_eq_U : η =ᵐ[P] fun ω =>
      limsup (fun n : ℕ => ((ξ 0 n ω / n : ℝ) : EReal)) atTop := measLimsup_ae_eq_limsup hξ
  have hconv : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => ((ξ 0 n ω / n : ℝ) : EReal)) atTop (𝓝 (η ω)) := by
    filter_upwards [hrow, h_trunc_all] with ω hωrow hωtr
    have hseq : (fun n : ℕ => ((measRow hξ n ω / n : ℝ) : EReal)) =
        (fun n : ℕ => ((ξ 0 n ω / n : ℝ) : EReal)) := by
      funext n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [hωrow n hn]
    have hlimsup_eq : limsup (fun n : ℕ => ((ξ 0 n ω / n : ℝ) : EReal)) atTop = η ω := by
      change limsup (fun n : ℕ => ((ξ 0 n ω / n : ℝ) : EReal)) atTop =
        limsup (fun n : ℕ => ((measRow hξ n ω / n : ℝ) : EReal)) atTop
      rw [hseq]
    have h := tendsto_of_exists_tendsto_max_neg (x := fun n : ℕ => ((ξ 0 n ω / n : ℝ) : EReal))
      fun r => ⟨((y r ω : ℝ) : EReal), hωtr r⟩
    rwa [hlimsup_eq] at h
  -- the upper bound and finiteness of the positive part
  obtain ⟨Z, hZi, -, hZle, -⟩ := exists_integrable_limsup_div_le hξ hpos le_rfl (0 : ℝ)
  have hη_le_Z : η ≤ᵐ[P] fun ω => (Z ω : EReal) := by
    filter_upwards [hη_eq_U, hZle] with ω h1 h2
    rw [h1]
    exact h2
  have hη_lt_top : ∀ᵐ ω ∂P, η ω < ⊤ :=
    hη_le_Z.mono fun ω hω => lt_of_le_of_lt hω (EReal.coe_lt_top _)
  have hη_lintegral : ∫⁻ ω, (η ω).toENNReal ∂P < ∞ := by
    have hle : ∫⁻ ω, (η ω).toENNReal ∂P ≤ ∫⁻ ω, ENNReal.ofReal (max (Z ω) 0) ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [hη_le_Z] with ω hω
      exact (EReal.toENNReal_le_toENNReal hω).trans
        (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    have hfin : ∫⁻ ω, ENNReal.ofReal (max (Z ω) 0) ∂P < ∞ := by
      have hZmax : Integrable (fun ω => max (Z ω) 0) P := hZi.pos_part
      have hZnn : 0 ≤ᵐ[P] fun ω => max (Z ω) 0 := ae_of_all _ fun _ => le_max_right _ _
      rw [← ofReal_integral_eq_lintegral_ofReal hZmax hZnn]
      exact ENNReal.ofReal_lt_top
    exact hle.trans_lt hfin
  -- the value of the extended integral
  set cInf : EReal := ⨅ (n : ℕ) (_ : 1 ≤ n), extIntegral (fun ω ↦ (ξ 0 n ω : EReal)) P / (n : EReal) with hcInf
  have hmean : extIntegral η P = cInf := by
    by_cases hc : ⊥ < cInf
    · obtain ⟨c, -, -, hc1, -⟩ := exists_real_eq_iInf_extIntegral_div hξ hpos hc
      obtain ⟨ηr, hηri, hηrlim, -, hηrmean⟩ :=
        exists_integrable_tendsto_eLpNorm_div_of_isStationarySubadditiveArray hξ hpos hc
      have hη_eq_ηr : η =ᵐ[P] fun ω => (ηr ω : EReal) := by
        have hηr_ereal : ∀ᵐ ω ∂P,
            Tendsto (fun n : ℕ => ((ξ 0 n ω / n : ℝ) : EReal)) atTop (𝓝 ((ηr ω : ℝ) : EReal)) := by
          filter_upwards [hηrlim] with ω hω
          exact (continuous_coe_real_ereal.tendsto (ηr ω)).comp hω
        filter_upwards [hconv, hηr_ereal] with ω h1 h2
        exact tendsto_nhds_unique h1 h2
      rw [extIntegral_congr_ae hη_eq_ηr,
        extIntegral_coe_eq_integral_and_eq_extMean.1 hηri, hηrmean]
    · have hcbot : cInf = ⊥ := le_antisymm (le_of_not_gt hc) bot_le
      have hle_terms : ∀ k : ℕ, 1 ≤ k →
          extIntegral η P ≤ extIntegral (fun ω ↦ (ξ 0 k ω : EReal)) P / (k : EReal) := by
        intro k hk
        have hK_le : ∀ K : ℕ, extIntegral η P ≤
            (((k : ℝ)⁻¹ * ∫ ω, max (ξ 0 k ω) (-(K : ℝ)) ∂P : ℝ) : EReal) := by
          intro K
          obtain ⟨Z, hZi, hZm, hZle, -⟩ := exists_integrable_limsup_div_le hξ hpos hk (K : ℝ)
          have hη_le_Z : η ≤ᵐ[P] fun ω => (Z ω : EReal) := by
            filter_upwards [hη_eq_U, hZle] with ω h1 h2
            rw [h1]; exact h2
          have h := extIntegral_mono_ae hη_le_Z hZi
          rwa [hZm] at h
        have hbase := tendsto_integral_max_neg_ereal (P := P) (aemeasurable_row hξ hk) (hrowpos k hk)
        have hconstmul := EReal.Tendsto.const_mul
          (a := (((k : ℝ)⁻¹ : ℝ) : EReal)) hbase
          (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
        have hreal : Tendsto (fun K : ℕ =>
            (((k : ℝ)⁻¹ * ∫ ω, max (ξ 0 k ω) (-(K : ℝ)) ∂P : ℝ) : EReal)) atTop
            (𝓝 ((((k : ℝ)⁻¹ : ℝ) : EReal) * extIntegral (fun ω => (ξ 0 k ω : EReal)) P)) := by
          refine hconstmul.congr' (Eventually.of_forall fun K => ?_)
          exact (EReal.coe_mul _ _).symm
        have hlim_eq : ((((k : ℝ)⁻¹ : ℝ) : EReal) *
            extIntegral (fun ω => (ξ 0 k ω : EReal)) P) =
            extIntegral (fun ω => (ξ 0 k ω : EReal)) P / (k : EReal) := by
          rw [div_eq_mul_inv, mul_comm]
          congr 1
        rw [hlim_eq] at hreal
        exact le_of_tendsto_of_tendsto tendsto_const_nhds hreal
          (Eventually.of_forall fun K => hK_le K)
      have hle_cInf : extIntegral η P ≤ cInf := le_iInf₂ hle_terms
      rw [hcbot] at hle_cInf
      rw [hcbot]
      exact le_antisymm hle_cInf bot_le
  exact ⟨η, hη_meas, hη_lt_top, hconv, hη_lintegral, hmean⟩

/-- [kallenberg2021], Theorem 25.20 (iii): if, for every `k ≥ 1`, the stationary sequence
`ξ_{0,k}, ξ_{k,2k}, …` of condition (5) is ergodic, then the limit of `ξ_{0,n} / n` is almost surely
constant, equal to `c = inf_{n ≥ 1} E ξ_{0,n} / n`. Here `c` may be `-∞`. -/
theorem ae_tendsto_div_const_of_isStationarySubadditiveArray {ξ : ℕ → ℕ → Ω → ℝ}
    (hξ : IsStationarySubadditiveArray ξ P)
    (hpos : ∫⁻ ω, ENNReal.ofReal (ξ 0 1 ω) ∂P < ∞)
    (herg : ∀ k, 1 ≤ k → Ergodic (shiftPath 1) (P.map fun ω (j : ℕ) ↦ ξ (j * k) ((j + 1) * k) ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((ξ 0 n ω / n : ℝ) : EReal)) atTop
      (𝓝 (⨅ (n : ℕ) (_ : 1 ≤ n), extIntegral (fun ω ↦ (ξ 0 n ω : EReal)) P / (n : EReal))) := by
  have hrowpos : ∀ k : ℕ, 1 ≤ k → ∫⁻ ω, ENNReal.ofReal (ξ 0 k ω) ∂P < ∞ := by
    intro k hk
    refine (lintegral_ofReal_row_le hξ hk).trans_lt ?_
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top k) hpos
  set cInf : EReal := ⨅ (n : ℕ) (_ : 1 ≤ n), extIntegral (fun ω ↦ (ξ 0 n ω : EReal)) P / (n : EReal) with hcInf
  set U : Ω → EReal := fun ω =>
    limsup (fun n : ℕ => ((ξ 0 n ω / n : ℝ) : EReal)) atTop with hU
  -- the ergodic upper bound for every block length, before truncation
  have hU_le_trunc : ∀ᵐ ω ∂P, ∀ p : ℕ × ℕ, 1 ≤ p.1 →
      U ω ≤ (((p.1 : ℝ)⁻¹ * ∫ ω, max (ξ 0 p.1 ω) (-(p.2 : ℝ)) ∂P : ℝ) : EReal) := by
    rw [ae_all_iff]
    rintro ⟨k, K⟩
    by_cases hk : 1 ≤ k
    · obtain ⟨Z, hZi, hZm, hZle, hZerg⟩ := exists_integrable_limsup_div_le hξ hpos hk (K : ℝ)
      have hZc := hZerg (herg k hk)
      filter_upwards [hZle, hZc] with ω hωle hωeq
      intro _
      rw [hωeq] at hωle
      change limsup (fun n : ℕ => ((ξ 0 n ω / n : ℝ) : EReal)) atTop ≤ _
      exact hωle
    · exact ae_of_all _ fun ω h => (hk h).elim
  -- let the truncation level tend to infinity
  have hU_le_term : ∀ k : ℕ, 1 ≤ k → ∀ᵐ ω ∂P,
      U ω ≤ extIntegral (fun ω ↦ (ξ 0 k ω : EReal)) P / (k : EReal) := by
    intro k hk
    have hreal : Tendsto (fun K : ℕ =>
        (((k : ℝ)⁻¹ * ∫ ω, max (ξ 0 k ω) (-(K : ℝ)) ∂P : ℝ) : EReal)) atTop
        (𝓝 (extIntegral (fun ω => (ξ 0 k ω : EReal)) P / (k : EReal))) := by
      have hbase := tendsto_integral_max_neg_ereal (P := P) (aemeasurable_row hξ hk) (hrowpos k hk)
      have hconstmul := EReal.Tendsto.const_mul
        (a := (((k : ℝ)⁻¹ : ℝ) : EReal)) hbase
        (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
      have hreal' : Tendsto (fun K : ℕ =>
          (((k : ℝ)⁻¹ * ∫ ω, max (ξ 0 k ω) (-(K : ℝ)) ∂P : ℝ) : EReal)) atTop
          (𝓝 ((((k : ℝ)⁻¹ : ℝ) : EReal) * extIntegral (fun ω => (ξ 0 k ω : EReal)) P)) := by
        refine hconstmul.congr' (Eventually.of_forall fun K => ?_)
        exact (EReal.coe_mul _ _).symm
      have hlim_eq : ((((k : ℝ)⁻¹ : ℝ) : EReal) *
          extIntegral (fun ω => (ξ 0 k ω : EReal)) P) =
          extIntegral (fun ω => (ξ 0 k ω : EReal)) P / (k : EReal) := by
        rw [div_eq_mul_inv, mul_comm]
        congr 1
      rwa [hlim_eq] at hreal'
    filter_upwards [hU_le_trunc] with ω hω
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hreal
      (Eventually.of_forall fun K => hω (k, K) hk)
  have hU_le_cInf : ∀ᵐ ω ∂P, U ω ≤ cInf := by
    have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, 1 ≤ k →
        U ω ≤ extIntegral (fun ω ↦ (ξ 0 k ω : EReal)) P / (k : EReal) := by
      rw [ae_all_iff]
      intro k
      by_cases hk : 1 ≤ k
      · filter_upwards [hU_le_term k hk] with ω hω
        intro _
        exact hω
      · exact ae_of_all _ fun ω h => (hk h).elim
    filter_upwards [hall] with ω hω
    exact le_iInf₂ fun k hk => hω k hk
  by_cases hc : ⊥ < cInf
  · -- the case `c > -∞`
    obtain ⟨c, -, -, hc1, -⟩ := exists_real_eq_iInf_extIntegral_div hξ hpos hc
    have hc1' : (c : EReal) = cInf := hc1.trans hcInf.symm
    obtain ⟨ηr, hηri, hηrlim, -, hηrmean⟩ :=
      exists_integrable_tendsto_eLpNorm_div_of_isStationarySubadditiveArray hξ hpos hc
    have hlim_ereal : ∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ => ((ξ 0 n ω / n : ℝ) : EReal)) atTop (𝓝 ((ηr ω : ℝ) : EReal)) := by
      filter_upwards [hηrlim] with ω hω
      exact (continuous_coe_real_ereal.tendsto (ηr ω)).comp hω
    have hU_eq_ηr : U =ᵐ[P] fun ω => (ηr ω : EReal) := by
      filter_upwards [hlim_ereal] with ω hω
      exact hω.limsup_eq
    have hη_le_c : ∀ᵐ ω ∂P, ηr ω ≤ c := by
      filter_upwards [hU_eq_ηr, hU_le_cInf] with ω h1 h2
      rw [h1] at h2
      rw [← hc1'] at h2
      exact EReal.coe_le_coe_iff.1 h2
    have hηr_int : ∫ ω, ηr ω ∂P = c := by
      have h := (hηrmean.trans hcInf.symm).trans hc1'.symm
      exact EReal.coe_eq_coe_iff.1 h
    have hηr_eq_c : ηr =ᵐ[P] fun _ => c := by
      have hnn : 0 ≤ᵐ[P] fun ω => c - ηr ω :=
        hη_le_c.mono fun ω hω => sub_nonneg.2 hω
      have hint_nn : Integrable (fun ω => c - ηr ω) P := (integrable_const c).sub hηri
      have hzero : ∫ ω, (c - ηr ω) ∂P = 0 := by
        rw [integral_sub (integrable_const c) hηri, integral_const, probReal_univ, one_smul,
          hηr_int, sub_self]
      have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae hnn hint_nn).1 hzero
      filter_upwards [hzero_ae] with ω hω
      have : c - ηr ω = 0 := hω
      linarith
    filter_upwards [hηrlim, hηr_eq_c] with ω hlim hEq
    have hlim' := hlim
    rw [hEq] at hlim'
    have hconv := (continuous_coe_real_ereal.tendsto c).comp hlim'
    rw [hc1'] at hconv
    exact hconv
  · -- the case `c = -∞`
    have hcbot : cInf = ⊥ := le_antisymm (le_of_not_gt hc) bot_le
    have hU_bot : ∀ᵐ ω ∂P, U ω = ⊥ := by
      filter_upwards [hU_le_cInf] with ω hω
      rw [hcbot] at hω
      exact le_antisymm hω bot_le
    filter_upwards [hU_bot] with ω hωU
    rw [hcbot]
    have hinf : liminf (fun n : ℕ => ((ξ 0 n ω / n : ℝ) : EReal)) atTop = ⊥ :=
      le_antisymm ((liminf_le_limsup).trans (le_of_eq hωU)) bot_le
    exact tendsto_of_liminf_eq_limsup hinf hωU

end Probability

end Kallenberg.Internal.ErgodicTheory
