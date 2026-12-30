/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsProcess
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.TightNormed

/-! # Auxiliary results: Tightness by a second moment bound; tightness of the squares

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ConditionalTightness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Exchangeability

/-- Pull a nonnegative weight measurable for `𝓕` out of a conditional Lebesgue expectation:
`∫⁻ w · P⁻[f | 𝓕] dP = ∫⁻ w · f dP`. -/
theorem lintegral_mul_condLExp {Ω : Type*} {m 𝓕 : MeasurableSpace Ω} (hm : 𝓕 ≤ m)
    (P : Measure[m] Ω) [SigmaFinite (P.trim hm)] {f : Ω → ℝ≥0∞} (hf : Measurable[m] f)
    {w : Ω → ℝ≥0∞} (hw : Measurable[𝓕] w) :
    ∫⁻ ω, w ω * P⁻[f | 𝓕] ω ∂P = ∫⁻ ω, w ω * f ω ∂P := by
  let g : Ω → ℝ≥0∞ := P⁻[f | 𝓕]
  have hg : Measurable[𝓕] g := measurable_condLExp 𝓕 P f
  have hgm : Measurable[m] g := hg.mono hm le_rfl
  have hbase : ∀ (c : ℝ≥0∞) ⦃s : Set Ω⦄, MeasurableSet[𝓕] s →
      ∫⁻ ω, Set.indicator s (fun _ => c) ω * g ω ∂P =
        ∫⁻ ω, Set.indicator s (fun _ => c) ω * f ω ∂P := by
    intro c s hs
    have hs' : MeasurableSet[m] s := hm s hs
    have hL : (fun ω => Set.indicator s (fun _ => c) ω * g ω) =
        Set.indicator s (fun ω => c * g ω) := by
      funext ω
      by_cases hω : ω ∈ s <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hω]
    have hR : (fun ω => Set.indicator s (fun _ => c) ω * f ω) =
        Set.indicator s (fun ω => c * f ω) := by
      funext ω
      by_cases hω : ω ∈ s <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hω]
    rw [hL, hR, lintegral_indicator hs', lintegral_indicator hs']
    rw [lintegral_const_mul'' c hgm.aemeasurable, lintegral_const_mul'' c hf.aemeasurable]
    rw [setLIntegral_condLExp hm P f hs]
  have hadd : ∀ ⦃w₁ w₂ : Ω → ℝ≥0∞⦄, Disjoint (Function.support w₁) (Function.support w₂) →
      Measurable[𝓕] w₁ → Measurable[𝓕] w₂ →
      (∫⁻ ω, w₁ ω * g ω ∂P = ∫⁻ ω, w₁ ω * f ω ∂P) →
      (∫⁻ ω, w₂ ω * g ω ∂P = ∫⁻ ω, w₂ ω * f ω ∂P) →
      ∫⁻ ω, (w₁ + w₂) ω * g ω ∂P = ∫⁻ ω, (w₁ + w₂) ω * f ω ∂P := by
    intro w₁ w₂ _ hw₁ hw₂ h₁ h₂
    have hL : (fun ω => (w₁ + w₂) ω * g ω) =
        (fun ω => w₁ ω * g ω) + (fun ω => w₂ ω * g ω) := by
      funext ω; simp [add_mul]
    have hR : (fun ω => (w₁ + w₂) ω * f ω) =
        (fun ω => w₁ ω * f ω) + (fun ω => w₂ ω * f ω) := by
      funext ω; simp [add_mul]
    rw [hL, hR]
    have hm₁ : Measurable[m] (fun ω => w₁ ω * g ω) :=
      (hw₁.mono hm le_rfl).mul hgm
    have hm₁f : Measurable[m] (fun ω => w₁ ω * f ω) :=
      (hw₁.mono hm le_rfl).mul hf
    calc
      ∫⁻ ω, (w₁ ω * g ω) + w₂ ω * g ω ∂P
          = (∫⁻ ω, w₁ ω * g ω ∂P) + (∫⁻ ω, w₂ ω * g ω ∂P) :=
            lintegral_add_left hm₁ (fun ω => w₂ ω * g ω)
      _ = (∫⁻ ω, w₁ ω * g ω ∂P) + (∫⁻ ω, w₂ ω * f ω ∂P) := by rw [h₂]
      _ = (∫⁻ ω, w₁ ω * f ω ∂P) + (∫⁻ ω, w₂ ω * f ω ∂P) := by rw [h₁]
      _ = ∫⁻ ω, (w₁ ω * f ω) + w₂ ω * f ω ∂P :=
            (lintegral_add_left hm₁f (fun ω => w₂ ω * f ω)).symm
  have hsup : ∀ ⦃u : ℕ → Ω → ℝ≥0∞⦄, (∀ n, Measurable[𝓕] (u n)) → Monotone u →
      (∀ n, ∫⁻ ω, u n ω * g ω ∂P = ∫⁻ ω, u n ω * f ω ∂P) →
      ∫⁻ ω, (fun ω => ⨆ n, u n ω) ω * g ω ∂P =
        ∫⁻ ω, (fun ω => ⨆ n, u n ω) ω * f ω ∂P := by
    intro u hu hmono ih
    have hL : (fun ω => (fun x => ⨆ n, u n x) ω * g ω) =
        fun ω => ⨆ n, u n ω * g ω := by
      funext ω; exact ENNReal.iSup_mul (fun n => u n ω) (g ω)
    have hR : (fun ω => (fun x => ⨆ n, u n x) ω * f ω) =
        fun ω => ⨆ n, u n ω * f ω := by
      funext ω; exact ENNReal.iSup_mul (fun n => u n ω) (f ω)
    rw [hL, hR]
    have hmₗ : ∀ n, Measurable[m] (fun ω => u n ω * g ω) :=
      fun n => ((hu n).mono hm le_rfl).mul hgm
    have hmᵣ : ∀ n, Measurable[m] (fun ω => u n ω * f ω) :=
      fun n => ((hu n).mono hm le_rfl).mul hf
    calc
      ∫⁻ ω, ⨆ n, u n ω * g ω ∂P
          = ⨆ n, ∫⁻ ω, u n ω * g ω ∂P :=
            lintegral_iSup (f := fun n ω => u n ω * g ω) hmₗ
              (fun i j hij ω => mul_le_mul_left (hmono hij ω) (g ω))
      _ = ⨆ n, ∫⁻ ω, u n ω * f ω ∂P := iSup_congr ih
      _ = ∫⁻ ω, ⨆ n, u n ω * f ω ∂P :=
            (lintegral_iSup (f := fun n ω => u n ω * f ω) hmᵣ
              (fun i j hij ω => mul_le_mul_left (hmono hij ω) (f ω))).symm
  exact @Measurable.ennreal_induction Ω 𝓕
    (fun w => ∫⁻ ω, w ω * g ω ∂P = ∫⁻ ω, w ω * f ω ∂P)
    hbase hadd hsup w hw

/-- Step for [kallenberg2021], Lemma 27.13, the tail estimate for one index:
if `E(ξ² | 𝓕) ≤ c η²` and `η` is a finite version of `E(ξ | 𝓕)`, then
`P(η > r) ≤ 4 c P(ξ > r / 2)`. -/
private theorem measure_lt_le_of_condLExp_sq_le {Ω : Type*} {m 𝓕 : MeasurableSpace Ω}
    (hm : 𝓕 ≤ m) (P : Measure[m] Ω) [IsProbabilityMeasure P]
    {ξ η : Ω → ℝ≥0} (hξ : Measurable[m] ξ)
    (hη : (fun ω => (η ω : ℝ≥0∞)) =ᵐ[P] P⁻[fun ω => (ξ ω : ℝ≥0∞) | 𝓕]) {c : ℝ≥0}
    (hc : P⁻[fun ω => (ξ ω : ℝ≥0∞) ^ 2 | 𝓕] ≤ᵐ[P]
      fun ω => (c : ℝ≥0∞) * (η ω : ℝ≥0∞) ^ 2) (r : ℝ≥0) :
    P {ω | r < η ω} ≤ 4 * (c : ℝ≥0∞) * P {ω | r / 2 < ξ ω} := by
  let L : Ω → ℝ≥0∞ := P⁻[fun ω => (ξ ω : ℝ≥0∞) | 𝓕]
  let ξE : Ω → ℝ≥0∞ := fun ω => (ξ ω : ℝ≥0∞)
  have hLmeas𝓕 : Measurable[𝓕] L := measurable_condLExp 𝓕 P _
  have hLmeasm : Measurable[m] L := hLmeas𝓕.mono hm le_rfl
  have hξE : Measurable[m] ξE := hξ.coe_nnreal_ennreal
  have h0r : (0 : ℝ≥0∞) ≤ (r : ℝ≥0∞) := zero_le
  have hL_finite : ∀ᵐ ω ∂P, L ω ≠ ∞ := by
    filter_upwards [hη] with ω hω
    have hEL : L ω = (η ω : ℝ≥0∞) := by simpa [L] using hω.symm
    rw [hEL]
    exact ENNReal.coe_ne_top
  let G : Set Ω := {ω | (r : ℝ≥0∞) < L ω}
  have hG𝓕 : MeasurableSet[𝓕] G := measurableSet_lt measurable_const hLmeas𝓕
  have hGm : MeasurableSet[m] G := hm G hG𝓕
  have hGP : P {ω | r < η ω} = P G := by
    calc
      P {ω | r < η ω} = P {ω | (r : ℝ≥0∞) < (η ω : ℝ≥0∞)} := by
        congr 1
        ext ω
        exact ENNReal.coe_lt_coe.symm
      _ = P G := measure_congr (hη.preimage {x | (r : ℝ≥0∞) < x})
  let w : Ω → ℝ≥0∞ := G.indicator (fun ω => (L ω)⁻¹)
  have hw𝓕 : Measurable[𝓕] w := hLmeas𝓕.inv.indicator hG𝓕
  have hwL : (fun ω => w ω * L ω) =ᵐ[P] G.indicator (1 : Ω → ℝ≥0∞) := by
    filter_upwards [hL_finite] with ω htop
    by_cases hω : ω ∈ G
    · have hpos : L ω ≠ 0 := by
        have hlt : (0 : ℝ≥0∞) < L ω := lt_of_le_of_lt h0r hω
        exact ne_of_gt hlt
      simp [w, hω, ENNReal.inv_mul_cancel hpos htop]
    · simp [w, hω]
  have hPG_int : P G = ∫⁻ ω, w ω * L ω ∂P := by
    rw [lintegral_congr_ae hwL]
    simpa using (lintegral_indicator_one (μ := P) hGm).symm
  have hpull : ∫⁻ ω, w ω * L ω ∂P = ∫⁻ ω, w ω * ξE ω ∂P := by
    simpa [L, ξE] using lintegral_mul_condLExp hm P hξE hw𝓕
  let B : Set Ω := {ω | L ω / 2 < ξE ω}
  let A : Set Ω := G ∩ B
  have hBm : MeasurableSet[m] B :=
    measurableSet_lt (hLmeasm.div measurable_const) hξE
  have hAm : MeasurableSet[m] A := hGm.inter hBm
  have hwξG : ∫⁻ ω, w ω * ξE ω ∂P = ∫⁻ ω in G, w ω * ξE ω ∂P := by
    rw [← lintegral_indicator hGm]
    congr 1
    funext ω
    by_cases hω : ω ∈ G <;> simp [w, hω]
  have hsplitG : ∫⁻ ω in G, w ω * ξE ω ∂P =
      (∫⁻ ω in A, w ω * ξE ω ∂P) + ∫⁻ ω in G \ A, w ω * ξE ω ∂P := by
    have h := lintegral_inter_add_sdiff (μ := P) (fun ω => w ω * ξE ω) G hAm
    have hGA : G ∩ A = A := by
      ext ω
      simp only [A, Set.mem_inter_iff]
      tauto
    simpa [hGA] using h.symm
  have hbound : ∫⁻ ω in G \ A, w ω * ξE ω ∂P ≤ P G / 2 := by
    have hmeas : MeasurableSet[m] (G \ A) := hGm.diff hAm
    have hle1 : ∫⁻ ω in G \ A, w ω * ξE ω ∂P ≤
        ∫⁻ ω in G \ A, (fun _ => (2 : ℝ≥0∞)⁻¹) ω ∂P := by
      refine setLIntegral_mono_ae' hmeas ?_
      filter_upwards [hL_finite] with ω htop hω
      have hG : ω ∈ G := hω.1
      have hnotB : ω ∉ B := fun hB => hω.2 ⟨hG, hB⟩
      have hξle : ξE ω ≤ L ω / 2 := le_of_not_gt hnotB
      have hpos : L ω ≠ 0 := by
        have hlt : (0 : ℝ≥0∞) < L ω := lt_of_le_of_lt h0r hG
        exact ne_of_gt hlt
      have hwval : w ω = (L ω)⁻¹ := by simp [w, hG]
      rw [hwval]
      refine (mul_le_mul_right hξle (L ω)⁻¹).trans_eq ?_
      rw [div_eq_mul_inv, ← mul_assoc, ENNReal.inv_mul_cancel hpos htop, one_mul]
    refine hle1.trans ?_
    rw [setLIntegral_const]
    calc (2 : ℝ≥0∞)⁻¹ * P (G \ A) ≤ (2 : ℝ≥0∞)⁻¹ * P G :=
          mul_le_mul_right (measure_mono (Set.sdiff_subset)) _
      _ = P G / 2 := by rw [div_eq_mul_inv, mul_comm]
  have hhalf : P G / 2 ≤ ∫⁻ ω in A, w ω * ξE ω ∂P := by
    have hle : P G / 2 + P G / 2 ≤
        (∫⁻ ω in A, w ω * ξE ω ∂P) + P G / 2 := by
      calc
        P G / 2 + P G / 2 = P G := ENNReal.add_halves _
        _ = ∫⁻ ω, w ω * L ω ∂P := hPG_int
        _ = ∫⁻ ω, w ω * ξE ω ∂P := hpull
        _ = ∫⁻ ω in G, w ω * ξE ω ∂P := hwξG
        _ = (∫⁻ ω in A, w ω * ξE ω ∂P) + ∫⁻ ω in G \ A, w ω * ξE ω ∂P := hsplitG
        _ ≤ (∫⁻ ω in A, w ω * ξE ω ∂P) + P G / 2 := add_le_add_right hbound _
    exact (ENNReal.add_le_add_iff_right
      (ENNReal.div_ne_top (measure_ne_top P G) (by norm_num))).mp hle
  -- Cauchy--Schwarz on `A`
  have hw_m : Measurable[m] w := hw𝓕.mono hm le_rfl
  have hpq : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hA_meas_holder : ∫⁻ ω in A, w ω * ξE ω ∂P ≤
      (∫⁻ ω in A, (w ω * ξE ω) ^ 2 ∂P) ^ (1 / (2 : ℝ)) * (P A) ^ (1 / (2 : ℝ)) := by
    have hholder := @ENNReal.lintegral_mul_le_Lp_mul_Lq Ω m (P.restrict A) 2 2 hpq
      (fun ω => w ω * ξE ω) (fun _ => (1 : ℝ≥0∞))
      ((hw_m.mul hξE).aemeasurable.mono_measure Measure.restrict_le_self)
      (measurable_const.aemeasurable.mono_measure Measure.restrict_le_self)
    simpa [Pi.mul_apply, ENNReal.rpow_two] using hholder
  have hcs : (∫⁻ ω in A, w ω * ξE ω ∂P) ^ 2 ≤
      (∫⁻ ω in A, (w ω * ξE ω) ^ 2 ∂P) * P A := by
    have hsquare := pow_le_pow_left₀ zero_le hA_meas_holder 2
    have hR : ((∫⁻ ω in A, (w ω * ξE ω) ^ 2 ∂P) ^ (1 / (2 : ℝ)) * (P A) ^ (1 / (2 : ℝ))) ^ 2 =
        (∫⁻ ω in A, (w ω * ξE ω) ^ 2 ∂P) * P A := by
      rw [mul_pow]
      have h1 : ((∫⁻ ω in A, (w ω * ξE ω) ^ 2 ∂P) ^ (1 / (2 : ℝ))) ^ 2 =
          ∫⁻ ω in A, (w ω * ξE ω) ^ 2 ∂P := by
        rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
        norm_num
      have h2 : ((P A) ^ (1 / (2 : ℝ))) ^ 2 = P A := by
        rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
        norm_num
      rw [h1, h2]
    rwa [hR] at hsquare
  have hA_le_G : ∫⁻ ω in A, (w ω * ξE ω) ^ 2 ∂P ≤
      ∫⁻ ω in G, (w ω * ξE ω) ^ 2 ∂P :=
    @lintegral_mono_set Ω m P A G (fun ω => (w ω * ξE ω) ^ 2) (by
      intro ω hω; exact hω.1)
  -- Bound `E[(w ξ)^2; G]` using the conditional second-moment hypothesis
  have hw2𝓕 : Measurable[𝓕] (fun ω => w ω * w ω) := hw𝓕.mul hw𝓕
  have hξ2 : Measurable[m] (fun ω => (ξ ω : ℝ≥0∞) ^ 2) := hξE.pow_const 2
  have hpull2 : ∫⁻ ω, (w ω * w ω) * P⁻[fun ω => (ξ ω : ℝ≥0∞) ^ 2 | 𝓕] ω ∂P =
      ∫⁻ ω, (w ω * w ω) * ξE ω ^ 2 ∂P := by
    simpa [ξE] using lintegral_mul_condLExp hm P hξ2 hw2𝓕
  have hcond_bound : ∀ᵐ ω ∂P, (w ω * w ω) * P⁻[fun ω => (ξ ω : ℝ≥0∞) ^ 2 | 𝓕] ω ≤
      G.indicator (fun _ => (c : ℝ≥0∞)) ω := by
    filter_upwards [hc, hη, hL_finite] with ω hcω hηω htop
    by_cases hω : ω ∈ G
    · have hpos : L ω ≠ 0 := by
        have hlt : (0 : ℝ≥0∞) < L ω := lt_of_le_of_lt h0r hω
        exact ne_of_gt hlt
      have hwval : w ω = (L ω)⁻¹ := by simp [w, hω]
      have hηLω : (η ω : ℝ≥0∞) = L ω := hηω
      rw [Set.indicator_of_mem hω]
      calc
        (w ω * w ω) * P⁻[fun ω => (ξ ω : ℝ≥0∞) ^ 2 | 𝓕] ω
            ≤ (w ω * w ω) * ((c : ℝ≥0∞) * (η ω : ℝ≥0∞) ^ 2) :=
              mul_le_mul_right hcω (w ω * w ω)
        _ = (c : ℝ≥0∞) := by
              rw [hηLω, hwval]
              have hcancel : (L ω)⁻¹ * L ω = 1 := ENNReal.inv_mul_cancel hpos htop
              calc
                ((L ω)⁻¹ * (L ω)⁻¹) * ((c : ℝ≥0∞) * L ω ^ 2)
                    = (c : ℝ≥0∞) * (((L ω)⁻¹ * L ω) * ((L ω)⁻¹ * L ω)) := by ring
                _ = (c : ℝ≥0∞) := by rw [hcancel, mul_one, mul_one]
    · have hw0 : w ω = 0 := by simp [w, hω]
      simp [hw0]
  have hE2 : ∫⁻ ω, (w ω * ξE ω) ^ 2 ∂P ≤ (c : ℝ≥0∞) * P G := by
    have hint1 : ∫⁻ ω, (w ω * ξE ω) ^ 2 ∂P =
        ∫⁻ ω, (w ω * w ω) * ξE ω ^ 2 ∂P := by
      congr 1
      funext ω
      ring
    have hint2 : ∫⁻ ω, G.indicator (fun _ => (c : ℝ≥0∞)) ω ∂P = (c : ℝ≥0∞) * P G := by
      rw [lintegral_indicator hGm, setLIntegral_const]
    calc
      ∫⁻ ω, (w ω * ξE ω) ^ 2 ∂P
          = ∫⁻ ω, (w ω * w ω) * ξE ω ^ 2 ∂P := hint1
      _ = ∫⁻ ω, (w ω * w ω) * P⁻[fun ω => (ξ ω : ℝ≥0∞) ^ 2 | 𝓕] ω ∂P := hpull2.symm
      _ ≤ ∫⁻ ω, G.indicator (fun _ => (c : ℝ≥0∞)) ω ∂P := lintegral_mono_ae hcond_bound
      _ = (c : ℝ≥0∞) * P G := hint2
  have hE2G : ∫⁻ ω in G, (w ω * ξE ω) ^ 2 ∂P ≤ (c : ℝ≥0∞) * P G :=
    (setLIntegral_le_lintegral G _).trans hE2
  have hA_sub : A ⊆ {ω | r / 2 < ξ ω} := by
    intro ω hω
    have hG : (r : ℝ≥0∞) < L ω := hω.1
    have hB : L ω / 2 < ξE ω := hω.2
    have hlt : (r : ℝ≥0∞) / 2 < ξE ω :=
      (ENNReal.div_lt_div_right (by norm_num) (by norm_num) hG).trans hB
    have hcast : ((r / 2 : ℝ≥0) : ℝ≥0∞) = (r : ℝ≥0∞) / 2 := by
      push_cast
      norm_num
    exact (ENNReal.coe_lt_coe).mp (by rw [hcast]; exact hlt)
  have hPA_le : P A ≤ P {ω | r / 2 < ξ ω} := measure_mono hA_sub
  have hsquare_bound :
      (P G / 2) ^ 2 ≤ ((c : ℝ≥0∞) * P G) * P {ω | r / 2 < ξ ω} := by
    calc
      (P G / 2) ^ 2 ≤ (∫⁻ ω in A, w ω * ξE ω ∂P) ^ 2 :=
        pow_le_pow_left₀ zero_le hhalf 2
      _ ≤ (∫⁻ ω in A, (w ω * ξE ω) ^ 2 ∂P) * P A := hcs
      _ ≤ (∫⁻ ω in G, (w ω * ξE ω) ^ 2 ∂P) * P A :=
        mul_le_mul_left hA_le_G (P A)
      _ ≤ ((c : ℝ≥0∞) * P G) * P A := mul_le_mul_left hE2G (P A)
      _ ≤ ((c : ℝ≥0∞) * P G) * P {ω | r / 2 < ξ ω} :=
        mul_le_mul_right hPA_le _
  have hmain : P G ≤ 4 * (c : ℝ≥0∞) * P {ω | r / 2 < ξ ω} := by
    by_cases ha : P G = 0
    · simp [ha]
    have ha_top : P G ≠ ∞ := measure_ne_top P G
    have ha_half : P G / 2 ≠ 0 := by
      intro h0
      apply ha
      have hsum := ENNReal.add_halves (P G)
      rw [h0, zero_add] at hsum
      exact hsum.symm
    have htop : P G / 2 ≠ ∞ := ENNReal.div_ne_top ha_top (by norm_num)
    have hre : (P G / 2) * (P G / 2) ≤
        (P G / 2) * (2 * ((c : ℝ≥0∞) * P {ω | r / 2 < ξ ω})) := by
      have h1 : (P G / 2) * (P G / 2) ≤
          ((c : ℝ≥0∞) * P G) * P {ω | r / 2 < ξ ω} := by
        simpa [pow_two] using hsquare_bound
      have h2 : ((c : ℝ≥0∞) * P G) * P {ω | r / 2 < ξ ω} =
          (P G / 2) * ((c : ℝ≥0∞) * P {ω | r / 2 < ξ ω} +
            (c : ℝ≥0∞) * P {ω | r / 2 < ξ ω}) := by
        have hsum : P G / 2 + P G / 2 = P G := ENNReal.add_halves (P G)
        calc
          ((c : ℝ≥0∞) * P G) * P {ω | r / 2 < ξ ω}
              = ((c : ℝ≥0∞) * (P G / 2 + P G / 2)) * P {ω | r / 2 < ξ ω} := by
                rw [hsum]
          _ = (P G / 2) * ((c : ℝ≥0∞) * P {ω | r / 2 < ξ ω} +
              (c : ℝ≥0∞) * P {ω | r / 2 < ξ ω}) := by ring
      have h3 : (P G / 2) * ((c : ℝ≥0∞) * P {ω | r / 2 < ξ ω} +
            (c : ℝ≥0∞) * P {ω | r / 2 < ξ ω}) =
          (P G / 2) * (2 * ((c : ℝ≥0∞) * P {ω | r / 2 < ξ ω})) := by
        congr 1
        rw [two_mul]
      rw [h2, h3] at h1
      exact h1
    have hale : P G / 2 ≤ 2 * ((c : ℝ≥0∞) * P {ω | r / 2 < ξ ω}) :=
      (ENNReal.mul_le_mul_iff_right ha_half htop).mp hre
    calc
      P G = P G / 2 + P G / 2 := (ENNReal.add_halves (P G)).symm
      _ ≤ 2 * ((c : ℝ≥0∞) * P {ω | r / 2 < ξ ω}) +
            2 * ((c : ℝ≥0∞) * P {ω | r / 2 < ξ ω}) := add_le_add hale hale
      _ = 4 * (c : ℝ≥0∞) * P {ω | r / 2 < ξ ω} := by ring
  rwa [hGP]

/-- The complement of a closed ball in `ℝ≥0` is the tail above its real radius. -/
private theorem closedBall_compl_nnreal (r : ℝ) :
    (Metric.closedBall (0 : ℝ≥0) r)ᶜ = {x : ℝ≥0 | r < (x : ℝ)} := by
  ext x
  simp [Metric.mem_closedBall, NNReal.dist_eq, not_le]

/-- [kallenberg2021], Lemma 27.13: let `ξ_i ≥ 0` be random variables and `𝓕_i` σ-fields such that
almost surely `E (ξ_i² | 𝓕_i) ≤ c η_i² < ∞`, where `η_i = E (ξ_i | 𝓕_i)`. If the family `(ξ_i)` is
tight, then so is `(η_i)`. The conditional expectations are in `[0, ∞]`, since `ξ_i` need not be
integrable; the hypothesis `hη` says that `η_i` is a finite version. The index set is arbitrary, and
each `ξ_i` has its own probability space. The book assumes `c > 0`; the case `c = 0` is trivial. -/
theorem isTightMeasureSet_condLExp_of_sq_le {ι : Type*} {Ω : ι → Type*} {𝓕 m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure[m i] (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] (h𝓕 : ∀ i, 𝓕 i ≤ m i) {ξ η : ∀ i, Ω i → ℝ≥0}
    (hξ : ∀ i, Measurable[m i] (ξ i)) (hη : ∀ i, (fun ω ↦ (η i ω : ℝ≥0∞)) =ᵐ[P i] (P i)⁻[fun ω ↦ (ξ i ω : ℝ≥0∞) | 𝓕 i]) {c : ℝ≥0}
    (hc : ∀ i, (P i)⁻[fun ω ↦ (ξ i ω : ℝ≥0∞) ^ 2 | 𝓕 i] ≤ᵐ[P i] fun ω ↦ (c : ℝ≥0∞) * (η i ω : ℝ≥0∞) ^ 2)
    (hT : IsTightMeasureSet (Set.range fun i ↦ (P i).map (ξ i))) : IsTightMeasureSet (Set.range fun i ↦ (P i).map (η i)) := by
  have hclosed : ∀ r : ℝ, (Metric.closedBall (0 : ℝ≥0) r)ᶜ = {x : ℝ≥0 | r < (x : ℝ)} :=
    Kallenberg.Internal.Exchangeability.closedBall_compl_nnreal
  have hTtail : Tendsto (fun r : ℝ => ⨆ i, (P i).map (ξ i) {x : ℝ≥0 | r < (x : ℝ)}) atTop (𝓝 0) := by
    have h := (isTightMeasureSet_iff_tendsto_measure_compl_closedBall (0 : ℝ≥0)).mp hT
    simp_rw [hclosed, iSup_range] at h
    exact h
  have hslow : Tendsto (fun r : ℝ => ⨆ i, (P i).map (η i) {x : ℝ≥0 | r < (x : ℝ)}) atTop (𝓝 0) := by
    have hbound : ∀ᶠ r : ℝ in atTop,
        (⨆ i, (P i).map (η i) {x : ℝ≥0 | r < (x : ℝ)}) ≤
          4 * (c : ℝ≥0∞) * (⨆ i, (P i).map (ξ i) {x : ℝ≥0 | r / 2 < (x : ℝ)}) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      refine iSup_le fun i => ?_
      let R : ℝ≥0 := ⟨r, hr⟩
      have hR2 : ((R / 2 : ℝ≥0) : ℝ) = r / 2 := by
        rw [NNReal.coe_div, NNReal.coe_two]
        rfl
      have hηaem : AEMeasurable[m i] (η i) (P i) := by
        have hLm : Measurable[m i] (P i)⁻[fun ω => (ξ i ω : ℝ≥0∞) | 𝓕 i] :=
          (measurable_condLExp (𝓕 i) (P i) _).mono (h𝓕 i) le_rfl
        have hηEae : AEMeasurable[m i] (fun ω => (η i ω : ℝ≥0∞)) (P i) :=
          hLm.aemeasurable.congr (hη i).symm
        exact aemeasurable_coe_nnreal_ennreal_iff.mp hηEae
      have hsetη : {x : ℝ≥0 | r < (x : ℝ)} = {x : ℝ≥0 | R < x} := by
        ext x
        change (R : ℝ) < (x : ℝ) ↔ R < x
        exact NNReal.coe_lt_coe
      have hsetξ : {x : ℝ≥0 | r / 2 < (x : ℝ)} = {x : ℝ≥0 | R / 2 < x} := by
        ext x
        rw [← hR2]
        exact NNReal.coe_lt_coe
      have hmapη : (P i).map (η i) {x : ℝ≥0 | r < (x : ℝ)} =
          P i {ω | R < η i ω} := by
        rw [hsetη]
        simpa [Set.Ioi] using
          Measure.map_apply_of_aemeasurable hηaem (measurableSet_Ioi (a := R))
      have hsingle := Kallenberg.Internal.Exchangeability.measure_lt_le_of_condLExp_sq_le
        (h𝓕 i) (P i) (hξ i) (hη i) (hc i) R
      have hmapξ : P i {ω | R / 2 < ξ i ω} =
          (P i).map (ξ i) {x : ℝ≥0 | R / 2 < x} := by
        simpa [Set.Ioi] using
          (Measure.map_apply (hξ i) (measurableSet_Ioi (a := R / 2))).symm
      calc
        (P i).map (η i) {x : ℝ≥0 | r < (x : ℝ)}
            = P i {ω | R < η i ω} := hmapη
        _ ≤ 4 * (c : ℝ≥0∞) * P i {ω | R / 2 < ξ i ω} := hsingle
        _ = 4 * (c : ℝ≥0∞) * (P i).map (ξ i) {x : ℝ≥0 | R / 2 < x} := by rw [hmapξ]
        _ = 4 * (c : ℝ≥0∞) * (P i).map (ξ i) {x : ℝ≥0 | r / 2 < (x : ℝ)} := by
              rw [← hsetξ]
        _ ≤ 4 * (c : ℝ≥0∞) * (⨆ j, (P j).map (ξ j) {x : ℝ≥0 | r / 2 < (x : ℝ)}) := by
              exact mul_le_mul_right
                (le_iSup (fun j => (P j).map (ξ j) {x : ℝ≥0 | r / 2 < (x : ℝ)}) i)
                (4 * (c : ℝ≥0∞))
    have hcomp : Tendsto (fun r : ℝ =>
          ⨆ i, (P i).map (ξ i) {x : ℝ≥0 | r / 2 < (x : ℝ)}) atTop (𝓝 0) :=
      hTtail.comp (Filter.tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    have hupper : Tendsto (fun r : ℝ =>
          4 * (c : ℝ≥0∞) * (⨆ i, (P i).map (ξ i) {x : ℝ≥0 | r / 2 < (x : ℝ)})) atTop (𝓝 0) := by
      have hconst_top : (4 * (c : ℝ≥0∞)) ≠ ∞ := by
        exact ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top
      have h := ENNReal.Tendsto.const_mul hcomp (Or.inr hconst_top)
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ => zero_le) hbound
  rw [isTightMeasureSet_iff_tendsto_measure_compl_closedBall (0 : ℝ≥0)]
  simp_rw [hclosed]
  simp_rw [iSup_range]
  exact hslow

end Kallenberg.Internal.Exchangeability
