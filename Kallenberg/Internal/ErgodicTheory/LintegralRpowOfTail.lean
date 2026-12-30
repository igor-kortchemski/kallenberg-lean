/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Kallenberg.Internal.ErgodicTheory.Base

/-! # From a tail estimate to an inequality in `L^p`

If `r P{X > 2r} ≤ ∫_{Y > r} Y` for every `r ≥ 0`, then `∫ X^p ≤ C ∫ Y^p` for every `p > 1`, with a
constant that depends only on `p`: see `lintegral_rpow_le_of_tail`. This is how the maximal ergodic
lemma gives the maximum inequality in `L^p`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

/-! ### One-dimensional integrals -/

/-- The power `x^p`, for `p > 1`, is at most `2^p` times the integral of `t^(p-1)` over `0 < t < x`.
-/
private theorem rpow_le_integral_indicator (x : ℝ≥0∞) {p : ℝ} (hp : 1 < p) :
    x ^ p ≤ ENNReal.ofReal (2 ^ p) *
      ∫⁻ t in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (t ^ (p - 1)) *
          ({t : ℝ | ENNReal.ofReal t < x}.indicator (fun _ => (1 : ℝ≥0∞)) t) ∂volume := by
  by_cases hx : x = ⊤
  · subst hx
    let g : ℝ → ℝ≥0∞ := fun t =>
      ENNReal.ofReal (t ^ (p - 1)) *
        ({t : ℝ | ENNReal.ofReal t < (⊤ : ℝ≥0∞)}.indicator (fun _ => (1 : ℝ≥0∞)) t)
    have hle : (∫⁻ t in Set.Ioi (1 : ℝ), (1 : ℝ≥0∞) ∂volume) ≤
        ∫⁻ t in Set.Ioi (1 : ℝ), g t ∂volume := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
      have ht1 : (1 : ℝ) ≤ t := le_of_lt ht
      have hpow : (1 : ℝ) ≤ t ^ (p - 1) := by
        simpa using Real.rpow_le_rpow zero_le_one ht1 (by linarith : 0 ≤ p - 1)
      have hind : ({t : ℝ | ENNReal.ofReal t < (⊤ : ℝ≥0∞)}.indicator (fun _ => (1 : ℝ≥0∞)) t) = 1 := by
        simp
      dsimp only [g]
      rw [hind, mul_one]
      simpa using ENNReal.ofReal_le_ofReal hpow
    have hvol1 : (∫⁻ t in Set.Ioi (1 : ℝ), (1 : ℝ≥0∞) ∂volume) = ⊤ := by
      rw [setLIntegral_one, Real.volume_Ioi]
    have hL : ∫⁻ t in Set.Ioi (0 : ℝ), g t ∂volume = ⊤ := by
      have hstep : (⊤ : ℝ≥0∞) ≤ ∫⁻ t in Set.Ioi (0 : ℝ), g t ∂volume := by
        rw [← hvol1]
        exact hle.trans (lintegral_mono_set (Set.Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1)))
      exact top_le_iff.mp hstep
    change (⊤ : ℝ≥0∞) ^ p ≤ ENNReal.ofReal (2 ^ p) *
      ∫⁻ t in Set.Ioi (0 : ℝ), g t ∂volume
    rw [hL, ENNReal.mul_top]
    · simp [ENNReal.top_rpow_of_pos (by linarith : 0 < p)]
    · have hpos : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos (by norm_num) p
      exact ne_of_gt (ENNReal.ofReal_pos.mpr hpos)
  have hx_ne_top : x ≠ ⊤ := hx
  let a : ℝ := x.toReal
  have hax : ENNReal.ofReal a = x := ENNReal.ofReal_toReal hx_ne_top
  have ha_nonneg : 0 ≤ a := ENNReal.toReal_nonneg
  by_cases ha0 : a = 0
  · have hx0 : x = 0 := by rw [← hax, ha0]; simp
    rw [hx0]
    simp [ENNReal.zero_rpow_of_pos (by linarith : 0 < p)]
  have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha0)
  let S : Set ℝ := {t : ℝ | ENNReal.ofReal t < x}
  let g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (p - 1)) * S.indicator (fun _ => (1 : ℝ≥0∞)) t
  have hlow1 : ENNReal.ofReal ((a / 2) ^ (p - 1)) * volume (Set.Ioo (a / 2) a) ≤
      ∫⁻ t in Set.Ioo (a / 2) a, g t ∂volume := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
    have ht_pos : 0 < t := lt_trans (by positivity) ht.1
    have hta : t < a := ht.2
    have hmemS : t ∈ S := by
      change ENNReal.ofReal t < x
      rw [← hax]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht_pos.le).mpr hta
    have hpow : (a / 2) ^ (p - 1) ≤ t ^ (p - 1) :=
      Real.rpow_le_rpow (by positivity) ht.1.le (by linarith : 0 ≤ p - 1)
    dsimp only [g]
    rw [Set.indicator_of_mem hmemS, mul_one]
    exact ENNReal.ofReal_le_ofReal hpow
  have hlow2 : (∫⁻ t in Set.Ioo (a / 2) a, g t ∂volume) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), g t ∂volume :=
    lintegral_mono_set (fun t ht => lt_trans (by positivity : (0 : ℝ) < a / 2) ht.1)
  have hvol : volume (Set.Ioo (a / 2) a) = ENNReal.ofReal (a / 2) := by
    rw [Real.volume_Ioo]
    congr 1
    ring
  have hlow : ENNReal.ofReal ((a / 2) ^ (p - 1)) * ENNReal.ofReal (a / 2) ≤
      ∫⁻ t in Set.Ioi (0 : ℝ), g t ∂volume := by
    rw [← hvol]
    exact hlow1.trans hlow2
  have hlb_eq : ENNReal.ofReal ((a / 2) ^ (p - 1)) * ENNReal.ofReal (a / 2) =
      ENNReal.ofReal ((a / 2) ^ p) := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) (p - 1))]
    congr 1
    have hx : (0 : ℝ) < a / 2 := by positivity
    calc
      (a / 2) ^ (p - 1) * (a / 2) = (a / 2) ^ (p - 1) * (a / 2) ^ (1 : ℝ) := by
        rw [Real.rpow_one]
      _ = (a / 2) ^ ((p - 1) + 1) := (Real.rpow_add hx _ _).symm
      _ = (a / 2) ^ p := by
        congr 1
        ring
  have htarget : x ^ p = ENNReal.ofReal (a ^ p) := by
    rw [← hax, ENNReal.ofReal_rpow_of_nonneg ha_nonneg (by linarith : 0 ≤ p)]
  calc
    x ^ p = ENNReal.ofReal (a ^ p) := htarget
    _ = ENNReal.ofReal (2 ^ p) * ENNReal.ofReal ((a / 2) ^ p) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p)]
        congr 1
        rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity : 0 ≤ a / 2)]
        have h2a : 2 * (a / 2) = a := by ring
        rw [h2a]
    _ = ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal ((a / 2) ^ (p - 1)) * ENNReal.ofReal (a / 2)) := by
        rw [hlb_eq]
    _ ≤ ENNReal.ofReal (2 ^ p) * ∫⁻ t in Set.Ioi (0 : ℝ), g t ∂volume := by
        gcongr

/-- For a finite `y`, the integral of `t^(p-2)` over `0 < t < 2 y` is `(2 y)^(p-1) / (p-1)`. -/
private theorem lintegral_rpow_halflt_eq (p : ℝ) (hp : 1 < p) {y : ℝ≥0∞} (hy : y ≠ ⊤) :
    ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (p - 2)) *
        ({t : ℝ | ENNReal.ofReal (t / 2) < y}.indicator (fun _ => (1 : ℝ≥0∞)) t) ∂volume =
      ENNReal.ofReal ((2 * y.toReal) ^ (p - 1) / (p - 1)) := by
  let b : ℝ := 2 * y.toReal
  have hy_eq : ENNReal.ofReal y.toReal = y := ENNReal.ofReal_toReal hy
  have hb_nonneg : 0 ≤ b := by dsimp [b]; positivity
  have hset : {t : ℝ | ENNReal.ofReal (t / 2) < y} ∩ Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) b := by
    ext t
    constructor
    · rintro ⟨htS, ht0⟩
      change ENNReal.ofReal (t / 2) < y at htS
      rw [Set.mem_Ioi] at ht0
      have hhalf_nonneg : 0 ≤ t / 2 := by linarith
      have hlt_real : t / 2 < y.toReal := by
        rw [← hy_eq] at htS
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hhalf_nonneg).mp htS
      exact ⟨ht0, by dsimp [b]; linarith⟩
    · rintro ⟨ht0, htb⟩
      refine ⟨?_, ht0⟩
      change ENNReal.ofReal (t / 2) < y
      rw [← hy_eq]
      have hhalf_nonneg : 0 ≤ t / 2 := by linarith
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hhalf_nonneg).mpr (by dsimp [b] at htb; linarith)
  have hind_eq : ∀ t : ℝ,
      ENNReal.ofReal (t ^ (p - 2)) *
          ({t : ℝ | ENNReal.ofReal (t / 2) < y}.indicator (fun _ => (1 : ℝ≥0∞)) t) =
        ({t : ℝ | ENNReal.ofReal (t / 2) < y}.indicator
          (fun t => ENNReal.ofReal (t ^ (p - 2))) t) := by
    intro t
    by_cases h : t ∈ {t : ℝ | ENNReal.ofReal (t / 2) < y}
    · simp [h]
    · simp [h]
  have h1 : ∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (p - 2)) *
        ({t : ℝ | ENNReal.ofReal (t / 2) < y}.indicator (fun _ => (1 : ℝ≥0∞)) t) ∂volume =
      ∫⁻ t in Set.Ioo (0 : ℝ) b, ENNReal.ofReal (t ^ (p - 2)) ∂volume := by
    simp_rw [hind_eq]
    have hSmeas : MeasurableSet {t : ℝ | ENNReal.ofReal (t / 2) < y} := by
      exact measurableSet_lt
        (ENNReal.measurable_ofReal.comp (measurable_id.div_const 2)) measurable_const
    rw [setLIntegral_indicator hSmeas]
    rw [hset]
  rw [h1]
  have hInt_Ioc : IntegrableOn (fun t : ℝ => t ^ (p - 2)) (Set.Ioc (0 : ℝ) b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb_nonneg).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < p - 2))
  have hInt_Ioo : IntegrableOn (fun t : ℝ => t ^ (p - 2)) (Set.Ioo (0 : ℝ) b) volume :=
    (integrableOn_Ioc_iff_integrableOn_Ioo (f := fun t : ℝ => t ^ (p - 2))).mp hInt_Ioc
  have hL_eq : ∫⁻ t in Set.Ioo (0 : ℝ) b, ENNReal.ofReal (t ^ (p - 2)) ∂volume =
      ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) b, t ^ (p - 2) ∂volume) := by
    symm
    have hnn : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) b), (0 : ℝ) ≤ t ^ (p - 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Real.rpow_nonneg (le_of_lt ht.1) (p - 2)
    exact ofReal_integral_eq_lintegral_ofReal hInt_Ioo hnn
  have hInt_val : ∫ t in Set.Ioo (0 : ℝ) b, t ^ (p - 2) ∂volume = b ^ (p - 1) / (p - 1) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb_nonneg]
    rw [integral_rpow (Or.inl (by linarith : -1 < p - 2))]
    have hexp : p - 2 + 1 = p - 1 := by ring
    rw [hexp, Real.zero_rpow (by linarith : p - 1 ≠ 0), sub_zero]
  rw [hL_eq, hInt_val]

/-! ### The constant -/

/-- A nonnegative constant depending only on `p`, used in `lintegral_rpow_le_of_tail`. -/
noncomputable def maximalRpowConstant (p : ℝ) : ℝ≥0 :=
  Real.toNNReal (max 2 (2 ^ (2 * p) / (p - 1)))

private theorem maximalRpowConstant_coe (p : ℝ) :
    (maximalRpowConstant p : ℝ) = max 2 (2 ^ (2 * p) / (p - 1)) := by
  unfold maximalRpowConstant
  exact Real.coe_toNNReal _ (le_trans zero_le_two (le_max_left _ _))

private theorem maximalRpowConstant_pos (p : ℝ) : 0 < maximalRpowConstant p := by
  apply NNReal.coe_pos.mp
  rw [maximalRpowConstant_coe]
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_left _ _)

private theorem le_maximalRpowConstant (p : ℝ) :
    ENNReal.ofReal (2 ^ (2 * p) / (p - 1)) ≤ (maximalRpowConstant p : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_coe_nnreal, maximalRpowConstant_coe]
  exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

/-! ### The inequality -/

/-- For a finite `y ≥ 0`, the second inner integral in the `L^p` estimate is
`y (2 y)^{p-1} / (p-1) = (2^{p-1} / (p-1)) y^p`. -/
private theorem mul_rpow_halflt_eq {p : ℝ} (hp : 1 < p) {y : ℝ≥0∞} (hy : y ≠ ⊤) :
    y * ENNReal.ofReal ((2 * y.toReal) ^ (p - 1) / (p - 1)) =
      ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) * y ^ p := by
  let a : ℝ := y.toReal
  have hya : ENNReal.ofReal a = y := ENNReal.ofReal_toReal hy
  have ha_nonneg : 0 ≤ a := ENNReal.toReal_nonneg
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  by_cases ha0 : a = 0
  · have hy0 : y = 0 := by rw [← hya, ha0]; simp
    rw [hy0]
    simp [ENNReal.zero_rpow_of_pos hp_pos]
  have ha_pos : 0 < a := lt_of_le_of_ne ha_nonneg (Ne.symm ha0)
  have hleft : y * ENNReal.ofReal ((2 * y.toReal) ^ (p - 1) / (p - 1)) =
      ENNReal.ofReal (a * ((2 * a) ^ (p - 1) / (p - 1))) := by
    rw [← hya]
    simp_rw [ENNReal.toReal_ofReal ha_nonneg]
    rw [ENNReal.ofReal_mul ha_nonneg]
  have hright : ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) * y ^ p =
      ENNReal.ofReal ((2 ^ (p - 1) / (p - 1)) * a ^ p) := by
    have hc_nonneg : 0 ≤ 2 ^ (p - 1) / (p - 1) := by
      have hnum : 0 ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_nonneg (by norm_num) (p - 1)
      exact div_nonneg hnum hp1_pos.le
    rw [← hya]
    calc
      ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) * (ENNReal.ofReal a) ^ p
          = ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) * ENNReal.ofReal (a ^ p) := by
              rw [ENNReal.ofReal_rpow_of_nonneg ha_nonneg hp_pos.le]
      _ = ENNReal.ofReal ((2 ^ (p - 1) / (p - 1)) * a ^ p) := by
              rw [ENNReal.ofReal_mul hc_nonneg]
  rw [hleft, hright]
  congr 1
  have hmul : (2 * a) ^ (p - 1) = 2 ^ (p - 1) * a ^ (p - 1) :=
    Real.mul_rpow (by norm_num) ha_nonneg
  have hsum : a * a ^ (p - 1) = a ^ p := by
    calc
      a * a ^ (p - 1) = a ^ (1 : ℝ) * a ^ (p - 1) := by rw [Real.rpow_one]
      _ = a ^ (1 + (p - 1)) := (Real.rpow_add ha_pos 1 (p - 1)).symm
      _ = a ^ p := by
            congr 1
            ring
  rw [hmul]
  calc
    a * (2 ^ (p - 1) * a ^ (p - 1) / (p - 1))
        = (2 ^ (p - 1) / (p - 1)) * (a * a ^ (p - 1)) := by ring
    _ = (2 ^ (p - 1) / (p - 1)) * a ^ p := by rw [hsum]

/-- Integration of a tail estimate, in `L^p`: if `r P{X > 2r} ≤ ∫_{Y > r} Y` for every
`r ≥ 0`, then `∫ X^p ≤ C_p ∫ Y^p` for every `p > 1`, with a constant depending only on `p`. -/
theorem lintegral_rpow_le_of_tail {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [SFinite P] {X Y : Ω → ℝ≥0∞} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hH : ∀ r : ℝ≥0, (r : ℝ≥0∞) * P {ω | (2 * (r : ℝ≥0∞)) < X ω} ≤
      ∫⁻ ω in {ω | (r : ℝ≥0∞) < Y ω}, Y ω ∂P)
    {p : ℝ} (hp : 1 < p) :
    ∫⁻ ω, X ω ^ p ∂P ≤ maximalRpowConstant p * ∫⁻ ω, Y ω ^ p ∂P := by
  by_cases hYint : (∫⁻ ω, Y ω ^ p ∂P) = ⊤
  · rw [hYint, ENNReal.mul_top]
    · exact le_top
    · exact ne_of_gt (ENNReal.coe_pos.mpr (maximalRpowConstant_pos p))
  have hYint_ne : (∫⁻ ω, Y ω ^ p ∂P) ≠ ⊤ := hYint
  have hY_lt : ∀ᵐ ω ∂P, Y ω ^ p < ⊤ := ae_lt_top' (hY.pow_const p) hYint_ne
  have hY_ae_fin : ∀ᵐ ω ∂P, Y ω ≠ ⊤ := by
    filter_upwards [hY_lt] with ω hω htop
    rw [htop] at hω
    simp [ENNReal.top_rpow_of_pos (by linarith : (0 : ℝ) < p)] at hω
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F2 : Ω × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (z.2 ^ (p - 1)) *
      ({z : Ω × ℝ | ENNReal.ofReal z.2 < X z.1}.indicator (fun _ => (1 : ℝ≥0∞)) z)
  have hSetF : NullMeasurableSet {z : Ω × ℝ | ENNReal.ofReal z.2 < X z.1} (P.prod volume) :=
    nullMeasurableSet_lt ((ENNReal.measurable_ofReal.comp measurable_snd).aemeasurable) hX.comp_fst
  have hIndF : AEMeasurable
      (fun z : Ω × ℝ => ({z : Ω × ℝ | ENNReal.ofReal z.2 < X z.1}.indicator
        (fun _ => (1 : ℝ≥0∞)) z)) (P.prod volume) :=
    aemeasurable_const.indicator₀ hSetF
  have hPowF : Measurable (fun z : Ω × ℝ => ENNReal.ofReal (z.2 ^ (p - 1))) :=
    ENNReal.measurable_ofReal.comp (measurable_snd.pow_const (p - 1))
  have hF2_aemeas : AEMeasurable F2 (P.prod volume) := hPowF.aemeasurable.mul hIndF
  have hF2_res : AEMeasurable F2 (P.prod ν) := by
    refine hF2_aemeas.mono_measure ?_
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hF2_cur : AEMeasurable (Function.uncurry fun ω t => F2 (ω, t)) (P.prod ν) := by
    have hfun : Function.uncurry (fun ω t => F2 (ω, t)) = F2 := by
      funext z
      rfl
    rw [hfun]
    exact hF2_res
  have hInner_ae : AEMeasurable (fun ω => ∫⁻ t, F2 (ω, t) ∂ν) P :=
    hF2_res.lintegral_prod_right'
  have hstep1 : ∫⁻ ω, X ω ^ p ∂P ≤
      ENNReal.ofReal (2 ^ p) * ∫⁻ ω, ∫⁻ t, F2 (ω, t) ∂ν ∂P := by
    calc
      ∫⁻ ω, X ω ^ p ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal (2 ^ p) * ∫⁻ t, F2 (ω, t) ∂ν ∂P := by
              refine lintegral_mono fun ω => ?_
              exact rpow_le_integral_indicator (X ω) hp
      _ = ENNReal.ofReal (2 ^ p) * ∫⁻ ω, ∫⁻ t, F2 (ω, t) ∂ν ∂P :=
              lintegral_const_mul'' _ hInner_ae
  have hInner_eq : ∀ t : ℝ, ∫⁻ ω, F2 (ω, t) ∂P =
      ENNReal.ofReal (t ^ (p - 1)) * P {ω | ENNReal.ofReal t < X ω} := by
    intro t
    let S : Set Ω := {ω | ENNReal.ofReal t < X ω}
    have hS : NullMeasurableSet S P := nullMeasurableSet_lt aemeasurable_const hX
    have hInd : AEMeasurable (fun ω => S.indicator (fun _ => (1 : ℝ≥0∞)) ω) P :=
      aemeasurable_const.indicator₀ hS
    calc
      ∫⁻ ω, F2 (ω, t) ∂P
          = ∫⁻ ω, ENNReal.ofReal (t ^ (p - 1)) *
              (S.indicator (fun _ => (1 : ℝ≥0∞)) ω) ∂P := by
              refine lintegral_congr fun ω => ?_
              by_cases h : ENNReal.ofReal t < X ω
              · have hmem : (ω, t) ∈ {z : Ω × ℝ | ENNReal.ofReal z.2 < X z.1} := h
                have hS : ω ∈ S := h
                dsimp only [F2]
                rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hS]
              · have hmem : (ω, t) ∉ {z : Ω × ℝ | ENNReal.ofReal z.2 < X z.1} := h
                have hS : ω ∉ S := h
                dsimp only [F2]
                rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hS]
      _ = ENNReal.ofReal (t ^ (p - 1)) *
            ∫⁻ ω, S.indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P :=
              lintegral_const_mul'' _ hInd
      _ = ENNReal.ofReal (t ^ (p - 1)) * P S := by
              congr 1
              rw [lintegral_indicator₀ hS (fun _ => (1 : ℝ≥0∞)), setLIntegral_one]
  have hTail : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (t ^ (p - 1)) * P {ω | ENNReal.ofReal t < X ω} ≤
        ENNReal.ofReal (t ^ (p - 2)) *
          (2 * ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) := by
    intro t ht
    let r : ℝ≥0 := Real.toNNReal (t / 2)
    have hr_real : (r : ℝ) = t / 2 := Real.coe_toNNReal (t / 2) (by positivity)
    have hr_enn : (r : ℝ≥0∞) = ENNReal.ofReal (t / 2) := by
      rw [← ENNReal.ofReal_coe_nnreal, hr_real]
    have htwo_half : (2 : ℝ≥0∞) * ENNReal.ofReal (t / 2) = ENNReal.ofReal t := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring
    have htwo_r : (2 * (r : ℝ≥0∞)) = ENNReal.ofReal t := by
      rw [hr_enn, htwo_half]
    have hH' := hH r
    rw [htwo_r] at hH'
    rw [hr_enn] at hH'
    have hstep : ENNReal.ofReal t * P {ω | ENNReal.ofReal t < X ω} ≤
        2 * ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P := by
      calc
        ENNReal.ofReal t * P {ω | ENNReal.ofReal t < X ω}
            = (2 * ENNReal.ofReal (t / 2)) * P {ω | ENNReal.ofReal t < X ω} := by rw [htwo_half]
        _ = 2 * (ENNReal.ofReal (t / 2) * P {ω | ENNReal.ofReal t < X ω}) := by ring
        _ ≤ 2 * ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P := by
            gcongr
    have hpow_eq : ENNReal.ofReal (t ^ (p - 1)) =
        ENNReal.ofReal (t ^ (p - 2)) * ENNReal.ofReal t := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le (p - 2))]
      congr 1
      have hrpow : t ^ (p - 1) = t ^ (p - 2) * t := by
        calc
          t ^ (p - 1) = t ^ ((p - 2) + 1) := by
            congr 1
            ring
          _ = t ^ (p - 2) * t ^ (1 : ℝ) := Real.rpow_add ht (p - 2) 1
          _ = t ^ (p - 2) * t := by rw [Real.rpow_one]
      exact hrpow
    calc
      ENNReal.ofReal (t ^ (p - 1)) * P {ω | ENNReal.ofReal t < X ω}
          = (ENNReal.ofReal (t ^ (p - 2)) * ENNReal.ofReal t) *
              P {ω | ENNReal.ofReal t < X ω} := by rw [hpow_eq]
      _ = ENNReal.ofReal (t ^ (p - 2)) *
            (ENNReal.ofReal t * P {ω | ENNReal.ofReal t < X ω}) := by ring
      _ ≤ ENNReal.ofReal (t ^ (p - 2)) *
            (2 * ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) := by gcongr
  have hswap1 : ∫⁻ ω, ∫⁻ t, F2 (ω, t) ∂ν ∂P =
      ∫⁻ t, ∫⁻ ω, F2 (ω, t) ∂P ∂ν :=
    lintegral_lintegral_swap hF2_cur
  let H2 : Ω × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (z.2 ^ (p - 2)) *
      ({z : Ω × ℝ | ENNReal.ofReal (z.2 / 2) < Y z.1}.indicator (fun _ => (1 : ℝ≥0∞)) z) *
      Y z.1
  have hSetH : NullMeasurableSet {z : Ω × ℝ | ENNReal.ofReal (z.2 / 2) < Y z.1} (P.prod volume) :=
    nullMeasurableSet_lt
      ((ENNReal.measurable_ofReal.comp (measurable_snd.div_const 2)).aemeasurable) hY.comp_fst
  have hIndH : AEMeasurable
      (fun z : Ω × ℝ => ({z : Ω × ℝ | ENNReal.ofReal (z.2 / 2) < Y z.1}.indicator
        (fun _ => (1 : ℝ≥0∞)) z)) (P.prod volume) :=
    aemeasurable_const.indicator₀ hSetH
  have hPowH : Measurable (fun z : Ω × ℝ => ENNReal.ofReal (z.2 ^ (p - 2))) :=
    ENNReal.measurable_ofReal.comp (measurable_snd.pow_const (p - 2))
  have hH2_aemeas : AEMeasurable H2 (P.prod volume) :=
    (hPowH.aemeasurable.mul hIndH).mul hY.comp_fst
  have hH2_res : AEMeasurable H2 (P.prod ν) := by
    refine hH2_aemeas.mono_measure ?_
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hH2_cur : AEMeasurable (Function.uncurry fun ω t => H2 (ω, t)) (P.prod ν) := by
    have hfun : Function.uncurry (fun ω t => H2 (ω, t)) = H2 := by
      funext z
      rfl
    rw [hfun]
    exact hH2_res
  have hH2_inner_ae : AEMeasurable (fun t => ∫⁻ ω, H2 (ω, t) ∂P) ν :=
    hH2_res.lintegral_prod_left'
  have hInnerH_eq : ∀ t : ℝ,
      ∫⁻ ω, H2 (ω, t) ∂P =
        ENNReal.ofReal (t ^ (p - 2)) * ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P := by
    intro t
    let S : Set Ω := {ω | ENNReal.ofReal (t / 2) < Y ω}
    have hS : NullMeasurableSet S P := nullMeasurableSet_lt aemeasurable_const hY
    have hIndY : AEMeasurable (fun ω => S.indicator (fun _ => (1 : ℝ≥0∞)) ω * Y ω) P :=
      (aemeasurable_const.indicator₀ hS).mul hY
    calc
      ∫⁻ ω, H2 (ω, t) ∂P
          = ∫⁻ ω, ENNReal.ofReal (t ^ (p - 2)) *
              (S.indicator (fun _ => (1 : ℝ≥0∞)) ω * Y ω) ∂P := by
              refine lintegral_congr fun ω => ?_
              by_cases h : ENNReal.ofReal (t / 2) < Y ω
              · have hmem : (ω, t) ∈
                    {z : Ω × ℝ | ENNReal.ofReal (z.2 / 2) < Y z.1} := h
                have hS : ω ∈ S := h
                dsimp only [H2]
                rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hS]
                simp
              · have hmem : (ω, t) ∉
                    {z : Ω × ℝ | ENNReal.ofReal (z.2 / 2) < Y z.1} := h
                have hS : ω ∉ S := h
                dsimp only [H2]
                rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hS]
                simp
      _ = ENNReal.ofReal (t ^ (p - 2)) *
            ∫⁻ ω, S.indicator (fun _ => (1 : ℝ≥0∞)) ω * Y ω ∂P :=
              lintegral_const_mul'' _ hIndY
      _ = ENNReal.ofReal (t ^ (p - 2)) * ∫⁻ ω in S, Y ω ∂P := by
              congr 1
              have hcongr : (fun ω => S.indicator (fun _ => (1 : ℝ≥0∞)) ω * Y ω) =
                  S.indicator (fun ω => Y ω) := by
                funext ω
                by_cases h : ω ∈ S <;> simp [h]
              rw [hcongr, lintegral_indicator₀ hS (fun ω => Y ω)]
  have hInnerY_ae : AEMeasurable (fun t : ℝ => ENNReal.ofReal (t ^ (p - 2)) *
      ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) ν :=
    hH2_inner_ae.congr (Eventually.of_forall fun t => hInnerH_eq t)
  have hstep2 : ∫⁻ ω, ∫⁻ t, F2 (ω, t) ∂ν ∂P ≤
      2 * ∫⁻ t, ENNReal.ofReal (t ^ (p - 2)) *
        (∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) ∂ν := by
    rw [hswap1]
    have hmono : ∫⁻ t, ∫⁻ ω, F2 (ω, t) ∂P ∂ν ≤
        ∫⁻ t, ENNReal.ofReal (t ^ (p - 2)) *
          (2 * ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) ∂ν := by
      refine lintegral_mono_ae ?_
      have hν_pos : ∀ᵐ t ∂ν, 0 < t := by
        simpa [ν, Set.mem_Ioi] using
          ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi
      filter_upwards [hν_pos] with t ht
      rw [hInner_eq t]
      exact hTail t ht
    have hfactor : ∫⁻ t, ENNReal.ofReal (t ^ (p - 2)) *
          (2 * ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) ∂ν =
        ∫⁻ t, 2 * (ENNReal.ofReal (t ^ (p - 2)) *
          ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) ∂ν := by
      refine lintegral_congr fun t => ?_
      ring
    have hpull : ∫⁻ t, 2 * (ENNReal.ofReal (t ^ (p - 2)) *
          ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) ∂ν =
        2 * ∫⁻ t, ENNReal.ofReal (t ^ (p - 2)) *
          ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P ∂ν :=
      lintegral_const_mul'' (2 : ℝ≥0∞) hInnerY_ae
    calc
      ∫⁻ t, ∫⁻ ω, F2 (ω, t) ∂P ∂ν
          ≤ ∫⁻ t, ENNReal.ofReal (t ^ (p - 2)) *
              (2 * ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) ∂ν := hmono
      _ = ∫⁻ t, 2 * (ENNReal.ofReal (t ^ (p - 2)) *
              ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) ∂ν := hfactor
      _ = 2 * ∫⁻ t, ENNReal.ofReal (t ^ (p - 2)) *
              ∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P ∂ν := hpull
  have hswap2 : ∫⁻ t, ∫⁻ ω, H2 (ω, t) ∂P ∂ν =
      ∫⁻ ω, ∫⁻ t, H2 (ω, t) ∂ν ∂P :=
    (lintegral_lintegral_swap hH2_cur).symm
  have hInnerA : ∀ ω, Y ω ≠ ⊤ →
      ∫⁻ t, H2 (ω, t) ∂ν =
        Y ω * ENNReal.ofReal ((2 * (Y ω).toReal) ^ (p - 1) / (p - 1)) := by
    intro ω hy
    let S : Set ℝ := {t : ℝ | ENNReal.ofReal (t / 2) < Y ω}
    have hSmeas : MeasurableSet S := by
      exact measurableSet_lt
        (ENNReal.measurable_ofReal.comp (measurable_id.div_const 2)) measurable_const
    have hf_meas : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ (p - 2)) *
        (S.indicator (fun _ => (1 : ℝ≥0∞)) t)) := by
      exact (ENNReal.measurable_ofReal.comp (measurable_id.pow_const (p - 2))).mul
        (measurable_const.indicator hSmeas)
    calc
      ∫⁻ t, H2 (ω, t) ∂ν
          = ∫⁻ t, ENNReal.ofReal (t ^ (p - 2)) *
              (S.indicator (fun _ => (1 : ℝ≥0∞)) t) * Y ω ∂ν := by
              refine lintegral_congr fun t => ?_
              by_cases h : ENNReal.ofReal (t / 2) < Y ω
              · have hmem : (ω, t) ∈
                    {z : Ω × ℝ | ENNReal.ofReal (z.2 / 2) < Y z.1} := h
                have hS : t ∈ S := h
                dsimp only [H2]
                rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hS]
              · have hmem : (ω, t) ∉
                    {z : Ω × ℝ | ENNReal.ofReal (z.2 / 2) < Y z.1} := h
                have hS : t ∉ S := h
                dsimp only [H2]
                rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hS]
      _ = Y ω * ∫⁻ t, ENNReal.ofReal (t ^ (p - 2)) *
              (S.indicator (fun _ => (1 : ℝ≥0∞)) t) ∂ν := by
              have h := lintegral_mul_const'' (μ := ν) (Y ω) hf_meas.aemeasurable
              rw [h, mul_comm]
      _ = Y ω * ENNReal.ofReal ((2 * (Y ω).toReal) ^ (p - 1) / (p - 1)) := by
              congr 1
              change ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ (p - 2)) *
                ({t : ℝ | ENNReal.ofReal (t / 2) < Y ω}.indicator
                  (fun _ => (1 : ℝ≥0∞)) t) ∂volume = _
              exact lintegral_rpow_halflt_eq p hp hy
  have hH2_t_eq : ∫⁻ t, ENNReal.ofReal (t ^ (p - 2)) *
        (∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) ∂ν =
      ∫⁻ t, ∫⁻ ω, H2 (ω, t) ∂P ∂ν := by
    refine lintegral_congr fun t => ?_
    exact (hInnerH_eq t).symm
  have hInner_bound : (fun ω => ∫⁻ t, H2 (ω, t) ∂ν) ≤ᵐ[P] fun ω =>
      ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) * Y ω ^ p := by
    filter_upwards [hY_ae_fin] with ω hy
    rw [hInnerA ω hy]
    exact (mul_rpow_halflt_eq hp hy).le
  have hfinal_inner : ∫⁻ ω, ∫⁻ t, H2 (ω, t) ∂ν ∂P ≤
      ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) * ∫⁻ ω, Y ω ^ p ∂P := by
    calc
      ∫⁻ ω, ∫⁻ t, H2 (ω, t) ∂ν ∂P
          ≤ ∫⁻ ω, ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) * Y ω ^ p ∂P :=
              lintegral_mono_ae hInner_bound
      _ = ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) * ∫⁻ ω, Y ω ^ p ∂P :=
              lintegral_const_mul'' _ (hY.pow_const p)
  have hcoeff : ENNReal.ofReal (2 ^ p) * 2 *
      ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) =
      ENNReal.ofReal (2 ^ (2 * p) / (p - 1)) := by
    have hA_nonneg : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
    have hA2_nonneg : 0 ≤ (2 : ℝ) ^ p * 2 := by positivity
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    rw [← ENNReal.ofReal_mul hA_nonneg]
    rw [← ENNReal.ofReal_mul hA2_nonneg]
    congr 1
    have hpowmul : (2 : ℝ) ^ p * 2 = (2 : ℝ) ^ (p + 1) := by
      calc
        (2 : ℝ) ^ p * 2 = (2 : ℝ) ^ p * (2 : ℝ) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (p + 1) :=
          (Real.rpow_add (by norm_num : (0 : ℝ) < 2) p 1).symm
    rw [hpowmul]
    calc
      (2 : ℝ) ^ (p + 1) * ((2 : ℝ) ^ (p - 1) / (p - 1))
          = ((2 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (p - 1)) / (p - 1) := by ring
      _ = (2 : ℝ) ^ ((p + 1) + (p - 1)) / (p - 1) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      _ = (2 : ℝ) ^ (2 * p) / (p - 1) := by
            congr 1
            ring_nf
  calc
    ∫⁻ ω, X ω ^ p ∂P
        ≤ ENNReal.ofReal (2 ^ p) * ∫⁻ ω, ∫⁻ t, F2 (ω, t) ∂ν ∂P := hstep1
    _ ≤ ENNReal.ofReal (2 ^ p) * (2 * ∫⁻ t, ENNReal.ofReal (t ^ (p - 2)) *
          (∫⁻ ω in {ω | ENNReal.ofReal (t / 2) < Y ω}, Y ω ∂P) ∂ν) := by gcongr
    _ = ENNReal.ofReal (2 ^ p) * 2 *
          ∫⁻ t, ∫⁻ ω, H2 (ω, t) ∂P ∂ν := by
          rw [hH2_t_eq, ← mul_assoc]
    _ = ENNReal.ofReal (2 ^ p) * 2 * ∫⁻ ω, ∫⁻ t, H2 (ω, t) ∂ν ∂P := by rw [hswap2]
    _ ≤ ENNReal.ofReal (2 ^ p) * 2 * (ENNReal.ofReal (2 ^ (p - 1) / (p - 1)) *
          ∫⁻ ω, Y ω ^ p ∂P) := by gcongr
    _ = (ENNReal.ofReal (2 ^ p) * 2 * ENNReal.ofReal (2 ^ (p - 1) / (p - 1))) *
          ∫⁻ ω, Y ω ^ p ∂P := by ring
    _ = ENNReal.ofReal (2 ^ (2 * p) / (p - 1)) * ∫⁻ ω, Y ω ^ p ∂P := by rw [hcoeff]
    _ ≤ (maximalRpowConstant p : ℝ≥0∞) * ∫⁻ ω, Y ω ^ p ∂P := by
          gcongr
          exact le_maximalRpowConstant p

end Kallenberg.Internal.ErgodicTheory
