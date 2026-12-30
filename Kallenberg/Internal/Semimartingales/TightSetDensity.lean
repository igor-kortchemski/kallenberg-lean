/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Mathlib.MeasureTheory.VectorMeasure.AddContent
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.Analysis.Convex.Join
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecificLimits.Basic
public import Kallenberg.Semimartingales.DefinitionsDecomposition

/-! # A bounded density for a convex tight set in L¹

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.Tightness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Pointwise

namespace Kallenberg.Internal.Semimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 400000 in
-- The approximation argument is one long chain of estimates; to be split in the quality pass.
/-- Every continuous linear functional on `L¹(P)` is integration against a measurable function
bounded by the operator norm. -/
theorem exists_measurable_bounded_integral_eq (φ : StrongDual ℝ (Lp ℝ 1 P)) :
    ∃ γ : Ω → ℝ, Measurable γ ∧ Integrable γ P ∧ (∀ᵐ ω ∂P, |γ ω| ≤ ‖φ‖) ∧
      ∀ ξ : Lp ℝ 1 P, φ ξ = ∫ ω, γ ω * ξ ω ∂P := by
  classical
  let m : Set Ω → ℝ := fun A ↦ if hA : MeasurableSet A then
    φ (indicatorConstLp 1 hA (measure_ne_top P A) (1 : ℝ)) else 0
  have hm_apply {A : Set Ω} (hA : MeasurableSet A) :
      m A = φ (indicatorConstLp 1 hA (measure_ne_top P A) (1 : ℝ)) := by simp [m, hA]
  have hm_bound_real (A : Set Ω) (hA : MeasurableSet A) :
      |m A| ≤ ‖φ‖ * P.real A := by
    calc
      |m A| = ‖φ (indicatorConstLp 1 hA (measure_ne_top P A) (1 : ℝ))‖ := by
        rw [hm_apply hA, Real.norm_eq_abs]
      _ ≤ ‖φ‖ * ‖indicatorConstLp 1 hA (measure_ne_top P A) (1 : ℝ)‖ :=
        φ.le_opNorm _
      _ = ‖φ‖ * P.real A := by
        rw [norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
        simp
  have hm_bound (A : Set Ω) : ‖m A‖ₑ ≤ (‖φ‖₊ • P) A := by
    by_cases hA : MeasurableSet A
    · rw [← ofReal_norm, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
      rw [show (‖φ‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖φ‖ from (ofReal_norm φ).symm]
      calc
        ENNReal.ofReal ‖m A‖ ≤ ENNReal.ofReal (‖φ‖ * P.real A) :=
          ENNReal.ofReal_le_ofReal (hm_bound_real A hA)
        _ = ENNReal.ofReal ‖φ‖ * P A := by
          rw [ENNReal.ofReal_mul (norm_nonneg φ), measureReal_def,
            ENNReal.ofReal_toReal (measure_ne_top P A)]
    · simp [m, hA]
  let s : SignedMeasure Ω := VectorMeasure.of_additive_of_le_measure m hm_bound
    (fun A B hA hB hdisj ↦ by
      simp only [m, hA, hB, hA.union hB, dite_true]
      rw [indicatorConstLp_disjoint_union hA hB (measure_ne_top P A) (measure_ne_top P B)
        hdisj (1 : ℝ), map_add])
    (fun A hA ↦ by simp [m, hA])
  have hs_apply (A : Set Ω) : s A = m A := rfl
  have hs_bound_real (A : Set Ω) (hA : MeasurableSet A) :
      |s A| ≤ ‖φ‖ * P.real A := by rw [hs_apply]; exact hm_bound_real A hA
  have hs_ac : s ≪ᵥ P.toENNRealVectorMeasure := by
    refine VectorMeasure.AbsolutelyContinuous.mk fun A hA hzero ↦ ?_
    rw [Measure.toENNRealVectorMeasure_apply_measurable hA] at hzero
    have hb := hm_bound A
    have hz : (‖φ‖₊ • P) A = 0 := by
      simp [Measure.smul_apply, hzero]
    rw [hs_apply]
    exact enorm_eq_zero.mp (le_antisymm (by simpa [hz] using hb) bot_le)
  let γ : Ω → ℝ := s.rnDeriv P
  have hγmeas : Measurable γ := SignedMeasure.measurable_rnDeriv s P
  have hγint : Integrable γ P := SignedMeasure.integrable_rnDeriv s P
  have hs_integral (A : Set Ω) (hA : MeasurableSet A) : s A = ∫ ω in A, γ ω ∂P := by
    rw [← SignedMeasure.withDensityᵥ_rnDeriv_eq s P hs_ac]
    exact withDensityᵥ_apply hγint hA
  have hγupper : γ ≤ᵐ[P] fun _ ↦ ‖φ‖ := by
    refine ae_le_of_forall_setIntegral_le hγint (integrable_const _) fun A hA _ ↦ ?_
    rw [← hs_integral A hA, setIntegral_const, smul_eq_mul, mul_comm]
    exact (le_abs_self (s A)).trans (hs_bound_real A hA)
  have hγlower : (fun _ ↦ -‖φ‖) ≤ᵐ[P] γ := by
    refine ae_le_of_forall_setIntegral_le (integrable_const _) hγint fun A hA _ ↦ ?_
    rw [← hs_integral A hA, setIntegral_const, smul_eq_mul, mul_comm]
    simpa only [neg_mul] using (neg_le_neg (hs_bound_real A hA)).trans (neg_abs_le (s A))
  have hγbound : ∀ᵐ ω ∂P, |γ ω| ≤ ‖φ‖ := by
    filter_upwards [hγlower, hγupper] with ω hlo hhi
    exact abs_le.mpr ⟨hlo, hhi⟩
  have hγtop : MemLp γ ∞ P := by
    refine memLp_top_of_bound hγmeas.aestronglyMeasurable ‖φ‖ ?_
    simpa only [Real.norm_eq_abs] using hγbound
  let g : Lp ℝ ∞ P := hγtop.toLp γ
  let ψ : StrongDual ℝ (Lp ℝ 1 P) :=
    (((ContinuousLinearMap.lsmul ℝ ℝ).flip.lpPairing P 1 ∞).flip g)
  have hψ (ξ : Lp ℝ 1 P) : ψ ξ = ∫ ω, γ ω * ξ ω ∂P := by
    rw [show ψ ξ = ∫ ω, ((ContinuousLinearMap.lsmul ℝ ℝ).flip (ξ ω)) (g ω) ∂P by
      exact ContinuousLinearMap.lpPairing_eq_integral _ _ _]
    apply integral_congr_ae
    filter_upwards [hγtop.coeFn_toLp] with ω hω
    change g ω = γ ω at hω
    change g ω * ξ ω = γ ω * ξ ω
    rw [hω]
  have h_one (A : Set Ω) (hA : MeasurableSet A) :
      φ (indicatorConstLp 1 hA (measure_ne_top P A) (1 : ℝ)) =
        ψ (indicatorConstLp 1 hA (measure_ne_top P A) (1 : ℝ)) := by
    rw [hψ, ← hm_apply hA, ← hs_apply, hs_integral A hA, ← integral_indicator hA]
    apply integral_congr_ae
    filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := P) (s := A) (hs := hA)
      (hμs := measure_ne_top P A) (c := (1 : ℝ))] with ω hω
    rw [hω]
    by_cases hωA : ω ∈ A <;> simp [hωA]
  have h_indicator (c : ℝ) (A : Set Ω) (hA : MeasurableSet A) :
      φ (indicatorConstLp 1 hA (measure_ne_top P A) c) =
        ψ (indicatorConstLp 1 hA (measure_ne_top P A) c) := by
    have hc : indicatorConstLp 1 hA (measure_ne_top P A) c =
        c • indicatorConstLp 1 hA (measure_ne_top P A) (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := P) (s := A) (hs := hA)
        (hμs := measure_ne_top P A) (c := c),
        Lp.coeFn_smul c (indicatorConstLp 1 hA (measure_ne_top P A) (1 : ℝ)),
        indicatorConstLp_coeFn (p := 1) (μ := P) (s := A) (hs := hA)
        (hμs := measure_ne_top P A) (c := (1 : ℝ))] with ω h₁ h₂ h₃
      rw [h₁, h₂]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [h₃]
      by_cases hωA : ω ∈ A <;> simp [Set.indicator, hωA]
    rw [hc, map_smul, map_smul, h_one A hA]
  have hφψ : φ = ψ := by
    ext ξ
    induction ξ using Lp.induction (p := 1) ENNReal.one_ne_top with
    | indicatorConst c hs hμs => exact h_indicator c _ hs
    | add hf hg hdisj ihf ihg => simp only [map_add, ihf, ihg]
    | isClosed => exact isClosed_eq φ.continuous ψ.continuous
  exact ⟨γ, hγmeas, hγint, hγbound, fun ξ ↦ by rw [hφψ, hψ]⟩

private lemma exists_tail_convexJoin_zero {K : Set (Lp ℝ 1 P)}
    (htight : IsTightMeasureSet ((fun ξ : Lp ℝ 1 P ↦ P.map ξ) '' K))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ ∈ convexJoin ℝ K {0}, P.real {ω | c < |ξ ω|} ≤ ε := by
  have htend := tendsto_measure_norm_gt_of_isTightMeasureSet htight
  rw [ENNReal.tendsto_atTop_zero] at htend
  obtain ⟨c, hc⟩ := htend (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  let C := max c 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hC, fun ξ hξ ↦ ?_⟩
  rcases mem_convexJoin.mp hξ with ⟨x, hx, y, hy, a, b, ha, hb, hab, hξeq⟩
  have hy0 : y = 0 := Set.mem_singleton_iff.mp hy
  subst y
  subst ξ
  have ha1 : a ≤ 1 := by linarith
  have hξcoe : ⇑(a • x + b • (0 : Lp ℝ 1 P)) =ᵐ[P] fun ω ↦ a * x ω := by
    filter_upwards [Lp.coeFn_add (a • x) (b • (0 : Lp ℝ 1 P)), Lp.coeFn_smul a x,
      Lp.coeFn_smul b (0 : Lp ℝ 1 P)] with ω h₁ h₂ h₃
    simp [h₂, smul_eq_mul]
  have hsub : {ω | C < |(a • x + b • (0 : Lp ℝ 1 P)) ω|} ≤ᵐ[P]
      {ω | C < |x ω|} := by
    filter_upwards [hξcoe] with ω hω htail
    rw [hω, abs_mul, abs_of_nonneg ha] at htail
    exact htail.trans_le (by
      calc
        a * |x ω| ≤ 1 * |x ω| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
        _ = |x ω| := one_mul _)
  have hxmem : P.map x ∈ (fun ξ : Lp ℝ 1 P ↦ P.map ξ) '' K := ⟨x, hx, rfl⟩
  have hμ : (P.map x) {z : ℝ | C < ‖z‖} ≤ ENNReal.ofReal ε :=
    (le_iSup_of_le (P.map x) (le_iSup (fun _ : P.map x ∈
      (fun ξ : Lp ℝ 1 P ↦ P.map ξ) '' K ↦ (P.map x) {z : ℝ | C < ‖z‖}) hxmem)).trans
    (hc C (le_max_left _ _))
  calc
    P.real {ω | C < |(a • x + b • (0 : Lp ℝ 1 P)) ω|} ≤ P.real {ω | C < |x ω|} :=
      ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub)
    _ = (P.map x).real {z : ℝ | C < ‖z‖} := by
      rw [map_measureReal_apply_of_aemeasurable (Lp.aestronglyMeasurable x).aemeasurable
        (measurableSet_lt measurable_const measurable_norm)]
      simp only [Real.norm_eq_abs]
      congr 1
    _ ≤ ε := by
      rw [measureReal_def, ← ENNReal.toReal_ofReal hε.le]
      exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hμ

omit [IsProbabilityMeasure P] in
private lemma measureReal_abs_ge_le (f : Lp ℝ 1 P) {a : ℝ} (ha : 0 < a) :
    P.real {ω | a ≤ |f ω|} ≤ ‖f‖ / a := by
  have h := meas_ge_le_mul_pow_eLpNorm_enorm P (p := 1) one_ne_zero ENNReal.one_ne_top
    (f := (f : Ω → ℝ)) (ε := ENNReal.ofReal a) (ENNReal.ofReal_pos.mpr ha).ne' (by simp)
  have hr := ENNReal.toReal_mono (by finiteness) h
  simp only [ENNReal.toReal_one, ENNReal.rpow_one, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal ha.le, ← Lp.enorm_def, toReal_enorm] at hr
  have hset : {ω | ENNReal.ofReal a ≤ ‖f ω‖ₑ} = {ω | a ≤ |f ω|} := by
    ext ω
    change ENNReal.ofReal a ≤ ‖f ω‖ₑ ↔ a ≤ |f ω|
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
  rw [hset] at hr
  simpa only [measureReal_def, div_eq_inv_mul] using hr

private lemma exists_large_indicator_not_mem_closure {K₀ : Set (Lp ℝ 1 P)}
    (htail : ∀ {ε : ℝ}, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ ξ ∈ K₀, P.real {ω | c < |ξ ω|} ≤ ε)
    {A : Set Ω} (hA : MeasurableSet A) (hApos : 0 < P.real A) :
    ∃ c : ℝ, 0 < c ∧ c • indicatorConstLp 1 hA (measure_ne_top P A) (1 : ℝ) ∉
      closure (K₀ - {b : Lp ℝ 1 P | 0 ≤ᵐ[P] (b : Ω → ℝ)}) := by
  let B : Set (Lp ℝ 1 P) := {b | 0 ≤ᵐ[P] (b : Ω → ℝ)}
  let I : Lp ℝ 1 P := indicatorConstLp 1 hA (measure_ne_top P A) (1 : ℝ)
  by_contra! hall
  obtain ⟨t, ht, htail'⟩ := htail (show 0 < P.real A / 4 by positivity)
  let c := 2 * t
  have hc : 0 < c := by positivity
  obtain ⟨d, hd, hdist⟩ := Metric.mem_closure_iff.mp (hall c hc)
    (c * P.real A / 8) (by positivity)
  rcases Set.mem_sub.mp hd with ⟨k, hk, b, hb, rfl⟩
  change 0 ≤ᵐ[P] (b : Ω → ℝ) at hb
  have henorm : ‖(k - b) - c • I‖ < c * P.real A / 8 := by
    simpa only [dist_eq_norm, norm_sub_rev] using hdist
  let T : Set Ω := {ω | c / 2 < |k ω|}
  let E : Set Ω := {ω | c / 2 ≤ |((k - b) - c • I) ω|}
  have hAsub : A ≤ᵐ[P] T ∪ E := by
    filter_upwards [hb, Lp.coeFn_sub k b, Lp.coeFn_sub (k - b) (c • I),
      Lp.coeFn_smul c I,
      indicatorConstLp_coeFn (p := 1) (μ := P) (s := A) (hs := hA)
        (hμs := measure_ne_top P A) (c := (1 : ℝ))] with ω hb₀ hkb hd hcI hI
    intro hωA
    by_cases hkT : c / 2 < |k ω|
    · exact Or.inl hkT
    · apply Or.inr
      change c / 2 ≤ |((k - b) - c • I) ω|
      have hI1 : I ω = 1 := by
        rw [hI, Set.indicator_of_mem hωA]
      have hcI1 : (c • I) ω = c := by
        rw [hcI]
        change c * I ω = c
        rw [hI1, mul_one]
      rw [hd]
      simp only [Pi.sub_apply]
      rw [hkb, hcI1]
      simp only [Pi.sub_apply]
      have hb0 : 0 ≤ b ω := by simpa using hb₀
      have hkle : k ω ≤ c / 2 := (le_abs_self _).trans (le_of_not_gt hkT)
      have hnonpos : k ω - b ω - c ≤ 0 := by linarith
      rw [abs_of_nonpos hnonpos]
      linarith
  have hmeasure : P.real A ≤ P.real T + P.real E := by
    calc
      P.real A ≤ P.real (T ∪ E) :=
        ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hAsub)
      _ ≤ P.real T + P.real E := measureReal_union_le _ _
  have hT : P.real T ≤ P.real A / 4 := by
    have hc2 : c / 2 = t := by dsimp [c]; ring
    simpa only [T, hc2] using htail' k hk
  have hE : P.real E < P.real A / 4 := by
    have h₁ : P.real E ≤ ‖(k - b) - c • I‖ / (c / 2) := by
      exact measureReal_abs_ge_le _ (half_pos hc)
    have h₂ : ‖(k - b) - c • I‖ / (c / 2) < P.real A / 4 := by
      calc
        ‖(k - b) - c • I‖ / (c / 2) < (c * P.real A / 8) / (c / 2) :=
          (div_lt_div_iff_of_pos_right (half_pos hc)).mpr henorm
        _ = P.real A / 4 := by field_simp; ring
    exact h₁.trans_lt h₂
  have := hmeasure.trans_lt (add_lt_add_of_le_of_lt hT hE)
  linarith

private lemma exists_separating_density {K₀ : Set (Lp ℝ 1 P)}
    (hconv : Convex ℝ K₀) (h0 : 0 ∈ K₀)
    (htail : ∀ {ε : ℝ}, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ ξ ∈ K₀, P.real {ω | c < |ξ ω|} ≤ ε)
    {A : Set Ω} (hA : MeasurableSet A) (hApos : 0 < P.real A) :
    ∃ γ : Ω → ℝ, Measurable γ ∧ Integrable γ P ∧
      (∃ C : ℝ, ∀ᵐ ω ∂P, |γ ω| ≤ C) ∧ 0 ≤ᵐ[P] γ ∧ 0 < ∫ ω in A, γ ω ∂P ∧
      ∃ s : ℝ, 0 ≤ s ∧ ∀ ξ ∈ K₀, ∫ ω, γ ω * ξ ω ∂P ≤ s := by
  let B : Set (Lp ℝ 1 P) := {b | 0 ≤ᵐ[P] (b : Ω → ℝ)}
  have hB0 : (0 : Lp ℝ 1 P) ∈ B := by
    change 0 ≤ᵐ[P] ((0 : Lp ℝ 1 P) : Ω → ℝ)
    filter_upwards [Lp.coeFn_zero (p := 1) (μ := P) (E := ℝ)] with ω hω
    simp only [Pi.zero_apply] at hω ⊢
    rw [hω]
  have hBsmul (r : ℝ) (hr : 0 ≤ r) {b : Lp ℝ 1 P} (hb : b ∈ B) : r • b ∈ B := by
    change 0 ≤ᵐ[P] (b : Ω → ℝ) at hb
    change 0 ≤ᵐ[P] ((r • b : Lp ℝ 1 P) : Ω → ℝ)
    filter_upwards [hb, Lp.coeFn_smul r b] with ω hb₀ hr₀
    simp only [Pi.zero_apply, hr₀, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg hr (by simpa using hb₀)
  have hBconv : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ᵐ[P] (x : Ω → ℝ) at hx
    change 0 ≤ᵐ[P] (y : Ω → ℝ) at hy
    change 0 ≤ᵐ[P] ((a • x + b • y : Lp ℝ 1 P) : Ω → ℝ)
    filter_upwards [hx, hy, Lp.coeFn_add (a • x) (b • y),
      Lp.coeFn_smul a x, Lp.coeFn_smul b y] with ω hx₀ hy₀ hadd ha₀ hb₀
    simp only [Pi.zero_apply, hadd, ha₀, hb₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (by simpa using hx₀))
      (mul_nonneg hb (by simpa using hy₀))
  have h0D : (0 : Lp ℝ 1 P) ∈ K₀ - B := by
    exact Set.mem_sub.mpr ⟨0, h0, 0, hB0, sub_zero 0⟩
  obtain ⟨c, hc, hcD⟩ := exists_large_indicator_not_mem_closure (K₀ := K₀) htail hA hApos
  obtain ⟨φ, u, hφD, huI⟩ := geometric_hahn_banach_closed_point
    ((hconv.sub hBconv).closure) isClosed_closure hcD
  have hu0 : 0 < u := by
    have h := hφD 0 (subset_closure h0D)
    simpa using h
  have hφB : ∀ b ∈ B, 0 ≤ φ b := by
    intro b hb
    by_contra! hneg
    let r := u / -(φ b) + 1
    have hden : 0 < -(φ b) := neg_pos.mpr hneg
    have hratio : 0 ≤ u / -(φ b) := (div_pos hu0 hden).le
    have hr : 0 < r := by dsimp [r]; linarith
    have hru : u < r * -(φ b) := by
      calc
        u = (u / -(φ b)) * -(φ b) := by
          rw [div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hneg))]
        _ < r * -(φ b) := by
          apply mul_lt_mul_of_pos_right _ hden
          dsimp [r]
          linarith
    have hmem : -r • b ∈ K₀ - B := by
      refine Set.mem_sub.mpr ⟨0, h0, r • b, hBsmul r hr.le hb, ?_⟩
      simp only [zero_sub, neg_smul]
    have hlt := hφD _ (subset_closure hmem)
    simp only [map_smul, smul_eq_mul] at hlt
    linarith
  obtain ⟨γ, hγmeas, hγint, hγbound, hφeq⟩ := exists_measurable_bounded_integral_eq φ
  have h_int_indicator (S : Set Ω) (hS : MeasurableSet S) :
      ∫ ω, γ ω * (indicatorConstLp 1 hS (measure_ne_top P S) (1 : ℝ)) ω ∂P =
        ∫ ω in S, γ ω ∂P := by
    rw [← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := P) (s := S) (hs := hS)
      (hμs := measure_ne_top P S) (c := (1 : ℝ))] with ω hω
    rw [hω]
    by_cases hωS : ω ∈ S <;> simp [hωS]
  have hIB (S : Set Ω) (hS : MeasurableSet S) :
      indicatorConstLp 1 hS (measure_ne_top P S) (1 : ℝ) ∈ B := by
    change 0 ≤ᵐ[P] (indicatorConstLp 1 hS (measure_ne_top P S) (1 : ℝ) : Ω → ℝ)
    filter_upwards [indicatorConstLp_coeFn (p := 1) (μ := P) (s := S) (hs := hS)
      (hμs := measure_ne_top P S) (c := (1 : ℝ))] with ω hω
    rw [hω]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hγnonneg : 0 ≤ᵐ[P] γ := by
    refine ae_nonneg_of_forall_setIntegral_nonneg hγint fun S hS _ ↦ ?_
    rw [← h_int_indicator S hS, ← hφeq]
    exact hφB _ (hIB S hS)
  rw [map_smul, hφeq, h_int_indicator A hA] at huI
  have hAint : 0 < ∫ ω in A, γ ω ∂P := by
    have hpos : 0 < c * ∫ ω in A, γ ω ∂P := hu0.trans huI
    exact (mul_pos_iff_of_pos_left hc).mp hpos
  refine ⟨γ, hγmeas, hγint, ⟨‖φ‖, hγbound⟩, hγnonneg, hAint, u, hu0.le, fun ξ hξ ↦ ?_⟩
  have hξD : ξ ∈ K₀ - B := Set.mem_sub.mpr ⟨ξ, hξ, 0, hB0, sub_zero ξ⟩
  have hlt := hφD ξ (subset_closure hξD)
  rw [hφeq] at hlt
  exact hlt.le

variable {K₀ : Set (Lp ℝ 1 P)}

private structure GoodDensity (P : Measure Ω) (K₀ : Set (Lp ℝ 1 P)) where
  toFun : Ω → ℝ
  measurable : Measurable toFun
  nonneg : ∀ ω, 0 ≤ toFun ω
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  bound_le : ∀ ω, toFun ω ≤ bound
  level : ℝ
  level_nonneg : 0 ≤ level
  integral_le : ∀ ξ ∈ K₀, ∫ ω, toFun ω * ξ ω ∂P ≤ level

omit [IsProbabilityMeasure P] in
private lemma goodDensity_integrable_mul (g : GoodDensity P K₀) (ξ : Lp ℝ 1 P) :
    Integrable (fun ω ↦ g.toFun ω * ξ ω) P := by
  refine (memLp_one_iff_integrable.mp (Lp.memLp ξ)).bdd_mul (c := g.bound)
    g.measurable.aestronglyMeasurable ?_
  exact Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (g.nonneg ω)]
    exact g.bound_le ω

omit [IsProbabilityMeasure P] in
private def zeroDensity : GoodDensity P K₀ where
  toFun := 0
  measurable := measurable_const
  nonneg := fun _ ↦ le_rfl
  bound := 0
  bound_nonneg := le_rfl
  bound_le := fun _ ↦ le_rfl
  level := 0
  level_nonneg := le_rfl
  integral_le := by intro ξ hξ; simp

omit [IsProbabilityMeasure P] in
private def addDensity (g h : GoodDensity P K₀) : GoodDensity P K₀ where
  toFun := g.toFun + h.toFun
  measurable := g.measurable.add h.measurable
  nonneg := fun ω ↦ add_nonneg (g.nonneg ω) (h.nonneg ω)
  bound := g.bound + h.bound
  bound_nonneg := add_nonneg g.bound_nonneg h.bound_nonneg
  bound_le := fun ω ↦ add_le_add (g.bound_le ω) (h.bound_le ω)
  level := g.level + h.level
  level_nonneg := add_nonneg g.level_nonneg h.level_nonneg
  integral_le := by
    intro ξ hξ
    calc
      ∫ ω, (g.toFun + h.toFun) ω * ξ ω ∂P =
          ∫ ω, g.toFun ω * ξ ω + h.toFun ω * ξ ω ∂P := by
        apply integral_congr_ae
        filter_upwards [] with ω
        simp only [Pi.add_apply]
        ring
      _ = (∫ ω, g.toFun ω * ξ ω ∂P) + ∫ ω, h.toFun ω * ξ ω ∂P :=
        integral_add (goodDensity_integrable_mul g ξ) (goodDensity_integrable_mul h ξ)
      _ ≤ g.level + h.level := add_le_add (g.integral_le ξ hξ) (h.integral_le ξ hξ)

omit [IsProbabilityMeasure P] in
private lemma addDensity_support (g h : GoodDensity P K₀) :
    Function.support (addDensity g h).toFun =
      Function.support g.toFun ∪ Function.support h.toFun := by
  ext ω
  change g.toFun ω + h.toFun ω ≠ 0 ↔ g.toFun ω ≠ 0 ∨ h.toFun ω ≠ 0
  constructor
  · intro hsum
    by_contra! hn
    rcases hn with ⟨hg, hh⟩
    exact hsum (by rw [hg, hh, add_zero])
  · intro hor hsum
    rcases (add_eq_zero_iff_of_nonneg (g.nonneg ω) (h.nonneg ω)).mp hsum with ⟨hg, hh⟩
    exact hor.elim (fun hne ↦ hne hg) (fun hne ↦ hne hh)

omit [IsProbabilityMeasure P] in
private noncomputable def normalizeDensity (g : GoodDensity P K₀) : GoodDensity P K₀ :=
  let d := 1 + g.bound + g.level
  have hd : 0 < d := by dsimp [d]; linarith [g.bound_nonneg, g.level_nonneg]
  { toFun := fun ω ↦ g.toFun ω / d
    measurable := g.measurable.div_const d
    nonneg := fun ω ↦ div_nonneg (g.nonneg ω) hd.le
    bound := 1
    bound_nonneg := zero_le_one
    bound_le := by
      intro ω
      apply (div_le_one hd).mpr
      exact (g.bound_le ω).trans (by dsimp [d]; linarith [g.level_nonneg])
    level := 1
    level_nonneg := zero_le_one
    integral_le := by
      intro ξ hξ
      calc
        ∫ ω, g.toFun ω / d * ξ ω ∂P = d⁻¹ * ∫ ω, g.toFun ω * ξ ω ∂P := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards [] with ω
          ring
        _ ≤ d⁻¹ * g.level :=
          mul_le_mul_of_nonneg_left (g.integral_le ξ hξ) (inv_nonneg.mpr hd.le)
        _ ≤ 1 := by
          rw [inv_mul_eq_div, div_le_one hd]
          dsimp [d]
          linarith [g.bound_nonneg] }

omit [IsProbabilityMeasure P] in
private lemma normalizeDensity_support (g : GoodDensity P K₀) :
    Function.support (normalizeDensity g).toFun = Function.support g.toFun := by
  let d := 1 + g.bound + g.level
  have hd : 0 < d := by dsimp [d]; linarith [g.bound_nonneg, g.level_nonneg]
  ext ω
  change g.toFun ω / d ≠ 0 ↔ g.toFun ω ≠ 0
  simp [hd.ne']

private lemma exists_maximal_goodDensity :
    ∃ ρ : GoodDensity P K₀, P.real (Function.support ρ.toFun) =
      sSup (Set.range fun g : GoodDensity P K₀ ↦ P.real (Function.support g.toFun)) := by
  let S := Set.range fun g : GoodDensity P K₀ ↦ P.real (Function.support g.toFun)
  let M := sSup S
  have hSne : S.Nonempty := ⟨P.real (Function.support (zeroDensity (P := P) (K₀ := K₀)).toFun),
    ⟨zeroDensity, rfl⟩⟩
  have hSbdd : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro x ⟨g, rfl⟩
    have h := measureReal_mono (μ := P) (Set.subset_univ (Function.support g.toFun))
    simp
  obtain ⟨u, humono, hutend, huS⟩ := exists_seq_tendsto_sSup hSne hSbdd
  choose h hh using huS
  let H : ℕ → GoodDensity P K₀ := fun n ↦
    Nat.rec (h 0) (fun k Hk ↦ addDensity Hk (h (k + 1))) n
  have Hsucc (n : ℕ) : H (n + 1) = addDensity (H n) (h (n + 1)) := rfl
  have hHsupport (n : ℕ) : Function.support (h n).toFun ⊆ Function.support (H n).toFun := by
    cases n with
    | zero => exact Set.Subset.rfl
    | succ n =>
      rw [Hsucc, addDensity_support]
      exact Set.subset_union_right
  let V : ℕ → Set Ω := fun n ↦ Function.support (H n).toFun
  let U : Set Ω := ⋃ n, V n
  have hVmono : Monotone V := by
    apply monotone_nat_of_le_succ
    intro n
    change Function.support (H n).toFun ⊆ Function.support (H (n + 1)).toFun
    rw [Hsucc, addDensity_support]
    exact Set.subset_union_left
  have hVupper (n : ℕ) : P.real (V n) ≤ M := by
    exact le_csSup hSbdd ⟨H n, rfl⟩
  have hVlower (n : ℕ) : u n ≤ P.real (V n) := by
    rw [← hh n]
    exact measureReal_mono (hHsupport n)
  have hVlim : Tendsto (fun n ↦ P.real (V n)) atTop (𝓝 M) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hutend tendsto_const_nhds hVlower hVupper
  have hmeasureEnn : Tendsto (fun n ↦ P (V n)) atTop (𝓝 (P U)) := by
    simpa only [Function.comp_def, U] using tendsto_measure_iUnion_atTop hVmono
  have hmeasureReal : Tendsto (fun n ↦ P.real (V n)) atTop (𝓝 (P.real U)) := by
    exact (ENNReal.tendsto_toReal (measure_ne_top P U)).comp hmeasureEnn
  have hPU : P.real U = M := tendsto_nhds_unique hmeasureReal hVlim
  let w : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
  have hw : HasSum w 1 := by
    simpa [w, pow_succ, div_eq_mul_inv, mul_comm, mul_assoc] using (hasSum_geometric_two' 1)
  let G : ℕ → GoodDensity P K₀ := fun n ↦ normalizeDensity (H n)
  let ρ : Ω → ℝ := fun ω ↦ ∑' n, w n * (G n).toFun ω
  have hterm_nonneg (ω : Ω) (n : ℕ) : 0 ≤ w n * (G n).toFun ω :=
    mul_nonneg (by positivity) ((G n).nonneg ω)
  have hterm_le (ω : Ω) (n : ℕ) : w n * (G n).toFun ω ≤ w n := by
    have hw0 : 0 ≤ w n := by positivity
    exact mul_le_of_le_one_right hw0 ((G n).bound_le ω)
  have hρsummable (ω : Ω) : Summable fun n ↦ w n * (G n).toFun ω :=
    Summable.of_nonneg_of_le (hterm_nonneg ω) (hterm_le ω) hw.summable
  let hρgood : GoodDensity P K₀ := {
    toFun := ρ
    measurable := Measurable.tsum fun n ↦ (G n).measurable.const_mul (w n)
    nonneg := fun ω ↦ tsum_nonneg (hterm_nonneg ω)
    bound := 1
    bound_nonneg := zero_le_one
    bound_le := by
      intro ω
      calc
        ρ ω ≤ ∑' n, w n := Summable.tsum_le_tsum (hterm_le ω) (hρsummable ω) hw.summable
        _ = 1 := hw.tsum_eq
    level := 1
    level_nonneg := zero_le_one
    integral_le := by
      intro ξ hξ
      let F : ℕ → Ω → ℝ := fun n ω ↦ w n * (G n).toFun ω * ξ ω
      let bound : ℕ → Ω → ℝ := fun n ω ↦ w n * |ξ ω|
      have hFmeas : ∀ n, AEStronglyMeasurable (F n) P := by
        intro n
        exact ((G n).measurable.const_mul (w n)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable ξ)
      have hFbound : ∀ n, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ bound n ω := by
        intro n
        filter_upwards [] with ω
        change ‖w n * (G n).toFun ω * ξ ω‖ ≤ w n * |ξ ω|
        have hw0 : 0 ≤ w n := by positivity
        have hg0 : 0 ≤ (G n).toFun ω := (G n).nonneg ω
        have hg1 : (G n).toFun ω ≤ 1 := (G n).bound_le ω
        simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg hw0, abs_of_nonneg hg0]
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hw0 hg1) (abs_nonneg _)
      have hboundSum : ∀ᵐ ω ∂P, Summable fun n ↦ bound n ω := by
        filter_upwards [] with ω
        exact hw.summable.mul_right |ξ ω|
      have hboundInt : Integrable (fun ω ↦ ∑' n, bound n ω) P := by
        have hfun : (fun ω ↦ ∑' n, bound n ω) = fun ω ↦ |ξ ω| := by
          funext ω
          change (∑' n, w n * |ξ ω|) = |ξ ω|
          rw [hw.summable.tsum_mul_right, hw.tsum_eq, one_mul]
        rw [hfun]
        exact (memLp_one_iff_integrable.mp (Lp.memLp ξ)).norm
      have hlim : ∀ᵐ ω ∂P, HasSum (fun n ↦ F n ω) (ρ ω * ξ ω) := by
        filter_upwards [] with ω
        have hs := (hρsummable ω).hasSum.mul_right (ξ ω)
        simpa only [F, ρ, mul_assoc] using hs
      have hHas := hasSum_integral_of_dominated_convergence bound hFmeas hFbound
        hboundSum hboundInt hlim
      have hFint_le (n : ℕ) : ∫ ω, F n ω ∂P ≤ w n := by
        change (∫ ω, w n * (G n).toFun ω * ξ ω ∂P) ≤ w n
        have hG := (G n).integral_le ξ hξ
        change (∫ ω, (G n).toFun ω * ξ ω ∂P) ≤ 1 at hG
        calc
          (∫ ω, w n * (G n).toFun ω * ξ ω ∂P) =
              w n * ∫ ω, (G n).toFun ω * ξ ω ∂P := by
            rw [← integral_const_mul]
            apply integral_congr_ae
            filter_upwards [] with ω
            ring
          _ ≤ w n * 1 := mul_le_mul_of_nonneg_left hG (by positivity)
          _ = w n := mul_one _
      calc
        (∫ ω, ρ ω * ξ ω ∂P) = ∑' n, ∫ ω, F n ω ∂P := hHas.tsum_eq.symm
        _ ≤ ∑' n, w n := Summable.tsum_le_tsum hFint_le hHas.summable hw.summable
        _ = 1 := hw.tsum_eq }
  have hρsupport : Function.support (hρgood).toFun = U := by
    apply Set.Subset.antisymm
    · intro ω hω
      by_contra hU
      have hzero : ∀ n, (G n).toFun ω = 0 := by
        intro n
        have hn : ω ∉ Function.support (H n).toFun := by
          intro hn
          exact hU (Set.mem_iUnion.mpr ⟨n, hn⟩)
        have hg : ω ∉ Function.support (G n).toFun := by
          change ω ∉ Function.support (normalizeDensity (H n)).toFun
          rwa [normalizeDensity_support]
        simpa only [Function.mem_support, not_ne_iff] using hg
      exact hω (by simp [hρgood, ρ, hzero])
    · intro ω hω
      rcases Set.mem_iUnion.mp hω with ⟨n, hn⟩
      have hnG : (G n).toFun ω ≠ 0 := by
        have hnG' : ω ∈ Function.support (G n).toFun := by
          change ω ∈ Function.support (normalizeDensity (H n)).toFun
          rw [normalizeDensity_support]
          exact hn
        exact hnG'
      have htermpos : 0 < w n * (G n).toFun ω :=
        mul_pos (by positivity) (((G n).nonneg ω).lt_of_ne' hnG)
      have hle : w n * (G n).toFun ω ≤ ρ ω :=
        (hρsummable ω).le_tsum n (fun k _ ↦ hterm_nonneg ω k)
      exact ne_of_gt (htermpos.trans_le hle)
  exact ⟨hρgood, by rw [hρsupport]; exact hPU⟩

private lemma ae_pos_of_maximal_goodDensity
    (hconv : Convex ℝ K₀) (h0 : 0 ∈ K₀)
    (htail : ∀ {ε : ℝ}, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ ξ ∈ K₀, P.real {ω | c < |ξ ω|} ≤ ε)
    (ρ : GoodDensity P K₀)
    (hρmax : P.real (Function.support ρ.toFun) =
      sSup (Set.range fun g : GoodDensity P K₀ ↦ P.real (Function.support g.toFun))) :
    ∀ᵐ ω ∂P, 0 < ρ.toFun ω := by
  let U : Set Ω := Function.support ρ.toFun
  let A : Set Ω := Uᶜ
  have hU : MeasurableSet U := measurableSet_support ρ.measurable
  have hA : MeasurableSet A := hU.compl
  by_contra hpos
  have hApos : 0 < P.real A := by
    by_contra! hz
    have hreal0 : P.real A = 0 := le_antisymm hz measureReal_nonneg
    have hP0 : P A = 0 := by
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at hreal0
      exact hreal0.resolve_right (measure_ne_top P A)
    apply hpos
    rw [ae_iff]
    have hset : {ω | ¬0 < ρ.toFun ω} = A := by
      ext ω
      simp only [A, U, Set.mem_compl_iff, Function.mem_support, Set.mem_ofPred_eq, not_ne_iff]
      constructor
      · intro h
        exact le_antisymm (le_of_not_gt h) (ρ.nonneg ω)
      · intro h
        simp [h]
    rw [hset]
    exact hP0
  obtain ⟨η, hηmeas, hηint, ⟨C, hηbound⟩, hηnonneg, hηpos, s, hs0, hsbound⟩ :=
    exists_separating_density hconv h0 htail hA hApos
  let S : Set Ω := {ω | 0 ≤ η ω ∧ |η ω| ≤ C}
  have hηabs : Measurable fun ω ↦ |η ω| := by
    simpa only [Real.norm_eq_abs] using hηmeas.norm
  have hS : MeasurableSet S :=
    (measurableSet_le measurable_const hηmeas).inter
      (measurableSet_le hηabs measurable_const)
  let δfun : Ω → ℝ := S.indicator η
  have hδae : δfun =ᵐ[P] η := by
    filter_upwards [hηnonneg, hηbound] with ω hnon hb
    have hnon' : 0 ≤ η ω := by simpa using hnon
    simp [δfun, S, hnon', hb]
  have hδint : Integrable δfun P := hηint.indicator hS
  let δ : GoodDensity P K₀ := {
    toFun := δfun
    measurable := hηmeas.indicator hS
    nonneg := by
      intro ω
      by_cases hω : ω ∈ S
      · simp only [δfun, Set.indicator_of_mem hω]
        exact hω.1
      · simp [δfun, Set.indicator_of_notMem hω]
    bound := max C 0
    bound_nonneg := le_max_right _ _
    bound_le := by
      intro ω
      by_cases hω : ω ∈ S
      · simp only [δfun, Set.indicator_of_mem hω]
        exact (le_abs_self _).trans (hω.2.trans (le_max_left _ _))
      · simp [δfun, Set.indicator_of_notMem hω]
    level := s
    level_nonneg := hs0
    integral_le := by
      intro ξ hξ
      have hprod : (fun ω ↦ δfun ω * ξ ω) =ᵐ[P] fun ω ↦ η ω * ξ ω :=
        hδae.mul EventuallyEq.rfl
      rw [integral_congr_ae hprod]
      exact hsbound ξ hξ }
  have hδpos : 0 < ∫ ω in A, δ.toFun ω ∂P := by
    change 0 < ∫ ω in A, δfun ω ∂P
    rw [integral_congr_ae (ae_restrict_of_ae hδae)]
    exact hηpos
  let V : Set Ω := Function.support δ.toFun ∩ A
  have hV : MeasurableSet V := (measurableSet_support δ.measurable).inter hA
  have hVenn : 0 < P V := by
    exact (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall δ.nonneg)
      hδint.integrableOn).mp hδpos
  have hVreal : 0 < P.real V := ENNReal.toReal_pos (ne_of_gt hVenn) (measure_ne_top P V)
  have hUVsub : U ∪ V ⊆ Function.support (addDensity ρ δ).toFun := by
    rw [addDensity_support]
    exact Set.union_subset Set.subset_union_left
      (Set.inter_subset_left.trans Set.subset_union_right)
  have hUVdisj : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro ω hωU hωV
    exact hωV.2 hωU
  have hUV : P.real (U ∪ V) = P.real U + P.real V :=
    measureReal_union hUVdisj hV
  have hSbdd : BddAbove (Set.range fun g : GoodDensity P K₀ ↦
      P.real (Function.support g.toFun)) := by
    refine ⟨1, ?_⟩
    rintro x ⟨g, rfl⟩
    have h := measureReal_mono (μ := P) (Set.subset_univ (Function.support g.toFun))
    simp
  have hle : P.real (Function.support (addDensity ρ δ).toFun) ≤ P.real U := by
    rw [hρmax]
    exact le_csSup hSbdd ⟨addDensity ρ δ, rfl⟩
  have hgt : P.real U < P.real (Function.support (addDensity ρ δ).toFun) := by
    calc
      P.real U < P.real U + P.real V := by linarith
      _ = P.real (U ∪ V) := hUV.symm
      _ ≤ P.real (Function.support (addDensity ρ δ).toFun) := measureReal_mono hUVsub
  linarith

/-- [kallenberg2021], Lemma 20.23: a convex tight set in `L¹(P)` has a bounded,
everywhere-positive density with uniformly bounded upper expectations. -/
theorem exists_bounded_pos_bddAbove_integral_mul {K : Set (Lp ℝ 1 P)} (hK : Convex ℝ K)
    (htight : IsTightMeasureSet ((fun ξ : Lp ℝ 1 P ↦ P.map ξ) '' K)) :
    ∃ ρ : Ω → ℝ, Measurable ρ ∧ (∀ ω, 0 < ρ ω) ∧ (∃ C : ℝ, ∀ ω, ρ ω ≤ C) ∧
      BddAbove ((fun ξ : Lp ℝ 1 P ↦ ∫ ω, ρ ω * ξ ω ∂P) '' K) := by
  classical
  by_cases hKe : K = ∅
  · exact ⟨fun _ ↦ 1, measurable_const, fun _ ↦ zero_lt_one, ⟨1, fun _ ↦ le_rfl⟩,
      by simp [hKe]⟩
  · let K₀ : Set (Lp ℝ 1 P) := convexJoin ℝ K {0}
    have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKe
    have hK0conv : Convex ℝ K₀ := hK.convexJoin (convex_singleton (0 : Lp ℝ 1 P))
    have h0 : 0 ∈ K₀ := subset_convexJoin_right hKne (Set.mem_singleton 0)
    have hKK0 : K ⊆ K₀ := subset_convexJoin_left (Set.singleton_nonempty 0)
    have htail : ∀ {ε : ℝ}, 0 < ε → ∃ c : ℝ, 0 < c ∧
        ∀ ξ ∈ K₀, P.real {ω | c < |ξ ω|} ≤ ε := by
      intro ε hε
      exact exists_tail_convexJoin_zero htight hε
    obtain ⟨ρ, hρmax⟩ := exists_maximal_goodDensity (K₀ := K₀)
    have hρpos : ∀ᵐ ω ∂P, 0 < ρ.toFun ω :=
      ae_pos_of_maximal_goodDensity hK0conv h0 htail ρ hρmax
    let S : Set Ω := {ω | 0 < ρ.toFun ω}
    have hS : MeasurableSet S := measurableSet_lt measurable_const ρ.measurable
    let ρ' : Ω → ℝ := S.piecewise ρ.toFun (fun _ ↦ 1)
    have hρ'ae : ρ' =ᵐ[P] ρ.toFun := by
      filter_upwards [hρpos] with ω hω
      simp [ρ', S, hω]
    have hρ'meas : Measurable ρ' := ρ.measurable.piecewise hS measurable_const
    have hρ'pos : ∀ ω, 0 < ρ' ω := by
      intro ω
      by_cases hω : ω ∈ S
      · have heq : ρ' ω = ρ.toFun ω := Set.piecewise_eq_of_mem S _ _ hω
        change 0 < ρ.toFun ω at hω
        rw [heq]
        exact hω
      · have heq : ρ' ω = 1 := Set.piecewise_eq_of_notMem S _ _ hω
        rw [heq]
        exact zero_lt_one
    have hρ'bound : ∀ ω, ρ' ω ≤ max ρ.bound 1 := by
      intro ω
      by_cases hω : ω ∈ S
      · have heq : ρ' ω = ρ.toFun ω := Set.piecewise_eq_of_mem S _ _ hω
        rw [heq]
        exact (ρ.bound_le ω).trans (le_max_left _ _)
      · have heq : ρ' ω = 1 := Set.piecewise_eq_of_notMem S _ _ hω
        rw [heq]
        exact le_max_right _ _
    refine ⟨ρ', hρ'meas, hρ'pos, ⟨max ρ.bound 1, hρ'bound⟩, ρ.level, ?_⟩
    rintro y ⟨ξ, hξ, rfl⟩
    have hprod : (fun ω ↦ ρ' ω * ξ ω) =ᵐ[P] fun ω ↦ ρ.toFun ω * ξ ω :=
      hρ'ae.mul EventuallyEq.rfl
    change (∫ ω, ρ' ω * ξ ω ∂P) ≤ ρ.level
    rw [integral_congr_ae hprod]
    exact ρ.integral_le ξ (hKK0 hξ)

end Kallenberg.Internal.Semimartingales
