/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Layercake
public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows

/-! # Auxiliary results: The volume of the difference body

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ConvexAverages`.

The bound for the volume of `B - B` is the classical argument of Rogers and Shephard. For an open
convex set `U` and `K = U - U`, the volume of `U ∩ (z + U)` is at least `(1 - gauge K z) ^ d` times
the volume of `U`. The integral over `z` of the first quantity is the square of the volume of `U`,
and the layer cake formula gives the integral of the second one, by a beta integral. -/

@[expose] public section

open MeasureTheory Module Set
open scoped ENNReal Pointwise Topology

namespace Kallenberg.Internal.ErgodicTheory

/-- The beta integral with integer parameters: `∫_0^1 t^m (1 - t)^n dt = m! n! / (m + n + 1)!`. -/
theorem integral_pow_mul_one_sub_pow (m n : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ n = (m.factorial * n.factorial : ℝ) / (m + n + 1).factorial := by
  induction n generalizing m with
  | zero =>
    have hm : (m.factorial : ℝ) ≠ 0 := by positivity
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, Nat.cast_one, add_zero, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    field_simp
    simp
  | succ n ih =>
    have hu : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (n + 1)) (-((n + 1 : ℝ) * (1 - x) ^ n)) x := fun x _ ↦ by
      have h := ((hasDerivAt_id' x).const_sub 1).fun_pow (n + 1)
      convert h using 1
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
    have hv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ (m + 1) / (m + 1 : ℝ)) (x ^ m) x := fun x _ ↦ by
      have h := (hasDerivAt_pow (m + 1) x).div_const (m + 1 : ℝ)
      convert h using 1
      have : (m + 1 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h1 : ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (n + 1) = ∫ t in (0 : ℝ)..1, (1 - t) ^ (n + 1) * t ^ m := by
      simp only [mul_comm]
    have h2 : ∫ t in (0 : ℝ)..1, -((n + 1 : ℝ) * (1 - t) ^ n) * (t ^ (m + 1) / (m + 1 : ℝ)) =
        -((n + 1 : ℝ) / (m + 1)) * ∫ t in (0 : ℝ)..1, t ^ (m + 1) * (1 - t) ^ n := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1 with t
      ring
    rw [h1, key, h2, ih (m + 1), show m + 1 + n + 1 = m + (n + 1) + 1 by ring, Nat.factorial_succ m, Nat.factorial_succ n]
    have : (m + 1 : ℝ) ≠ 0 := by positivity
    have : ((m + (n + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    simp

section Haar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The integral over `z` of the volume of `U ∩ (z + U)` is the square of the volume of `U`. -/
private theorem lintegral_measure_inter_vadd {U : Set E} (hU : MeasurableSet U) :
    ∫⁻ z, μ (U ∩ (z +ᵥ U)) ∂μ = μ U * μ U := by
  have h1 : ∀ z, μ (U ∩ (z +ᵥ U)) = ∫⁻ x, U.indicator 1 x * U.indicator 1 (x - z) ∂μ := fun z ↦ by
    rw [← lintegral_indicator_one (hU.inter (hU.const_vadd z))]
    refine lintegral_congr fun x ↦ ?_
    rw [inter_indicator_one, Pi.mul_apply]
    congr 1
    have hx : x ∈ z +ᵥ U ↔ x - z ∈ U := by rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub]
    by_cases h : x - z ∈ U
    · rw [indicator_of_mem h, indicator_of_mem (hx.2 h), Pi.one_apply, Pi.one_apply]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hx.1 h)]
  have hm : Measurable (U.indicator (1 : E → ℝ≥0∞)) := measurable_one.indicator hU
  simp_rw [h1]
  rw [lintegral_lintegral_swap (by fun_prop)]
  have h2 : ∀ x, ∫⁻ z, U.indicator (1 : E → ℝ≥0∞) x * U.indicator 1 (x - z) ∂μ = U.indicator 1 x * μ U := fun x ↦ by
    rw [lintegral_const_mul _ (by fun_prop), lintegral_sub_left_eq_self (fun z ↦ U.indicator (1 : E → ℝ≥0∞) z) x,
      lintegral_indicator_one hU]
  simp_rw [h2]
  rw [lintegral_mul_const _ hm, lintegral_indicator_one hU]

/-- If `z ∈ t (U - U)` with `0 ≤ t ≤ 1` and `U` convex, then `U ∩ (z + U)` contains a translate of
`(1 - t) U`. -/
private theorem ofReal_pow_mul_measure_le_measure_inter_vadd {U : Set E} (hU : Convex ℝ U) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {z : E}
    (hz : z ∈ t • (U - U)) : ENNReal.ofReal ((1 - t) ^ finrank ℝ E) * μ U ≤ μ (U ∩ (z +ᵥ U)) := by
  obtain ⟨_, ⟨b, hb, c, hc, rfl⟩, rfl⟩ := hz
  rw [← Measure.addHaar_smul_of_nonneg μ (sub_nonneg.2 h1), ← measure_vadd μ (t • b)]
  refine measure_mono ?_
  rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · simp only [vadd_eq_add]
    exact hU hb hu h0 (sub_nonneg.2 h1) (by ring)
  · rw [mem_vadd_set_iff_neg_vadd_mem]
    have h := hU hc hu h0 (sub_nonneg.2 h1) (by ring)
    convert h using 1
    simp only [vadd_eq_add, smul_sub]
    abel

/-- The volume of `U ∩ (z + U)` is at least `(1 - gauge (U - U) z) ^ d` times the volume of `U`, for
`U` open and convex. -/
private theorem ofReal_max_pow_mul_measure_le {U : Set E} (hU : Convex ℝ U) (hUo : IsOpen U) (hne : U.Nonempty) (hd : finrank ℝ E ≠ 0)
    (hfin : μ U ≠ ∞) (z : E) :
    ENNReal.ofReal (max (1 - gauge (U - U) z) 0 ^ finrank ℝ E) * μ U ≤ μ (U ∩ (z +ᵥ U)) := by
  have hK0 : U - U ∈ 𝓝 (0 : E) := hUo.sub_right.mem_nhds (by obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, x, hx, sub_self x⟩)
  rcases le_or_gt 1 (gauge (U - U) z) with h | h
  · rw [max_eq_right (by linarith), zero_pow hd]
    simp
  rw [max_eq_left (by linarith)]
  have hlim : Filter.Tendsto (fun t : ℝ ↦ ENNReal.ofReal ((1 - t) ^ finrank ℝ E) * μ U) (𝓝[>] gauge (U - U) z)
      (𝓝 (ENNReal.ofReal ((1 - gauge (U - U) z) ^ finrank ℝ E) * μ U)) := by
    refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_) (Or.inr hfin)
    exact ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ finrank ℝ E).tendsto _).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT h] with t ht
  obtain ⟨b, hb0, hbt, hzb⟩ := exists_lt_of_gauge_lt (absorbent_nhds_zero hK0) ht.1
  refine le_trans ?_ (ofReal_pow_mul_measure_le_measure_inter_vadd μ hU hb0.le (hbt.trans ht.2).le hzb)
  gcongr
  linarith [ht.2]

/-- The layer cake lower bound for the integral of `(1 - gauge K z) ^ d` over an open set `K`. -/
private theorem ofReal_integral_mul_measure_le_lintegral {K : Set E} (hK : Convex ℝ K) (hKo : IsOpen K) (hK0 : K ∈ 𝓝 (0 : E)) {n : ℕ}
    (hn : finrank ℝ E = n + 1) :
    ENNReal.ofReal (∫ t in (0 : ℝ)..1, (n + 1) * (t ^ n * (1 - t) ^ (n + 1))) * μ K ≤
      ∫⁻ z, ENNReal.ofReal (max (1 - gauge K z) 0 ^ (n + 1)) ∂μ := by
  have hG : ∀ z, max (1 - gauge K z) 0 ^ (n + 1) = ∫ t in (0 : ℝ)..max (1 - gauge K z) 0, (n + 1 : ℝ) * t ^ n := fun z ↦ by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
    simp
  have hmeas : Measurable fun z ↦ max (1 - gauge K z) 0 :=
    ((continuous_const.sub (continuous_gauge hK hK0)).max continuous_const).measurable
  simp_rw [hG]
  rw [lintegral_comp_eq_lintegral_meas_lt_mul (f := fun z ↦ max (1 - gauge K z) 0) (g := fun t ↦ (n + 1 : ℝ) * t ^ n) μ
    (Filter.Eventually.of_forall fun z ↦ le_max_right _ _) hmeas.aemeasurable
    (fun t _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ by positivity)]
  have hint : IntegrableOn (fun t : ℝ ↦ (n + 1 : ℝ) * (t ^ n * (1 - t) ^ (n + 1))) (Ioc 0 1) :=
    ((Continuous.intervalIntegrable (by fun_prop) 0 1 : IntervalIntegrable _ volume (0 : ℝ) 1)).1
  rw [intervalIntegral.integral_of_le zero_le_one, ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
      have h1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
      have h0 : 0 ≤ t := ht.1.le
      simp only [Pi.zero_apply]
      positivity),
    ← lintegral_mul_const _ (by fun_prop)]
  refine le_trans (setLIntegral_mono_ae' measurableSet_Ioc (Filter.Eventually.of_forall fun t ht ↦ ?_))
    (lintegral_mono_set Ioc_subset_Ioi_self)
  have h1 : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  have h0 : 0 ≤ t := ht.1.le
  rcases h1.eq_or_lt with h | h
  · simp [← h]
  have hsub : (1 - t) • K ⊆ {z | t < max (1 - gauge K z) 0} := fun z hz ↦ by
    have := gauge_lt_of_mem_smul z (1 - t) h hKo hz
    have hlt : t < 1 - gauge K z := by linarith
    exact lt_max_of_lt_left hlt
  calc ENNReal.ofReal ((n + 1) * (t ^ n * (1 - t) ^ (n + 1))) * μ K
      = ENNReal.ofReal ((1 - t) ^ finrank ℝ E) * μ K * ENNReal.ofReal ((n + 1) * t ^ n) := by
        rw [hn, show (n + 1 : ℝ) * (t ^ n * (1 - t) ^ (n + 1)) = (1 - t) ^ (n + 1) * ((n + 1) * t ^ n) by ring,
          ENNReal.ofReal_mul (by positivity)]
        ring
    _ ≤ _ := by
        rw [← Measure.addHaar_smul_of_nonneg μ h1]
        gcongr

/-- The bound for an open convex set of finite volume, in positive dimension. -/
private theorem measure_sub_self_le_of_isOpen {U : Set E} (hU : Convex ℝ U) (hUo : IsOpen U) (hne : U.Nonempty) (hfin : μ U ≠ ∞) {n : ℕ}
    (hn : finrank ℝ E = n + 1) : μ (U - U) ≤ (2 * (n + 1)).choose (n + 1) * μ U := by
  have hK0 : U - U ∈ 𝓝 (0 : E) := hUo.sub_right.mem_nhds (by obtain ⟨x, hx⟩ := hne; exact ⟨x, hx, x, hx, sub_self x⟩)
  have hpos : μ U ≠ 0 := (hUo.measure_pos μ hne).ne'
  have hC : (0 : ℝ) < (2 * (n + 1)).choose (n + 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have hI : ∫ t in (0 : ℝ)..1, (n + 1 : ℝ) * (t ^ n * (1 - t) ^ (n + 1)) = ((2 * (n + 1)).choose (n + 1) : ℝ)⁻¹ := by
    have h : (((2 * (n + 1)).choose (n + 1) * (n + 1).factorial * (n + 1).factorial : ℕ) : ℝ) = (2 * (n + 1)).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 2 * (n + 1) by omega)
      rw [show 2 * (n + 1) - (n + 1) = n + 1 by omega] at this
      exact_mod_cast this
    have hf : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by rw [Nat.factorial_succ]; push_cast; ring
    rw [intervalIntegral.integral_const_mul, integral_pow_mul_one_sub_pow, show n + (n + 1) + 1 = 2 * (n + 1) by ring, ← h, ← mul_div_assoc,
      ← mul_assoc, ← hf]
    push_cast
    have : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have h1 := ofReal_integral_mul_measure_le_lintegral μ (hU.sub hU) hUo.sub_right hK0 hn
  have h2 : (∫⁻ z, ENNReal.ofReal (max (1 - gauge (U - U) z) 0 ^ (n + 1)) ∂μ) * μ U ≤ μ U * μ U := by
    rw [← lintegral_measure_inter_vadd μ hUo.measurableSet, ← lintegral_mul_const' _ _ hfin]
    refine lintegral_mono fun z ↦ ?_
    have := ofReal_max_pow_mul_measure_le μ hU hUo hne (by omega) hfin z
    rwa [hn] at this
  have h3 := h1.trans ((ENNReal.mul_le_mul_iff_left hpos hfin).1 h2)
  rw [hI, ENNReal.ofReal_inv_of_pos hC, ENNReal.ofReal_natCast] at h3
  have hC0 : ((2 * (n + 1)).choose (n + 1) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.ne'
  calc μ (U - U) = (2 * (n + 1)).choose (n + 1) * (((2 * (n + 1)).choose (n + 1) : ℝ≥0∞)⁻¹ * μ (U - U)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hC0 (ENNReal.natCast_ne_top _), one_mul]
    _ ≤ _ := by gcongr

/-- If a convex set `B` is null for a Haar measure, then so is `B - B`. -/
private theorem measure_sub_self_eq_zero_of_convex {B : Set E} (hB : Convex ℝ B) (h : μ B = 0) : μ (B - B) = 0 := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · simp
  have hspan : affineSpan ℝ B ≠ ⊤ := fun htop ↦
    ((isOpen_interior.measure_pos μ (hB.interior_nonempty_iff_affineSpan_eq_top.2 htop)).trans_le (measure_mono interior_subset)).ne' h
  have hdir : (affineSpan ℝ B).direction ≠ ⊤ := fun htop ↦
    hspan ((AffineSubspace.direction_eq_top_iff_of_nonempty (hne.mono (subset_affineSpan ℝ B))).1 htop)
  refine measure_mono_null ?_ (Measure.addHaar_submodule μ _ hdir)
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ B hx) (subset_affineSpan ℝ B hy)

/-- [kallenberg2021], Lemma A6.5 (i) (Rogers and Shephard), for a Haar measure `μ` on a normed space
of finite dimension `d`: `μ (B - B) ≤ (2d choose d) μ B` for every convex set `B`. -/
theorem addHaar_sub_self_le_choose_mul_of_convex {B : Set E} (hB : Convex ℝ B) :
    μ (B - B) ≤ (2 * finrank ℝ E).choose (finrank ℝ E) * μ B := by
  rcases hd : finrank ℝ E with _ | n
  · have : Subsingleton E := finrank_zero_iff.1 hd
    simp only [mul_zero, Nat.choose_self, Nat.cast_one, one_mul]
    refine measure_mono ?_
    rintro _ ⟨x, hx, y, _, rfl⟩
    rwa [Subsingleton.elim ((fun a b ↦ a - b) x y) x]
  rcases eq_or_ne (μ B) 0 with h0 | h0
  · simp [measure_sub_self_eq_zero_of_convex μ hB h0]
  rcases eq_or_ne (μ B) ∞ with htop | htop
  · have : ((2 * (n + 1)).choose (n + 1) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    rw [htop, ENNReal.mul_top this]
    exact le_top
  have hvol : μ (interior B) = μ B := measure_interior_of_null_frontier (hB.addHaar_frontier μ)
  have hne : (interior B).Nonempty := nonempty_of_measure_ne_zero (hvol ▸ h0)
  have hsub : B - B ⊆ closure (interior B - interior B) := by
    have hcl : B ⊆ closure (interior B) := by
      rw [hB.closure_interior_eq_closure_of_nonempty_interior hne]
      exact subset_closure
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact map_mem_closure₂ continuous_sub (hcl hx) (hcl hy) fun a ha b hb ↦ sub_mem_sub ha hb
  calc μ (B - B) ≤ μ (closure (interior B - interior B)) := measure_mono hsub
    _ = μ (interior B - interior B) := measure_closure_of_null_frontier ((hB.interior.sub hB.interior).addHaar_frontier μ)
    _ ≤ (2 * (n + 1)).choose (n + 1) * μ (interior B) :=
        measure_sub_self_le_of_isOpen μ hB.interior isOpen_interior hne (hvol ▸ htop) hd
    _ = _ := by rw [hvol]

end Haar

variable {d : ℕ}

/-- [kallenberg2021], Lemma A6.5 (i) (Rogers and Shephard): `λ^d(B - B) ≤ (2d choose d) λ^d B` for a
convex set `B` in `ℝ^d`. The set can be empty or unbounded, and it need not be a Borel set. -/
theorem volume_sub_self_le_choose_mul_of_convex {B : Set (EuclideanSpace ℝ (Fin d))} (hB : Convex ℝ B) :
    volume (B - B) ≤ (2 * d).choose d * volume B := by
  simpa only [finrank_euclideanSpace_fin] using addHaar_sub_self_le_choose_mul_of_convex volume hB

end Kallenberg.Internal.ErgodicTheory
