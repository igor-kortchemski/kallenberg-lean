/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LargeDeviations.LargeDeviationPaths
public import Kallenberg.Internal.LargeDeviations.PathEnergyDensities
import Kallenberg.Internal.BrownianCalculus.BrownianPaths
import Kallenberg.Internal.LargeDeviations.GaussianRates
import Kallenberg.Internal.LargeDeviations.EnergyLevelCompactness
import Kallenberg.Internal.LargeDeviations.BrownianPathOscillations
import Kallenberg.Internal.LargeDeviations.ExponentialRateCalculus
import Kallenberg.Internal.LargeDeviations.GoodRateExponentialTightness

/-! # Auxiliary results: Schilder's theorem

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.SchilderTheorem`.

* `measure_exists_le_mul_norm_sub_polygonalInterpolation_le`: the probability that a rescaled
  Brownian path is far from its polygonal interpolation.
* `limsup_mul_log_measure_norm_sub_polygonalInterpolation_le`: the exponential rate of this
  probability.
* `eventually_limsup_norm_sub_polygonalInterpolation_le`: this rate is as negative as wanted on fine
  grids.
* `hasLargeDeviationPrinciple_smul_brownianMotion`: Schilder's theorem. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LargeDeviations

variable {d : ℕ} {T : ℝ≥0} {N : ℕ}

/-! ### Polygonal interpolation on a regular grid -/

/-- A uniform strict bound on the oscillations in the cells of the grid gives twice this bound for
the distance to the polygonal interpolation. -/
theorem norm_sub_polygonalInterpolation_lt (hT : 0 < T) (hN : 0 < N) {x : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hx : Continuous x)
    (hx0 : x 0 = 0) {c : ℝ}
    (h : ∀ k < N, ∀ s ∈ Set.Icc ((k : ℝ≥0) * gridStep T N) (((k : ℝ≥0) + 1) * gridStep T N), ‖x s - x ((k : ℝ≥0) * gridStep T N)‖ < c)
    {s : ℝ≥0} (hs : s ≤ T) : ‖x s - polygonalInterpolation T N x s‖ < 2 * c := by
  have hδ : 0 < gridStep T N := gridStep_pos hT hN
  have hN' : (0 : ℝ≥0) < N := by exact_mod_cast hN
  have hNδ : (N : ℝ≥0) * gridStep T N = T := by
    unfold gridStep
    exact mul_div_cancel₀ _ hN'.ne'
  obtain ⟨k, hk, hks⟩ : ∃ k < N, s ∈ Set.Icc ((k : ℝ≥0) * gridStep T N) (((k : ℝ≥0) + 1) * gridStep T N) := by
    rcases hs.eq_or_lt with rfl | hs
    · refine ⟨N - 1, by omega, ?_, ?_⟩
      · conv_rhs => rw [← hNδ]
        gcongr
        omega
      · have h1 : ((N - 1 : ℕ) : ℝ≥0) + 1 = N := by exact_mod_cast Nat.sub_add_cancel hN
        rw [h1, hNδ]
    · refine ⟨⌊s / gridStep T N⌋₊, ?_, ?_, ?_⟩
      · rw [Nat.floor_lt zero_le, div_lt_iff₀ hδ, hNδ]
        exact hs
      · rw [← le_div_iff₀ hδ]
        exact Nat.floor_le zero_le
      · rw [← div_le_iff₀ hδ]
        exact (Nat.lt_floor_add_one _).le
  refine (norm_sub_polygonalInterpolation_le hT hN hx hx0 (k := ⟨k, hk⟩) hks).trans_lt ?_
  have hne : ((fun u ↦ ‖x u - x ((k : ℝ≥0) * gridStep T N)‖) ''
      Set.Icc ((k : ℝ≥0) * gridStep T N) (((k : ℝ≥0) + 1) * gridStep T N)).Nonempty := ⟨_, s, hks, rfl⟩
  have hc := isCompact_Icc.image (f := fun u ↦ ‖x u - x ((k : ℝ≥0) * gridStep T N)‖) (s := Set.Icc ((k : ℝ≥0) * gridStep T N)
    (((k : ℝ≥0) + 1) * gridStep T N)) (hx.sub continuous_const).norm
  obtain ⟨u, hu, hu'⟩ := hc.sSup_mem hne
  have h1 := h k hk u hu
  simp only at hu'
  rw [hu'] at h1
  linarith

/-- The probability that a Brownian path, multiplied by `ε`, is at distance at least `h` from its
polygonal interpolation with `N` cells on `[0, T]` is at most `4 d N exp (-(h² N / (8 d T)) / ε²)`.
-/
theorem measure_exists_le_mul_norm_sub_polygonalInterpolation_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hW : IsBrownianVec (fun t ω ↦ W ω t) P) (hT : 0 < T) (hN : 0 < N) {h ε : ℝ} (hh : 0 < h)
    (hε : 0 < ε) :
    P {ω | ∃ s ≤ T, h ≤ ε * ‖W ω s - polygonalInterpolation T N (W ω) s‖} ≤
      ENNReal.ofReal (4 * d * N * Real.exp (-(h ^ 2 * N / (8 * d * T)) / ε ^ 2)) := by
  have hP := isProbabilityMeasure_of_isBrownianVec hW
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h1 := measure_exists_le_norm_sub_le hW N (gridStep T N) (h := h / (2 * ε)) (by positivity)
  refine (measure_mono_ae ?_).trans (h1.trans_eq ?_)
  · filter_upwards [Kallenberg.Internal.BrownianCalculus.eval_zero_ae_eq_zero_of_isBrownianVec hW] with ω h0 hω
    by_contra hcon
    obtain ⟨s, hs, hω⟩ := hω
    have h2 := norm_sub_polygonalInterpolation_lt hT hN (W ω).continuous h0 (c := h / (2 * ε)) (fun k hk s hs ↦ by
      by_contra hlt
      exact hcon ⟨k, hk, s, hs, not_lt.1 hlt⟩) hs
    have h3 : ε * ‖W ω s - polygonalInterpolation T N (W ω) s‖ < ε * (2 * (h / (2 * ε))) := mul_lt_mul_of_pos_left h2 hε
    have h4 : ε * (2 * (h / (2 * ε))) = h := by field_simp
    linarith
  · congr 3
    have h5 : ((gridStep T N : ℝ≥0) : ℝ) = T / N := by simp [gridStep]
    rw [h5]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      field_simp
      norm_num

/-- The rate, at speed `ε²`, of the probability that a Brownian path multiplied by `ε` is at
distance at least `h` from its polygonal interpolation with `N` cells on `[0, T]` is at most
`-h² N / (8 d T)`. -/
theorem limsup_mul_log_measure_norm_sub_polygonalInterpolation_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hW : IsBrownianVec (fun t ω ↦ W ω t) P) (hT : 0 < T) (hN : 0 < N) {h : ℝ} (hh : 0 < h) :
    limsup (fun ε : ℝ ↦ ((ε ^ 2 : ℝ) : EReal) *
        ENNReal.log (P {ω | ∃ s ≤ T, h ≤ ε * ‖W ω s - polygonalInterpolation T N (W ω) s‖})) (𝓝[>] 0) ≤
      ((-(h ^ 2 * N / (8 * d * T)) : ℝ) : EReal) := by
  refine limsup_mul_log_le_of_eventually_le tendsto_sq_nhdsGT_zero (C := ENNReal.ofReal (4 * d * N)) ENNReal.ofReal_ne_top ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact measure_exists_le_mul_norm_sub_polygonalInterpolation_le hW hT hN hh hε

/-- For every real `a` and every `h > 0`, on all sufficiently fine grids on `[0, T]`, the rate at
speed `ε²` of the probability that a Brownian path multiplied by `ε` is at distance at least `h`
from its polygonal interpolation is at most `-a`. The case `d = 0` is included. -/
theorem eventually_limsup_norm_sub_polygonalInterpolation_le {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hW : IsBrownianVec (fun t ω ↦ W ω t) P) (hT : 0 < T) {h : ℝ} (hh : 0 < h) (a : ℝ) :
    ∀ᶠ N : ℕ in atTop, limsup (fun ε : ℝ ↦ ((ε ^ 2 : ℝ) : EReal) *
        ENNReal.log (P {ω | ∃ s ≤ T, h ≤ ε * ‖W ω s - polygonalInterpolation T N (W ω) s‖})) (𝓝[>] 0) ≤ ((-a : ℝ) : EReal) := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · filter_upwards [eventually_gt_atTop 0] with N hN
    refine limsup_mul_log_le_of_eventually_le tendsto_sq_nhdsGT_zero (C := 1) ENNReal.one_ne_top ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    refine (measure_exists_le_mul_norm_sub_polygonalInterpolation_le hW hT hN hh hε).trans ?_
    simp
  · have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have h1 : Tendsto (fun N : ℕ ↦ h ^ 2 / (8 * d * T) * (N : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
    filter_upwards [eventually_gt_atTop 0, h1.eventually_ge_atTop a] with N hN ha
    refine (limsup_mul_log_measure_norm_sub_polygonalInterpolation_le hW hT hN hh).trans (EReal.coe_le_coe_iff.2 (neg_le_neg ?_))
    rwa [mul_div_right_comm]

/-! ### Polygonal paths with normalized increments -/

/-- The increments, on the grid with `N` cells on `[0, T]`, whose normalized coordinates are those
of `z`. -/
private noncomputable def gridIncrement (T : ℝ≥0) (N : ℕ) (z : EuclideanSpace ℝ (Fin N × Fin d)) (k : Fin N) : EuclideanSpace ℝ (Fin d) :=
  √(gridStep T N : ℝ) • WithLp.toLp 2 fun i ↦ z (k, i)

/-- The normalized increments of a path on the grid with `N` cells on `[0, T]`. -/
private noncomputable def normalizedIncrement (T : ℝ≥0) (N : ℕ) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin N × Fin d) :=
  WithLp.toLp 2 fun p : Fin N × Fin d ↦
    (√(gridStep T N : ℝ))⁻¹ * (x ((((p.1 : ℕ) : ℝ≥0) + 1) * gridStep T N) p.2 - x (((p.1 : ℕ) : ℝ≥0) * gridStep T N) p.2)

/-- The polygonal interpolation is the polygonal path given by the normalized increments. -/
private lemma polygonalPath_normalizedIncrement (hT : 0 < T) (hN : 0 < N) (x : ℝ≥0 → EuclideanSpace ℝ (Fin d)) :
    polygonalPath T N (gridIncrement T N (normalizedIncrement T N x)) = polygonalInterpolation T N x := by
  unfold polygonalInterpolation
  congr 1
  funext k
  ext i
  have h : √(gridStep T N : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast gridStep_pos hT hN)).ne'
  simp [gridIncrement, normalizedIncrement, mul_inv_cancel_left₀ h]

/-- The energy of the polygonal path with normalized increments `z` is `|z|² / 2`. -/
private lemma pathEnergy_polygonalPath_gridIncrement (hT : 0 < T) (hN : 0 < N) (z : EuclideanSpace ℝ (Fin N × Fin d)) :
    pathEnergy (polygonalPath T N (gridIncrement T N z)) = ENNReal.ofReal (‖z‖ ^ 2 / 2) := by
  have hδ : (0 : ℝ) < gridStep T N := by exact_mod_cast gridStep_pos hT hN
  have h1 (k : Fin N) : ‖gridIncrement T N z k‖ₑ ^ 2 = ENNReal.ofReal (gridStep T N * ∑ i, z (k, i) ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), gridIncrement, norm_smul, mul_pow, EuclideanSpace.real_norm_sq_eq,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt hδ.le]
  have h2 : 2 * (gridStep T N : ℝ≥0∞) = ENNReal.ofReal (2 * gridStep T N) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
  rw [pathEnergy_polygonalPath hT hN, Finset.sum_congr rfl fun k _ ↦ h1 k, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ by positivity),
    ← Finset.mul_sum, ← Fintype.sum_prod_type (f := fun p : Fin N × Fin d ↦ z p ^ 2), ← EuclideanSpace.real_norm_sq_eq, h2,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

/-- The polygonal path with normalized increments `z`, as an element of `C([0, T], ℝᵈ)`. -/
private noncomputable def polygonalMap (hT : 0 < T) (hN : 0 < N) (z : EuclideanSpace ℝ (Fin N × Fin d)) :
    C(Set.Iic T, EuclideanSpace ℝ (Fin d)) where
  toFun t := polygonalPath T N (gridIncrement T N z) t
  continuous_toFun := (Kallenberg.Internal.BrownianCalculus.continuous_and_ae_eq_of_isCameronMartinDensity
    (isCameronMartinDensity_polygonalDensity hT hN _)).1.comp continuous_subtype_val

private lemma polygonalMap_apply (hT : 0 < T) (hN : 0 < N) (z : EuclideanSpace ℝ (Fin N × Fin d)) (t : Set.Iic T) :
    polygonalMap hT hN z t = polygonalPath T N (gridIncrement T N z) t :=
  rfl

/-- The energy of `polygonalMap z` is `|z|² / 2`. -/
private lemma pathEnergy_iicExtend_polygonalMap (hT : 0 < T) (hN : 0 < N) (z : EuclideanSpace ℝ (Fin N × Fin d)) :
    pathEnergy (Set.IicExtend (polygonalMap hT hN z)) = ENNReal.ofReal (‖z‖ ^ 2 / 2) := by
  rw [← pathEnergy_polygonalPath_gridIncrement hT hN z]
  congr 1
  funext t
  rcases le_total t T with ht | ht
  · rw [Set.IicExtend_of_mem _ (Set.mem_Iic.2 ht), polygonalMap_apply]
  · rw [Set.IicExtend_of_le _ ht,polygonalMap_apply, polygonalPath_eq_sum_of_le hT hN _ ht,
      polygonalPath_eq_sum_of_le hT hN _ le_rfl]

private lemma polygonalMap_smul (hT : 0 < T) (hN : 0 < N) (c : ℝ) (z : EuclideanSpace ℝ (Fin N × Fin d)) :
    polygonalMap hT hN (c • z) = c • polygonalMap hT hN z := by
  ext1 t
  rw [ContinuousMap.smul_apply, polygonalMap_apply, polygonalMap_apply, polygonalPath_eq_sum hT hN, polygonalPath_eq_sum hT hN,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h : gridIncrement T N (c • z) k = c • gridIncrement T N z k := by
    ext i
    simp [gridIncrement, mul_left_comm]
  rw [h, smul_comm]

private lemma continuous_polygonalMap (hT : 0 < T) (hN : 0 < N) :
    Continuous (polygonalMap (d := d) hT hN) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  simp only [Function.uncurry_def, polygonalMap_apply, polygonalPath_eq_sum hT hN, gridIncrement]
  have h (k : Fin N) : Continuous fun q : EuclideanSpace ℝ (Fin N × Fin d) × Set.Iic T ↦
      min 1 (((q.2 : ℝ≥0) - ((k : ℕ) : ℝ≥0) * gridStep T N) / gridStep T N) := by
    simp only [div_eq_mul_inv]
    fun_prop
  refine continuous_finsetSum _ fun k _ ↦ (h k).smul ?_
  fun_prop

/-- The normalized increments of a Brownian motion have the standard Gaussian law. -/
private lemma hasLaw_normalizedIncrement {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))} (hW : IsBrownianVec (fun t ω ↦ W ω t) P) (hT : 0 < T) (hN : 0 < N) :
    HasLaw (fun ω ↦ normalizedIncrement T N (W ω)) (stdGaussian (EuclideanSpace ℝ (Fin N × Fin d))) P :=
  hasLaw_normalizedIncrements hW N (gridStep_pos hT hN).ne'

/-! ### The two bounds, for a path version of the Brownian motion -/

section Bounds

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {W : Ω → C(ℝ≥0, EuclideanSpace ℝ (Fin d))}

/-- Off the exceptional event, the rescaled path is close to the polygonal path of its normalized
increments. -/
private lemma dist_smul_restrict_polygonalMap_lt [CompactSpace (Set.Iic T)] (hT : 0 < T) (hN : 0 < N)
    {x : C(ℝ≥0, EuclideanSpace ℝ (Fin d))} {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hx : ¬∃ s ≤ T, h ≤ ε * ‖x s - polygonalInterpolation T N x s‖) :
    dist (ε • x.restrict (Set.Iic T)) (polygonalMap hT hN (ε • normalizedIncrement T N x)) < h := by
  rw [ContinuousMap.dist_lt_iff hh]
  intro t
  rw [polygonalMap_smul, ContinuousMap.smul_apply, ContinuousMap.smul_apply, polygonalMap_apply, polygonalPath_normalizedIncrement hT hN,
    dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hε.le]
  by_contra hlt
  exact hx ⟨t, t.2, not_lt.1 hlt⟩

/-- An event for the normalized increments has its probability under the standard Gaussian law. -/
private lemma measure_normalizedIncrement (hW : IsBrownianVec (fun t ω ↦ W ω t) P) (hT : 0 < T) (hN : 0 < N)
    {A : Set (EuclideanSpace ℝ (Fin N × Fin d))} (hA : MeasurableSet A) :
    P {ω | normalizedIncrement T N (W ω) ∈ A} = stdGaussian (EuclideanSpace ℝ (Fin N × Fin d)) A := by
  have h := hasLaw_normalizedIncrement hW hT hN
  rw [← h.map_eq, Measure.map_apply_of_aemeasurable h.aemeasurable hA]
  rfl

/-- The upper bound for closed sets. -/
private lemma limsup_mul_log_measure_smul_restrict_le (hW : IsBrownianVec (fun t ω ↦ W ω t) P) (hT : 0 < T)
    {F : Set C(Set.Iic T, EuclideanSpace ℝ (Fin d))} (hF : IsClosed F) :
    limsup (fun ε : ℝ ↦ ((ε ^ 2 : ℝ) : EReal) * ENNReal.log (P {ω | ε • (W ω).restrict (Set.Iic T) ∈ F})) (𝓝[>] 0) ≤
      -((⨅ x ∈ F, pathEnergy (Set.IicExtend x) : ℝ≥0∞) : EReal) := by
  have hc : CompactSpace (Set.Iic T) := compactSpace_Iic T
  have key (a : ℝ) (ha : (a : EReal) < ((⨅ x ∈ F, pathEnergy (Set.IicExtend x) : ℝ≥0∞) : EReal)) :
      limsup (fun ε : ℝ ↦ ((ε ^ 2 : ℝ) : EReal) * ENNReal.log (P {ω | ε • (W ω).restrict (Set.Iic T) ∈ F})) (𝓝[>] 0) ≤
        ((-a : ℝ) : EReal) := by
    obtain ⟨h, hh, hr⟩ := exists_pos_le_iInf_cthickening_of_isGoodRateFunction isGoodRateFunction_pathEnergy_iicExtend hF ha
    obtain ⟨N, hN, hNa⟩ := ((eventually_gt_atTop 0).and (eventually_limsup_norm_sub_polygonalInterpolation_le hW hT hh a)).exists
    refine (limsup_mul_log_mono tendsto_sq_nhdsGT_zero
      (b := fun ε ↦ P {ω | √(2 * a) ≤ ε * ‖normalizedIncrement T N (W ω)‖} +
        P {ω | ∃ s ≤ T, h ≤ ε * ‖W ω s - polygonalInterpolation T N (W ω) s‖}) ?_).trans
      ((limsup_mul_log_add_le tendsto_sq_nhdsGT_zero).trans (max_le ?_ hNa))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
      by_cases hω' : ∃ s ≤ T, h ≤ ε * ‖W ω s - polygonalInterpolation T N (W ω) s‖
      · exact Or.inr hω'
      · left
        have h1 := dist_smul_restrict_polygonalMap_lt hT hN hh hε hω'
        rw [dist_comm] at h1
        have h2 := hr.trans (EReal.coe_ennreal_le_coe_ennreal_iff.2
          (iInf₂_le _ (Metric.mem_cthickening_of_dist_le _ _ h F hω h1.le)))
        rw [pathEnergy_iicExtend_polygonalMap, EReal.coe_ennreal_ofReal, max_eq_left (by positivity), EReal.coe_le_coe_iff,
          norm_smul, Real.norm_of_nonneg (le_of_lt hε)] at h2
        exact Real.sqrt_le_iff.2 ⟨mul_nonneg (le_of_lt hε) (norm_nonneg _), by linarith⟩
    · have h3 (ε : ℝ) : P {ω | √(2 * a) ≤ ε * ‖normalizedIncrement T N (W ω)‖} =
          stdGaussian (EuclideanSpace ℝ (Fin N × Fin d)) {z | √(2 * a) ≤ ε * ‖z‖} :=
        measure_normalizedIncrement hW hT hN (A := {z | √(2 * a) ≤ ε * ‖z‖}) (measurableSet_le measurable_const (by fun_prop))
      simp only [h3]
      refine (stdGaussian_limsup_log_measure_norm_ge (Real.sqrt_nonneg _)).trans (EReal.coe_le_coe_iff.2 (neg_le_neg ?_))
      rcases le_total 0 a with ha0 | ha0
      · rw [Real.sq_sqrt (by positivity)]
        linarith
      · exact ha0.trans (by positivity)
  by_contra hcon
  obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hcon)
  have h4 := key (-c) (by rw [EReal.coe_neg]; exact EReal.neg_lt_comm.1 hc1)
  rw [neg_neg] at h4
  exact absurd hc2 h4.not_gt

/-- The lower bound for open sets. -/
private lemma le_liminf_mul_log_measure_smul_restrict (hW : IsBrownianVec (fun t ω ↦ W ω t) P) (hT : 0 < T)
    {G : Set C(Set.Iic T, EuclideanSpace ℝ (Fin d))} (hG : IsOpen G) :
    -((⨅ x ∈ G, pathEnergy (Set.IicExtend x) : ℝ≥0∞) : EReal) ≤
      liminf (fun ε : ℝ ↦ ((ε ^ 2 : ℝ) : EReal) * ENNReal.log (P {ω | ε • (W ω).restrict (Set.Iic T) ∈ G})) (𝓝[>] 0) := by
  have hc : CompactSpace (Set.Iic T) := compactSpace_Iic T
  refine neg_iInf_mem_le_iff.2 fun x hx ↦ ?_
  by_cases hI : pathEnergy (Set.IicExtend x) = ∞
  · rw [hI, EReal.coe_ennreal_top, EReal.neg_top]
    exact bot_le
  let y : ℝ≥0 → EuclideanSpace ℝ (Fin d) := Set.IicExtend x
  let e : ℝ := (pathEnergy y).toReal
  have he : 0 ≤ e := ENNReal.toReal_nonneg
  have hIe : -((pathEnergy (Set.IicExtend x) : ℝ≥0∞) : EReal) = ((-e : ℝ) : EReal) := by
    rw [EReal.coe_neg, ← ENNReal.ofReal_toReal hI, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg]
  rw [hIe]
  obtain ⟨f, hf, -⟩ := (pathEnergy_lt_top_iff y).1 (lt_top_iff_ne_top.2 hI)
  obtain ⟨hy, hy0, -⟩ := Kallenberg.Internal.BrownianCalculus.continuous_and_ae_eq_of_isCameronMartinDensity hf
  obtain ⟨r, hr, hrG⟩ := Metric.isOpen_iff.1 hG x hx
  let h : ℝ := r / 3
  have hh : 0 < h := by positivity
  have hstep : Tendsto (fun N : ℕ ↦ √(2 * ((T : ℝ) / N) * e)) atTop (𝓝 0) := by
    have h1 := (((tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).const_mul 2).mul_const e).sqrt
    simpa using h1
  obtain ⟨N, hN, hNe, hNh⟩ := ((eventually_gt_atTop 0).and ((eventually_limsup_norm_sub_polygonalInterpolation_le hW hT hh (e + 1)).and
    (hstep.eventually_lt_const (half_pos hh)))).exists
  let v := normalizedIncrement T N y
  have hv : ‖v‖ ^ 2 / 2 ≤ e := by
    refine (ENNReal.ofReal_le_iff_le_toReal hI).1 ?_
    rw [← pathEnergy_polygonalPath_gridIncrement hT hN, polygonalPath_normalizedIncrement hT hN]
    exact pathEnergy_polygonalInterpolation_le hT hN hf
  have hvx : dist (polygonalMap hT hN v) x < h := by
    rw [dist_comm, ContinuousMap.dist_lt_iff hh]
    intro t
    rw [polygonalMap_apply, polygonalPath_normalizedIncrement hT hN, dist_eq_norm, ← Set.IicExtend_coe x t]
    refine (norm_sub_polygonalInterpolation_lt hT hN hy hy0 (c := h / 2) (fun k _ s hs ↦ ?_) t.2).trans_eq (by ring)
    refine (norm_sub_le_sqrt_mul_pathEnergy (lt_top_iff_ne_top.2 hI) hs.1).trans_lt (lt_of_le_of_lt ?_ hNh)
    have h2 : ((s - (k : ℝ≥0) * gridStep T N : ℝ≥0) : ℝ) ≤ T / N := by
      have h3 : s - (k : ℝ≥0) * gridStep T N ≤ gridStep T N := by
        rw [tsub_le_iff_left]
        exact hs.2.trans_eq (by ring)
      calc ((s - (k : ℝ≥0) * gridStep T N : ℝ≥0) : ℝ) ≤ gridStep T N := by exact_mod_cast h3
        _ = T / N := by simp [gridStep]
    exact Real.sqrt_le_sqrt (by gcongr)
  obtain ⟨η, hη, hηv⟩ := Metric.continuousAt_iff.1 ((continuous_polygonalMap (d := d) hT hN).continuousAt (x := v)) h hh
  have h3 (ε : ℝ) : P {ω | ‖ε • normalizedIncrement T N (W ω) - v‖ < η} =
      stdGaussian (EuclideanSpace ℝ (Fin N × Fin d)) {z | ‖ε • z - v‖ < η} :=
    measure_normalizedIncrement hW hT hN (A := {z | ‖ε • z - v‖ < η}) (measurableSet_lt (by fun_prop) measurable_const)
  refine le_liminf_mul_log_of_le_add tendsto_sq_nhdsGT_zero (a := fun ε ↦ P {ω | ‖ε • normalizedIncrement T N (W ω) - v‖ < η})
    (c := fun ε ↦ P {ω | ∃ s ≤ T, h ≤ ε * ‖W ω s - polygonalInterpolation T N (W ω) s‖}) ?_
    (hNe.trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
    by_cases hω' : ∃ s ≤ T, h ≤ ε * ‖W ω s - polygonalInterpolation T N (W ω) s‖
    · exact Or.inr hω'
    · left
      have h4 := dist_smul_restrict_polygonalMap_lt hT hN hh hε hω'
      have h5 := hηv (x := ε • normalizedIncrement T N (W ω)) (by rw [dist_eq_norm]; exact hω)
      refine hrG (Metric.mem_ball.2 ?_)
      have h6 := dist_triangle4 (ε • (W ω).restrict (Set.Iic T)) (polygonalMap hT hN (ε • normalizedIncrement T N (W ω)))
        (polygonalMap hT hN v) x
      have h7 : h + h + h = r := by simp only [h]; ring
      linarith
  · simp only [h3]
    exact (EReal.coe_le_coe_iff.2 (neg_le_neg hv)).trans (stdGaussian_le_liminf_log_measure_norm_sub_lt v hη)

end Bounds

/-! ### Schilder's theorem -/

/-- [kallenberg2021], Theorem 24.6 (Schilder): if `X` is a random element of `C([0, T], ℝᵈ)` with
the finite-dimensional laws of a Brownian motion, the paths `ε X` satisfy the large deviation
principle as `ε → 0`, with speed `ε²` and rate `½ ‖ẋ‖₂²`, and the rate is good. -/
theorem hasLargeDeviationPrinciple_smul_brownianMotion {d : ℕ} {T : ℝ≥0} {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} {P' : Measure Ω'} {B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianVec B P')
    {X : Ω → C(Set.Iic T, EuclideanSpace ℝ (Fin d))}
    (hX : ∀ (k : ℕ) (t : Fin k → Set.Iic T), IdentDistrib (fun ω j ↦ X ω (t j)) (fun ω j ↦ B (t j) ω) P P') :
    HasLargeDeviationPrinciple (fun ε : ℝ ↦ P.map fun ω ↦ ε • X ω) (fun ε ↦ ε ^ 2) (𝓝[>] 0) (fun x ↦ pathEnergy (Set.IicExtend x)) ∧
      IsGoodRateFunction fun x : C(Set.Iic T, EuclideanSpace ℝ (Fin d)) ↦ pathEnergy (Set.IicExtend x) := by
  refine ⟨?_, isGoodRateFunction_pathEnergy_iicExtend⟩
  obtain ⟨W, hWm, hW0, hWB, hW⟩ := exists_continuousMap_of_isBrownianVec hB
  have hP' := isProbabilityMeasure_of_isBrownianVec hB
  obtain ⟨hXm, hXW⟩ := map_eq_map_restrict_of_identDistrib hW hWB hX
  have hlaw (ε : ℝ) {A : Set C(Set.Iic T, EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
      P.map (fun ω ↦ ε • X ω) A = P' {ω | ε • (W ω).restrict (Set.Iic T) ∈ A} := by
    have hs : Measurable fun x : C(Set.Iic T, EuclideanSpace ℝ (Fin d)) ↦ ε • x := (continuous_const_smul ε).measurable
    have hR : AEMeasurable (fun ω ↦ (W ω).restrict (Set.Iic T)) P' :=
      (ContinuousMap.continuous_restrict (Set.Iic T)).measurable.comp_aemeasurable hWm
    have h1 : P.map (fun ω ↦ ε • X ω) = P'.map fun ω ↦ ε • (W ω).restrict (Set.Iic T) := by
      have h2 := congrArg (Measure.map fun x : C(Set.Iic T, EuclideanSpace ℝ (Fin d)) ↦ ε • x) hXW
      rwa [AEMeasurable.map_map_of_aemeasurable hs.aemeasurable hXm, AEMeasurable.map_map_of_aemeasurable hs.aemeasurable hR] at h2
    have hsR : AEMeasurable (fun ω ↦ ε • (W ω).restrict (Set.Iic T)) P' := hs.comp_aemeasurable hR
    rw [h1, Measure.map_apply_of_aemeasurable hsR hA]
    rfl
  rcases eq_or_ne T 0 with rfl | hT
  · have hzero (x : C(Set.Iic (0 : ℝ≥0), EuclideanSpace ℝ (Fin d))) (hx : x ⟨0, le_rfl⟩ = 0) : x = 0 := by
      ext1 t
      have ht : t = ⟨0, le_rfl⟩ := Subtype.ext (le_antisymm t.2 zero_le)
      rw [ht, hx, ContinuousMap.zero_apply]
    have hR (ε : ℝ) (ω : Ω') : ε • (W ω).restrict (Set.Iic 0) = 0 := by
      rw [hzero ((W ω).restrict (Set.Iic 0)) (hW0 ω), smul_zero]
    refine ⟨tendsto_sq_nhdsGT_zero, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
    · simp only [hlaw _ hG.measurableSet, hR]
      refine neg_iInf_mem_le_iff.2 fun x hx ↦ ?_
      by_cases hI : pathEnergy (Set.IicExtend x) = ∞
      · rw [hI, EReal.coe_ennreal_top, EReal.neg_top]
        exact bot_le
      · obtain ⟨f, hf, -⟩ := (pathEnergy_lt_top_iff _).1 (lt_top_iff_ne_top.2 hI)
        have hx0 := (Kallenberg.Internal.BrownianCalculus.continuous_and_ae_eq_of_isCameronMartinDensity hf).2.1
        rw [Set.IicExtend_self] at hx0
        rw [hzero x hx0] at hx
        have h1 : ((0 : ℝ) : EReal) ≤ liminf (fun ε : ℝ ↦ ((ε ^ 2 : ℝ) : EReal) *
            ENNReal.log (P' {_ω | (0 : C(Set.Iic (0 : ℝ≥0), EuclideanSpace ℝ (Fin d))) ∈ G})) (𝓝[>] 0) :=
          le_liminf_mul_log_of_eventually_le tendsto_sq_nhdsGT_zero (C := 1) one_ne_zero (.of_forall fun ε ↦ by simp [hx])
        refine le_trans ?_ h1
        rw [EReal.neg_le, EReal.coe_zero, neg_zero]
        exact EReal.coe_ennreal_nonneg _
    · simp only [hlaw _ hF.measurableSet, hR]
      by_cases h0 : (0 : C(Set.Iic (0 : ℝ≥0), EuclideanSpace ℝ (Fin d))) ∈ F
      · have h1 : (⨅ x ∈ F, pathEnergy (Set.IicExtend x)) = 0 := by
          refine le_antisymm ((iInf₂_le _ h0).trans_eq ?_) zero_le
          exact pathEnergy_zero
        rw [h1, EReal.coe_ennreal_zero, neg_zero, ← EReal.coe_zero]
        exact limsup_mul_log_le_of_eventually_le tendsto_sq_nhdsGT_zero (C := 1) ENNReal.one_ne_top (.of_forall fun ε ↦ by simp [h0])
      · simp only [h0, Set.ofPred_false, measure_empty]
        rw [limsup_mul_log_zero tendsto_sq_nhdsGT_zero]
        exact bot_le
  · have hT' : 0 < T := pos_iff_ne_zero.2 hT
    refine ⟨tendsto_sq_nhdsGT_zero, fun G hG ↦ ?_, fun F hF ↦ ?_⟩
    · simp only [hlaw _ hG.measurableSet]
      exact le_liminf_mul_log_measure_smul_restrict hW hT' hG
    · simp only [hlaw _ hF.measurableSet]
      exact limsup_mul_log_measure_smul_restrict_le hW hT' hF

end Kallenberg.Internal.LargeDeviations
