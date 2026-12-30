/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.Internal.LocalTime.PathMeasureCalculus
public import Kallenberg.Internal.LocalTime.DensityAdditiveFunctional
public import Kallenberg.Internal.LocalTime.VolkonskyApproximationBounds

/-! # Auxiliary results: Volkonsky: existence of the functional

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.AdditiveFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.LocalTime

/-! ### Exponential weights and integration by parts, for one path -/

section Path

attribute [local instance] Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal

private lemma continuous_expWeight (c : ℝ) : Continuous fun s : ℝ≥0 ↦ Real.exp (c * s) := by
  fun_prop

private lemma expWeight_le (c : ℝ) {s t : ℝ≥0} (hst : s ≤ t) : Real.exp (c * s) ≤ Real.exp (|c| * t) := by
  refine Real.exp_le_exp.2 ?_
  have h1 : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  calc c * s ≤ |c| * s := mul_le_mul_of_nonneg_right (le_abs_self c) s.coe_nonneg
    _ ≤ |c| * t := mul_le_mul_of_nonneg_left h1 (abs_nonneg c)

private lemma lebesgueNNReal_Ioc_lt_top (t : ℝ≥0) : lebesgueNNReal (Set.Ioc 0 t) < ∞ := by
  rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  exact tsub_le_self.trans_lt ENNReal.coe_lt_top

private lemma lebesgueNNReal_real_Ioc (t : ℝ≥0) : lebesgueNNReal.real (Set.Ioc 0 t) = t := by
  rw [measureReal_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  simp

private lemma restrict_Ioc_zero (t : ℝ≥0) :
    lebesgueNNReal.restrict (Set.Ioc 0 t) = lebesgueNNReal.restrict (Set.Iic t) := by
  refine Measure.restrict_congr_set ?_
  have h : ∀ᵐ s ∂lebesgueNNReal, s ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1 (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)
  filter_upwards [h] with s hs
  exact propext ⟨fun h ↦ h.2, fun h ↦ ⟨pos_iff_ne_zero.2 hs, h⟩⟩

private lemma integral_Iic_expWeight (c : ℝ) (t : ℝ≥0) :
    ∫ r in Set.Iic t, c * Real.exp (c * r) ∂lebesgueNNReal = Real.exp (c * t) - 1 := by
  rw [← integral_indicator measurableSet_Iic,
    Kallenberg.Internal.Feller.integral_indicator_Iic_lebesgueNNReal (fun r : ℝ ↦ c * Real.exp (c * r)) t]
  have h : ∀ r ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (c * Real.exp (c * r)) r := fun r _ ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ c * r) c r := by simpa using (hasDerivAt_id r).const_mul c
    simpa [mul_comm] using h1.exp
  have hc : Continuous fun r : ℝ ↦ c * Real.exp (c * r) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (hc.intervalIntegrable _ _)]
  simp

private lemma integrableOn_continuous (ρ : Measure ℝ≥0) {t : ℝ≥0} (hρ : ρ (Set.Ioc 0 t) < ∞) {u : ℝ≥0 → ℝ}
    (hu : Continuous u) : IntegrableOn u (Set.Ioc 0 t) ρ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn hu.continuousOn
  refine IntegrableOn.of_bound hρ hu.aestronglyMeasurable C ?_
  exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs ↦ hC s ⟨hs.1.le, hs.2⟩)

private lemma integral_Ioc_indicator_expWeight (c : ℝ) {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) :
    ∫ r in Set.Ioc 0 t, (Set.Ici s).indicator (fun r : ℝ≥0 ↦ c * Real.exp (c * r)) r ∂lebesgueNNReal =
      Real.exp (c * t) - Real.exp (c * s) := by
  have hcont : Continuous fun r : ℝ≥0 ↦ c * Real.exp (c * r) := by fun_prop
  have hint (u : ℝ≥0) := integrableOn_continuous lebesgueNNReal (lebesgueNNReal_Ioc_lt_top u) hcont
  have hsplit : ∫ r in Set.Ioc 0 t, c * Real.exp (c * r) ∂lebesgueNNReal =
      ∫ r in Set.Ioc 0 s, c * Real.exp (c * r) ∂lebesgueNNReal +
        ∫ r in Set.Ioc s t, c * Real.exp (c * r) ∂lebesgueNNReal := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc (zero_le (a := s)) hst]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hint s)
      ((hint t).mono_set (Set.Ioc_subset_Ioc_left zero_le))
  have hset : lebesgueNNReal.restrict (Set.Ioc 0 t ∩ Set.Ici s) = lebesgueNNReal.restrict (Set.Ioc s t) := by
    refine Measure.restrict_congr_set ?_
    have h : ∀ᵐ r ∂lebesgueNNReal, r ≠ s :=
      measure_eq_zero_iff_ae_notMem.1 (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton s)
    filter_upwards [h] with r hr
    exact propext ⟨fun h ↦ ⟨lt_of_le_of_ne h.2 hr.symm, h.1.2⟩, fun h ↦ ⟨⟨hs.trans h.1, h.2⟩, h.1.le⟩⟩
  rw [setIntegral_indicator measurableSet_Ici, hset]
  rw [restrict_Ioc_zero, restrict_Ioc_zero, integral_Iic_expWeight, integral_Iic_expWeight] at hsplit
  linarith

/-- Integration by parts for the weight `e^{c s}` and a measure on the half-line, finite on
`(0, t]`. -/
private lemma integral_expWeight_measure (ρ : Measure ℝ≥0) [SFinite ρ] {t : ℝ≥0} (hρ : ρ (Set.Ioc 0 t) < ∞) (c : ℝ) :
    ∫ s in Set.Ioc 0 t, Real.exp (c * s) ∂ρ =
      Real.exp (c * t) * ρ.real (Set.Ioc 0 t) -
        ∫ r in Set.Ioc 0 t, c * Real.exp (c * r) * ρ.real (Set.Ioc 0 r) ∂lebesgueNNReal := by
  have hf1 : IsFiniteMeasure (ρ.restrict (Set.Ioc 0 t)) := isFiniteMeasure_restrict.2 hρ.ne
  have hf2 : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc 0 t)) :=
    isFiniteMeasure_restrict.2 (lebesgueNNReal_Ioc_lt_top t).ne
  let F : ℝ≥0 → ℝ≥0 → ℝ := fun s r ↦ {p : ℝ≥0 × ℝ≥0 | p.1 ≤ p.2}.indicator (fun p ↦ c * Real.exp (c * p.2)) (s, r)
  have hFm : Measurable (Function.uncurry F) :=
    (by fun_prop : Measurable fun p : ℝ≥0 × ℝ≥0 ↦ c * Real.exp (c * p.2)).indicator
      (measurableSet_le measurable_fst measurable_snd)
  have hFb : ∀ᵐ p ∂(ρ.restrict (Set.Ioc 0 t)).prod (lebesgueNNReal.restrict (Set.Ioc 0 t)),
      ‖Function.uncurry F p‖ ≤ |c| * Real.exp (|c| * t) := by
    rw [Measure.prod_restrict]
    refine (ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).2 (ae_of_all _ fun p hp ↦ ?_)
    have h0 : 0 ≤ |c| * Real.exp (|c| * t) := by positivity
    simp only [Function.uncurry, F, Set.indicator_apply]
    split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (expWeight_le c hp.2.2) (abs_nonneg c)
    · simpa using h0
  have hFi : Integrable (Function.uncurry F)
      ((ρ.restrict (Set.Ioc 0 t)).prod (lebesgueNNReal.restrict (Set.Ioc 0 t))) :=
    Integrable.of_bound hFm.aestronglyMeasurable _ hFb
  have hswap := integral_integral_swap hFi
  have hL : ∫ s in Set.Ioc 0 t, ∫ r in Set.Ioc 0 t, F s r ∂lebesgueNNReal ∂ρ =
      ∫ s in Set.Ioc 0 t, (Real.exp (c * t) - Real.exp (c * s)) ∂ρ := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [← integral_Ioc_indicator_expWeight c hs.1 hs.2]
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    simp only [F, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Ici]
  have hR : ∫ r in Set.Ioc 0 t, ∫ s in Set.Ioc 0 t, F s r ∂ρ ∂lebesgueNNReal =
      ∫ r in Set.Ioc 0 t, c * Real.exp (c * r) * ρ.real (Set.Ioc 0 r) ∂lebesgueNNReal := by
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    have h1 : (fun s ↦ F s r) = (Set.Iic r).indicator fun _ ↦ c * Real.exp (c * r) := by
      funext s
      simp only [F, Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_Iic]
    rw [h1, setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic, min_eq_right hr.2, setIntegral_const,
      smul_eq_mul, mul_comm]
  rw [hL, hR, integral_sub (integrable_const _) (integrableOn_continuous ρ hρ (continuous_expWeight c)),
    setIntegral_const, smul_eq_mul] at hswap
  linarith

/-- Integration by parts for the weight `e^{c s}` and a nondecreasing, continuous path, null at `0`.
-/
private lemma integral_expWeight_pathMeasure {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a) (ha0 : a 0 = 0)
    (c : ℝ) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, Real.exp (c * s) ∂pathMeasure a =
      Real.exp (c * t) * a t - ∫ r in Set.Ioc 0 t, c * Real.exp (c * r) * a r ∂lebesgueNNReal := by
  have hreal (r : ℝ≥0) : (pathMeasure a).real (Set.Ioc 0 r) = a r := by
    rw [measureReal_def, (Kallenberg.Internal.Compensator.pathMeasure_spec ha hac.isRightContinuous).1 0 r, ha0, sub_zero,
      ENNReal.toReal_ofReal]
    exact ha0 ▸ ha zero_le
  have hfin : pathMeasure a (Set.Ioc 0 t) < ∞ := by
    rw [(Kallenberg.Internal.Compensator.pathMeasure_spec ha hac.isRightContinuous).1 0 t]
    exact ENNReal.ofReal_lt_top
  have hl := Kallenberg.Internal.StochasticCalculus.isLocallyFiniteMeasure_pathMeasure a
  rw [integral_expWeight_measure _ hfin c]
  simp only [hreal]

/-- The integrals of the weight `e^{c s}` for two paths that are uniformly close on `[0, t]` are
close. -/
private lemma abs_integral_expWeight_sub_le {a b : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a) (ha0 : a 0 = 0)
    (hb : Monotone b) (hbc : Continuous b) (hb0 : b 0 = 0) (c : ℝ) {t : ℝ≥0} {δ : ℝ}
    (h : ∀ s ≤ t, |a s - b s| ≤ δ) :
    |∫ s in Set.Ioc 0 t, Real.exp (c * s) ∂pathMeasure a - ∫ s in Set.Ioc 0 t, Real.exp (c * s) ∂pathMeasure b| ≤
      Real.exp (|c| * t) * (1 + |c| * t) * δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h t le_rfl)
  have hia := integrableOn_continuous lebesgueNNReal (lebesgueNNReal_Ioc_lt_top t)
    (by fun_prop : Continuous fun r : ℝ≥0 ↦ c * Real.exp (c * r) * a r)
  have hib := integrableOn_continuous lebesgueNNReal (lebesgueNNReal_Ioc_lt_top t)
    (by fun_prop : Continuous fun r : ℝ≥0 ↦ c * Real.exp (c * r) * b r)
  rw [integral_expWeight_pathMeasure ha hac ha0, integral_expWeight_pathMeasure hb hbc hb0]
  have h1 : |Real.exp (c * t) * (a t - b t)| ≤ Real.exp (|c| * t) * δ := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (expWeight_le c le_rfl) (h t le_rfl) (abs_nonneg _) (Real.exp_pos _).le
  have h2 : |∫ r in Set.Ioc 0 t, (c * Real.exp (c * r) * a r - c * Real.exp (c * r) * b r) ∂lebesgueNNReal| ≤
      |c| * Real.exp (|c| * t) * δ * t := by
    have h3 := norm_setIntegral_le_of_norm_le_const (μ := lebesgueNNReal) (lebesgueNNReal_Ioc_lt_top t)
      (f := fun r : ℝ≥0 ↦ c * Real.exp (c * r) * a r - c * Real.exp (c * r) * b r) (C := |c| * Real.exp (|c| * t) * δ)
      fun r hr ↦ by
        rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (expWeight_le c hr.2) (abs_nonneg c)) (h r hr.2) (abs_nonneg _)
          (by positivity)
    rwa [lebesgueNNReal_real_Ioc, Real.norm_eq_abs] at h3
  rw [integral_sub hia hib] at h2
  have h4 := abs_sub (Real.exp (c * t) * (a t - b t))
    (∫ r in Set.Ioc 0 t, c * Real.exp (c * r) * a r ∂lebesgueNNReal -
      ∫ r in Set.Ioc 0 t, c * Real.exp (c * r) * b r ∂lebesgueNNReal)
  calc _ = |Real.exp (c * t) * (a t - b t) - (∫ r in Set.Ioc 0 t, c * Real.exp (c * r) * a r ∂lebesgueNNReal -
      ∫ r in Set.Ioc 0 t, c * Real.exp (c * r) * b r ∂lebesgueNNReal)| := by congr 1; ring
    _ ≤ _ := h4
    _ ≤ Real.exp (|c| * t) * δ + |c| * Real.exp (|c| * t) * δ * t := add_le_add h1 h2
    _ = _ := by ring

/-- The integral of the weight `e^{c s}` for the path with a bounded density `y`. -/
private lemma integral_expWeight_density {y : ℝ≥0 → ℝ≥0} (hy : Measurable y) (hb : ∃ C, ∀ s, y s ≤ C) (c : ℝ)
    (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, Real.exp (c * s) ∂pathMeasure (fun t ↦ ∫ s in Set.Iic t, (y s : ℝ) ∂lebesgueNNReal) =
      ∫ s in Set.Iic t, Real.exp (c * s) * (y s : ℝ) ∂lebesgueNNReal := by
  rw [pathMeasure_setIntegral_eq_withDensity hy hb,
    setIntegral_withDensity_eq_setIntegral_smul hy _ measurableSet_Ioc, restrict_Ioc_zero]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only
  rw [NNReal.smul_def, smul_eq_mul, mul_comm]

/-- The integral of `e^{-α s}` over `(0, t]` for a nondecreasing, continuous path, as a real
integral. -/
private lemma setLIntegral_exp_neg_pathMeasure {a : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a) (α t : ℝ≥0) :
    ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (Real.exp (-(α * s))) ∂pathMeasure a =
      ENNReal.ofReal (∫ s in Set.Ioc 0 t, Real.exp (-(α : ℝ) * s) ∂pathMeasure a) := by
  have hfin : pathMeasure a (Set.Ioc 0 t) < ∞ := by
    rw [(Kallenberg.Internal.Compensator.pathMeasure_spec ha hac.isRightContinuous).1 0 t]
    exact ENNReal.ofReal_lt_top
  rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_continuous _ hfin (continuous_expWeight _))
    (ae_of_all _ fun s ↦ (Real.exp_pos _).le)]
  simp only [neg_mul]

private lemma ofReal_le_ofReal_add_edist (u v : ℝ) : ENNReal.ofReal u ≤ ENNReal.ofReal v + edist u v := by
  rw [edist_dist, Real.dist_eq]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  linarith [le_abs_self (u - v)]

/-- If the discounted integrals over `(0, t]` for two paths differ by at most `R`, for every `t`, so
do those over the half-line. -/
private lemma lintegral_exp_neg_pathMeasure_le_add {a b : ℝ≥0 → ℝ} (ha : Monotone a) (hac : Continuous a)
    (hb : Monotone b) (hbc : Continuous b) (α : ℝ≥0) {R : ℝ≥0∞}
    (h : ∀ t : ℝ≥0, edist (∫ s in Set.Ioc 0 t, Real.exp (-(α : ℝ) * s) ∂pathMeasure a)
      (∫ s in Set.Ioc 0 t, Real.exp (-(α : ℝ) * s) ∂pathMeasure b) ≤ R) :
    ∫⁻ s, ENNReal.ofReal (Real.exp (-(α * s))) ∂pathMeasure a ≤
      ∫⁻ s, ENNReal.ofReal (Real.exp (-(α * s))) ∂pathMeasure b + R := by
  have hU : ⋃ n : ℕ, Set.Ioc (0 : ℝ≥0) n = Set.Ioi 0 := by
    ext s
    simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioi]
    exact ⟨fun ⟨n, hn⟩ ↦ hn.1, fun hs ↦ (exists_nat_ge s).imp fun n hn ↦ ⟨hs, hn⟩⟩
  have hr : (pathMeasure a).restrict (⋃ n : ℕ, Set.Ioc (0 : ℝ≥0) n) = pathMeasure a := by
    rw [hU]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1
      (Kallenberg.Internal.StochasticCalculus.pathMeasure_singleton_zero ha hac.isRightContinuous)] with s hs
    have hs' : s ≠ 0 := hs
    exact Set.mem_Ioi.2 (pos_iff_ne_zero.2 hs')
  have hmono : Monotone fun n : ℕ ↦ Set.Ioc (0 : ℝ≥0) n :=
    fun m n hmn ↦ Set.Ioc_subset_Ioc_right (Nat.cast_le.2 hmn)
  conv_lhs => rw [← hr]
  rw [setLIntegral_iUnion_of_directed _ hmono.directed_le]
  refine iSup_le fun n ↦ ?_
  rw [setLIntegral_exp_neg_pathMeasure ha hac]
  refine (ofReal_le_ofReal_add_edist _ _).trans (add_le_add ?_ (h n))
  rw [← setLIntegral_exp_neg_pathMeasure hb hbc]
  exact setLIntegral_le_lintegral _ _

/-- The discounted density `e^{-α s} y_s`, with values in `ℝ≥0`. -/
private noncomputable def discountedDensity (α : ℝ≥0) (y : ℝ≥0 → ℝ≥0) (s : ℝ≥0) : ℝ≥0 :=
  Real.toNNReal (Real.exp (-(α * s))) * y s

private lemma coe_discountedDensity (α : ℝ≥0) (y : ℝ≥0 → ℝ≥0) (s : ℝ≥0) :
    (discountedDensity α y s : ℝ) = Real.exp (-(α * s)) * y s := by
  rw [discountedDensity, NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le]

private lemma measurable_discountedDensity (α : ℝ≥0) {y : ℝ≥0 → ℝ≥0} (hy : Measurable y) :
    Measurable (discountedDensity α y) :=
  (by fun_prop : Measurable fun s : ℝ≥0 ↦ Real.toNNReal (Real.exp (-(α * s)))).mul hy

private lemma discountedDensity_le (α : ℝ≥0) {y : ℝ≥0 → ℝ≥0} (hb : ∃ C, ∀ s, y s ≤ C) :
    ∃ C, ∀ s, discountedDensity α y s ≤ C := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C, fun s ↦ ?_⟩
  have h1 : Real.toNNReal (Real.exp (-(α * s))) ≤ 1 :=
    Real.toNNReal_le_one.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  calc discountedDensity α y s ≤ 1 * C := mul_le_mul' h1 (hC s)
    _ = C := one_mul C

/-- Removal of the discount: if the discounted integrals of two densities are uniformly close on
`[0, t]`, so are the integrals. -/
private lemma abs_integral_sub_le_of_discounted {y z : ℝ≥0 → ℝ≥0} (hy : Measurable y) (hyb : ∃ C, ∀ s, y s ≤ C)
    (hz : Measurable z) (hzb : ∃ C, ∀ s, z s ≤ C) (α : ℝ≥0) {t : ℝ≥0} {δ : ℝ}
    (h : ∀ s ≤ t, |∫ r in Set.Iic s, Real.exp (-(α * r)) * (y r : ℝ) ∂lebesgueNNReal -
      ∫ r in Set.Iic s, Real.exp (-(α * r)) * (z r : ℝ) ∂lebesgueNNReal| ≤ δ) :
    |∫ r in Set.Iic t, (y r : ℝ) ∂lebesgueNNReal - ∫ r in Set.Iic t, (z r : ℝ) ∂lebesgueNNReal| ≤
      Real.exp (α * t) * (1 + α * t) * δ := by
  have hy' := measurable_discountedDensity α hy
  have hz' := measurable_discountedDensity α hz
  have hyb' := discountedDensity_le α hyb
  have hzb' := discountedDensity_le α hzb
  have key := abs_integral_expWeight_sub_le (pathMeasure_setIntegral_monotone hy' hyb')
    (pathMeasure_setIntegral_continuous hy' hyb') (pathMeasure_setIntegral_zero _)
    (pathMeasure_setIntegral_monotone hz' hzb') (pathMeasure_setIntegral_continuous hz' hzb')
    (pathMeasure_setIntegral_zero _) (α : ℝ) (t := t) (δ := δ) (by simpa only [coe_discountedDensity] using h)
  rw [integral_expWeight_density hy' hyb', integral_expWeight_density hz' hzb', abs_of_nonneg α.coe_nonneg] at key
  have hexp (w : ℝ≥0 → ℝ≥0) (s : ℝ≥0) : Real.exp (α * s) * (discountedDensity α w s : ℝ) = w s := by
    rw [coe_discountedDensity, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  simpa only [hexp] using key

/-- A locally uniform limit of paths satisfies the same bounds as the paths for the discounted
integrals over the half-line. -/
private lemma lintegral_exp_neg_pathMeasure_limit {y : ℕ → ℝ≥0 → ℝ≥0} (hy : ∀ n, Measurable (y n))
    (hyb : ∀ n, ∃ C, ∀ s, y n s ≤ C) (α : ℝ≥0) {b : ℝ≥0 → ℝ} (hb : Monotone b) (hbc : Continuous b) (hb0 : b 0 = 0)
    (hlim : ∀ t, TendstoUniformlyOn (fun n t ↦ ∫ s in Set.Iic t, (y n s : ℝ) ∂lebesgueNNReal) b atTop (Set.Iic t))
    {d : ℕ → ℝ≥0∞} (hd : ∀ n t, edist (∫ s in Set.Iic t, Real.exp (-(α * s)) * (y n s : ℝ) ∂lebesgueNNReal)
      (∫ s in Set.Iic t, Real.exp (-(α * s)) * (y (n + 1) s : ℝ) ∂lebesgueNNReal) ≤ d n) (n : ℕ) :
    ∫⁻ s, ENNReal.ofReal (Real.exp (-(α * s))) ∂pathMeasure b ≤
        ∫⁻ s, ENNReal.ofReal (Real.exp (-(α * s)))
          ∂pathMeasure (fun t ↦ ∫ s in Set.Iic t, (y n s : ℝ) ∂lebesgueNNReal) + ∑' m, d (n + m) ∧
      ∫⁻ s, ENNReal.ofReal (Real.exp (-(α * s)))
          ∂pathMeasure (fun t ↦ ∫ s in Set.Iic t, (y n s : ℝ) ∂lebesgueNNReal) ≤
        ∫⁻ s, ENNReal.ofReal (Real.exp (-(α * s))) ∂pathMeasure b + ∑' m, d (n + m) := by
  let A : ℕ → ℝ≥0 → ℝ := fun n t ↦ ∫ s in Set.Iic t, (y n s : ℝ) ∂lebesgueNNReal
  have hA (n : ℕ) : Monotone (A n) := pathMeasure_setIntegral_monotone (hy n) (hyb n)
  have hAc (n : ℕ) : Continuous (A n) := pathMeasure_setIntegral_continuous (hy n) (hyb n)
  have hA0 (n : ℕ) : A n 0 = 0 := pathMeasure_setIntegral_zero _
  have hI (n : ℕ) (t : ℝ≥0) : ∫ s in Set.Ioc 0 t, Real.exp (-(α : ℝ) * s) ∂pathMeasure (A n) =
      ∫ s in Set.Iic t, Real.exp (-(α * s)) * (y n s : ℝ) ∂lebesgueNNReal := by
    simpa only [neg_mul] using integral_expWeight_density (hy n) (hyb n) (-(α : ℝ)) t
  have hconv (t : ℝ≥0) : Tendsto (fun n ↦ ∫ s in Set.Ioc 0 t, Real.exp (-(α : ℝ) * s) ∂pathMeasure (A n)) atTop
      (𝓝 (∫ s in Set.Ioc 0 t, Real.exp (-(α : ℝ) * s) ∂pathMeasure b)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hK : 0 < Real.exp (|(-(α : ℝ))| * t) * (1 + |(-(α : ℝ))| * t) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 (hlim t) _ (half_pos (div_pos hε hK)))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    refine (abs_integral_expWeight_sub_le (hA n) (hAc n) (hA0 n) hb hbc hb0 (-(α : ℝ))
      (δ := ε / (Real.exp (|(-(α : ℝ))| * t) * (1 + |(-(α : ℝ))| * t)) / 2) fun s hs ↦ ?_).trans_lt ?_
    · have h1 := (hN n hn s hs).le
      rwa [dist_comm, Real.dist_eq] at h1
    · rw [mul_div_assoc', mul_div_cancel₀ _ hK.ne']
      exact half_lt_self hε
  have hE (t : ℝ≥0) : edist (∫ s in Set.Ioc 0 t, Real.exp (-(α : ℝ) * s) ∂pathMeasure (A n))
      (∫ s in Set.Ioc 0 t, Real.exp (-(α : ℝ) * s) ∂pathMeasure b) ≤ ∑' m, d (n + m) :=
    edist_le_tsum_of_edist_le_of_tendsto d (fun k ↦ by rw [hI, hI]; exact hd k t) (hconv t) n
  exact ⟨lintegral_exp_neg_pathMeasure_le_add hb hbc (hA n) (hAc n) α fun t ↦ by rw [edist_comm]; exact hE t,
    lintegral_exp_neg_pathMeasure_le_add (hA n) (hAc n) hb hbc α hE⟩

/-- If the increments of the discounted integrals are summable, uniformly in time, then the
integrals converge uniformly on bounded sets of times. -/
private lemma uniformCauchySeqOn_of_discounted {y : ℕ → ℝ≥0 → ℝ≥0} (hy : ∀ n, Measurable (y n))
    (hyb : ∀ n, ∃ C, ∀ s, y n s ≤ C) (α : ℝ≥0)
    {d : ℕ → ℝ≥0∞} (hd : ∀ n t, edist (∫ s in Set.Iic t, Real.exp (-(α * s)) * (y n s : ℝ) ∂lebesgueNNReal)
      (∫ s in Set.Iic t, Real.exp (-(α * s)) * (y (n + 1) s : ℝ) ∂lebesgueNNReal) ≤ d n) (hsum : ∑' n, d n ≠ ∞) (t : ℝ≥0) :
    UniformCauchySeqOn (fun n t ↦ ∫ s in Set.Iic t, (y n s : ℝ) ∂lebesgueNNReal) atTop (Set.Iic t) := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hK : 0 < Real.exp (α * t) * (1 + α * t) := by positivity
  let η : ℝ := ε / (Real.exp (α * t) * (1 + α * t)) / 2
  have hη : 0 < η := half_pos (div_pos hε hK)
  have hR : Tendsto (fun n ↦ ∑' m, d (n + m)) atTop (𝓝 0) := by
    simpa only [add_comm] using ENNReal.tendsto_sum_nat_add d hsum
  have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.2 (half_pos hη)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hR.eventually (gt_mem_nhds hη2))
  refine ⟨N, fun m hm n hn s hs ↦ ?_⟩
  have hclose (k : ℕ) (hk : N ≤ k) (r : ℝ≥0) :
      edist (∫ s in Set.Iic r, Real.exp (-(α * s)) * (y N s : ℝ) ∂lebesgueNNReal)
        (∫ s in Set.Iic r, Real.exp (-(α * s)) * (y k s : ℝ) ∂lebesgueNNReal) ≤ ENNReal.ofReal (η / 2) := by
    refine le_trans ?_ (hN N le_rfl).le
    refine (edist_le_Ico_sum_of_edist_le
      (f := fun k ↦ ∫ s in Set.Iic r, Real.exp (-(α * s)) * (y k s : ℝ) ∂lebesgueNNReal) hk fun {j} _ _ ↦ hd j r).trans ?_
    rw [Finset.sum_Ico_eq_sum_range]
    exact ENNReal.sum_le_tsum _
  have hdist (r : ℝ≥0) : |∫ s in Set.Iic r, Real.exp (-(α * s)) * (y m s : ℝ) ∂lebesgueNNReal -
      ∫ s in Set.Iic r, Real.exp (-(α * s)) * (y n s : ℝ) ∂lebesgueNNReal| ≤ η := by
    have h1 := hclose m hm r
    have h2 := hclose n hn r
    rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (half_pos hη).le] at h1 h2
    rw [← Real.dist_eq]
    have h3 := dist_triangle_left (∫ s in Set.Iic r, Real.exp (-(α * s)) * (y m s : ℝ) ∂lebesgueNNReal)
      (∫ s in Set.Iic r, Real.exp (-(α * s)) * (y n s : ℝ) ∂lebesgueNNReal)
      (∫ s in Set.Iic r, Real.exp (-(α * s)) * (y N s : ℝ) ∂lebesgueNNReal)
    linarith
  have hst : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hs
  have h1 := abs_integral_sub_le_of_discounted (hy m) (hyb m) (hy n) (hyb n) α (t := s) fun r _ ↦ hdist r
  rw [Real.dist_eq]
  calc _ ≤ _ := h1
    _ ≤ Real.exp (α * t) * (1 + α * t) * η := by gcongr
    _ = ε / 2 := by
      dsimp only [η]
      rw [mul_div_assoc', mul_div_cancel₀ _ hK.ne']
    _ < ε := half_lt_self hε

end Path

/-! ### Limits of the functionals of bounded densities -/

section Feller

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace (OnePoint S)] [BorelSpace (OnePoint S)] {T : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ)}
  {Q : Kernel (OnePoint S) (FellerPath S)}

private lemma measurable_density_path {g : OnePoint S → ℝ≥0} (hg : Measurable g) (ω : FellerPath S) :
    Measurable fun s : ℝ≥0 ↦ g (ω.1 s) :=
  hg.comp ((Kallenberg.Internal.Feller.measurable_eval_and_fellerShift (S := S)).1.comp (measurable_id.prodMk measurable_const))

/-- The integral functional of the density `g`. -/
private noncomputable def densityFunctional (g : OnePoint S → ℝ≥0) (t : ℝ≥0) (ω : FellerPath S) : ℝ :=
  ∫ s in Set.Iic t, (g (ω.1 s) : ℝ) ∂lebesgueNNReal

/-- The limit of the functionals of the densities `g n`, as an upper limit. -/
private noncomputable def limitFunctional (g : ℕ → OnePoint S → ℝ≥0) (t : ℝ≥0) (ω : FellerPath S) : ℝ :=
  limsup (fun n ↦ densityFunctional (g n) t ω) atTop

/-- The paths on which the functionals of the densities `g n` converge, uniformly on bounded sets of
times. -/
private def IsConvergencePath (g : ℕ → OnePoint S → ℝ≥0) (ω : FellerPath S) : Prop :=
  ∀ t, UniformCauchySeqOn (fun n t ↦ densityFunctional (g n) t ω) atTop (Set.Iic t)

private lemma densityFunctional_eq_of_terminalTime_le {g : OnePoint S → ℝ≥0} (hg : Measurable g) (hb : ∃ C, ∀ x, g x ≤ C)
    (h0 : g OnePoint.infty = 0) (ω : FellerPath S) {s t : ℝ≥0} (hs : terminalTime ω.1 ≤ s) (hst : s ≤ t) :
    densityFunctional g t ω = densityFunctional g s ω := by
  have h := setIntegral_shift_eq hg hb s (t - s) ω
  rw [add_tsub_cancel_of_le hst] at h
  rw [densityFunctional, h, densityFunctional, add_eq_left]
  refine setIntegral_eq_zero_of_forall_eq_zero fun u _ ↦ ?_
  have hle : terminalTime ω.1 ≤ ((u + s : ℝ≥0) : WithTop ℝ≥0) :=
    hs.trans (WithTop.coe_le_coe.2 (le_add_of_nonneg_left zero_le))
  rw [Kallenberg.Internal.Feller.fellerShift_apply, (Kallenberg.Internal.Feller.eq_infty_iff_terminalTime_le ω (u + s)).1.2 hle, h0, NNReal.coe_zero]

section Limit

variable {g : ℕ → OnePoint S → ℝ≥0}

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)] in
private lemma IsConvergencePath.tendsto {ω : FellerPath S} (hω : IsConvergencePath g ω) (t : ℝ≥0) :
    Tendsto (fun n ↦ densityFunctional (g n) t ω) atTop (𝓝 (limitFunctional g t ω)) := by
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete ((hω t).cauchySeq (Set.mem_Iic.2 le_rfl))
  rwa [limitFunctional, hl.limsup_eq]

omit [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace (OnePoint S)]
  [BorelSpace (OnePoint S)] in
private lemma IsConvergencePath.tendstoUniformlyOn {ω : FellerPath S} (hω : IsConvergencePath g ω) (t : ℝ≥0) :
    TendstoUniformlyOn (fun n t ↦ densityFunctional (g n) t ω) (fun t ↦ limitFunctional g t ω) atTop (Set.Iic t) :=
  (hω t).tendstoUniformlyOn_of_tendsto fun s _ ↦ hω.tendsto s

private lemma IsConvergencePath.shift (hg : ∀ n, Measurable (g n)) (hb : ∀ n, ∃ C, ∀ x, g n x ≤ C) {ω : FellerPath S}
    (hω : IsConvergencePath g ω) (s : ℝ≥0) : IsConvergencePath g (ω.shift s) := by
  intro t
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 (hω (s + t)) (ε / 2) (half_pos hε)
  refine ⟨N, fun m hm n hn u hu ↦ ?_⟩
  have h1 := hN m hm n hn (s + u) (add_le_add_right (Set.mem_Iic.1 hu) s)
  have h2 := hN m hm n hn s (Set.mem_Iic.2 (le_add_of_nonneg_right zero_le))
  have h3 (k : ℕ) : densityFunctional (g k) (s + u) ω = densityFunctional (g k) s ω + densityFunctional (g k) u (ω.shift s) :=
    setIntegral_shift_eq (hg k) (hb k) s u ω
  rw [h3, h3, Real.dist_eq, abs_lt] at h1
  rw [Real.dist_eq, abs_lt] at h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma IsConvergencePath.add (hg : ∀ n, Measurable (g n)) (hb : ∀ n, ∃ C, ∀ x, g n x ≤ C) {ω : FellerPath S}
    (hω : IsConvergencePath g ω) (s t : ℝ≥0) :
    limitFunctional g (s + t) ω = limitFunctional g s ω + limitFunctional g t (ω.shift s) := by
  refine tendsto_nhds_unique (hω.tendsto (s + t)) ?_
  refine ((hω.tendsto s).add ((hω.shift hg hb s).tendsto t)).congr fun n ↦ ?_
  exact (setIntegral_shift_eq (hg n) (hb n) s t ω).symm

private lemma IsConvergencePath.regular (hg : ∀ n, Measurable (g n)) (hb : ∀ n, ∃ C, ∀ x, g n x ≤ C)
    {ω : FellerPath S} (hω : IsConvergencePath g ω) :
    limitFunctional g 0 ω = 0 ∧ (Monotone fun t ↦ limitFunctional g t ω) ∧ Continuous fun t ↦ limitFunctional g t ω := by
  refine ⟨tendsto_nhds_unique (hω.tendsto 0) ?_, fun s t hst ↦ ?_, ?_⟩
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    exact (pathMeasure_setIntegral_zero _).symm
  · exact le_of_tendsto_of_tendsto' (hω.tendsto s) (hω.tendsto t) fun n ↦
      pathMeasure_setIntegral_monotone (measurable_density_path (hg n) ω) ((hb n).imp fun C hC s ↦ hC (ω.1 s)) hst
  · refine continuous_iff_continuousAt.2 fun t ↦ ?_
    have h1 : ContinuousOn (fun t ↦ limitFunctional g t ω) (Set.Iic (t + 1)) :=
      (hω.tendstoUniformlyOn (t + 1)).continuousOn (Frequently.of_forall fun n ↦
        (pathMeasure_setIntegral_continuous (measurable_density_path (hg n) ω)
          ((hb n).imp fun C hC s ↦ hC (ω.1 s))).continuousOn)
    exact h1.continuousAt (Iic_mem_nhds (lt_add_one t))

/-- If the functionals of bounded densities converge almost surely under each `P_x`, uniformly on
bounded sets of times, the limit is a perfect continuous additive functional. -/
private lemma isPerfectAdditiveFunctional_limitFunctional (hg : ∀ n, Measurable (g n)) (hb : ∀ n, ∃ C, ∀ x, g n x ≤ C)
    (h0 : ∀ n, g n OnePoint.infty = 0) (hconv : ∀ x, ∀ᵐ ω ∂Q x, IsConvergencePath g ω) :
    IsPerfectAdditiveFunctional Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) (limitFunctional g) where
  adapted t := by
    have h (n : ℕ) : Measurable[fellerFiltration S t] (densityFunctional (g n) t) :=
      (isPerfectAdditiveFunctional_setIntegral (Q := Q) (hg n) (hb n) (h0 n)).adapted t
    exact Measurable.limsup h
  ae_zero x := (hconv x).mono fun ω hω ↦ (hω.regular hg hb).1
  ae_monotone x := (hconv x).mono fun ω hω ↦ (hω.regular hg hb).2.1
  ae_continuous x := (hconv x).mono fun ω hω ↦ (hω.regular hg hb).2.2
  ae_eq_of_lifetime_le x := (hconv x).mono fun ω hω s t hs hst ↦
    tendsto_nhds_unique (hω.tendsto t) ((hω.tendsto s).congr fun n ↦
      (densityFunctional_eq_of_terminalTime_le (hg n) (hb n) (h0 n) ω hs hst).symm)
  ae_add x s := (hconv x).mono fun ω hω t _ ↦ hω.add hg hb s t
  ae_forall_add x := (hconv x).mono fun ω hω s t _ ↦ hω.add hg hb s t

/-- Functionals of bounded densities whose discounted versions have increments summable in mean,
uniformly in time, converge to a perfect continuous additive functional, and its potential is the
limit of the potentials. -/
private lemma exists_limit_of_summable_discounted (hg : ∀ n, Measurable (g n)) (hb : ∀ n, ∃ C, ∀ x, g n x ≤ C)
    (h0 : ∀ n, g n OnePoint.infty = 0) (α : ℝ≥0) {d : ℕ → FellerPath S → ℝ≥0∞} (hdm : ∀ n, Measurable (d n))
    (hd : ∀ n t ω, edist (∫ s in Set.Iic t, Real.exp (-(α * s)) * (g n (ω.1 s) : ℝ) ∂lebesgueNNReal)
      (∫ s in Set.Iic t, Real.exp (-(α * s)) * (g (n + 1) (ω.1 s) : ℝ) ∂lebesgueNNReal) ≤ d n ω)
    (hsum : ∀ x, ∑' n, ∫⁻ ω, d n ω ∂Q x ≠ ∞) {v : OnePoint S → ℝ≥0∞}
    (hv : ∀ x, Tendsto (fun n ↦ additivePotential Q (densityFunctional (g n)) α x) atTop (𝓝 (v x))) :
    IsPerfectAdditiveFunctional Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) (limitFunctional g) ∧
      ∀ x, additivePotential Q (limitFunctional g) α x = v x := by
  have hbp (ω : FellerPath S) (n : ℕ) : ∃ C, ∀ s : ℝ≥0, g n (ω.1 s) ≤ C := (hb n).imp fun C hC s ↦ hC (ω.1 s)
  have hconv (x : OnePoint S) : ∀ᵐ ω ∂Q x, IsConvergencePath g ω := by
    have h1 : ∫⁻ ω, ∑' n, d n ω ∂Q x ≠ ∞ := by
      rw [lintegral_tsum fun n ↦ (hdm n).aemeasurable]
      exact hsum x
    filter_upwards [ae_lt_top (Measurable.tsum hdm) h1] with ω hω t
    exact uniformCauchySeqOn_of_discounted (y := fun n s ↦ g n (ω.1 s)) (fun n ↦ measurable_density_path (hg n) ω)
      (hbp ω) α (d := fun n ↦ d n ω) (fun n t ↦ hd n t ω) hω.ne t
  refine ⟨isPerfectAdditiveFunctional_limitFunctional hg hb h0 hconv, fun x ↦ ?_⟩
  have hR : Tendsto (fun n ↦ ∑' m, ∫⁻ ω, d (n + m) ω ∂Q x) atTop (𝓝 0) := by
    simpa only [add_comm] using ENNReal.tendsto_sum_nat_add (fun n ↦ ∫⁻ ω, d n ω ∂Q x) (hsum x)
  have hint (n : ℕ) (J : FellerPath S → ℝ≥0∞) :
      ∫⁻ ω, (J ω + ∑' m, d (n + m) ω) ∂Q x = ∫⁻ ω, J ω ∂Q x + ∑' m, ∫⁻ ω, d (n + m) ω ∂Q x := by
    rw [lintegral_add_right _ (Measurable.tsum fun m ↦ hdm (n + m)),
      lintegral_tsum fun m ↦ (hdm (n + m)).aemeasurable]
  have hpath (n : ℕ) : ∀ᵐ ω ∂Q x, _ := (hconv x).mono fun ω hω ↦
    lintegral_exp_neg_pathMeasure_limit (y := fun n s ↦ g n (ω.1 s)) (fun n ↦ measurable_density_path (hg n) ω)
      (hbp ω) α (hω.regular hg hb).2.1 (hω.regular hg hb).2.2 (hω.regular hg hb).1 hω.tendstoUniformlyOn
      (d := fun n ↦ d n ω) (fun n t ↦ hd n t ω) n
  have hle (n : ℕ) : additivePotential Q (limitFunctional g) α x ≤
      additivePotential Q (densityFunctional (g n)) α x + ∑' m, ∫⁻ ω, d (n + m) ω ∂Q x := by
    simp only [additivePotential]
    rw [← hint]
    exact lintegral_mono_ae ((hpath n).mono fun ω hω ↦ hω.1)
  have hge (n : ℕ) : additivePotential Q (densityFunctional (g n)) α x ≤
      additivePotential Q (limitFunctional g) α x + ∑' m, ∫⁻ ω, d (n + m) ω ∂Q x := by
    simp only [additivePotential]
    rw [← hint]
    exact lintegral_mono_ae ((hpath n).mono fun ω hω ↦ hω.2)
  refine le_antisymm ?_ ?_
  · simpa only [add_zero] using ge_of_tendsto' ((hv x).add hR) hle
  · simpa only [add_zero] using le_of_tendsto_of_tendsto' (hv x) (tendsto_const_nhds.add hR) hge

end Limit

/-- An elementary bound of a real number by its square. -/
private lemma enorm_le_add_enorm_sq (u : ℝ) {b : ℝ} (hb : 0 < b) :
    ‖u‖ₑ ≤ ENNReal.ofReal b + ENNReal.ofReal b⁻¹ * ‖u‖ₑ ^ 2 := by
  rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg u), ← ENNReal.ofReal_mul (inv_pos.2 hb).le,
    ← ENNReal.ofReal_add hb.le (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : b⁻¹ * |u| ^ 2 = |u| ^ 2 / b := by rw [div_eq_inv_mul]
  rw [h1, ← sub_le_iff_le_add', le_div_iff₀ hb]
  nlinarith [sq_nonneg (|u| - b), abs_nonneg u]

/-- For a uniformly `α`-excessive `f`, there are steps `h n > 0` for which the potentials of the
approximating densities are within `8⁻ⁿ` of `f`, at all states together. -/
private lemma exists_steps (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α) {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) α f) :
    ∃ h : ℕ → ℝ≥0, (∀ n, 0 < h n) ∧ ∀ n x, |f x - volkPot Q f α (h n) x| ≤ (1 / 8 : ℝ) ^ n := by
  have hex (n : ℕ) : ∃ h : ℝ≥0, 0 < h ∧ ∀ x, |f x - volkPot Q f α h x| ≤ (1 / 8 : ℝ) ^ n := by
    have h1 := Metric.tendstoUniformly_iff.1 (tendstoUniformly_volkPot hQ hα hf) ((1 / 8 : ℝ) ^ n) (by positivity)
    obtain ⟨h, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨h, h3, fun x ↦ (Real.dist_eq _ _ ▸ h2 x).le⟩
  choose h hh hb using hex
  exact ⟨h, hh, hb⟩

/-- [kallenberg2021], Theorem 29.23 (Volkonsky), the existence: a function `f` that is uniformly
`α`-excessive for a Feller process, with `α > 0`, is the `α`-potential of a perfect continuous
additive functional. -/
theorem exists_isPerfectAdditiveFunctional_of_isUniformlyExcessive (hQ : IsFellerFamily T Q) {α : ℝ≥0} (hα : 0 < α)
    {f : OnePoint S → ℝ}
    (hf : IsUniformlyExcessive Q (fun t (ω : FellerPath S) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1) α f) :
    ∃ A : ℝ≥0 → FellerPath S → ℝ,
      IsPerfectAdditiveFunctional Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) A ∧
      ∀ x, additivePotential Q A α x = ENNReal.ofReal (f x) := by
  obtain ⟨h, hh, hclose⟩ := exists_steps hQ hα hf
  obtain ⟨K, hK⟩ := hf.exists_le
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK OnePoint.infty)
  have hMK : IsMarkovKernel Q := (Kallenberg.Internal.Feller.isMarkovKernel_of_isFellerFamily hQ).1
  let D : ℕ → FellerPath S → ℝ≥0∞ := fun n ω ↦
    ⨆ t : ℝ≥0, ‖volkProcess Q f α (h n) t ω - volkProcess Q f α (h (n + 1)) t ω‖ₑ ^ 2
  have hDm (n : ℕ) : Measurable (D n) := measurable_iSup_enorm_volkProcess_sub_sq hQ hf (hh n) (hh (n + 1))
  let d : ℕ → FellerPath S → ℝ≥0∞ := fun n ω ↦
    ENNReal.ofReal ((1 / 2 : ℝ) ^ n) + ENNReal.ofReal ((1 / 2 : ℝ) ^ n)⁻¹ * D n ω
  have hdm (n : ℕ) : Measurable (d n) := ((hDm n).const_mul _).const_add _
  have hDint (n : ℕ) (x : OnePoint S) : ∫⁻ ω, D n ω ∂Q x ≤ ENNReal.ofReal ((64 * K + 8) * (1 / 8 : ℝ) ^ n) := by
    refine (lintegral_iSup_volkProcess_sub_sq_le hQ hα hf (hh n) (hh (n + 1)) hK (ε := 2 * (1 / 8 : ℝ) ^ n)
      (fun y ↦ ?_) x).trans (ENNReal.ofReal_le_ofReal ?_)
    · have h1 := abs_le.1 (hclose n y)
      have h2 := abs_le.1 (hclose (n + 1) y)
      have h3 : (1 / 8 : ℝ) ^ (n + 1) ≤ (1 / 8 : ℝ) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · have h1 : (1 / 8 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : (0 : ℝ) < (1 / 8 : ℝ) ^ n := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 h2.le]
  have hdint (n : ℕ) (x : OnePoint S) : ∫⁻ ω, d n ω ∂Q x ≤ ENNReal.ofReal ((64 * K + 9) * (1 / 2 : ℝ) ^ n) := by
    have hP : IsProbabilityMeasure (Q x) := hMK.isProbabilityMeasure x
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    calc ∫⁻ ω, d n ω ∂Q x
        = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) + ENNReal.ofReal ((1 / 2 : ℝ) ^ n)⁻¹ * ∫⁻ ω, D n ω ∂Q x := by
          simp only [d]
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ (hDm n)]
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) +
          ENNReal.ofReal ((1 / 2 : ℝ) ^ n)⁻¹ * ENNReal.ofReal ((64 * K + 8) * (1 / 8 : ℝ) ^ n) := by
          gcongr
          exact hDint n x
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ n + ((1 / 2 : ℝ) ^ n)⁻¹ * ((64 * K + 8) * (1 / 8 : ℝ) ^ n)) := by
          rw [← ENNReal.ofReal_mul (inv_pos.2 hpos).le, ← ENNReal.ofReal_add hpos.le (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (1 / 8 : ℝ) ^ n = (1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := by
            rw [← mul_pow, ← mul_pow]
            norm_num
          have h2 : ((1 / 2 : ℝ) ^ n)⁻¹ * ((64 * K + 8) * (1 / 8 : ℝ) ^ n) =
              (64 * K + 8) * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) := by
            rw [h1]
            field_simp
          have h3 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          have h4 : (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n := mul_le_of_le_one_left hpos.le h3
          rw [h2]
          nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 64 * K + 8)]
  have hg (n : ℕ) : Measurable (volkDensity Q f α (h n)) := volkDensity_measurable hQ hf (h n)
  have hb (n : ℕ) : ∃ C : ℝ≥0, ∀ x, volkDensity Q f α (h n) x ≤ C := volkDensity_exists_le hQ hf (hh n)
  have h0 (n : ℕ) : volkDensity Q f α (h n) OnePoint.infty = 0 := volkDensity_infty hQ hf (h n)
  refine ⟨_, exists_limit_of_summable_discounted (g := fun n ↦ volkDensity Q f α (h n)) hg hb h0 α (d := d) hdm
    (fun n t ω ↦ ?_) (fun x ↦ ?_) (v := fun x ↦ ENNReal.ofReal (f x)) fun x ↦ ?_⟩
  · have h1 : ‖volkProcess Q f α (h n) t ω - volkProcess Q f α (h (n + 1)) t ω‖ₑ ^ 2 ≤ D n ω :=
      le_iSup (fun t : ℝ≥0 ↦ ‖volkProcess Q f α (h n) t ω - volkProcess Q f α (h (n + 1)) t ω‖ₑ ^ 2) t
    have h2 := enorm_le_add_enorm_sq (volkProcess Q f α (h n) t ω - volkProcess Q f α (h (n + 1)) t ω)
      (b := (1 / 2 : ℝ) ^ n) (by positivity)
    rw [edist_eq_enorm_sub]
    exact h2.trans (add_le_add_right (mul_le_mul_right h1 _) _)
  · refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n ↦ hdint n x)
    exact ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _).tsum_ofReal_ne_top
  · have h1 (n : ℕ) : additivePotential Q (densityFunctional (volkDensity Q f α (h n))) α x =
        ENNReal.ofReal (volkPot Q f α (h n) x) :=
      ((isPerfectAdditiveFunctional_integral_and_additivePotential_eq hQ (hg n) (hb n) (h0 n)).2 α x).trans
        (ofReal_volkPot_eq_lintegral hQ hα hf (hh n) x).symm
    simp only [h1]
    refine ENNReal.tendsto_ofReal ?_
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n ↦ dist_nonneg) (fun n ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num))
    rw [dist_comm, Real.dist_eq]
    exact hclose n x

end Feller

end Kallenberg.Internal.LocalTime
