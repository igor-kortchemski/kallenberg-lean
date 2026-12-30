/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.Internal.PotentialTheory.BrownianExitTimes
public import Kallenberg.Internal.LocalTime.BrownianDensities
public import Kallenberg.Internal.LocalTime.TranslationInvariantBrownianLaws
public import Mathlib.Probability.Kernel.MeasurableIntegral
import Kallenberg.Internal.Martingale.OptionalTimes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Auxiliary results: The killed density is the transition density of killed Brownian motion

Lemmas for the proofs of the statements of `Kallenberg.PotentialTheory.KilledDensity`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PotentialTheory

/-! ### Bounds for the Gaussian density -/

section Gaussian

variable {d : ℕ}

/-- The real value of the Gaussian density. -/
theorem toReal_brownianDensity (d : ℕ) (s : ℝ≥0) (z : EuclideanSpace ℝ (Fin d)) :
    (brownianDensity d s z).toReal = (2 * Real.pi * s) ^ (-(d : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (2 * s)) :=
  ENNReal.toReal_ofReal (by positivity)

/-- The Gaussian density is finite. -/
theorem brownianDensity_lt_top (d : ℕ) (s : ℝ≥0) (z : EuclideanSpace ℝ (Fin d)) : brownianDensity d s z < ⊤ :=
  ENNReal.ofReal_lt_top

/-- The Gaussian density is at most its value at the center. -/
theorem toReal_brownianDensity_le (d : ℕ) (s : ℝ≥0) (z : EuclideanSpace ℝ (Fin d)) :
    (brownianDensity d s z).toReal ≤ (2 * Real.pi * s) ^ (-(d : ℝ) / 2) := by
  rw [toReal_brownianDensity]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  rw [neg_div]
  exact neg_nonpos.2 (by positivity)

private lemma exists_rpow_mul_exp_le (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 < s → (2 * Real.pi * s) ^ (-(d : ℝ) / 2) * Real.exp (-(c / s)) ≤ C := by
  set b : ℝ := 2 * Real.pi * c with hb
  have hb0 : 0 < b := by positivity
  refine ⟨1 + d.factorial / b ^ d, by positivity, fun s hs ↦ ?_⟩
  set v : ℝ := (2 * Real.pi * s)⁻¹ with hv
  have hv0 : 0 < v := by positivity
  have h1 : (2 * Real.pi * s) ^ (-(d : ℝ) / 2) = v ^ ((d : ℝ) / 2) := by
    rw [hv, Real.inv_rpow (by positivity), neg_div, Real.rpow_neg (by positivity)]
  have h2 : c / s = b * v := by
    rw [hb, hv]
    field_simp
  have h3 : v ^ ((d : ℝ) / 2) ≤ 1 + v ^ d := by
    rcases le_total v 1 with h | h
    · exact (Real.rpow_le_one hv0.le h (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    · have h4 : v ^ ((d : ℝ) / 2) ≤ v ^ (d : ℝ) := Real.rpow_le_rpow_of_exponent_le h (half_le_self (Nat.cast_nonneg d))
      rw [Real.rpow_natCast] at h4
      linarith
  have h5 : v ^ d * Real.exp (-(b * v)) ≤ d.factorial / b ^ d := by
    have h6 := Real.pow_div_factorial_le_exp (b * v) (mul_nonneg hb0.le hv0.le) d
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    rw [div_le_iff₀ (by positivity), mul_pow] at h6
    linarith
  have h7 : Real.exp (-(b * v)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  rw [h1, h2]
  calc
    v ^ ((d : ℝ) / 2) * Real.exp (-(b * v)) ≤ (1 + v ^ d) * Real.exp (-(b * v)) := by gcongr
    _ = Real.exp (-(b * v)) + v ^ d * Real.exp (-(b * v)) := by ring
    _ ≤ _ := add_le_add h7 h5

private lemma abs_exp_sub_exp_le {s a K : ℝ} (hs : 0 < s) (ha : 0 ≤ a)
    (hK : ∀ r, a ≤ r → r / s * Real.exp (-r ^ 2 / (2 * s)) ≤ K) {r r' : ℝ} (hr : a ≤ r) (hr' : a ≤ r') :
    |Real.exp (-r ^ 2 / (2 * s)) - Real.exp (-r' ^ 2 / (2 * s))| ≤ K * |r - r'| := by
  have hd (u : ℝ) : HasDerivAt (fun r : ℝ ↦ Real.exp (-r ^ 2 / (2 * s))) (-(u / s * Real.exp (-u ^ 2 / (2 * s)))) u := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -r ^ 2 / (2 * s)) (-(u / s)) u := by
      have h2 := ((hasDerivAt_pow 2 u).neg).div_const (2 * s)
      convert h2 using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp
    convert h1.exp using 1
    ring
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Ici a) (C := K)
    (fun u _ ↦ (hd u).hasDerivWithinAt) (fun u hu ↦ ?_) (convex_Ici a) hr' hr
  · simpa only [Real.norm_eq_abs] using h
  · have hu0 : 0 ≤ u := ha.trans hu
    rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    exact hK u hu

/-- The Gaussian density is bounded away from the center, uniformly in the time. -/
theorem exists_forall_toReal_brownianDensity_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ≥0) (z : EuclideanSpace ℝ (Fin d)), ε ≤ ‖z‖ → (brownianDensity d s z).toReal ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_rpow_mul_exp_le d (show 0 < ε ^ 2 / 2 by positivity)
  refine ⟨max C 1, hC0.trans (le_max_left _ _), fun s z hz ↦ ?_⟩
  rcases eq_zero_or_pos s with rfl | hs
  · refine (toReal_brownianDensity_le d 0 z).trans (le_trans ?_ (le_max_right _ _))
    rw [NNReal.coe_zero, mul_zero]
    exact Real.zero_rpow_le_one _
  · have hs' : (0 : ℝ) < s := hs
    refine le_trans ?_ ((hC s hs').trans (le_max_left _ _))
    rw [toReal_brownianDensity]
    have h1 : -‖z‖ ^ 2 / (2 * (s : ℝ)) ≤ -(ε ^ 2 / 2 / s) := by
      rw [neg_div, div_div]
      gcongr
    gcongr

/-- Away from the center, the Gaussian density is Lipschitz in the space variable, uniformly in the
time. -/
theorem exists_forall_abs_toReal_brownianDensity_sub_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ≥0) (z z' : EuclideanSpace ℝ (Fin d)), ε ≤ ‖z‖ → ε ≤ ‖z'‖ →
      |(brownianDensity d s z).toReal - (brownianDensity d s z').toReal| ≤ C * ‖z - z'‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_rpow_mul_exp_le d (show 0 < ε ^ 2 / 4 by positivity)
  refine ⟨C * (4 / ε), by positivity, fun s z z' hz hz' ↦ ?_⟩
  rcases eq_zero_or_pos s with rfl | hs
  · simp only [toReal_brownianDensity, NNReal.coe_zero, mul_zero, div_zero, sub_self, abs_zero]
    positivity
  · have hs' : (0 : ℝ) < s := hs
    have hK (r : ℝ) (hr : ε ≤ r) : r / s * Real.exp (-r ^ 2 / (2 * s)) ≤ 4 / ε * Real.exp (-(ε ^ 2 / 4 / s)) := by
      have hr0 : 0 < r := hε.trans_le hr
      set u : ℝ := r ^ 2 / 4 / s with hu
      have hu0 : 0 < u := by positivity
      have h1 : -r ^ 2 / (2 * (s : ℝ)) = -u + -u := by
        rw [hu]
        field_simp
        ring
      have h2 : r / s = 4 / r * u := by
        rw [hu]
        field_simp
      have h3 : u * Real.exp (-u) ≤ 1 := by
        have := Real.add_one_le_exp u
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
        linarith
      have h4 : Real.exp (-u) ≤ Real.exp (-(ε ^ 2 / 4 / s)) := by
        rw [hu]
        gcongr
      rw [h1, h2, Real.exp_add]
      calc
        4 / r * u * (Real.exp (-u) * Real.exp (-u)) = 4 / r * (u * Real.exp (-u)) * Real.exp (-u) := by ring
        _ ≤ 4 / ε * 1 * Real.exp (-(ε ^ 2 / 4 / s)) := by gcongr
        _ = _ := by ring
    have h := abs_exp_sub_exp_le hs' hε.le hK hz hz'
    simp only [toReal_brownianDensity]
    rw [← mul_sub, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (2 * Real.pi * s) ^ (-(d : ℝ) / 2) by positivity)]
    calc
      _ ≤ (2 * Real.pi * (s : ℝ)) ^ (-(d : ℝ) / 2) * (4 / ε * Real.exp (-(ε ^ 2 / 4 / s)) * |‖z‖ - ‖z'‖|) := by gcongr
      _ = (2 * Real.pi * (s : ℝ)) ^ (-(d : ℝ) / 2) * Real.exp (-(ε ^ 2 / 4 / s)) * (4 / ε) * |‖z‖ - ‖z'‖| := by ring
      _ ≤ C * (4 / ε) * ‖z - z'‖ := by
        gcongr
        · exact hC s hs'
        · exact abs_norm_sub_norm_le z z'

/-- At a time `t > 0`, the Gaussian density is Lipschitz in the space variable. -/
theorem exists_forall_abs_toReal_brownianDensity_sub_le_of_pos (d : ℕ) {t : ℝ≥0} (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z z' : EuclideanSpace ℝ (Fin d),
      |(brownianDensity d t z).toReal - (brownianDensity d t z').toReal| ≤ C * ‖z - z'‖ := by
  have ht' : (0 : ℝ) < t := ht
  refine ⟨(2 * Real.pi * t) ^ (-(d : ℝ) / 2) * ((1 + 2 * t) / (2 * t)), by positivity, fun z z' ↦ ?_⟩
  have hK (r : ℝ) (_ : 0 ≤ r) : r / t * Real.exp (-r ^ 2 / (2 * t)) ≤ (1 + 2 * t) / (2 * t) := by
    have h1 : Real.exp (-r ^ 2 / (2 * t)) ≤ 1 := by
      rw [neg_div]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
    have h2 : r ^ 2 / (2 * t) * Real.exp (-r ^ 2 / (2 * t)) ≤ 1 := by
      have := Real.add_one_le_exp (r ^ 2 / (2 * t))
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      linarith
    have h3 : r / t ≤ 1 / (2 * t) + r ^ 2 / (2 * t) := by
      rw [← add_div, div_le_div_iff₀ ht' (by positivity)]
      nlinarith [sq_nonneg (r - 1)]
    calc
      r / t * Real.exp (-r ^ 2 / (2 * t)) ≤ (1 / (2 * t) + r ^ 2 / (2 * t)) * Real.exp (-r ^ 2 / (2 * t)) := by gcongr
      _ = 1 / (2 * t) * Real.exp (-r ^ 2 / (2 * t)) + r ^ 2 / (2 * t) * Real.exp (-r ^ 2 / (2 * t)) := by ring
      _ ≤ 1 / (2 * t) * 1 + 1 := by gcongr
      _ = _ := by field_simp
  have h := abs_exp_sub_exp_le ht' le_rfl hK (norm_nonneg z) (norm_nonneg z')
  simp only [toReal_brownianDensity]
  rw [← mul_sub, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (2 * Real.pi * t) ^ (-(d : ℝ) / 2) by positivity)]
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z z') (by positivity)))
    (by positivity)).trans_eq (mul_assoc _ _ _).symm

end Gaussian

/-! ### The strong Markov property with the time -/

section StrongMarkov

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {Q : Kernel E (ContinuousPath E)}

/-- The strong Markov property with the time, in integral form: for an optional time `τ` for the
right-continuous filtration, an event `F` of `𝓕_τ` where `τ` is finite, and a measurable `Ψ ≥ 0` of
a time and a path, `E_x (Ψ(τ, θ_τ) ; F) = E_x (∫ Ψ(τ, ω') P_{X_τ}(dω') ; F)`. -/
theorem setLIntegral_shift_time (hQ : LocalTime.IsTranslationFamily Q) (x : E) {τ : ContinuousPath E → WithTop ℝ≥0}
    (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) {F : Set (ContinuousPath E)} (hF : MeasurableSet[hτ.ambientSpace] F)
    (hFt : ∀ ω ∈ F, τ ω ≠ ⊤) {Ψ : ℝ≥0 × ContinuousPath E → ℝ≥0∞} (hΨ : Measurable Ψ) :
    ∫⁻ ω in F, Ψ ((τ ω).untopD 0, ω.shift ((τ ω).untopD 0)) ∂Q x =
      ∫⁻ ω in F, ∫⁻ ω', Ψ ((τ ω).untopD 0, ω') ∂Q (ω.1 ((τ ω).untopD 0)) ∂Q x := by
  have := hQ.isMarkovKernel
  have hσ : Measurable fun ω ↦ (τ ω).untopD 0 := hτ.measurable'.untopD 0
  have hU : Measurable[hτ.ambientSpace] fun ω : ContinuousPath E ↦ ((τ ω).untopD 0, ω.1 ((τ ω).untopD 0)) :=
    ((Kallenberg.Internal.Martingale.measurable_ambientSpace hτ).untopD 0).prodMk (Internal.LocalTime.measurable_ambientSpace_continuousPath_eval hτ)
  have hUm : Measurable fun ω : ContinuousPath E ↦ ((τ ω).untopD 0, ω.1 ((τ ω).untopD 0)) :=
    hσ.prodMk (Internal.LocalTime.measurable_continuousPath_eval_time hσ)
  have hΔ := Internal.LocalTime.measurable_pathIncrement hσ
  have hj : (((Q x).restrict F).map fun ω ↦ ((τ ω).untopD 0, ω.1 ((τ ω).untopD 0))).prod (Q 0) =
      ((Q x).restrict F).map fun ω ↦ (((τ ω).untopD 0, ω.1 ((τ ω).untopD 0)), Internal.LocalTime.pathIncrement ((τ ω).untopD 0) ω) := by
    refine Measure.prod_eq fun a b ha hb ↦ ?_
    have h1 := congrArg (fun ν : Measure (ContinuousPath E) ↦ ν b) (hQ.map_restrict_pathIncrement x τ hτ _
      (MeasurableSet.inter (hU ha) hF) fun ω hω ↦ hFt ω hω.2)
    simp only [Measure.map_apply hΔ hb, Measure.restrict_apply (hΔ hb), Measure.smul_apply, smul_eq_mul] at h1
    rw [Measure.map_apply (hUm.prodMk hΔ) (ha.prod hb), Measure.map_apply hUm ha, Measure.restrict_apply (hUm ha), ← h1,
      Measure.restrict_apply ((hUm.prodMk hΔ) (ha.prod hb))]
    congr 1
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]
    tauto
  have hΨ' : Measurable fun p : (ℝ≥0 × E) × ContinuousPath E ↦ Ψ (p.1.1, Internal.LocalTime.translatePath p.1.2 p.2) :=
    hΨ.comp ((measurable_fst.comp measurable_fst).prodMk
      (Internal.LocalTime.measurable_translatePath_uncurry.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  calc
    ∫⁻ ω in F, Ψ ((τ ω).untopD 0, ω.shift ((τ ω).untopD 0)) ∂Q x =
        ∫⁻ ω in F, Ψ ((τ ω).untopD 0,
          Internal.LocalTime.translatePath (ω.1 ((τ ω).untopD 0)) (Internal.LocalTime.pathIncrement ((τ ω).untopD 0) ω)) ∂Q x := by
      simp only [Internal.LocalTime.translatePath_pathIncrement]
    _ = ∫⁻ p, Ψ (p.1.1, Internal.LocalTime.translatePath p.1.2 p.2)
        ∂((((Q x).restrict F).map fun ω ↦ ((τ ω).untopD 0, ω.1 ((τ ω).untopD 0))).prod (Q 0)) := by
      rw [hj, lintegral_map hΨ' (hUm.prodMk hΔ)]
    _ = ∫⁻ u, ∫⁻ ω', Ψ (u.1, Internal.LocalTime.translatePath u.2 ω') ∂Q 0
        ∂((Q x).restrict F).map fun ω ↦ ((τ ω).untopD 0, ω.1 ((τ ω).untopD 0)) := lintegral_prod _ hΨ'.aemeasurable
    _ = ∫⁻ ω in F, ∫⁻ ω', Ψ ((τ ω).untopD 0, Internal.LocalTime.translatePath (ω.1 ((τ ω).untopD 0)) ω') ∂Q 0 ∂Q x :=
      lintegral_map hΨ'.lintegral_prod_right' hUm
    _ = _ := lintegral_congr fun ω ↦ (hQ.lintegral_eq _ (hΨ.comp measurable_prodMk_left)).symm

end StrongMarkov

/-! ### The splitting of the transition law at the exit time -/

section Killed

variable {d : ℕ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d)))} {D : Set (EuclideanSpace ℝ (Fin d))}

/-- The correction term of the killed density, in `[0, ∞]`. -/
private noncomputable def exitDensity (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
  ∫⁻ ω in {ω | domainExitTime D ω < t}, brownianDensity d (t - (domainExitTime D ω).untopD 0)
    (ω.1 ((domainExitTime D ω).untopD 0) - y) ∂Q x

private lemma measurable_exitIntegrand (hD : IsOpen D) :
    Measurable fun p : (ℝ≥0 × EuclideanSpace ℝ (Fin d)) × ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      brownianDensity d (p.1.1 - (domainExitTime D p.2).untopD 0) (p.2.1 ((domainExitTime D p.2).untopD 0) - p.1.2) := by
  have hσ : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ (domainExitTime D ω).untopD 0 :=
    (measurable_domainExitTime hD).untopD 0
  exact (Internal.LocalTime.measurable_brownianDensity d).comp (((measurable_fst.comp measurable_fst).sub (hσ.comp measurable_snd)).prodMk
    (((Internal.LocalTime.measurable_continuousPath_eval_time hσ).comp measurable_snd).sub (measurable_snd.comp measurable_fst)))

private lemma measurable_exitIntegrand_path (hD : IsOpen D) (t : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) :
    Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      brownianDensity d (t - (domainExitTime D ω).untopD 0) (ω.1 ((domainExitTime D ω).untopD 0) - y) := by
  have h : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ((t, y), ω) := measurable_const.prodMk measurable_id
  have h' := (measurable_exitIntegrand hD).comp h
  exact h'

private lemma measurableSet_domainExitTime_lt (hD : IsOpen D) (t : ℝ≥0) :
    MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | domainExitTime D ω < t} :=
  measurable_domainExitTime hD measurableSet_Iio

private lemma measurableSet_lt_domainExitTime (hD : IsOpen D) (t : ℝ≥0) :
    MeasurableSet {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (t : WithTop ℝ≥0) < domainExitTime D ω} :=
  measurable_domainExitTime hD measurableSet_Ioi

/-- Almost surely under `P_x`, `x ∈ D`, the path is not in the open set `D` at the exit time. -/
theorem ae_eval_domainExitTime_notMem (hQ : IsBrownianFamily Q) (hD : IsOpen D) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ∀ᵐ ω ∂Q x, domainExitTime D ω < ⊤ → ω.1 ((domainExitTime D ω).untopD 0) ∉ D := by
  filter_upwards [(Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).ae_eval_zero x] with ω hω hfin
  have h := domainExitTime_mem_frontier_of_mem hD (hω ▸ hx) hfin
  rw [hD.frontier_eq] at h
  exact h.2

private lemma lintegral_indicator_add_lintegral_exitDensity (hQ : IsBrownianFamily Q) (hD : IsOpen D) {t : ℝ≥0} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hAD : A ⊆ D) :
    ∫⁻ ω in {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}, A.indicator 1 (ω.1 t) ∂Q x + ∫⁻ y in A, exitDensity Q D t x y =
      ∫⁻ y in A, brownianDensity d t (x - y) := by
  have hT := Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ
  have := hT.isMarkovKernel
  have hg : Measurable (A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)) := measurable_one.indicator hA
  have heval (s : ℝ≥0) (hs : 0 < s) (z : EuclideanSpace ℝ (Fin d)) :
      ∫⁻ ω, A.indicator 1 (ω.1 s) ∂Q z = ∫⁻ y in A, brownianDensity d s (z - y) := by
    rw [lintegral_brownianFamily_eval hQ hs hg z, ← lintegral_indicator hA]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ A <;> simp [hy]
  have hF := measurableSet_domainExitTime_lt hD t
  rw [← heval t ht x, ← lintegral_add_compl (μ := Q x)
    (fun ω ↦ A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (ω.1 t)) (measurableSet_lt_domainExitTime hD t)]
  congr 1
  have h1 : ∫⁻ ω in {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}ᶜ, A.indicator 1 (ω.1 t) ∂Q x =
      ∫⁻ ω in {ω | domainExitTime D ω < t}, A.indicator 1 (ω.1 t) ∂Q x := by
    rw [← lintegral_indicator (measurableSet_lt_domainExitTime hD t).compl, ← lintegral_indicator hF]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_eval_domainExitTime_notMem hQ hD hx] with ω hω
    rcases lt_trichotomy (domainExitTime D ω) t with h | h | h
    · rw [Set.indicator_of_mem (show ω ∈ {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}ᶜ from h.le.not_gt),
        Set.indicator_of_mem (show ω ∈ {ω | domainExitTime D ω < t} from h)]
    · have h2 : ω.1 t ∉ A := fun hm ↦ by
        have h3 := hω (h ▸ WithTop.coe_lt_top t)
        rw [h, WithTop.untopD_coe] at h3
        exact h3 (hAD hm)
      have h4 : A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (ω.1 t) = 0 := Set.indicator_of_notMem h2 _
      have h5 (S : Set (ContinuousPath (EuclideanSpace ℝ (Fin d)))) :
          S.indicator (fun ω ↦ A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (ω.1 t)) ω = 0 :=
        Set.indicator_apply_eq_zero.2 fun _ ↦ h4
      exact (h5 _).trans (h5 _).symm
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}ᶜ from fun h' ↦ h' h),
        Set.indicator_of_notMem (show ω ∉ {ω | domainExitTime D ω < t} from h.le.not_gt)]
  have hΨ : Measurable fun p : ℝ≥0 × ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (p.2.1 (t - p.1)) := by
    have h : Measurable (Function.uncurry fun (s : ℝ≥0) (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 s) :=
      measurable_uncurry_of_continuous_of_measurable (fun ω ↦ ω.2) Internal.LocalTime.measurable_continuousPath_eval
    exact hg.comp (h.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd))
  have h2 := setLIntegral_shift_time hT x (isStoppingTime_domainExitTime hD) (F := {ω | domainExitTime D ω < t})
    (Kallenberg.Internal.Martingale.measurable_ambientSpace (isStoppingTime_domainExitTime hD) measurableSet_Iio)
    (fun ω h ↦ ne_top_of_lt (show domainExitTime D ω < t from h)) hΨ
  have hlt (ω : ContinuousPath (EuclideanSpace ℝ (Fin d))) (h : domainExitTime D ω < t) : (domainExitTime D ω).untopD 0 < t := by
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_lt h)
    rw [← hr] at h ⊢
    exact WithTop.coe_lt_coe.1 h
  rw [h1]
  calc
    ∫⁻ y in A, exitDensity Q D t x y =
        ∫⁻ ω in {ω | domainExitTime D ω < t}, (∫⁻ y in A, brownianDensity d (t - (domainExitTime D ω).untopD 0)
          (ω.1 ((domainExitTime D ω).untopD 0) - y)) ∂Q x := by
      have h3 : Measurable fun p : EuclideanSpace ℝ (Fin d) × ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ((t, p.1), p.2) :=
        (measurable_const.prodMk measurable_fst).prodMk measurable_snd
      exact lintegral_lintegral_swap ((measurable_exitIntegrand hD).comp h3).aemeasurable
    _ = ∫⁻ ω in {ω | domainExitTime D ω < t}, (∫⁻ ω', A.indicator 1 (ω'.1 (t - (domainExitTime D ω).untopD 0))
        ∂Q (ω.1 ((domainExitTime D ω).untopD 0))) ∂Q x :=
      setLIntegral_congr_fun hF fun ω hω ↦ (heval _ (tsub_pos_of_lt (hlt ω hω)) _).symm
    _ = ∫⁻ ω in {ω | domainExitTime D ω < t},
        A.indicator 1 ((ω.shift ((domainExitTime D ω).untopD 0)).1 (t - (domainExitTime D ω).untopD 0)) ∂Q x := h2.symm
    _ = _ := setLIntegral_congr_fun hF fun ω hω ↦ by
      change A.indicator 1 (ω.1 (t - (domainExitTime D ω).untopD 0 + (domainExitTime D ω).untopD 0)) = _
      rw [tsub_add_cancel_of_le (hlt ω hω).le]

/-! ### Regularity in the second variable -/

/-- The killed density at two points of `D`. -/
theorem killedDensity_of_mem {t : ℝ≥0} {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) (hy : y ∈ D) :
    killedDensity Q D t x y = (brownianDensity d t (x - y)).toReal -
      ∫ ω in {ω | domainExitTime D ω < t}, (brownianDensity d (t - (domainExitTime D ω).untopD 0)
        (ω.1 ((domainExitTime D ω).untopD 0) - y)).toReal ∂Q x :=
  Set.indicator_of_mem (show (x, y) ∈ D ×ˢ D from ⟨hx, hy⟩) _

/-- The killed density is `0` if the first point is not in `D`. -/
theorem killedDensity_of_notMem_left {t : ℝ≥0} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ D) (y : EuclideanSpace ℝ (Fin d)) :
    killedDensity Q D t x y = 0 :=
  Set.indicator_of_notMem (show (x, y) ∉ D ×ˢ D from fun h ↦ hx h.1) _

/-- The killed density is `0` if the second point is not in `D`. -/
theorem killedDensity_of_notMem_right {t : ℝ≥0} (x : EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∉ D) :
    killedDensity Q D t x y = 0 :=
  Set.indicator_of_notMem (show (x, y) ∉ D ×ˢ D from fun h ↦ hy h.2) _

private lemma ae_le_norm_eval_sub (hQ : IsBrownianFamily Q) (hD : IsOpen D) (t : ℝ≥0) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    ∀ᵐ ω ∂(Q x).restrict {ω | domainExitTime D ω < t}, ∀ (ε : ℝ) (y : EuclideanSpace ℝ (Fin d)), Metric.ball y ε ⊆ D →
      ε ≤ ‖ω.1 ((domainExitTime D ω).untopD 0) - y‖ := by
  filter_upwards [ae_restrict_of_ae (ae_eval_domainExitTime_notMem hQ hD hx), ae_restrict_mem (measurableSet_domainExitTime_lt hD t)]
    with ω hω hωt ε y hy
  by_contra hlt
  exact hω (lt_top_of_lt (show domainExitTime D ω < t from hωt)) (hy (mem_ball_iff_norm.2 (not_le.1 hlt)))

private lemma integrable_exitIntegrand (hQ : IsBrownianFamily Q) (hD : IsOpen D) (t : ℝ≥0) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ D) (hy : y ∈ D) :
    Integrable (fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ (brownianDensity d (t - (domainExitTime D ω).untopD 0)
        (ω.1 ((domainExitTime D ω).untopD 0) - y)).toReal) ((Q x).restrict {ω | domainExitTime D ω < t}) := by
  have := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 hD y hy
  obtain ⟨C, -, hC⟩ := exists_forall_toReal_brownianDensity_le d hε
  have hm : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ (brownianDensity d (t - (domainExitTime D ω).untopD 0)
      (ω.1 ((domainExitTime D ω).untopD 0) - y)).toReal :=
    (measurable_exitIntegrand_path hD t y).ennreal_toReal
  refine Integrable.of_bound hm.aestronglyMeasurable C ?_
  filter_upwards [ae_le_norm_eval_sub hQ hD t hx] with ω hω
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact hC _ _ (hω ε y hεD)

/-- Step for [kallenberg2021], Theorem 34.7: at the points `y` at distance at least `ε` of the
complement of `D`, the killed density `p_t^D(x, y)` is Lipschitz in `y`, uniformly in `x`. -/
theorem exists_forall_abs_killedDensity_sub_le (hQ : IsBrownianFamily Q) (hD : IsOpen D) {t : ℝ≥0} (ht : 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y y' : EuclideanSpace ℝ (Fin d), Metric.ball y ε ⊆ D → Metric.ball y' ε ⊆ D →
      |killedDensity Q D t x y - killedDensity Q D t x y'| ≤ C * ‖y - y'‖ := by
  have := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_forall_abs_toReal_brownianDensity_sub_le_of_pos d ht
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_forall_abs_toReal_brownianDensity_sub_le d hε
  refine ⟨C₁ + C₂, by positivity, fun x y y' hy hy' ↦ ?_⟩
  by_cases hx : x ∈ D
  swap
  · rw [killedDensity_of_notMem_left hx, killedDensity_of_notMem_left hx, sub_self, abs_zero]
    positivity
  have hyD := hy (Metric.mem_ball_self hε)
  have hyD' := hy' (Metric.mem_ball_self hε)
  have hnorm (a : EuclideanSpace ℝ (Fin d)) : ‖(a - y) - (a - y')‖ = ‖y - y'‖ := by
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
  have h1 := hC₁ (x - y) (x - y')
  rw [hnorm] at h1
  have h2 : ‖∫ ω in {ω | domainExitTime D ω < t}, ((brownianDensity d (t - (domainExitTime D ω).untopD 0)
        (ω.1 ((domainExitTime D ω).untopD 0) - y)).toReal - (brownianDensity d (t - (domainExitTime D ω).untopD 0)
        (ω.1 ((domainExitTime D ω).untopD 0) - y')).toReal) ∂Q x‖ ≤ C₂ * ‖y - y'‖ := by
    refine (norm_integral_le_of_norm_le_const (C := C₂ * ‖y - y'‖) ?_).trans ?_
    · filter_upwards [ae_le_norm_eval_sub hQ hD t hx] with ω hω
      have h3 := hC₂ (t - (domainExitTime D ω).untopD 0) _ _ (hω ε y hy) (hω ε y' hy')
      rwa [hnorm] at h3
    · refine mul_le_of_le_one_right (by positivity) ?_
      rw [measureReal_restrict_apply MeasurableSet.univ]
      exact measureReal_le_one
  rw [integral_sub (integrable_exitIntegrand hQ hD t hx hyD) (integrable_exitIntegrand hQ hD t hx hyD'), Real.norm_eq_abs] at h2
  rw [killedDensity_of_mem hx hyD, killedDensity_of_mem hx hyD', sub_sub_sub_comm, add_mul]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

private lemma continuousOn_of_lipschitz (hD : IsOpen D) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ y y', Metric.ball y ε ⊆ D → Metric.ball y' ε ⊆ D → |g y - g y'| ≤ C * ‖y - y'‖) :
    ContinuousOn g D := by
  intro y₀ hy₀
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨δ, hδ, hδD⟩ := Metric.isOpen_iff.1 hD y₀ hy₀
  obtain ⟨C, hC⟩ := hg (δ / 2) (half_pos hδ)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (g := fun y ↦ C * ‖y - y₀‖) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_)
  · filter_upwards [Metric.ball_mem_nhds y₀ (half_pos hδ)] with y hy
    refine hC y y₀ ((Metric.ball_subset_ball' ?_).trans hδD) ((Metric.ball_subset_ball (half_le_self hδ.le)).trans hδD)
    have := Metric.mem_ball.1 hy
    linarith
  · have h : Continuous fun y ↦ C * ‖y - y₀‖ := by fun_prop
    simpa using h.tendsto y₀

/-- For `t > 0`, the killed density `p_t^D(x, y)` is continuous in `y ∈ D`. -/
theorem continuousOn_killedDensity_right (hQ : IsBrownianFamily Q) (hD : IsOpen D) {t : ℝ≥0} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (killedDensity Q D t x) D :=
  continuousOn_of_lipschitz hD fun _ hε ↦
    let ⟨C, _, hC⟩ := exists_forall_abs_killedDensity_sub_le hQ hD ht hε
    ⟨C, hC x⟩

/-! ### Measurability, sign and bounds -/

/-- The killed density `p_t^D(x, y)` is measurable in `(t, x, y)`. -/
theorem measurable_killedDensity (hQ : IsBrownianFamily Q) (hD : IsOpen D) :
    Measurable fun p : ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ killedDensity Q D p.1 p.2.1 p.2.2 := by
  have := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  let α := ℝ≥0 × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  have hp : Measurable fun p : α ↦ p.2.1 := measurable_fst.comp measurable_snd
  have hS : MeasurableSet {u : α × ContinuousPath (EuclideanSpace ℝ (Fin d)) | domainExitTime D u.2 < u.1.1} :=
    measurableSet_lt ((measurable_domainExitTime hD).comp measurable_snd)
      (WithTop.measurable_coe.comp (measurable_fst.comp measurable_fst))
  have hf : Measurable fun u : α × ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦
      (brownianDensity d (u.1.1 - (domainExitTime D u.2).untopD 0) (u.2.1 ((domainExitTime D u.2).untopD 0) - u.1.2.2)).toReal :=
    ((measurable_exitIntegrand hD).comp (((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd)).ennreal_toReal
  have hI := (hf.indicator hS).stronglyMeasurable.integral_kernel_prod_right' (κ := Q.comap (fun p : α ↦ p.2.1) hp)
  have h1 : Measurable fun p : α ↦ (brownianDensity d p.1 (p.2.1 - p.2.2)).toReal :=
    ((Internal.LocalTime.measurable_brownianDensity d).comp (measurable_fst.prodMk
      ((measurable_fst.comp measurable_snd).sub (measurable_snd.comp measurable_snd)))).ennreal_toReal
  have h2 := (h1.sub hI.measurable).indicator (measurable_snd (hD.measurableSet.prod hD.measurableSet))
  convert h2 using 1
  funext p
  by_cases hpD : p.2 ∈ D ×ˢ D
  · rw [killedDensity_of_mem hpD.1 hpD.2, Set.indicator_of_mem (show p ∈ Prod.snd ⁻¹' (D ×ˢ D) from hpD)]
    exact congrArg ((brownianDensity d p.1 (p.2.1 - p.2.2)).toReal - ·)
      (integral_indicator (measurableSet_domainExitTime_lt hD p.1)).symm
  · rw [Set.indicator_of_notMem (show p ∉ Prod.snd ⁻¹' (D ×ˢ D) from hpD)]
    exact Set.indicator_of_notMem hpD _

/-- The killed density `p_t^D(x, y)` is measurable in `y`. -/
theorem measurable_killedDensity_right (hQ : IsBrownianFamily Q) (hD : IsOpen D) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (killedDensity Q D t x) := by
  have h : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ (t, x, y) := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have h' := (measurable_killedDensity hQ hD).comp h
  exact h'

/-- The killed density `p_t^D(x, y)` is measurable in `x`. -/
theorem measurable_killedDensity_left (hQ : IsBrownianFamily Q) (hD : IsOpen D) (t : ℝ≥0) (y : EuclideanSpace ℝ (Fin d)) :
    Measurable fun x ↦ killedDensity Q D t x y := by
  have h : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ (t, x, y) := measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have h' := (measurable_killedDensity hQ hD).comp h
  exact h'

private lemma measurable_exitDensity (hQ : IsBrownianFamily Q) (hD : IsOpen D) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (exitDensity Q D t x) := by
  have := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have h : Measurable fun p : EuclideanSpace ℝ (Fin d) × ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ((t, p.1), p.2) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  exact ((measurable_exitIntegrand hD).comp h).lintegral_prod_right'

private lemma exitDensity_lt_top (hQ : IsBrownianFamily Q) (hD : IsOpen D) (t : ℝ≥0) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ D) (hy : y ∈ D) : exitDensity Q D t x y < ⊤ := by
  have h := (integrable_exitIntegrand hQ hD t hx hy).lintegral_lt_top
  simp only [ENNReal.ofReal_toReal (brownianDensity_lt_top _ _ _).ne] at h
  exact h

private lemma killedDensity_eq_sub_toReal (hD : IsOpen D) (t : ℝ≥0) {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ D) (hy : y ∈ D) :
    killedDensity Q D t x y = (brownianDensity d t (x - y)).toReal - (exitDensity Q D t x y).toReal := by
  rw [killedDensity_of_mem hx hy, exitDensity,
    integral_toReal (measurable_exitIntegrand_path hD t y).aemeasurable (ae_of_all _ fun _ ↦ brownianDensity_lt_top _ _ _)]

/-- For `t > 0`, the killed density is nonnegative. -/
theorem killedDensity_nonneg (hQ : IsBrownianFamily Q) (hD : IsOpen D) {t : ℝ≥0} (ht : 0 < t) (x y : EuclideanSpace ℝ (Fin d)) :
    0 ≤ killedDensity Q D t x y := by
  by_cases hx : x ∈ D
  swap
  · rw [killedDensity_of_notMem_left hx]
  by_cases hy : y ∈ D
  swap
  · rw [killedDensity_of_notMem_right x hy]
  have hle : exitDensity Q D t x ≤ᵐ[volume.restrict D] fun y ↦ brownianDensity d t (x - y) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_exitDensity hQ hD t x) fun s hs _ ↦ ?_
    rw [Measure.restrict_restrict hs,
      ← lintegral_indicator_add_lintegral_exitDensity hQ hD ht hx (hs.inter hD.measurableSet) Set.inter_subset_right]
    exact le_add_self
  have h : (fun y ↦ max (killedDensity Q D t x y) 0) =ᵐ[volume.restrict D] killedDensity Q D t x := by
    filter_upwards [hle, ae_restrict_mem hD.measurableSet] with y h hy
    refine max_eq_left ?_
    rw [killedDensity_eq_sub_toReal hD t hx hy]
    exact sub_nonneg.2 (ENNReal.toReal_mono (brownianDensity_lt_top _ _ _).ne h)
  have hc := continuousOn_killedDensity_right hQ hD ht x
  exact max_eq_left_iff.1 (Measure.eqOn_open_of_ae_eq h hD (hc.sup continuousOn_const) hc hy)

/-- The killed density is at most the Gaussian density: `p_t^D(x, y) ≤ p_t(x - y)`. -/
theorem killedDensity_le (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) :
    killedDensity Q D t x y ≤ (brownianDensity d t (x - y)).toReal := by
  by_cases h : x ∈ D ∧ y ∈ D
  · rw [killedDensity_of_mem h.1 h.2]
    exact sub_le_self _ (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)
  · exact (Set.indicator_of_notMem (show (x, y) ∉ D ×ˢ D from h) _).trans_le ENNReal.toReal_nonneg

/-- The killed density is bounded: `p_t^D(x, y) ≤ (2 π t)^{-d/2}`. -/
theorem killedDensity_le_rpow (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (D : Set (EuclideanSpace ℝ (Fin d))) (t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) :
    killedDensity Q D t x y ≤ (2 * Real.pi * t) ^ (-(d : ℝ) / 2) :=
  (killedDensity_le Q D t x y).trans (toReal_brownianDensity_le d t _)

/-! ### The killed density is the transition density -/

private lemma lintegral_brownianDensity_sub (hQ : IsBrownianFamily Q) {t : ℝ≥0} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y, brownianDensity d t (x - y) = 1 := by
  have := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).isMarkovKernel
  have h := lintegral_brownianFamily_eval hQ ht (g := fun _ ↦ 1) measurable_const x
  simpa only [mul_one, lintegral_const, measure_univ] using h.symm

private lemma lintegral_indicator_eq_killedDensity (hQ : IsBrownianFamily Q) (hD : IsOpen D) {t : ℝ≥0} (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) (hAD : A ⊆ D) :
    ∫⁻ ω in {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}, A.indicator 1 (ω.1 t) ∂Q x =
      ∫⁻ y in A, ENNReal.ofReal (killedDensity Q D t x y) := by
  have h1 := lintegral_indicator_add_lintegral_exitDensity hQ hD ht hx hA hAD
  have h2 : (∫⁻ y in A, ENNReal.ofReal (killedDensity Q D t x y)) + ∫⁻ y in A, exitDensity Q D t x y =
      ∫⁻ y in A, brownianDensity d t (x - y) := by
    rw [← lintegral_add_right _ (measurable_exitDensity hQ hD t x)]
    refine setLIntegral_congr_fun hA fun y hy ↦ ?_
    have h3 := killedDensity_nonneg hQ hD ht x y
    have h4 := (exitDensity_lt_top hQ hD t hx (hAD hy)).ne
    have h5 := (brownianDensity_lt_top d t (x - y)).ne
    rw [killedDensity_eq_sub_toReal hD t hx (hAD hy), sub_nonneg, ENNReal.toReal_le_toReal h4 h5] at h3
    change ENNReal.ofReal (killedDensity Q D t x y) + exitDensity Q D t x y = brownianDensity d t (x - y)
    rw [killedDensity_eq_sub_toReal hD t hx (hAD hy), ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal h4,
      ENNReal.ofReal_toReal h5, tsub_add_cancel_of_le h3]
  have h6 : ∫⁻ y in A, exitDensity Q D t x y ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc
      _ ≤ ∫⁻ y in A, brownianDensity d t (x - y) := h1 ▸ le_add_self
      _ ≤ ∫⁻ y, brownianDensity d t (x - y) := setLIntegral_le_lintegral _ _
      _ = 1 := lintegral_brownianDensity_sub hQ ht x
  exact (ENNReal.add_left_inj h6).1 (h1.trans h2.symm)

/-- [kallenberg2021], before Theorem 34.7: for `t > 0` and `x ∈ D`, the killed density is the
transition density of Brownian motion killed at the exit from `D`:
`T_t f(x) = ∫ p_t^D(x, y) f(y) dy` for a measurable `f ≥ 0`. -/
theorem killedTransitionENNReal_eq_lintegral (hQ : IsBrownianFamily Q) (hD : IsOpen D) {t : ℝ≥0} (ht : 0 < t)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x = ∫⁻ y, ENNReal.ofReal (killedDensity Q D t x y) * f y := by
  have he : Measurable fun ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) ↦ ω.1 t := Internal.LocalTime.measurable_continuousPath_eval t
  have hk := (measurable_killedDensity_right hQ hD t x).ennreal_ofReal
  have hν : ((Q x).restrict {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}).map (fun ω ↦ ω.1 t) =
      volume.withDensity fun y ↦ ENNReal.ofReal (killedDensity Q D t x y) := by
    refine Measure.ext fun B hB ↦ ?_
    have hBD := hB.inter hD.measurableSet
    rw [Measure.map_apply he hB, withDensity_apply _ hB]
    calc
      _ = ∫⁻ ω in {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}, (B ∩ D).indicator 1 (ω.1 t) ∂Q x := by
        rw [← lintegral_indicator_one (he hB)]
        refine setLIntegral_congr_fun (measurableSet_lt_domainExitTime hD t) fun ω hω ↦ ?_
        have hm := domainExitTime_mem_of_lt ω ht hω
        by_cases hb : ω.1 t ∈ B <;> simp [Set.indicator, hb, hm]
      _ = ∫⁻ y in B ∩ D, ENNReal.ofReal (killedDensity Q D t x y) :=
        lintegral_indicator_eq_killedDensity hQ hD ht hx hBD Set.inter_subset_right
      _ = _ := by
        rw [← lintegral_indicator hBD, ← lintegral_indicator hB]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ D
        · by_cases hb : y ∈ B <;> simp [Set.indicator, hb, hy]
        · by_cases hb : y ∈ B <;> simp [Set.indicator, hb, hy, killedDensity_of_notMem_right x hy]
  rw [killedTransitionENNReal, ← lintegral_map hf he, hν, lintegral_withDensity_eq_lintegral_mul _ hk hf]
  rfl

/-- [kallenberg2021], before Theorem 34.7: for `t > 0` and `x ∈ D`, the function `p_t^D(x, ·)` is
nonnegative and it is the transition density of Brownian motion killed at the exit from `D`. -/
theorem killedDensity_nonneg_and_killedTransitionENNReal_eq (hQ : IsBrownianFamily Q) (hD : IsOpen D) {t : ℝ≥0} (ht : 0 < t) :
    (∀ x y, 0 ≤ killedDensity Q D t x y) ∧
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞, Measurable f → ∀ x ∈ D,
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f x = ∫⁻ y, ENNReal.ofReal (killedDensity Q D t x y) * f y :=
  ⟨killedDensity_nonneg hQ hD ht, fun _ hf _ hx ↦ killedTransitionENNReal_eq_lintegral hQ hD ht hf hx⟩

/-- For `t > 0`, the killed density has integral at most `1` in the second variable. -/
theorem lintegral_killedDensity_le_one (hQ : IsBrownianFamily Q) {t : ℝ≥0} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    ∫⁻ y, ENNReal.ofReal (killedDensity Q D t x y) ≤ 1 := by
  rw [← lintegral_brownianDensity_sub hQ ht x]
  exact lintegral_mono fun y ↦ ENNReal.ofReal_le_of_le_toReal (killedDensity_le Q D t x y)

/-- For `t > 0`, the killed density is integrable in the second variable. -/
theorem integrable_killedDensity_right (hQ : IsBrownianFamily Q) (hD : IsOpen D) {t : ℝ≥0} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (killedDensity Q D t x) := by
  refine ⟨(measurable_killedDensity_right hQ hD t x).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (killedDensity_nonneg hQ hD ht x))]
  exact (lintegral_killedDensity_le_one hQ ht x).trans_lt ENNReal.one_lt_top

/-! ### The semigroup property -/

/-- The killed transition operators preserve measurability. -/
theorem measurable_killedTransitionENNReal_domainExitTime (hD : IsOpen D) (t : ℝ≥0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) :
    Measurable (killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f) := by
  have hS := measurableSet_lt_domainExitTime (d := d) hD t
  have h : killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f = fun x ↦
      ∫⁻ ω, {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}.indicator (fun ω ↦ f (ω.1 t)) ω ∂Q x :=
    funext fun x ↦ (lintegral_indicator hS _).symm
  rw [h]
  exact ((hf.comp (Internal.LocalTime.measurable_continuousPath_eval t)).indicator hS).lintegral_kernel

/-- Used for [kallenberg2021], Theorem 34.7: the semigroup property `T_{s+t} f = T_s T_t f` of
Brownian motion killed at the exit from an open set, for a measurable `f ≥ 0`. -/
theorem killedTransitionENNReal_add (hQ : IsBrownianFamily Q) (hD : IsOpen D) (s t : ℝ≥0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} (hf : Measurable f) (x : EuclideanSpace ℝ (Fin d)) :
    killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) (s + t) f x =
      killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) s
        (killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f) x := by
  have hS (r : ℝ≥0) := measurableSet_lt_domainExitTime (d := d) hD r
  let ξ : ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ≥0∞ :=
    {ω | (t : WithTop ℝ≥0) < domainExitTime D ω}.indicator fun ω ↦ f (ω.1 t)
  have hξ : Measurable ξ := (hf.comp (Internal.LocalTime.measurable_continuousPath_eval t)).indicator (hS t)
  have hF : MeasurableSet[Filtration.pathRightCont Continuous s]
      {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (s : WithTop ℝ≥0) < domainExitTime D ω} := by
    have h := (isStoppingTime_domainExitTime hD s).compl
    have e : {ω : ContinuousPath (EuclideanSpace ℝ (Fin d)) | (s : WithTop ℝ≥0) < domainExitTime D ω} =
        {ω | domainExitTime D ω ≤ s}ᶜ := by
      ext ω
      exact (not_le (a := domainExitTime D ω) (b := (s : WithTop ℝ≥0))).symm
    rw [e]
    exact h
  have h1 := (Internal.LocalTime.isTranslationFamily_of_isBrownianFamily hQ).setLIntegral_shift_const x s hF hξ
  have h2 : ∫⁻ ω in {ω | (s : WithTop ℝ≥0) < domainExitTime D ω}, ξ (ω.shift s) ∂Q x =
      ∫⁻ ω in {ω | ((s + t : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω}, f (ω.1 (s + t)) ∂Q x := by
    rw [← lintegral_indicator (hS s), ← lintegral_indicator (hS (s + t))]
    refine lintegral_congr fun ω ↦ ?_
    by_cases h : (s : WithTop ℝ≥0) < domainExitTime D ω
    · have h3 := (isTerminalTime_domainExitTime_and_mem_frontier hD).1.eq_add_shift s ω h
      have h4 : ((s + t : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω ↔ (t : WithTop ℝ≥0) < domainExitTime D (ω.shift s) := by
        rw [h3, WithTop.coe_add]
        exact WithTop.add_lt_add_iff_left WithTop.coe_ne_top
      have h5 : (ω.shift s).1 t = ω.1 (s + t) := congrArg ω.1 (add_comm t s)
      rw [Set.indicator_of_mem (show ω ∈ {ω | (s : WithTop ℝ≥0) < domainExitTime D ω} from h)]
      by_cases h6 : (t : WithTop ℝ≥0) < domainExitTime D (ω.shift s)
      · rw [Set.indicator_of_mem (show ω ∈ {ω | ((s + t : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω} from h4.2 h6), ← h5]
        exact Set.indicator_of_mem (show ω.shift s ∈ {ω | (t : WithTop ℝ≥0) < domainExitTime D ω} from h6) _
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | ((s + t : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω} from fun h' ↦ h6 (h4.1 h'))]
        exact Set.indicator_of_notMem (show ω.shift s ∉ {ω | (t : WithTop ℝ≥0) < domainExitTime D ω} from h6) _
    · have h7 : ¬ ((s + t : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω := fun h' ↦
        h ((WithTop.coe_le_coe.2 (le_add_of_nonneg_right (zero_le (a := t)))).trans_lt h')
      rw [Set.indicator_of_notMem (show ω ∉ {ω | (s : WithTop ℝ≥0) < domainExitTime D ω} from h),
        Set.indicator_of_notMem (show ω ∉ {ω | ((s + t : ℝ≥0) : WithTop ℝ≥0) < domainExitTime D ω} from h7)]
  have h8 (z : EuclideanSpace ℝ (Fin d)) :
      ∫⁻ ω, ξ ω ∂Q z = killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t f z := lintegral_indicator (hS t) _
  rw [h2] at h1
  simp only [h8] at h1
  exact h1

private lemma ae_ofReal_killedDensity_add (hQ : IsBrownianFamily Q) (hD : IsOpen D) {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ D) :
    (fun y ↦ ENNReal.ofReal (killedDensity Q D (s + t) x y)) =ᵐ[volume]
      fun y ↦ ∫⁻ z, ENNReal.ofReal (killedDensity Q D s x z) * ENNReal.ofReal (killedDensity Q D t z y) := by
  have hk := (measurable_killedDensity_right hQ hD s x).ennreal_ofReal
  have hm : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (killedDensity Q D s x p.1) * ENNReal.ofReal (killedDensity Q D t p.1 p.2) := by
    have h : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (t, p) := measurable_const.prodMk measurable_id
    exact (hk.comp measurable_fst).mul ((measurable_killedDensity hQ hD).comp h).ennreal_ofReal
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (measurable_killedDensity_right hQ hD (s + t) x).ennreal_ofReal
    (hm.comp measurable_swap).lintegral_prod_right' fun B hB _ ↦ ?_
  have hind : Measurable (B.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)) := measurable_one.indicator hB
  have hmul (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) : ∫⁻ y, g y * B.indicator 1 y = ∫⁻ y in B, g y := by
    rw [← lintegral_indicator hB]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ B <;> simp [hy]
  calc
    _ = killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) (s + t) (B.indicator 1) x := by
      rw [killedTransitionENNReal_eq_lintegral hQ hD (add_pos hs ht) hind hx, hmul]
    _ = ∫⁻ z, ENNReal.ofReal (killedDensity Q D s x z) *
        killedTransitionENNReal Q (fun t ω ↦ ω.1 t) (domainExitTime D) t (B.indicator 1) z := by
      rw [killedTransitionENNReal_add hQ hD s t hind x,
        killedTransitionENNReal_eq_lintegral hQ hD hs (measurable_killedTransitionENNReal_domainExitTime hD t hind) hx]
    _ = ∫⁻ z, ∫⁻ y in B, ENNReal.ofReal (killedDensity Q D s x z) * ENNReal.ofReal (killedDensity Q D t z y) := by
      refine lintegral_congr fun z ↦ ?_
      rw [lintegral_const_mul _ (measurable_killedDensity_right hQ hD t z).ennreal_ofReal]
      by_cases hz : z ∈ D
      · rw [killedTransitionENNReal_eq_lintegral hQ hD ht hind hz, hmul]
      · rw [killedDensity_of_notMem_right x hz, ENNReal.ofReal_zero, zero_mul, zero_mul]
    _ = _ := lintegral_lintegral_swap hm.aemeasurable

/-- The product `p_s^D(x, z) p_t^D(z, y)` is integrable in `z`, for `s, t > 0`. -/
lemma integrable_killedDensity_mul (hQ : IsBrownianFamily Q) (hD : IsOpen D) {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) : Integrable fun z ↦ killedDensity Q D s x z * killedDensity Q D t z y := by
  have hm := measurable_killedDensity_left hQ hD t y
  refine ((integrable_killedDensity_right hQ hD hs x).mul_const ((2 * Real.pi * t) ^ (-(d : ℝ) / 2))).mono'
    ((measurable_killedDensity_right hQ hD s x).mul hm).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  have h1 := killedDensity_nonneg hQ hD hs x z
  rw [Real.norm_of_nonneg (mul_nonneg h1 (killedDensity_nonneg hQ hD ht z y))]
  exact mul_le_mul_of_nonneg_left (killedDensity_le_rpow Q D t z y) h1

/-- [kallenberg2021], before Theorem 34.7: the Chapman-Kolmogorov equation for the killed density,
at all points `x` and `y`: `p_{s+t}^D(x, y) = ∫ p_s^D(x, z) p_t^D(z, y) dz` for `s, t > 0`. -/
theorem killedDensity_add (hQ : IsBrownianFamily Q) (hD : IsOpen D) {s t : ℝ≥0} (hs : 0 < s) (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin d)) :
    killedDensity Q D (s + t) x y = ∫ z, killedDensity Q D s x z * killedDensity Q D t z y := by
  by_cases hx : x ∈ D
  swap
  · simp only [killedDensity_of_notMem_left hx, zero_mul, integral_zero]
  by_cases hy : y ∈ D
  swap
  · simp only [killedDensity_of_notMem_right _ hy, mul_zero, integral_zero]
  have hi := integrable_killedDensity_mul hQ hD hs ht x
  have hk := integrable_killedDensity_right hQ hD hs x
  have hnn (y z : EuclideanSpace ℝ (Fin d)) : 0 ≤ killedDensity Q D s x z * killedDensity Q D t z y :=
    mul_nonneg (killedDensity_nonneg hQ hD hs x z) (killedDensity_nonneg hQ hD ht z y)
  have hae : killedDensity Q D (s + t) x =ᵐ[volume.restrict D] fun y ↦ ∫ z, killedDensity Q D s x z * killedDensity Q D t z y := by
    refine ae_restrict_of_ae ?_
    filter_upwards [ae_ofReal_killedDensity_add hQ hD hs ht hx] with y hy
    rw [← ENNReal.ofReal_eq_ofReal_iff (killedDensity_nonneg hQ hD (add_pos hs ht) x y) (integral_nonneg (hnn y)), hy,
      ofReal_integral_eq_lintegral_ofReal (hi y) (ae_of_all _ (hnn y))]
    exact lintegral_congr fun z ↦ (ENNReal.ofReal_mul (killedDensity_nonneg hQ hD hs x z)).symm
  refine Measure.eqOn_open_of_ae_eq hae hD (continuousOn_killedDensity_right hQ hD (add_pos hs ht) x)
    (continuousOn_of_lipschitz hD fun ε hε ↦ ?_) hy
  obtain ⟨C, -, hC⟩ := exists_forall_abs_killedDensity_sub_le hQ hD ht hε
  refine ⟨(∫ z, killedDensity Q D s x z) * C, fun y y' hy hy' ↦ ?_⟩
  rw [← integral_sub (hi y) (hi y'), ← Real.norm_eq_abs, mul_assoc, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hk.mul_const _) (ae_of_all _ fun z ↦ ?_)
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (killedDensity_nonneg hQ hD hs x z), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC z y y' hy hy') (killedDensity_nonneg hQ hD hs x z)

end Killed

end Kallenberg.Internal.PotentialTheory
