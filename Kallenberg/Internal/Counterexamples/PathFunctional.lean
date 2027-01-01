/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Counterexamples.DefinitionsConditional
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Kallenberg.BrownianCalculus.DefinitionChecks
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.BrownianCalculus.DensityChecks
public import Kallenberg.BrownianCalculus.Invariance
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.Feller.Dynkin
public import Kallenberg.Feller.Operators
public import Kallenberg.Feller.Regularization
public import Kallenberg.FunctionalConvergence.PathFunctionals
public import Kallenberg.FunctionalConvergence.PathSpaceChecks
public import Kallenberg.LargeDeviations.Definitions
public import Kallenberg.Internal.LocalTime.ProcessCompositionIntegrands
public import Kallenberg.Internal.LocalTime.ItoTanakaApproximation
public import Kallenberg.MalliavinCalculus.MalliavinOperators
public import Kallenberg.OneDimensionalDiffusions.BoundaryTests
public import Kallenberg.OneDimensionalDiffusions.ClockLaws
public import Kallenberg.OneDimensionalDiffusions.Definitions
public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.StochasticCalculus.SemimartingaleIntegral

/-! # Proofs of the counterexamples on bridges, densities, path functionals and diffusions

The statements are in `Kallenberg.Counterexamples.PathFunctionals`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Kallenberg
open scoped ENNReal NNReal Topology ZeroAtInfty

/-- The unit interval `[0, 1]`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Counterexamples.PathFunctional

/-! ### 21.31: densities of smooth functionals -/

/-- No density of the cube of a standard normal variable is essentially bounded near `0`. -/
theorem not_ae_le_of_map_cube_eq_withDensity {g : ℝ → ℝ≥0∞} (hg : (gaussianReal 0 1).map (fun x : ℝ ↦ x ^ 3) = volume.withDensity g)
    {ε : ℝ} (hε : 0 < ε) (C : ℝ≥0) : ¬ ∀ᵐ x ∂(volume : Measure ℝ), |x| < ε → g x ≤ C := by
  intro hC
  let c : ℝ := gaussianPDFReal 0 1 0 / 2
  have hpdf0 : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  have hc0 : 0 < c := half_pos hpdf0
  have hcont : Continuous (gaussianPDFReal 0 1) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), c < gaussianPDFReal 0 1 r := hcont.continuousAt.eventually_const_lt (half_lt_self hpdf0)
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), (C : ℝ) * r ^ 2 < c := by
    have h : ContinuousAt (fun r : ℝ ↦ (C : ℝ) * r ^ 2) 0 := by fun_prop
    exact h.eventually_lt_const (by simpa using hc0)
  have h3 : ∀ᶠ r in 𝓝 (0 : ℝ), r ^ 3 < ε := by
    have h : ContinuousAt (fun r : ℝ ↦ r ^ 3) 0 := by fun_prop
    exact h.eventually_lt_const (by simpa using hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and h3))
  let r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  have hrδ : dist r 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr]
    exact half_lt_self hδ
  have hnear (x : ℝ) (hx : x ∈ Set.Icc (-r) r) : c < gaussianPDFReal 0 1 x := by
    refine (hball ?_).1
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.mpr hx).trans_lt (half_lt_self hδ)
  have hCr : (C : ℝ) * r ^ 2 < c := (hball hrδ).2.1
  have hrε : r ^ 3 < ε := (hball hrδ).2.2
  have hlower : ENNReal.ofReal c * ENNReal.ofReal (r - -r) ≤ gaussianReal 0 1 (Set.Icc (-r) r) := by
    rw [gaussianReal_apply 0 one_ne_zero, ← Real.volume_Icc, ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Icc fun x hx ↦ ENNReal.ofReal_le_ofReal (hnear x hx).le
  have hsub : Set.Icc (-r) r ⊆ (fun x : ℝ ↦ x ^ 3) ⁻¹' Set.Icc (-r ^ 3) (r ^ 3) := by
    intro x hx
    have hmono : StrictMono fun x : ℝ ↦ x ^ 3 := Odd.strictMono_pow (by decide)
    refine ⟨?_, hmono.monotone hx.2⟩
    have h : (-r) ^ 3 ≤ x ^ 3 := hmono.monotone hx.1
    exact (show -r ^ 3 = (-r) ^ 3 by ring).le.trans h
  have hupper : (gaussianReal 0 1).map (fun x : ℝ ↦ x ^ 3) (Set.Icc (-r ^ 3) (r ^ 3)) ≤
      ENNReal.ofReal C * ENNReal.ofReal (r ^ 3 - -r ^ 3) := by
    rw [hg, withDensity_apply _ measurableSet_Icc, ← Real.volume_Icc, ← setLIntegral_const, ENNReal.ofReal_coe_nnreal]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae hC, ae_restrict_mem measurableSet_Icc] with x hx hxr
    exact hx ((abs_le.mpr hxr).trans_lt hrε)
  rw [Measure.map_apply (by fun_prop) measurableSet_Icc] at hupper
  have hmass := hlower.trans ((measure_mono hsub).trans hupper)
  rw [← ENNReal.ofReal_mul hc0.le, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (by have := pow_pos hr 3; linarith))] at hmass
  have hlt := mul_lt_mul_of_pos_right hCr hr
  nlinarith

theorem exists_hasDivergence_gradient_not_exists_density_bounded_near_zero :
    let ζ : ℝ → ℝ → ℝ := fun h x ↦ h * x
    let ξ : ℝ → ℝ := fun x ↦ x ^ 3
    let U : ℝ → ℝ := fun x ↦ 3 * x ^ 2
    let P : Measure ℝ := gaussianReal 0 1
    ∃ γ : ℝ → ℝ,
      IsIsonormal ζ P ∧ (∀ h, Measurable (ζ h)) ∧ Measurable ξ ∧
      HasMalliavinDerivative ζ P 2 ξ U ∧ HasDivergence ζ P U γ ∧
      (∀ᵐ x ∂P, 0 < ‖U x‖) ∧
      (∀ g : ℝ → ℝ≥0∞, P.map ξ = volume.withDensity g → ∀ ε : ℝ, 0 < ε → ∀ C : ℝ≥0, ¬ ∀ᵐ x ∂(volume : Measure ℝ), |x| < ε → g x ≤ C) ∧
      ¬ ∃ g : ℝ → ℝ, ContinuousAt g 0 ∧ P.map ξ = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  intro ζ ξ U P
  obtain ⟨γ, h1, h2, h3, h4, h5, h6, -, -⟩ :=
    Kallenberg.Internal.MalliavinCalculus.exists_hasDivergence_gradient_not_exists_bounded_continuous_density
  refine ⟨γ, h1, h2, h3, h4, h5, h6, fun g hg ε hε C ↦ not_ae_le_of_map_cube_eq_withDensity hg hε C, ?_⟩
  rintro ⟨g, hg0, hg⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hg0.eventually_lt_const (lt_add_one (g 0)))
  refine not_ae_le_of_map_cube_eq_withDensity hg hε (Real.toNNReal (g 0 + 1)) (ae_of_all _ fun x hx ↦ ?_)
  exact ENNReal.ofReal_le_ofReal (hball (by simpa [Real.dist_eq] using hx)).le

/-! ### 22.12: the last time with the opposite sign -/

/-- The path `(t - 1/2) ∨ 0 + ε t` on `[0, 1]`. -/
noncomputable def kinkPath (ε : ℝ) : CadlagMap I ℝ :=
  ContinuousMap.toCadlagMap ⟨fun t : I ↦ max ((t : ℝ) - 1 / 2) 0 + ε * t, by fun_prop⟩

theorem kinkPath_apply (ε : ℝ) (t : I) : kinkPath ε t = max ((t : ℝ) - 1 / 2) 0 + ε * t := rfl

theorem exists_forall_strict_localExtr_ne_zero_not_continuousAt_sSup :
    ∃ x : CadlagMap I ℝ, (∀ t : I, x t = max ((t : ℝ) - 1 / 2) 0) ∧ Continuous x ∧
      (∀ t : I, 0 < t → ((∀ᶠ s in 𝓝[≠] t, x s < x t) ∨ ∀ᶠ s in 𝓝[≠] t, x t < x s) → x t ≠ 0) ∧
      (∀ t : I, 0 < t → ((∀ᶠ s in 𝓝[≠] t, Function.leftLim x s < Function.leftLim x t) ∨
        ∀ᶠ s in 𝓝[≠] t, Function.leftLim x t < Function.leftLim x s) → Function.leftLim x t ≠ 0) ∧
      ¬ @ContinuousAt _ _ (CadlagMap.locallyUniformTopology I ℝ) _
        (fun y : CadlagMap I ℝ ↦ sSup ((↑) '' {t : I | y t * y 1 ≤ 0} : Set ℝ)) x := by
  have hx (t : I) : kinkPath 0 t = max ((t : ℝ) - 1 / 2) 0 := by simp [kinkPath_apply]
  have hc : Continuous (kinkPath 0) := by
    have : (kinkPath 0 : I → ℝ) = fun t : I ↦ max ((t : ℝ) - 1 / 2) 0 := funext hx
    rw [this]
    fun_prop
  have hleft : Function.leftLim (kinkPath 0) = kinkPath 0 := funext fun t ↦ hc.continuousWithinAt.leftLim_eq
  have hext (t : I) (ht : 0 < t) (h : (∀ᶠ s in 𝓝[≠] t, kinkPath 0 s < kinkPath 0 t) ∨ ∀ᶠ s in 𝓝[≠] t, kinkPath 0 t < kinkPath 0 s) :
      kinkPath 0 t ≠ 0 := by
    intro h0
    have hne : (𝓝[<] t).NeBot := by
      have : (Set.Iio t).Nonempty := ⟨0, ht⟩
      exact nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    have hle : 𝓝[<] t ≤ 𝓝[≠] t := nhdsWithin_mono _ fun s hs ↦ ne_of_lt hs
    have hzero (s : I) (hs : s < t) : kinkPath 0 s = 0 := by
      have hs' : (s : ℝ) < t := hs
      rw [hx] at h0 ⊢
      have := le_max_left ((t : ℝ) - 1 / 2) 0
      exact max_eq_right (by linarith)
    rcases h with h | h
    · obtain ⟨s, hs, hst⟩ := ((h.filter_mono hle).and self_mem_nhdsWithin).exists
      rw [hzero s hst, h0] at hs
      exact lt_irrefl _ hs
    · obtain ⟨s, hs, hst⟩ := ((h.filter_mono hle).and self_mem_nhdsWithin).exists
      rw [hzero s hst, h0] at hs
      exact lt_irrefl _ hs
  refine ⟨kinkPath 0, hx, hc, hext, by rw [hleft]; exact hext, fun hcont ↦ ?_⟩
  rw [continuousAt_locallyUniformTopology_iff] at hcont
  obtain ⟨δ, hδ, h⟩ := hcont (1 / 2) (by norm_num)
  have h1 : 1 / 2 ≤ sSup ((↑) '' {t : I | kinkPath 0 t * kinkPath 0 1 ≤ 0} : Set ℝ) := by
    refine le_csSup ⟨1, ?_⟩ ⟨⟨1 / 2, by norm_num, by norm_num⟩, ?_, rfl⟩
    · rintro - ⟨t, -, rfl⟩
      exact t.2.2
    · simp [hx]
  have h2 : sSup ((↑) '' {t : I | kinkPath (δ / 2) t * kinkPath (δ / 2) 1 ≤ 0} : Set ℝ) ≤ 0 := by
    refine Real.sSup_le ?_ le_rfl
    rintro - ⟨t, ht, rfl⟩
    by_contra! hpos
    have hp (s : I) (hs : 0 < (s : ℝ)) : 0 < kinkPath (δ / 2) s := by
      rw [kinkPath_apply]
      have := le_max_right ((s : ℝ) - 1 / 2) 0
      positivity
    exact absurd ht (not_le.2 (mul_pos (hp t hpos) (hp 1 (by simp))))
  have h3 := h (kinkPath (δ / 2)) fun t ↦ by
    have ht0 := t.2.1
    have ht1 := t.2.2
    rw [Real.dist_eq, kinkPath_apply, hx, add_sub_cancel_left, abs_of_nonneg (by positivity)]
    nlinarith
  rw [abs_lt] at h3
  linarith [h3.1]

/-! ### 24.14: the rate of perturbed dynamical systems -/

section PerturbedSystems

local notation "E2" => EuclideanSpace ℝ (Fin 2)

theorem continuous_vec2 {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ (!₂[f x, g x] : E2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact hf
  · exact hg

theorem enorm_sq_vec2 (v : E2) : ‖v‖ₑ ^ 2 = ENNReal.ofReal (v 0 ^ 2 + v 1 ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg v), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem setIntegral_indicator_Ioc (a b t : ℝ≥0) (v : E2) :
    ∫ s in Set.Ioc 0 t, (Set.Ioc a b).indicator (fun _ ↦ v) s ∂lebesgueNNReal = ((min t b - a : ℝ≥0) : ℝ) • v := by
  rw [setIntegral_indicator measurableSet_Ioc, Set.Ioc_inter_Ioc, setIntegral_const, measureReal_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc,
    max_eq_right zero_le, ← ENNReal.coe_sub, ENNReal.coe_toReal]

/-- The density of the path that goes along the first axis until the time `n`, then along the second
axis until the time `n + 1`. -/
noncomputable def turnDensity (n : ℕ) (s : ℝ≥0) : E2 :=
  (Set.Ioc 0 (n : ℝ≥0)).indicator (fun _ ↦ !₂[1, 0]) s + (Set.Ioc (n : ℝ≥0) (n + 1)).indicator (fun _ ↦ !₂[0, 1]) s

theorem turnDensity_of_le {n : ℕ} {s : ℝ≥0} (h0 : 0 < s) (h : s ≤ n) : turnDensity n s = !₂[1, 0] := by
  rw [turnDensity, Set.indicator_of_mem (show s ∈ Set.Ioc 0 (n : ℝ≥0) from ⟨h0, h⟩), Set.indicator_of_notMem fun h' ↦ absurd h'.1 (not_lt.2 h), add_zero]

theorem turnDensity_of_mem {n : ℕ} {s : ℝ≥0} (h : s ∈ Set.Ioc (n : ℝ≥0) (n + 1)) : turnDensity n s = !₂[0, 1] := by
  rw [turnDensity, Set.indicator_of_mem h, Set.indicator_of_notMem fun h' ↦ absurd h'.2 (not_le.2 h.1), zero_add]

theorem turnDensity_of_lt {n : ℕ} {s : ℝ≥0} (h : (n : ℝ≥0) + 1 < s) : turnDensity n s = 0 := by
  have h1 : (n : ℝ≥0) < s := lt_of_le_of_lt (by simp) h
  rw [turnDensity, Set.indicator_of_notMem fun h' ↦ absurd h'.2 (not_le.2 h1), Set.indicator_of_notMem fun h' ↦ absurd h'.2 (not_le.2 h),
    zero_add]

/-- The path that goes along the first axis until the time `n`, then along the second axis until the
time `n + 1`. -/
noncomputable def turnPath (n : ℕ) : C(ℝ≥0, E2) :=
  ⟨fun t ↦ !₂[min (t : ℝ) n, min 1 (max 0 ((t : ℝ) - n))], continuous_vec2 (by fun_prop) (by fun_prop)⟩

/-- The path that goes along the first axis. -/
noncomputable def axisPath : C(ℝ≥0, E2) := ⟨fun t ↦ !₂[(t : ℝ), 0], continuous_vec2 (by fun_prop) (by fun_prop)⟩

theorem lintegral_turnDensity_lt_top (n : ℕ) : ∫⁻ s, ‖turnDensity n s‖ₑ ^ 2 ∂lebesgueNNReal < ∞ := by
  have h (s : ℝ≥0) : ‖turnDensity n s‖ₑ ^ 2 ≤ (Set.Ioc 0 ((n : ℝ≥0) + 1)).indicator 1 s := by
    rcases eq_or_lt_of_le (zero_le (a := s)) with rfl | h0
    · simp [turnDensity]
    rcases le_or_gt s n with h1 | h1
    · rw [turnDensity_of_le h0 h1, enorm_sq_vec2, Set.indicator_of_mem (show s ∈ Set.Ioc 0 ((n : ℝ≥0) + 1) from ⟨h0, h1.trans (by simp)⟩)]
      simp
    rcases le_or_gt s (n + 1) with h2 | h2
    · rw [turnDensity_of_mem ⟨h1, h2⟩, enorm_sq_vec2, Set.indicator_of_mem (show s ∈ Set.Ioc 0 ((n : ℝ≥0) + 1) from ⟨h0, h2⟩)]
      simp
    · simp [turnDensity_of_lt h2]
  refine (lintegral_mono h).trans_lt ?_
  rw [lintegral_indicator_one measurableSet_Ioc, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  exact tsub_le_self.trans_lt ENNReal.coe_lt_top

theorem isCameronMartinDensity_turnDensity (n : ℕ) : IsCameronMartinDensity (turnDensity n) (turnPath n) where
  measurable := (measurable_const.indicator measurableSet_Ioc).add (measurable_const.indicator measurableSet_Ioc)
  lintegral_lt_top _ := (setLIntegral_le_lintegral _ _).trans_lt (lintegral_turnDensity_lt_top n)
  eq_integral t := by
    have hfin : IsFiniteMeasure (lebesgueNNReal.restrict (Set.Ioc 0 t)) :=
      isFiniteMeasure_restrict.2 (by rw [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]; exact (tsub_le_self.trans_lt ENNReal.coe_lt_top).ne)
    have hint (a b : ℝ≥0) (v : E2) : Integrable ((Set.Ioc a b).indicator fun _ ↦ v) (lebesgueNNReal.restrict (Set.Ioc 0 t)) :=
      (integrable_const v).indicator measurableSet_Ioc
    have h := integral_add (hint 0 n !₂[1, 0]) (hint n (n + 1) !₂[0, 1])
    rw [setIntegral_indicator_Ioc, setIntegral_indicator_Ioc] at h
    refine Eq.trans ?_ h.symm
    change !₂[min (t : ℝ) n, min 1 (max 0 ((t : ℝ) - n))] = _
    ext i
    fin_cases i
    · simp
    · have h1 : ((min t ((n : ℝ≥0) + 1) - n : ℝ≥0) : ℝ) = min 1 (max 0 ((t : ℝ) - n)) := by
        rw [NNReal.coe_sub_def]
        push_cast
        simp only [min_def, max_def]
        split_ifs <;> linarith
      simp [h1]

theorem isCameronMartinDensity_axisPath : IsCameronMartinDensity (fun _ ↦ (!₂[1, 0] : E2)) axisPath where
  measurable := measurable_const
  lintegral_lt_top t := by
    rw [setLIntegral_const, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    exact ENNReal.mul_lt_top (by simp) (tsub_le_self.trans_lt ENNReal.coe_lt_top)
  eq_integral t := by
    rw [setIntegral_const, measureReal_def, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    change !₂[(t : ℝ), 0] = _
    ext i
    fin_cases i <;> simp

theorem tendsto_turnPath : Tendsto turnPath atTop (𝓝 axisPath) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  obtain ⟨M, hM⟩ := hK.bddAbove
  obtain ⟨N, hN⟩ := exists_nat_ge M
  intro u hu
  filter_upwards [eventually_ge_atTop N] with n hn t ht
  have h1 : (t : ℝ) ≤ n := by
    have : t ≤ (n : ℝ≥0) := (hM ht).trans (hN.trans (by exact_mod_cast hn))
    exact_mod_cast this
  have h2 : turnPath n t = axisPath t := by
    change !₂[min (t : ℝ) n, min 1 (max 0 ((t : ℝ) - n))] = !₂[(t : ℝ), 0]
    rw [min_eq_left h1, max_eq_left (by linarith), min_eq_right zero_le_one]
  rw [h2]
  exact refl_mem_uniformity hu

/-- The drift `(1 ∧ (1 - z₂)⁺, 0)` in the plane. -/
noncomputable def slowDrift (z : E2) : E2 := !₂[min 1 (max 0 (1 - z 1)), 0]

theorem lintegral_turnDensity_sub_slowDrift_le (n : ℕ) :
    ∫⁻ s, ‖turnDensity n s - slowDrift (turnPath n s)‖ₑ ^ 2 ∂lebesgueNNReal ≤ 2 := by
  have h : ∀ᵐ s ∂lebesgueNNReal, ‖turnDensity n s - slowDrift (turnPath n s)‖ₑ ^ 2 ≤ (Set.Ioc (n : ℝ≥0) (n + 1)).indicator (fun _ ↦ 2) s := by
    filter_upwards [compl_mem_ae_iff.2 (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)] with s hs
    have h0 : 0 < s := pos_iff_ne_zero.2 hs
    have hb : slowDrift (turnPath n s) = !₂[min 1 (max 0 (1 - min 1 (max 0 ((s : ℝ) - n)))), 0] := rfl
    rcases le_or_gt s n with h1 | h1
    · have h1' : (s : ℝ) ≤ n := by exact_mod_cast h1
      rw [turnDensity_of_le h0 h1, hb, max_eq_left (by linarith : (s : ℝ) - n ≤ 0)]
      simp
    have h1' : (n : ℝ) < s := by exact_mod_cast h1
    rcases le_or_gt s (n + 1) with h2 | h2
    · have h2' : (s : ℝ) ≤ n + 1 := by exact_mod_cast h2
      have h3 : slowDrift (turnPath n s) = !₂[1 - ((s : ℝ) - n), 0] := by
        rw [hb, max_eq_right (by linarith : 0 ≤ (s : ℝ) - n), min_eq_right (by linarith : (s : ℝ) - n ≤ 1),
          max_eq_right (by linarith : 0 ≤ 1 - ((s : ℝ) - n)), min_eq_right (by linarith : 1 - ((s : ℝ) - n) ≤ 1)]
      have hmem : s ∈ Set.Ioc (n : ℝ≥0) (n + 1) := ⟨h1, h2⟩
      rw [turnDensity_of_mem hmem, h3, enorm_sq_vec2, Set.indicator_of_mem hmem]
      refine (ENNReal.ofReal_le_ofReal (q := 2) ?_).trans (by simp)
      simp
      nlinarith
    · have h2' : (n : ℝ) + 1 < s := by exact_mod_cast h2
      have h3 : slowDrift (turnPath n s) = 0 := by
        rw [hb, max_eq_right (by linarith : 0 ≤ (s : ℝ) - n), min_eq_left (by linarith : 1 ≤ (s : ℝ) - n)]
        ext i
        fin_cases i <;> simp
      simp [turnDensity_of_lt h2, h3]
  refine (lintegral_mono_ae h).trans ?_
  rw [lintegral_indicator_const measurableSet_Ioc, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  simp

theorem exists_lipschitzWith_not_isGoodRateFunction_with_deriv_mem_l2 :
    ∃ (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (J : C(ℝ≥0, EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞)
      (x : ℕ → C(ℝ≥0, EuclideanSpace ℝ (Fin 2))) (y : C(ℝ≥0, EuclideanSpace ℝ (Fin 2))),
      (∀ z, b z = !₂[min 1 (max 0 (1 - z 1)), 0]) ∧ (∀ z, ‖b z‖ ≤ 1) ∧ LipschitzWith 1 b ∧
      (∀ z : C(ℝ≥0, EuclideanSpace ℝ (Fin 2)), J z =
        ⨅ (f : ℝ≥0 → EuclideanSpace ℝ (Fin 2)) (_ : IsCameronMartinDensity f z) (_ : ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal < ∞),
          (∫⁻ s, ‖f s - b (z s)‖ₑ ^ 2 ∂lebesgueNNReal) / 2) ∧
      (∀ (n : ℕ) (t : ℝ≥0), x n t = !₂[min (t : ℝ) n, min 1 (max 0 ((t : ℝ) - n))]) ∧ (∀ t : ℝ≥0, y t = !₂[(t : ℝ), 0]) ∧
      Tendsto x atTop (𝓝 y) ∧ (∀ n, J (x n) ≤ 1) ∧ J y = ∞ ∧ ¬ LowerSemicontinuous J ∧ ¬ IsGoodRateFunction J := by
  let J : C(ℝ≥0, E2) → ℝ≥0∞ := fun z ↦
    ⨅ (f : ℝ≥0 → E2) (_ : IsCameronMartinDensity f z) (_ : ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal < ∞),
      (∫⁻ s, ‖f s - slowDrift (z s)‖ₑ ^ 2 ∂lebesgueNNReal) / 2
  have hx (n : ℕ) : J (turnPath n) ≤ 1 := by
    refine iInf_le_of_le (turnDensity n) (iInf_le_of_le (isCameronMartinDensity_turnDensity n)
      (iInf_le_of_le (lintegral_turnDensity_lt_top n) ?_))
    exact (ENNReal.div_le_div_right (lintegral_turnDensity_sub_slowDrift_le n) 2).trans (ENNReal.div_self (by simp) (by simp)).le
  have hy : J axisPath = ∞ := by
    simp only [J, iInf_eq_top]
    intro f hf hfin
    have h1 : (fun _ ↦ (!₂[1, 0] : E2)) =ᵐ[lebesgueNNReal] f :=
      (Kallenberg.continuous_and_ae_eq_of_isCameronMartinDensity isCameronMartinDensity_axisPath).2.2.2 f hf
    have h2 : ∫⁻ s, ‖f s‖ₑ ^ 2 ∂lebesgueNNReal = lebesgueNNReal Set.univ := by
      rw [← lintegral_one]
      refine lintegral_congr_ae ?_
      filter_upwards [h1] with s hs
      rw [← hs, enorm_sq_vec2]
      simp
    have h3 : lebesgueNNReal Set.univ = ∞ := by
      refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
      have h4 : lebesgueNNReal (Set.Ioc 0 r) = r := by simp [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
      exact h4.ge.trans (measure_mono (Set.subset_univ _))
    exact absurd hfin (by simp [h2, h3])
  refine ⟨slowDrift, J, turnPath, axisPath, fun _ ↦ rfl, fun z ↦ ?_, LipschitzWith.of_dist_le_mul fun z w ↦ ?_, fun _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ ↦ rfl, tendsto_turnPath, hx, hy, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 : 0 ≤ min 1 (max 0 (1 - z 1)) := le_min zero_le_one (le_max_left _ _)
    have h1 : min 1 (max 0 (1 - z 1)) ≤ 1 := min_le_left _ _
    refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [slowDrift, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  · rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    have h1 : |min 1 (max 0 (1 - z 1)) - min 1 (max 0 (1 - w 1))| ≤ |z 1 - w 1| := by
      have h2 := le_abs_self (z 1 - w 1)
      have h3 := neg_abs_le (z 1 - w 1)
      rw [abs_le]
      constructor <;> simp only [min_def, max_def] <;> split_ifs <;> linarith
    have h2 := sq_le_sq.2 h1
    simp only [slowDrift, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (z 0 - w 0)]
  · have h1 := h axisPath 1 (show 1 < J axisPath from hy ▸ ENNReal.one_lt_top)
    obtain ⟨n, hn⟩ := (tendsto_turnPath.eventually h1).exists
    exact absurd (hx n) (not_le.2 hn)
  · have h1 : axisPath ∈ {z | J z ≤ (1 : ℝ≥0)} := (h 1).isClosed.mem_of_tendsto tendsto_turnPath (Eventually.of_forall hx)
    have h2 : J axisPath ≤ 1 := h1
    rw [hy] at h2
    exact absurd h2 (by simp)

end PerturbedSystems

/-! ### 33.9: time-changed Brownian motions that are not regular -/

section Speed

/-- The masses `2^k` at the points `2^{-k}`. -/
noncomputable def dyadicAtoms : Measure ℝ := Measure.sum fun k : ℕ ↦ (2 : ℝ≥0∞) ^ k • Measure.dirac (((2 : ℝ) ^ k)⁻¹)

/-- Lebesgue measure on `[0, ∞)`, with the masses `2^k` at the points `2^{-k}` and the mass `∞` at
`0`. -/
noncomputable def atomicSpeed : Measure ℝ := volume.restrict (Set.Ici 0) + dyadicAtoms + (∞ : ℝ≥0∞) • Measure.dirac 0

theorem lintegral_dyadicAtoms (g : ℝ → ℝ≥0∞) : ∫⁻ y, g y ∂dyadicAtoms = ∑' k : ℕ, 2 ^ k * g ((2 : ℝ) ^ k)⁻¹ := by
  rw [dyadicAtoms, lintegral_sum_measure]
  exact tsum_congr fun k ↦ by rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

theorem dyadicAtoms_apply {s : Set ℝ} (hs : MeasurableSet s) : dyadicAtoms s = ∑' k : ℕ, 2 ^ k * s.indicator 1 ((2 : ℝ) ^ k)⁻¹ := by
  rw [← lintegral_indicator_one hs, lintegral_dyadicAtoms]

theorem atomicSpeed_singleton_zero : atomicSpeed {0} = ∞ := by
  simp [atomicSpeed]

theorem atomicSpeed_Iio : atomicSpeed (Set.Iio 0) = 0 := by
  have h (k : ℕ) : ((2 : ℝ) ^ k)⁻¹ ∉ Set.Iio (0 : ℝ) := not_lt.2 (by positivity)
  have h1 : dyadicAtoms (Set.Iio 0) = 0 := by
    rw [dyadicAtoms_apply measurableSet_Iio, ENNReal.tsum_eq_zero]
    exact fun k ↦ by rw [Set.indicator_of_notMem (h k), mul_zero]
  have h2 : volume.restrict (Set.Ici (0 : ℝ)) (Set.Iio 0) = 0 := by
    rw [Measure.restrict_apply measurableSet_Iio, Set.Iio_inter_Ici, Set.Ico_self, measure_empty]
  simp [atomicSpeed, h1, h2]

theorem atomicSpeed_Icc {a b : ℝ} (ha : 0 < a) (hab : a < b) : 0 < atomicSpeed (Set.Icc a b) ∧ atomicSpeed (Set.Icc a b) < ∞ := by
  have hsub : Set.Icc a b ∩ Set.Ici 0 = Set.Icc a b := Set.inter_eq_left.2 fun x hx ↦ ha.le.trans hx.1
  have h1 : volume.restrict (Set.Ici (0 : ℝ)) (Set.Icc a b) = ENNReal.ofReal (b - a) := by
    rw [Measure.restrict_apply measurableSet_Icc, hsub, Real.volume_Icc]
  have h0 : (0 : ℝ) ∉ Set.Icc a b := fun h ↦ absurd h.1 (not_le.2 ha)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one ha (by norm_num : (1 / 2 : ℝ) < 1)
  have h2 : dyadicAtoms (Set.Icc a b) < ∞ := by
    rw [dyadicAtoms_apply measurableSet_Icc, tsum_eq_sum (s := Finset.range N)]
    · refine ENNReal.sum_lt_top.2 fun k _ ↦ ENNReal.mul_lt_top (ENNReal.pow_lt_top (by simp)) ?_
      exact (Set.indicator_le_self' (by simp) _).trans_lt (by simp)
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      rw [Set.indicator_of_notMem, mul_zero]
      intro h
      have h3 : ((2 : ℝ) ^ k)⁻¹ ≤ (1 / 2) ^ N := by
        rw [← inv_pow, ← one_div]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      linarith [h.1]
  have h3 : atomicSpeed (Set.Icc a b) = ENNReal.ofReal (b - a) + dyadicAtoms (Set.Icc a b) := by
    simp only [atomicSpeed, Measure.add_apply, h1, Measure.smul_apply, Measure.dirac_apply, Set.indicator_of_notMem h0, smul_zero, add_zero]
  rw [h3]
  exact ⟨(ENNReal.ofReal_pos.2 (by linarith)).trans_le le_self_add, ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, h2⟩⟩

theorem lintegral_Iio_one_atomicSpeed : ∫⁻ y in Set.Iio 1, ENNReal.ofReal (y - (0 : EReal).toReal) ∂atomicSpeed = ∞ := by
  rw [← lintegral_indicator measurableSet_Iio, eq_top_iff]
  have h1 : dyadicAtoms ≤ atomicSpeed := by
    rw [atomicSpeed, add_right_comm]
    exact Measure.le_add_left le_rfl
  refine le_trans ?_ (lintegral_mono' h1 le_rfl)
  rw [lintegral_dyadicAtoms]
  refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective 1) _)
  have h2 (k : ℕ) : (2 : ℝ≥0∞) ^ (k + 1) *
      (Set.Iio (1 : ℝ)).indicator (fun y ↦ ENNReal.ofReal (y - (0 : EReal).toReal)) ((2 : ℝ) ^ (k + 1))⁻¹ = 1 := by
    have h3 : (1 : ℝ) < 2 ^ (k + 1) := one_lt_pow₀ (by norm_num) (by simp)
    have h4 : ((2 : ℝ) ^ (k + 1))⁻¹ ∈ Set.Iio (1 : ℝ) := inv_lt_one_of_one_lt₀ h3
    have h5 : (2 : ℝ≥0∞) ^ (k + 1) = ENNReal.ofReal (2 ^ (k + 1)) := by
      rw [ENNReal.ofReal_pow (by norm_num)]
      simp
    rw [Set.indicator_of_mem h4, EReal.toReal_zero, sub_zero, h5, ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
      ENNReal.ofReal_one]
  rw [tsum_congr h2, ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]

theorem exists_isDiffusion_isSpeedMeasure_not_isRegularDiffusion :
    ∃ (ν : Measure ℝ) (P : Kernel EReal (ContinuousPath EReal)),
      ν = volume.restrict (Set.Ici 0) + Measure.sum (fun k : ℕ ↦ (2 : ℝ≥0∞) ^ k • Measure.dirac (((2 : ℝ) ^ k)⁻¹)) +
        (∞ : ℝ≥0∞) • Measure.dirac 0 ∧
      IsDiffusion (Set.Ici 0) P ∧ IsSpeedMeasure (Set.Ici 0) P ν ∧
      (∀ x : ℝ, 0 < x → P (x : EReal) {ω | firstHitTime (0 : EReal) ω.1 < ⊤} = 0) ∧
      ¬ ∃ Q : Kernel EReal (ContinuousPath EReal), IsRegularDiffusion (Set.Ici 0) Q ∧ IsTimeChangeMeasure (Set.Ici 0) Q ν := by
  have hc : closure (Set.Ioi (0 : ℝ)) = Set.Ici 0 := closure_Ioi 0
  have hc' : closure (Set.Ici (0 : ℝ)) = Set.Ici 0 := closure_Ici 0
  have hi : interior (Set.Ioi (0 : ℝ)) = Set.Ioi 0 := interior_Ioi
  have hi' : interior (Set.Ici (0 : ℝ)) = Set.Ioi 0 := interior_Ici
  have hIcc : ∀ a ∈ Set.Ioi (0 : ℝ), ∀ b ∈ Set.Ioi (0 : ℝ), a < b → 0 < atomicSpeed (Set.Icc a b) ∧ atomicSpeed (Set.Icc a b) < ∞ :=
    fun a ha b _ hab ↦ atomicSpeed_Icc ha hab
  have hone : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := one_pos
  obtain ⟨P, ⟨hP, -, hPν⟩, -⟩ := Kallenberg.existsUnique_isRegularDiffusion_of_measure (ν := atomicSpeed) (Set.ordConnected_Ioi (a := (0 : ℝ)))
    (by rw [hi]; exact ⟨1, hone⟩) (by rw [hc, Set.compl_Ici]; exact atomicSpeed_Iio) (by rw [hi]; exact hIcc)
    (by rw [hi, Set.sdiff_self]; exact fun e he ↦ absurd he (Set.notMem_empty e))
    (by
      rw [hc]
      intro e he U hU
      have he0 : e = 0 := le_antisymm (not_lt.1 he.2) he.1
      subst he0
      refine eq_top_iff.2 (atomicSpeed_singleton_zero.ge.trans (measure_mono ?_))
      exact Set.singleton_subset_iff.2 (mem_of_mem_nhds hU))
  have hglb : IsGLB ((↑) '' Set.Ioi (0 : ℝ) : Set EReal) 0 := by
    constructor
    · rintro - ⟨x, hx, rfl⟩
      exact_mod_cast (le_of_lt hx : (0 : ℝ) ≤ x)
    · intro b hb
      by_contra! h
      obtain ⟨r, hr0, hrb⟩ := EReal.lt_iff_exists_real_btwn.1 h
      exact absurd (hb ⟨r, by exact_mod_cast hr0, rfl⟩) (not_le.2 hrb)
  have hleast : IsGLB ((↑) '' Set.Ici (0 : ℝ) : Set EReal) 0 := by
    refine IsLeast.isGLB ⟨⟨0, Set.self_mem_Ici, rfl⟩, ?_⟩
    rintro - ⟨x, hx, rfl⟩
    exact_mod_cast (hx : (0 : ℝ) ≤ x)
  refine ⟨atomicSpeed, P, rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨Set.ordConnected_Ici, hP.isMarkovKernel, hP.ae_eval_zero, ?_, ?_, hP.hasStrongMarkovAt⟩
    · intro x hx
      rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx) with rfl | hx0
      · filter_upwards [hP.ae_eq_of_notMem ((0 : ℝ) : EReal) (by simp)] with ω hω t
        rw [hω t]
        exact subset_closure ⟨0, Set.self_mem_Ici, rfl⟩
      · filter_upwards [hP.ae_mem_closure x hx0] with ω hω t
        exact closure_mono (Set.image_mono Set.Ioi_subset_Ici_self) (hω t)
    · exact fun x hx ↦ hP.ae_eq_of_notMem x fun h ↦ hx (Set.image_mono Set.Ioi_subset_Ici_self h)
  · refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hc', Set.compl_Ici]
      exact atomicSpeed_Iio
    · rw [hi']
      exact hIcc
    · have h := hPν.map_eq
      rw [hc] at h
      rw [hc']
      exact h
    · rw [hc', hi']
      intro e he _
      have he0 : e = 0 := le_antisymm (not_lt.1 he.2) he.1
      rw [he0]
      exact atomicSpeed_singleton_zero
  · intro x hx
    by_contra h
    have h1 := (Kallenberg.isAccessiblePoint_left_iff hP hPν hglb (u := 1) (by rw [hi]; exact hone)).1.1 ⟨x, by rw [hi]; exact hx, h⟩
    exact h1.2.ne lintegral_Iio_one_atomicSpeed
  · rintro ⟨Q, hQ, hQν⟩
    have h0 := hQ.measure_firstHitTime_ne_zero 1 (by rw [hi']; exact hone) 0 Set.self_mem_Ici
    have h1 := (Kallenberg.isAccessiblePoint_left_iff hQ hQν hleast (u := 1) (by rw [hi']; exact hone)).1.1 ⟨1, by rw [hi']; exact hone, h0⟩
    exact h1.2.ne lintegral_Iio_one_atomicSpeed

end Speed

/-! ### 34.1: the Cauchy problem and differentiability in space -/

section Cauchy

theorem _root_.LinearPMap.apply_eq_of_eq {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {A B : E →ₗ.[ℝ] F} (h : A = B)
    {x : E} (hx : x ∈ A.domain) (hx' : x ∈ B.domain) : A ⟨x, hx⟩ = B ⟨x, hx'⟩ := by
  subst h
  rfl

/-- The function `(1 - ‖x‖)⁺` on `ℝ^d`. -/
noncomputable def cornerFun (d : ℕ) : C₀(EuclideanSpace ℝ (Fin d), ℝ) where
  toFun x := max 0 (1 - ‖x‖)
  continuous_toFun := by fun_prop
  zero_at_infty' := by
    refine HasCompactSupport.is_zero_at_infty (HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) fun x hx ↦ ?_)
    rw [mem_closedBall_zero_iff, not_le] at hx
    exact max_eq_left (by linarith)

theorem cornerFun_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : cornerFun d x = max 0 (1 - ‖x‖) := rfl

theorem not_differentiableAt_cornerFun (d : ℕ) [NeZero d] : ¬ DifferentiableAt ℝ (cornerFun d) 0 := by
  intro h
  refine not_differentiableAt_norm_zero (EuclideanSpace ℝ (Fin d)) ?_
  refine ((differentiableAt_const (1 : ℝ)).sub h).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) one_pos] with x hx
  rw [mem_ball_zero_iff] at hx
  simp only [Pi.sub_apply, cornerFun_apply]
  rw [max_eq_right (by linarith)]
  ring

theorem terminalTime_eq_top_of_forall_eq {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [T2Space S] {ω : ℝ≥0 → OnePoint S} {x : S}
    (h : ∀ t, ω t = (x : OnePoint S)) : terminalTime ω = ⊤ := by
  have hω : ω = fun _ ↦ (x : OnePoint S) := funext h
  have hl (t : ℝ≥0) : Function.leftLim (fun _ : ℝ≥0 ↦ (x : OnePoint S)) t = x := continuous_const.continuousWithinAt.leftLim_eq
  subst hω
  have h0 : {t : ℝ≥0 | (fun _ : ℝ≥0 ↦ (x : OnePoint S)) t = OnePoint.infty ∨
      Function.leftLim (fun _ : ℝ≥0 ↦ (x : OnePoint S)) t = OnePoint.infty} = ∅ := by
    ext t
    simp [hl]
  rw [terminalTime, h0, Set.image_empty, sInf_empty]

theorem exists_feynmanKacTransition_not_differentiableAt_not_isCauchySolutionOn {d : ℕ} [NeZero d]
    [MeasurableSpace (OnePoint (EuclideanSpace ℝ (Fin d)))] [BorelSpace (OnePoint (EuclideanSpace ℝ (Fin d)))] :
    ∃ (T : ℝ≥0 → C₀(EuclideanSpace ℝ (Fin d), ℝ) →L[ℝ] C₀(EuclideanSpace ℝ (Fin d), ℝ))
      (Q : Kernel (OnePoint (EuclideanSpace ℝ (Fin d))) (FellerPath (EuclideanSpace ℝ (Fin d))))
      (hD : smoothCompactSupport (EuclideanSpace ℝ (Fin d)) ≤ (semigroupGenerator T).domain) (f : (semigroupGenerator T).domain)
      (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ t g, T t g = g) ∧ IsFellerFamily T Q ∧
      (∀ x : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂Q x, ∀ t, ω.1 t = (x : OnePoint (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ (g : smoothCompactSupport (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)),
        semigroupGenerator T ⟨g, hD g.2⟩ x = ellipticOperator (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) g.1 x) ∧
      (∀ x, (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) x = max 0 (1 - ‖x‖)) ∧
      (∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)),
        u t x = feynmanKacTransition Q (fun t (ω : FellerPath (EuclideanSpace ℝ (Fin d))) ↦ ω.1 t) (fun ω ↦ terminalTime ω.1)
          (fun y ↦ y.elim 0 fun _ ↦ 0) t (fun y ↦ y.elim 0 (f : C₀(EuclideanSpace ℝ (Fin d), ℝ))) x) ∧
      (∀ t x, u t x = (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) x) ∧ (∀ t, ¬ DifferentiableAt ℝ (u t) 0) ∧
      ∀ A : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ,
        ¬ IsCauchySolutionOn A (fun _ ↦ 0) (fun x ↦ (f : C₀(EuclideanSpace ℝ (Fin d), ℝ)) x) u (Set.Ici 0) := by
  obtain ⟨hT, -, hgen⟩ := Kallenberg.uniformKilling_spec (S := EuclideanSpace ℝ (Fin d)) 0
  have hid (t : ℝ≥0) (g : C₀(EuclideanSpace ℝ (Fin d), ℝ)) : uniformKilling (EuclideanSpace ℝ (Fin d)) 0 t g = g := by simp [uniformKilling]
  obtain ⟨Q, hQ, -⟩ := Kallenberg.existsUnique_isFellerFamily hT
  have hdom (g : C₀(EuclideanSpace ℝ (Fin d), ℝ)) : g ∈ (semigroupGenerator (uniformKilling (EuclideanSpace ℝ (Fin d)) 0)).domain := by
    rw [hgen]
    exact Submodule.mem_top
  have habs (x : EuclideanSpace ℝ (Fin d)) : ∀ᵐ ω ∂Q x, ∀ t, ω.1 t = (x : OnePoint (EuclideanSpace ℝ (Fin d))) :=
    ((Kallenberg.isAbsorbingState_tfae hQ x).out 1 3).2 fun t g ↦ by rw [hid]
  have hprob (x : EuclideanSpace ℝ (Fin d)) : IsProbabilityMeasure (Q x) :=
    (Kallenberg.isMarkovKernel_of_isFellerFamily hQ).1.isProbabilityMeasure x
  refine ⟨uniformKilling _ 0, Q, fun g _ ↦ hdom g, ⟨cornerFun d, hdom _⟩, fun _ ↦ cornerFun d, hid, hQ, habs, ?_, cornerFun_apply, ?_,
    fun _ _ ↦ rfl, fun _ ↦ not_differentiableAt_cornerFun d, ?_⟩
  · intro g x
    rw [LinearPMap.apply_eq_of_eq hgen (hdom g) Submodule.mem_top]
    simp [ellipticOperator]
  · intro t x
    have h1 : ∀ᵐ ω ∂Q x, ω ∈ {ω : FellerPath (EuclideanSpace ℝ (Fin d)) | (t : WithTop ℝ≥0) < terminalTime ω.1} := by
      filter_upwards [habs x] with ω hω
      rw [terminalTime_eq_top_of_forall_eq hω]
      exact WithTop.coe_lt_top t
    rw [feynmanKacTransition, Measure.restrict_eq_self_of_ae_mem h1]
    have h2 : ∀ᵐ ω ∂Q x, Real.exp (-∫ s in Set.Iic t, (ω.1 s).elim 0 (fun _ ↦ 0) ∂lebesgueNNReal) *
        (ω.1 t).elim 0 (cornerFun d) = cornerFun d x := by
      filter_upwards [habs x] with ω hω
      simp [hω]
    rw [integral_congr_ae h2]
    simp
  · intro A hA
    exact not_differentiableAt_cornerFun d ((hA.contDiffOneTwoOn.contDiff 0 Set.self_mem_Ici).differentiable (by norm_num) 0)

end Cauchy

/-! ### 19.9 and 19.10: bridges with a nonzero start -/

section Bridges

/-- There is a Brownian bridge for a right-continuous and complete filtration, on a space in `Type`.
-/
theorem exists_space_isFiltrationBrownianBridge :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (β : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsFiltrationBrownianBridge 𝓕 P β := by
  let _ : (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit)).IsRightContinuous := ⟨le_top⟩
  obtain ⟨Ω, m, P, 𝓕, π, B, hP, hext, hB, -⟩ :=
    Kallenberg.exists_isStandardExtensionBy_brownian (P := Measure.dirac ()) (𝓕 := (⊤ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Unit))) 1
  have := hext.isRightContinuous
  have hW := Kallenberg.isFiltrationBrownianReal_apply_and_isFiltrationBrownianVec_induced.1 hB 0
  obtain ⟨β, hβ, -⟩ := Kallenberg.exists_isFiltrationBrownianBridge hext.isCompleteFor hW
  exact ⟨Ω, m, P, 𝓕, β, hP, hext.isRightContinuous, hext.isCompleteFor, hβ⟩

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m} {β X : ℝ≥0 → Ω → ℝ} {a : ℝ}

/-- The centered and rescaled future does not change if `a (1 - t)` is added to the process. -/
theorem bridgeFuture_eq_of_shift (hX : ∀ (t : ℝ≥0) ω, X t ω = a * (1 - min (t : ℝ) 1) + β t ω) {t : ℝ≥0} (ht : t < 1) :
    bridgeFuture X t = bridgeFuture β t := by
  funext s ω
  have ht' : (t : ℝ) < 1 := ht
  have h1 : ((t + (1 - t) * unitInterval.toNNReal s : ℝ≥0) : ℝ) = t + (1 - t) * s := by
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub ht.le, NNReal.coe_one, unitInterval.coe_toNNReal]
  have h2 : (t : ℝ) + (1 - t) * s ≤ 1 := by nlinarith [s.2.2]
  simp only [bridgeFuture, hX]
  rw [h1, min_eq_left h2, min_eq_left ht'.le]
  congr 1
  ring

theorem isConditionalBrownianBridge_of_shift (hβ : IsFiltrationBrownianBridge 𝓕 P β)
    (hX : ∀ (t : ℝ≥0) ω, X t ω = a * (1 - min (t : ℝ) 1) + β t ω) : IsConditionalBrownianBridge 𝓕 P X where
  adapted t := by
    rw [show X t = fun ω ↦ a * (1 - min (t : ℝ) 1) + β t ω from funext (hX t)]
    exact (hβ.adapted t).const_add _
  isBrownianBridgeReal t ht := by
    rw [bridgeFuture_eq_of_shift hX ht]
    exact hβ.isBrownianBridgeReal t ht
  indep t ht := by
    rw [bridgeFuture_eq_of_shift hX ht]
    exact hβ.indep t ht
  eq_zero := by
    filter_upwards [hβ.eq_zero] with ω hω t ht
    rw [hX, hω t ht, min_eq_right (by exact_mod_cast ht)]
    ring

variable [IsProbabilityMeasure P] [𝓕.IsRightContinuous]

/-- The canonical decomposition of the shifted bridge: the constant `a` goes to the martingale, and
`-a t` to the drift. -/
theorem isContinuousSemimartingaleDecomposition_of_shift (h𝓕 : 𝓕.IsCompleteFor P) {B A : ℝ≥0 → Ω → ℝ}
    (hβ : IsContinuousSemimartingaleDecomposition 𝓕 P β B A) (hX : ∀ (t : ℝ≥0) ω, X t ω = a * (1 - min (t : ℝ) 1) + β t ω) :
    IsContinuousSemimartingaleDecomposition 𝓕 P X (fun t ω ↦ B t ω - -a) fun t ω ↦ A t ω + -a * min (t : ℝ) 1 where
  adapted t := by
    rw [show X t = fun ω ↦ a * (1 - min (t : ℝ) 1) + β t ω from funext (hX t)]
    exact (hβ.adapted t).const_add _
  isContinuousLocalMartingale := Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.sub h𝓕 hβ.isContinuousLocalMartingale
    (Kallenberg.isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ ↦ -a) measurable_const).1
  adapted_variation t := (hβ.adapted_variation t).add_const _
  continuous_variation := by
    filter_upwards [hβ.continuous_variation] with ω hω
    exact hω.add (by fun_prop)
  zero_variation := by
    filter_upwards [hβ.zero_variation] with ω hω
    simp [hω]
  hasLocallyFiniteVariation := by
    have h : Monotone fun t : ℝ≥0 ↦ min (t : ℝ) 1 := fun s t hst ↦ min_le_min_right 1 (NNReal.coe_le_coe.2 hst)
    exact Kallenberg.Internal.StochasticCalculus.hasLocallyFiniteVariation_add hβ.hasLocallyFiniteVariation
      (.of_forall fun ω ↦ Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_const_mul (h.monotoneOn Set.univ).locallyBoundedVariationOn (-a))
  indistinguishable := by
    filter_upwards [hβ.indistinguishable] with ω hω t
    rw [hX, hω t]
    ring

/-- The integral of the indicator of `(0, s]` is the stopped increment. -/
theorem exists_isSemimartingaleIntegral_indicator_Ioc (h𝓕 : 𝓕.IsCompleteFor P) (hX : IsContinuousSemimartingale 𝓕 P X) (s : ℝ≥0) :
    ∃ J : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X (fun t _ ↦ (Set.Ioc 0 s).indicator 1 t) J ∧ ∀ ω t, s ≤ t → J t ω = X s ω - X 0 ω := by
  let V : StepProcess 𝓕 :=
    { length := 1
      time := fun k _ ↦ if k = 0 then ((0 : ℝ≥0) : WithTop ℝ≥0) else (s : WithTop ℝ≥0)
      coeff := fun _ _ ↦ 1
      isStoppingTime := fun k ↦ by
        by_cases hk : k = 0
        · simpa only [hk, ite_true] using isStoppingTime_const 𝓕 (0 : ℝ≥0)
        · simpa only [hk, ite_false] using isStoppingTime_const 𝓕 s
      mono := fun _ a b hab ↦ by
        by_cases ha : a = 0
        · simp [ha]
        · have hb : b ≠ 0 := fun h ↦ ha (le_antisymm (h ▸ hab) (Fin.zero_le _))
          simp only [ite_eq_right ha, ite_eq_right hb]
          exact le_rfl
      measurable_coeff := fun _ ↦ measurable_const }
  refine ⟨V.integral X, ?_, fun ω t ht ↦ ?_⟩
  · have h := (Kallenberg.isSemimartingaleIntegral_stepProcess h𝓕 hX V).2
    have e : V.toProcess = fun t _ ↦ (Set.Ioc 0 s).indicator 1 t := by
      funext t ω
      simp only [StepProcess.toProcess, V, Fin.sum_univ_one]
      by_cases ht : t ∈ Set.Ioc 0 s
      · rw [Set.indicator_of_mem ht]
        exact Set.indicator_of_mem (s := {_ω' : Ω | ((0 : ℝ≥0) : WithTop ℝ≥0) < t ∧ (t : WithTop ℝ≥0) ≤ s}) (a := ω)
          ⟨WithTop.coe_lt_coe.2 ht.1, WithTop.coe_le_coe.2 ht.2⟩ fun _ ↦ (1 : ℝ)
      · rw [Set.indicator_of_notMem ht]
        exact Set.indicator_of_notMem (s := {_ω' : Ω | ((0 : ℝ≥0) : WithTop ℝ≥0) < t ∧ (t : WithTop ℝ≥0) ≤ s}) (a := ω)
          (fun h ↦ ht ⟨WithTop.coe_lt_coe.1 h.1, WithTop.coe_le_coe.1 h.2⟩) fun _ ↦ (1 : ℝ)
    rwa [e] at h
  · have h1 : stoppedProcess X (fun _ ↦ (s : WithTop ℝ≥0)) t ω = X s ω := by
      rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ (s : WithTop ℝ≥0)) (WithTop.coe_le_coe.2 ht)]
      rfl
    have h0 : stoppedProcess X (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) t ω = X 0 ω := by
      rw [stoppedProcess_eq_of_ge (τ := fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) (WithTop.coe_le_coe.2 zero_le)]
      rfl
    simp only [StepProcess.integral, V, Fin.sum_univ_one, one_mul]
    simpa using congrArg₂ (· - ·) h1 h0

theorem setIntegral_indicator_Ioc_one {s : ℝ≥0} (hs : s ≤ 1) : ∫ r in Set.Ioc 0 1, (Set.Ioc 0 s).indicator (1 : ℝ≥0 → ℝ) r ∂lebesgueNNReal = s := by
  rw [setIntegral_indicator measurableSet_Ioc, Set.Ioc_inter_Ioc, max_self, min_eq_right hs]
  simp [Measure.real, Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]

theorem toNNReal_le_one (t : I) : unitInterval.toNNReal t ≤ 1 := t.2.2

theorem exists_isConditionalBrownianBridge_isSemimartingaleIntegral_not_isBrownianBridgeReal {a : ℝ} (ha : a ≠ 0) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (β X : ℝ≥0 → Ω → ℝ) (V : I → ℝ≥0 → Ω → ℝ) (Y : I → Ω → ℝ),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsFiltrationBrownianBridge 𝓕 P β ∧
      (∀ (t : ℝ≥0) ω, X t ω = a * (1 - min (t : ℝ) 1) + β t ω) ∧ IsConditionalBrownianBridge 𝓕 P X ∧
      (∀ (t : I) (r : ℝ≥0) ω, V t r ω = (Set.Ioc 0 (unitInterval.toNNReal t)).indicator 1 r) ∧ (∀ t, IsStronglyPredictable 𝓕 (V t)) ∧
      (∀ t, ∀ᵐ ω ∂P, ∫⁻ r in Set.Ioc 0 1, ‖V t r ω‖ₑ ^ 2 ∂lebesgueNNReal < ∞) ∧
      (∀ t : I, ∀ᵐ ω ∂P, ∫ r in Set.Ioc 0 1, V t r ω ∂lebesgueNNReal = t) ∧
      (∀ s t : I, ∀ᵐ ω ∂P, ∫ r in Set.Ioc 0 1, V s r ω * V t r ω ∂lebesgueNNReal = min (s : ℝ) t) ∧
      (∀ (t : I) ω, Y t ω = β (unitInterval.toNNReal t) ω - a * t) ∧
      (∀ t, ∃ J : ℝ≥0 → Ω → ℝ, IsSemimartingaleIntegral 𝓕 P X (V t) J ∧ Y t =ᵐ[P] J 1) ∧
      (∀ᵐ ω ∂P, Y 1 ω = -a) ∧ ¬ ∃ Z : I → Ω → ℝ, IsBrownianBridgeReal Z P ∧ ∀ t, Z t =ᵐ[P] Y t := by
  obtain ⟨Ω, m, P, 𝓕, β, hP, hrc, h𝓕, hβ⟩ := exists_space_isFiltrationBrownianBridge
  obtain ⟨B, A, hdec, -⟩ := Kallenberg.exists_isContinuousSemimartingaleDecomposition_of_isFiltrationBrownianBridge h𝓕 hβ
  have hX (t : ℝ≥0) (ω : Ω) : (fun (t : ℝ≥0) ω ↦ a * (1 - min (t : ℝ) 1) + β t ω) t ω = a * (1 - min (t : ℝ) 1) + β t ω := rfl
  have hY1 : ∀ᵐ ω ∂P, β (unitInterval.toNNReal 1) ω - a * ((1 : I) : ℝ) = -a := by
    filter_upwards [hβ.eq_zero] with ω hω
    rw [hω _ (by simp)]
    simp
  refine ⟨Ω, m, P, 𝓕, β, fun t ω ↦ a * (1 - min (t : ℝ) 1) + β t ω, fun t r _ ↦ (Set.Ioc 0 (unitInterval.toNNReal t)).indicator 1 r,
    fun t ω ↦ β (unitInterval.toNNReal t) ω - a * t, hP, hrc, h𝓕, hβ, hX, isConditionalBrownianBridge_of_shift hβ hX, fun _ _ _ ↦ rfl, fun t ↦ ?_,
    fun t ↦ .of_forall fun ω ↦ ?_, fun t ↦ .of_forall fun ω ↦ setIntegral_indicator_Ioc_one (toNNReal_le_one t), fun s t ↦ .of_forall fun ω ↦ ?_,
    fun _ _ ↦ rfl, fun t ↦ ?_, hY1, ?_⟩
  · have h : Function.uncurry (fun (r : ℝ≥0) (_ : Ω) ↦ (Set.Ioc 0 (unitInterval.toNNReal t)).indicator (1 : ℝ≥0 → ℝ) r) =
        (Set.Ioc 0 (unitInterval.toNNReal t) ×ˢ (Set.univ : Set Ω)).indicator fun _ ↦ 1 := by
      ext ⟨r, ω⟩
      simp [Set.indicator]
    rw [IsStronglyPredictable, h]
    exact stronglyMeasurable_const.indicator (measurableSet_predictable_Ioc_prod 0 _ MeasurableSet.univ)
  · refine lt_of_le_of_lt (lintegral_mono (g := fun _ ↦ 1) fun r ↦ ?_) ?_
    · by_cases hr : r ∈ Set.Ioc 0 (unitInterval.toNNReal t)
      · simp [Set.indicator_of_mem hr]
      · simp [Set.indicator_of_notMem hr]
    · simp [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
  · have h (r : ℝ≥0) : (Set.Ioc 0 (unitInterval.toNNReal s)).indicator (1 : ℝ≥0 → ℝ) r * (Set.Ioc 0 (unitInterval.toNNReal t)).indicator 1 r =
        (Set.Ioc 0 (min (unitInterval.toNNReal s) (unitInterval.toNNReal t))).indicator 1 r := by
      rw [← Set.inter_indicator_mul, Set.Ioc_inter_Ioc, max_self]
      simp [Set.indicator]
    simp only [h]
    rw [setIntegral_indicator_Ioc_one ((min_le_left _ _).trans (toNNReal_le_one s)), NNReal.coe_min, unitInterval.coe_toNNReal,
      unitInterval.coe_toNNReal]
  · obtain ⟨J, hJ, hJ1⟩ := exists_isSemimartingaleIntegral_indicator_Ioc h𝓕
      ⟨_, _, isContinuousSemimartingaleDecomposition_of_shift h𝓕 hdec hX⟩ (unitInterval.toNNReal t)
    refine ⟨J, hJ, ?_⟩
    filter_upwards [hβ.zero] with ω hω
    rw [hJ1 ω 1 (toNNReal_le_one t), hω, unitInterval.coe_toNNReal, min_eq_left t.2.2]
    simp
    ring
  · rintro ⟨Z, hZ, hZY⟩
    have h0 := hZ.integral_eval 1
    rw [integral_congr_ae ((hZY 1).trans hY1)] at h0
    simp [ha] at h0

theorem exists_isConditionalBrownianBridge_isSemimartingaleIntegral_not_ae_eq {a : ℝ} (ha : a ≠ 0) :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 m) (β X B A V Y J : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ 𝓕.IsRightContinuous ∧ 𝓕.IsCompleteFor P ∧ IsFiltrationBrownianBridge 𝓕 P β ∧
      (∀ (t : ℝ≥0) ω, X t ω = a * (1 - min (t : ℝ) 1) + β t ω) ∧ IsConditionalBrownianBridge 𝓕 P X ∧
      IsContinuousSemimartingaleDecomposition 𝓕 P X B A ∧ (∀ t ω, V t ω = 1) ∧ IsStronglyPredictable 𝓕 V ∧
      (∀ᵐ ω ∂P, P⁻[fun ω ↦ ∫⁻ s in Set.Ioc 0 1, ‖V s ω‖ₑ ^ 2 ∂lebesgueNNReal | 𝓕 0] ω < ∞) ∧
      AEStronglyMeasurable[𝓕 0] (fun ω ↦ ∫ s in Set.Ioc 0 1, V s ω ∂lebesgueNNReal) P ∧
      IsSemimartingaleIntegral 𝓕 P X V Y ∧ IsSemimartingaleIntegral 𝓕 P B (fun s ω ↦ V s ω - tailAverage (fun r ↦ V r ω) s) J ∧
      (∀ᵐ ω ∂P, Y 1 ω = -a) ∧ (∀ᵐ ω ∂P, J 1 ω = 0) ∧ ¬ Y 1 =ᵐ[P] J 1 := by
  obtain ⟨Ω, m, P, 𝓕, β, hP, hrc, h𝓕, hβ⟩ := exists_space_isFiltrationBrownianBridge
  obtain ⟨B, A, hdec, -⟩ := Kallenberg.exists_isContinuousSemimartingaleDecomposition_of_isFiltrationBrownianBridge h𝓕 hβ
  have hX (t : ℝ≥0) (ω : Ω) : (fun (t : ℝ≥0) ω ↦ a * (1 - min (t : ℝ) 1) + β t ω) t ω = a * (1 - min (t : ℝ) 1) + β t ω := rfl
  have hXdec := isContinuousSemimartingaleDecomposition_of_shift h𝓕 hdec hX
  have hV : IsStronglyPredictable 𝓕 fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ) := stronglyMeasurable_const
  have hV2 : ∀ᵐ ω ∂P, P⁻[fun ω ↦ ∫⁻ s in Set.Ioc 0 1, ‖(fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) s ω‖ₑ ^ 2 ∂lebesgueNNReal | 𝓕 0] ω < ∞ := by
    have h : (fun ω : Ω ↦ ∫⁻ s in Set.Ioc 0 1, ‖(fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) s ω‖ₑ ^ 2 ∂lebesgueNNReal) = fun _ ↦ 1 := by
      funext ω
      simp [Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc]
    rw [h, condLExp_const (𝓕.le 0)]
    simp
  have hV0 : AEStronglyMeasurable[𝓕 0] (fun ω ↦ ∫ s in Set.Ioc 0 1, (fun (_ : ℝ≥0) (_ : Ω) ↦ (1 : ℝ)) s ω ∂lebesgueNNReal) P :=
    aestronglyMeasurable_const
  obtain ⟨J, hJ, -⟩ := Kallenberg.exists_isImproperIntegral_of_isFiltrationBrownianBridge h𝓕 hβ hdec hV hV2 hV0
  have hβint := Kallenberg.Internal.LocalTime.isSemimartingaleIntegral_one h𝓕 ⟨_, _, hdec⟩
  have hJ1 : ∀ᵐ ω ∂P, J 1 ω = 0 := by
    filter_upwards [Kallenberg.ae_eq_of_isSemimartingaleIntegral_of_isFiltrationBrownianBridge h𝓕 hβ hdec hV hV2 hV0 hβint hJ, hβ.zero, hβ.eq_zero]
      with ω h1 h2 h3
    rw [← h1, h2, h3 1 le_rfl, sub_zero]
  have hY1 : ∀ᵐ ω ∂P, (fun t ω ↦ (fun (t : ℝ≥0) ω ↦ a * (1 - min (t : ℝ) 1) + β t ω) t ω -
      (fun (t : ℝ≥0) ω ↦ a * (1 - min (t : ℝ) 1) + β t ω) 0 ω) (1 : ℝ≥0) ω = -a := by
    filter_upwards [hβ.zero, hβ.eq_zero] with ω h2 h3
    simp [h2, h3 1 le_rfl]
  refine ⟨Ω, m, P, 𝓕, β, fun t ω ↦ a * (1 - min (t : ℝ) 1) + β t ω, _, _, fun _ _ ↦ 1, _, J, hP, hrc, h𝓕, hβ, hX,
    isConditionalBrownianBridge_of_shift hβ hX, hXdec, fun _ _ ↦ rfl, hV, hV2, hV0,
    Kallenberg.Internal.LocalTime.isSemimartingaleIntegral_one h𝓕 ⟨_, _, hXdec⟩,
    (Kallenberg.Internal.LocalTime.isSemimartingaleIntegral_sub_const_iff h𝓕 (-a)).2 hJ, hY1, hJ1, fun h ↦ ?_⟩
  obtain ⟨ω, h1, h2, h3⟩ := (h.and (hY1.and hJ1)).exists
  exact ha (neg_eq_zero.1 (h2.symm.trans (h1.trans h3)))

end Bridges

end Kallenberg.Internal.Counterexamples.PathFunctional
