/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Completion
public import Kallenberg.Internal.BrownianCalculus.Covariance
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.BrownianCalculus.GirsanovIntegrals
public import Kallenberg.Internal.MalliavinCalculus.BrownianKernels
public import Kallenberg.Internal.MalliavinCalculus.ClarkBound
public import Kallenberg.Internal.MalliavinCalculus.RawTerminal
public import Kallenberg.Internal.MalliavinCalculus.StoppedClark
public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Kallenberg.Internal.Process.KolmogorovChentsov
import Kallenberg.Internal.Brownian.BrownianMotion
import all Kallenberg.Internal.MalliavinCalculus.BrownianKernels -- private unit-interval measure formula

/-! # Auxiliary results: Continuous modification and finite-clock estimate

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.BrownianIntegration`.

An isonormal process on `L²([0,1])` gives a Brownian motion stopped at time one, which has a
continuous modification on the same probability space. The moment bound follows from the
representation of the differentiable variables for this modification and from the bound for
stochastic integrals, applied on the completed probability space. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.MalliavinCalculus

/-- Lebesgue measure on the unit interval, as a measure on the half-line. -/
local notation "ν₁" => (lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0)))

/-! ### The continuous modification -/

section Version

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

/-- The variance of an increment is at most the length of the time interval. -/
private theorem variance_increment_le (hG : IsGaussianProcess X P)
    (hc : ∀ s t, cov[X s, X t; P] = ((min (min s t) 1 : ℝ≥0) : ℝ)) (s t : ℝ≥0) :
    Var[fun ω ↦ X s ω - X t ω; P] ≤ dist s t := by
  have h2 (r : ℝ≥0) : MemLp (X r) 2 P := (hG.hasGaussianLaw_eval r).memLp_two
  rw [variance_fun_sub (h2 s) (h2 t), ← covariance_self (h2 s).aemeasurable, ← covariance_self (h2 t).aemeasurable,
    hc, hc, hc, min_self, min_self, NNReal.dist_eq]
  push_cast
  rcases le_total (s : ℝ) t with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]
    rcases min_cases (s : ℝ) 1 with h1 | h1 <;> rcases min_cases (t : ℝ) 1 with h3 | h3 <;> linarith
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]
    rcases min_cases (s : ℝ) 1 with h1 | h1 <;> rcases min_cases (t : ℝ) 1 with h3 | h3 <;> linarith

/-- The fourth moments of the increments. -/
private theorem lintegral_edist_rpow_four_le (hG : IsGaussianProcess X P) (h0 : ∀ t, ∫ ω, X t ω ∂P = 0)
    (hc : ∀ s t, cov[X s, X t; P] = ((min (min s t) 1 : ℝ≥0) : ℝ)) (s t : ℝ≥0) :
    ∫⁻ ω, edist (X s ω) (X t ω) ^ (4 : ℝ) ∂P ≤
      (∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(gaussianReal 0 1)) * edist s t ^ (2 : ℝ) := by
  have hi (r : ℝ≥0) : Integrable (X r) P := (hG.hasGaussianLaw_eval r).memLp_two.integrable one_le_two
  have hL := hG.hasGaussianLaw_fun_sub (s := s) (t := t)
  have hmap := hL.map_eq_gaussianReal
  rw [integral_sub (hi s) (hi t), h0, h0, sub_zero] at hmap
  have h1 : ∫⁻ ω, edist (X s ω) (X t ω) ^ (4 : ℝ) ∂P = ∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(P.map fun ω ↦ X s ω - X t ω) := by
    rw [lintegral_map' (by fun_prop) hL.aemeasurable]
    simp_rw [edist_eq_enorm_sub]
  rw [h1, hmap, Kallenberg.Internal.Brownian.lintegral_enorm_rpow_gaussianReal _ (by norm_num), mul_comm]
  have h2 : ((Var[fun ω ↦ X s ω - X t ω; P].toNNReal : ℝ≥0) : ℝ≥0∞) ≤ edist s t := by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (variance_increment_le hG hc s t)
  rw [show (4 : ℝ) / 2 = 2 by norm_num]
  gcongr

/-- A centered Gaussian process on the half-line with the covariance of a Brownian motion stopped at
time one has a modification with measurable coordinates, all of whose paths are continuous. -/
theorem RestrictedBound.exists_continuous_modification (hXm : ∀ t, Measurable (X t)) (hG : IsGaussianProcess X P)
    (h0 : ∀ t, ∫ ω, X t ω ∂P = 0) (hc : ∀ s t, cov[X s, X t; P] = ((min (min s t) 1 : ℝ≥0) : ℝ)) :
    ∃ B : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (B t)) ∧ (∀ t, B t =ᵐ[P] X t) ∧ ∀ ω, Continuous (B · ω) := by
  have hmom : ∀ s t : Fin 1 → ℝ, ∫⁻ ω, edist (X (s 0).toNNReal ω) (X (t 0).toNNReal ω) ^ (4 : ℝ) ∂P ≤
      (∫⁻ x, ‖x‖ₑ ^ (4 : ℝ) ∂(gaussianReal 0 1)).toNNReal * edist s t ^ (((1 : ℕ) : ℝ) + 1) := by
    intro s t
    have h2 : edist (s 0).toNNReal (t 0).toNNReal ≤ edist s t := by
      refine le_trans ?_ (edist_le_pi_edist s t 0)
      simpa using Real.lipschitzWith_toNNReal (s 0) (t 0)
    refine (lintegral_edist_rpow_four_le hG h0 hc _ _).trans ?_
    rw [ENNReal.coe_toNNReal (Kallenberg.Internal.Brownian.lintegral_enorm_rpow_gaussianReal_ne_top (by norm_num)),
      show ((1 : ℕ) : ℝ) + 1 = 2 by norm_num]
    gcongr
  obtain ⟨Y, hYm, hYX, hY⟩ := Kallenberg.Internal.Process.exists_version_locally_holder_of_moment
    (X := fun x : Fin 1 → ℝ ↦ X (x 0).toNNReal) (fun x ↦ hXm _) (fun s t ↦ (hXm _).dist (hXm _))
    (by norm_num : (0 : ℝ) < 4) one_pos _ hmom
  let i : ℝ≥0 → Fin 1 → ℝ := fun t _ ↦ (t : ℝ)
  have hi : Isometry i := fun s t ↦ by
    simp only [i, edist_pi_const]
    rfl
  refine ⟨fun t ↦ Y (i t), fun t ↦ hYm _, fun t ↦ ?_, fun ω ↦ ?_⟩
  · filter_upwards [hYX (i t)] with ω h1
    rw [h1]
    simp [i]
  · refine Kallenberg.Internal.Brownian.continuous_of_forall_holderOnWith (p := 1 / 8) (by positivity) fun A hA ↦ ?_
    obtain ⟨K, hK⟩ := hY ω (1 / 8) (by positivity) (by push_cast; norm_num) (i '' A)
      (hi.lipschitzWith.isBounded_image hA)
    refine ⟨K, fun s hs t ht ↦ ?_⟩
    have := hK (i s) (Set.mem_image_of_mem i hs) (i t) (Set.mem_image_of_mem i ht)
    rwa [hi.edist_eq] at this

/-- An isonormal process on `L²([0,1])` gives a Brownian motion on `[0,1]`, extended by its value at
time one: a process on the same probability space with continuous paths, whose value at each `t` is
almost surely the coordinate of the indicator of `(0, t]`. -/
theorem RestrictedBound.exists_stoppedBrownian {ζ : Lp ℝ 2 ν₁ → Ω → ℝ} (hζ : IsIsonormal ζ P)
    (hζm : ∀ h, Measurable (ζ h)) :
    ∃ B : ℝ≥0 → Ω → ℝ, (∀ t, Measurable (B t)) ∧ IsGaussianProcess B P ∧ (∀ t, ∫ ω, B t ω ∂P = 0) ∧
      (∀ s t, cov[B s, B t; P] = ((min (min s t) 1 : ℝ≥0) : ℝ)) ∧ (∀ ω, Continuous (B · ω)) ∧
      ∀ t, ∃ ht : ν₁ (Set.Ioc 0 t) ≠ ∞, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)) := by
  have hfin (t : ℝ≥0) : ν₁ (Set.Ioc 0 t) ≠ ∞ := by
    rw [BrownianKernels.nu_real_Ioc t]
    exact ENNReal.coe_ne_top
  let e : ℝ≥0 → Lp ℝ 2 ν₁ := fun t ↦ indicatorConstLp 2 measurableSet_Ioc (hfin t) (1 : ℝ)
  have hG : IsGaussianProcess (fun t ↦ ζ (e t)) P := hζ.isGaussianProcess.comp_right e
  have hc (s t : ℝ≥0) : cov[ζ (e s), ζ (e t); P] = ((min (min s t) 1 : ℝ≥0) : ℝ) := by
    rw [hζ.covariance_eval, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioc measurableSet_Ioc
      (hfin s) (hfin t), Set.Ioc_inter_Ioc, sup_idem, measureReal_def, BrownianKernels.nu_real_Ioc, ENNReal.coe_toReal]
  obtain ⟨B, hBm, hBX, hBc⟩ := RestrictedBound.exists_continuous_modification (X := fun t ↦ ζ (e t)) (fun t ↦ hζm _) hG
    (fun t ↦ hζ.integral_eval _) hc
  refine ⟨B, hBm, hG.congr fun t ↦ (hBX t).symm, fun t ↦ ?_, fun s t ↦ ?_, hBc, fun t ↦ ⟨hfin t, hBX t⟩⟩
  · rw [integral_congr_ae (hBX t)]
    exact hζ.integral_eval _
  · rw [Kallenberg.Internal.BrownianCalculus.covariance_congr_ae (hBX s) (hBX t)]
    exact hc s t

end Version

/-! ### The bound -/

/-- [kallenberg2021], Theorem 21.30 (ii), for an isonormal process on `L²([0,1])`: the same bound,
with one constant for each `p`. No filtration is needed. -/
theorem exists_lintegral_enorm_rpow_le_of_hasMalliavinDerivativeProcess_restrict_Iic
    (p : ℝ) (hp : 2 ≤ p) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ∞ ∧
      ∀ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
        [IsProbabilityMeasure P] (ζ : Lp ℝ 2 ν₁ → Ω → ℝ)
        (ξ : Ω → ℝ) (U : ℝ≥0 → Ω → ℝ),
        IsIsonormal ζ P → (∀ h, Measurable (ζ h)) →
        HasMalliavinDerivativeProcess ζ P ξ U →
          (∫⁻ ω, ‖ξ ω‖ₑ ^ p ∂P) ≤ C * (‖∫ ω, ξ ω ∂P‖ₑ ^ p +
            ∫⁻ t, ∫⁻ ω, ‖U t ω‖ₑ ^ p ∂P ∂ν₁) := by
  obtain ⟨C, hC0, hC, hbound⟩ := ClarkBound.bound.{u} p hp
  refine ⟨C, hC0, hC, ?_⟩
  intro Ω m P _ ζ ξ U hζ hζm hξ
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hprob : IsProbabilityMeasure P.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion P
  obtain ⟨B, hBm, hG, h0, hc, hcont, hBζ⟩ := RestrictedBound.exists_stoppedBrownian hζ hζm
  obtain ⟨hFcomp, hFrc, -, hBcov⟩ := StoppedClark.isCompleteFor_and_covariation hBm hG h0 hc (ae_of_all _ hcont)
  obtain ⟨V, J, hV, -, _, hJ, hξJ, hVU, hV0⟩ :=
    (exists_isIsonormal_and_isStochasticIntegral_condExp_of_stoppedBrownian hBm hG h0 hc (ae_of_all _ hcont)).2
      ζ ⟨hζ, hζm, hBζ⟩ ξ U hξ
  obtain ⟨D, hD, hUv⟩ := hξ
  have hU : ∀ᵐ t ∂ν₁, AEStronglyMeasurable (U t) P := hUv.1.aestronglyMeasurable.prodMk_left
  have hVm : Measurable (Function.uncurry V) := IsStronglyProgressive.measurable_uncurry hV
  -- a measurable version of the variable
  obtain ⟨ξ', hξ'm, hξξ'⟩ := hD.1.1.aestronglyMeasurable.aemeasurable
  -- the bound on the completed space
  have hmain := hbound (NullMeasurableSpace Ω P) inferInstance P.completion ((Filtration.induced B hBm).completed P)
    hFcomp (fun t ↦ ((min t 1 : ℝ≥0) : ℝ)) B V J ξ' (∫ ω, ξ ω ∂P) (by fun_prop)
    (fun a b hab ↦ NNReal.coe_mono (min_le_min_right 1 hab))
    (Kallenberg.Internal.BrownianCalculus.pathMeasure_min_one.trans_le Measure.restrict_le_self) hBcov
    (Kallenberg.Internal.BrownianCalculus.isStronglyProgressive_completed hV)
    (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (measurableSet_Ioi (a := (1 : ℝ≥0))))] with x hx
      rw [hV0 x.1 hx]
      rfl)
    hJ (Kallenberg.Internal.BrownianCalculus.ae_completion_iff.2 (hξξ'.symm.trans hξJ))
  have hl : ∫⁻ ω, ‖ξ ω‖ₑ ^ p ∂P = ∫⁻ ω : NullMeasurableSpace Ω P, ‖ξ' ω‖ₑ ^ p ∂P.completion := by
    rw [Kallenberg.Internal.BrownianCalculus.lintegral_completion_eq_of_measurable (f := fun ω ↦ ‖ξ' ω‖ₑ ^ p)
      (hξ'm.enorm.pow_const p)]
    exact lintegral_congr_ae (hξξ'.mono fun ω h ↦ by simp only [h])
  have hr (t : ℝ≥0) : ∫⁻ ω : NullMeasurableSpace Ω P, ‖V t ω‖ₑ ^ p ∂P.completion = ∫⁻ ω, ‖V t ω‖ₑ ^ p ∂P :=
    Kallenberg.Internal.BrownianCalculus.lintegral_completion_eq_of_measurable (f := fun ω ↦ ‖V t ω‖ₑ ^ p)
      ((hVm.comp measurable_prodMk_left).enorm.pow_const p)
  simp only [hr] at hmain
  rw [hl]
  exact hmain.trans (mul_le_mul' le_rfl (add_le_add le_rfl (ClarkBound.contract (one_le_two.trans hp) hU hVU)))

end Kallenberg.Internal.MalliavinCalculus
