/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Completion
public import Kallenberg.Internal.BrownianCalculus.CompletedFiltration
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Brownian.StrongMarkov
public import Kallenberg.Internal.LevyProcesses.LevyFiltration
public import Kallenberg.Internal.MalliavinCalculus.BrownianKernels
public import Kallenberg.Internal.MalliavinCalculus.ClarkOcone
public import Kallenberg.Internal.MalliavinCalculus.RawTerminal
public import Kallenberg.MalliavinCalculus.ProcessGraphs
public import Kallenberg.Internal.StochasticCalculus.Paths
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import all Kallenberg.Internal.LevyProcesses.LevyFiltration -- private measurability helper

/-! # Auxiliary results: Raw representatives on a stopped Brownian space

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.BrownianIntegration`.

A Gaussian process with the covariance of a Brownian motion stopped at time one has independent
increments. So its completed filtration is right-continuous, and the process is a continuous
martingale with covariation `min t 1`. The representation of the differentiable variables follows
from the identification of the projected derivative. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.MalliavinCalculus

/-- Lebesgue measure on the unit interval, as a measure on the half-line. -/
local notation "ν₁" => (lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0)))

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

/-! ### Independence of the increments -/

omit [IsProbabilityMeasure P] in
/-- The past up to `s` and one later increment are jointly Gaussian. -/
private theorem isGaussianProcess_past_increment (hG : IsGaussianProcess B P) (s t : ℝ≥0) :
    IsGaussianProcess (Sum.elim (fun (r : Set.Iic s) ω ↦ B r ω) (fun (_ : Unit) ω ↦ B t ω - B s ω)) P := by
  classical
  refine hG.of_isGaussianProcess fun i ↦ ?_
  rcases i with r | _
  · exact ⟨{(r : ℝ≥0)}, ContinuousLinearMap.proj ⟨(r : ℝ≥0), by simp⟩, fun ω ↦ rfl⟩
  · exact ⟨{s, t}, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({s, t} : Finset ℝ≥0) ↦ ℝ) ⟨t, by simp⟩ -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ({s, t} : Finset ℝ≥0) ↦ ℝ) ⟨s, by simp⟩, fun ω ↦ rfl⟩

/-- An increment after `s` is independent of the past up to `s`. -/
private theorem indep_increment (hBm : ∀ t, Measurable (B t)) (hG : IsGaussianProcess B P)
    (hc : ∀ s t, cov[B s, B t; P] = ((min (min s t) 1 : ℝ≥0) : ℝ)) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (Filtration.induced B hBm s) P := by
  have h2 (r : ℝ≥0) : MemLp (B r) 2 P := (hG.hasGaussianLaw_eval r).memLp_two
  have h := (isGaussianProcess_past_increment hG s t).indepFun_of_covariance_eq_zero
    (fun r ↦ (hBm r).aemeasurable) (fun _ ↦ ((hBm t).sub (hBm s)).aemeasurable) (fun r _ ↦ by
      have hr : (r : ℝ≥0) ≤ s := r.2
      rw [covariance_fun_sub_right (h2 _) (h2 _) (h2 _), hc, hc, min_eq_left (hr.trans hst), min_eq_left hr, sub_self])
  have h' : IndepFun (fun ω ↦ B t ω - B s ω) (fun ω (r : Set.Iic s) ↦ B r ω) P :=
    (h.comp measurable_id (measurable_pi_apply ())).symm
  refine indep_of_indep_of_le_right h' (iSup₂_le fun r hr ↦ ?_)
  exact ((measurable_pi_apply (⟨r, hr⟩ : Set.Iic s)).comp
    (comap_measurable fun ω (r : Set.Iic s) ↦ B r ω)).comap_le

/-- The increments after each time are independent of the generated filtration. -/
private theorem hasIndepFutureIncrements_stopped (hBm : ∀ t, Measurable (B t)) (hG : IsGaussianProcess B P)
    (hc : ∀ s t, cov[B s, B t; P] = ((min (min s t) 1 : ℝ≥0) : ℝ)) :
    HasIndepFutureIncrements B (Filtration.induced B hBm) P :=
  Kallenberg.hasIndepFutureIncrements_iff_forall_le.2
    ⟨fun t ↦ (comap_measurable (B t)).mono (le_iSup₂_of_le t le_rfl le_rfl) le_rfl,
      fun _ _ hst ↦ indep_increment hBm hG hc hst⟩

/-! ### The completed filtration -/

/-- The completion of the generated filtration is right-continuous. -/
private theorem isRightContinuous_completed_stopped (hBm : ∀ t, Measurable (B t)) (hG : IsGaussianProcess B P)
    (hc : ∀ s t, cov[B s, B t; P] = ((min (min s t) 1 : ℝ≥0) : ℝ)) (hcont : ∀ᵐ ω ∂P, Continuous (B · ω)) :
    ((Filtration.induced B hBm).completed P).IsRightContinuous := by
  refine ⟨fun s A hA ↦ ?_⟩
  have hA' : MeasurableSet[(Filtration.induced B hBm).augmentation P s] A := by
    rw [(Kallenberg.augmentation_eq (Filtration.induced B hBm) P s).2, ← Filtration.rightCont_eq]
    exact hA
  obtain ⟨C, hC, hAC⟩ := hA'
  obtain ⟨D, hD, hCD⟩ := Kallenberg.Internal.LevyProcesses.exists_measurableSet_ae_eq_of_mem_rightCont_induced hBm
    (hcont.mono fun _ h ↦ h.isRightContinuous) (hasIndepFutureIncrements_stopped hBm hG hc) s hC
  exact ⟨D, hD, hAC.trans hCD⟩

omit [IsProbabilityMeasure P] in
/-- The completed filtration contains the null sets. -/
private theorem isCompleteFor_completed_stopped (𝓕 : Filtration ℝ≥0 m) :
    (𝓕.completed P).IsCompleteFor P.completion := by
  refine ⟨Measure.completion.isComplete P, fun t A hA ↦ ?_⟩
  let A' : Set Ω := A
  have hA' : A' =ᵐ[P] (∅ : Set Ω) := ae_eq_empty.2 hA
  exact ⟨∅, @MeasurableSet.empty Ω (𝓕 t), hA'⟩

/-! ### The martingales -/

/-- The process is a martingale for the generated filtration. -/
private theorem martingale_stopped (hBm : ∀ t, Measurable (B t)) (hG : IsGaussianProcess B P)
    (h0 : ∀ t, ∫ ω, B t ω ∂P = 0) (hc : ∀ s t, cov[B s, B t; P] = ((min (min s t) 1 : ℝ≥0) : ℝ)) :
    Martingale B (Filtration.induced B hBm) P := by
  have hi (r : ℝ≥0) : Integrable (B r) P := (hG.hasGaussianLaw_eval r).memLp_two.integrable one_le_two
  have had := (hasIndepFutureIncrements_stopped hBm hG hc).adapted.stronglyAdapted
  refine ⟨had, fun s t hst ↦ ?_⟩
  have h1 : P[fun ω ↦ B t ω - B s ω | Filtration.induced B hBm s] =ᵐ[P] fun _ ↦ ∫ ω, (B t ω - B s ω) ∂P :=
    condExp_indep_eq ((hBm t).sub (hBm s)).comap_le ((Filtration.induced B hBm).le s)
      (comap_measurable _).stronglyMeasurable (indep_increment hBm hG hc hst)
  have h2 := condExp_sub (hi t) (hi s) (Filtration.induced B hBm s) (μ := P)
  rw [condExp_of_stronglyMeasurable ((Filtration.induced B hBm).le s) (had s) (hi s)] at h2
  filter_upwards [h1, h2] with ω h3 h4
  have h5 : P[fun ω ↦ B t ω - B s ω | Filtration.induced B hBm s] ω = P[B t | Filtration.induced B hBm s] ω - B s ω := h4
  rw [h3, integral_sub (hi t) (hi s), h0, h0] at h5
  linarith

/-- The compensated square is a martingale for the generated filtration. -/
private theorem martingale_sq_stopped (hBm : ∀ t, Measurable (B t)) (hG : IsGaussianProcess B P)
    (h0 : ∀ t, ∫ ω, B t ω ∂P = 0) (hc : ∀ s t, cov[B s, B t; P] = ((min (min s t) 1 : ℝ≥0) : ℝ)) :
    Martingale (fun t ω ↦ B t ω * B t ω - ((min t 1 : ℝ≥0) : ℝ)) (Filtration.induced B hBm) P := by
  have h2 (r : ℝ≥0) : MemLp (B r) 2 P := (hG.hasGaussianLaw_eval r).memLp_two
  have hii (r r' : ℝ≥0) : Integrable (fun ω ↦ B r ω * B r' ω) P := (h2 r).integrable_mul (h2 r')
  have hm (r r' : ℝ≥0) : ∫ ω, B r ω * B r' ω ∂P = ((min (min r r') 1 : ℝ≥0) : ℝ) := by
    have h := covariance_eq_sub (h2 r) (h2 r')
    rw [h0, h0, hc, mul_zero, sub_zero] at h
    exact h.symm
  have had := (hasIndepFutureIncrements_stopped hBm hG hc).adapted.stronglyAdapted
  have hM := martingale_stopped hBm hG h0 hc
  refine ⟨fun t ↦ ((had t).mul (had t)).sub stronglyMeasurable_const, fun s t hst ↦ ?_⟩
  let F := Filtration.induced B hBm s
  have hF : F ≤ m := (Filtration.induced B hBm).le s
  let S : Ω → ℝ := fun ω ↦ (B t ω - B s ω) * (B t ω - B s ω)
  let R : Ω → ℝ := fun ω ↦ B s ω * B s ω + ((min t 1 : ℝ≥0) : ℝ)
  have hSi : Integrable S P := ((h2 t).sub (h2 s)).integrable_mul ((h2 t).sub (h2 s))
  have hRi : Integrable R P := (hii s s).add (integrable_const _)
  have hSint : ∫ ω, S ω ∂P = ((min t 1 : ℝ≥0) : ℝ) - ((min s 1 : ℝ≥0) : ℝ) := by
    have h : S = fun ω ↦ B t ω * B t ω - 2 * (B s ω * B t ω) + B s ω * B s ω := by
      funext ω
      simp only [S]
      ring
    have hi1 : Integrable (fun ω ↦ 2 * (B s ω * B t ω)) P := (hii s t).const_mul 2
    have hi2 : Integrable (fun ω ↦ B t ω * B t ω - 2 * (B s ω * B t ω)) P := (hii t t).sub hi1
    simp only [h]
    rw [integral_add hi2 (hii s s), integral_sub (hii t t) hi1, integral_const_mul, hm, hm, hm, min_self, min_self, min_eq_left hst]
    ring
  have h1 : P[S | F] =ᵐ[P] fun _ ↦ ∫ ω, S ω ∂P :=
    condExp_indep_eq ((hBm t).sub (hBm s)).comap_le hF
      ((comap_measurable fun ω ↦ B t ω - B s ω).mul (comap_measurable fun ω ↦ B t ω - B s ω)).stronglyMeasurable
      (indep_increment hBm hG hc hst)
  have h3 : P[B s * B t | F] =ᵐ[P] B s * P[B t | F] :=
    condExp_mul_of_aestronglyMeasurable_left (had s).aestronglyMeasurable (hii s t) ((h2 t).integrable one_le_two)
  have h4 : P[R | F] = R :=
    condExp_of_stronglyMeasurable hF (((had s).mul (had s)).add stronglyMeasurable_const) hRi
  have h5 : (fun ω ↦ B t ω * B t ω - ((min t 1 : ℝ≥0) : ℝ)) = S + (2 : ℝ) • (B s * B t) - R := by
    funext ω
    simp only [S, R, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  have h2i : Integrable ((2 : ℝ) • (B s * B t)) P := (hii s t).smul 2
  have h6 := condExp_sub (hSi.add h2i) hRi F
  have h7 := condExp_add hSi h2i F
  have h8 := condExp_smul (μ := P) (2 : ℝ) (B s * B t) F
  change P[fun ω ↦ B t ω * B t ω - ((min t 1 : ℝ≥0) : ℝ) | F] =ᵐ[P] _
  rw [h5]
  filter_upwards [h1, h3, h6, h7, h8, hM.condExp_ae_eq hst] with ω e1 e3 e6 e7 e8 e9
  rw [e6, Pi.sub_apply, e7, Pi.add_apply, e8, Pi.smul_apply, e3, Pi.mul_apply, e9, e1, h4, hSint, smul_eq_mul]
  simp only [R]
  ring

/-! ### The assembled properties -/

/-- For a Brownian motion on `[0,1]`, extended by its value at time one, the completion of the
generated filtration is complete and right-continuous, and the process is a continuous local
martingale with covariation `min t 1`. -/
theorem StoppedClark.isCompleteFor_and_covariation {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hG : IsGaussianProcess B P)
    (h0 : ∀ t, ∫ ω, B t ω ∂P = 0)
    (hc : ∀ s t, cov[B s, B t; P] = ((min (min s t) 1 : ℝ≥0) : ℝ))
    (hcont : ∀ᵐ ω ∂P, Continuous (B · ω)) :
    let F := (Filtration.induced B hBm).completed P
    F.IsCompleteFor P.completion ∧ F.IsRightContinuous ∧ IsContinuousLocalMartingale F P.completion B ∧
      IsCovariation F P.completion B B (fun t _ ↦ ((min t 1 : ℝ≥0) : ℝ)) := by
  have hprob : IsProbabilityMeasure P.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion P
  have hmono : Monotone fun t : ℝ≥0 ↦ ((min t 1 : ℝ≥0) : ℝ) := fun a b hab ↦
    NNReal.coe_mono (min_le_min_right 1 hab)
  have hM1 := Kallenberg.Internal.BrownianCalculus.martingale_completed (Q := P) (martingale_stopped hBm hG h0 hc)
  have hM2 := Kallenberg.Internal.BrownianCalculus.martingale_completed (Q := P) (martingale_sq_stopped hBm hG h0 hc)
  refine ⟨isCompleteFor_completed_stopped _, isRightContinuous_completed_stopped hBm hG hc hcont, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact Kallenberg.Internal.StochasticCalculus.isLocalMartingale_of_martingale hM1
  · exact Kallenberg.Internal.BrownianCalculus.ae_completion_iff.2 hcont
  · exact ae_of_all _ fun _ ↦ by fun_prop
  · exact ae_of_all _ fun _ ↦ by simp
  · exact ae_of_all _ fun _ ↦ Kallenberg.Internal.StochasticCalculus.locallyBoundedVariationOn_of_monotone hmono
  · exact Kallenberg.Internal.StochasticCalculus.isLocalMartingale_of_martingale hM2

/-! ### The representation -/

/-- Every direction is supported in the unit interval, so the Gaussian σ-field is the one of the
past at time one. -/
private theorem processMeasurableSpace_le_supported (ζ : Lp ℝ 2 ν₁ → Ω → ℝ) :
    processMeasurableSpace ζ ≤ supportedGaussianMeasurableSpace ν₁ ζ (Set.Iic 1) := by
  refine iSup_le fun h ↦ le_iSup₂_of_le h ?_ le_rfl
  have h1 : (ν₁).restrict (Set.Iic (1 : ℝ≥0))ᶜ = 0 := by
    rw [Measure.restrict_restrict measurableSet_Iic.compl, Set.compl_inter_self, Measure.restrict_empty]
  rw [h1, ae_zero]
  exact eventually_bot

/-- [kallenberg2021], Theorem 21.30 (i), for a Brownian motion given on `[0,1]` only, extended by
its value at time one, and for the filtration that it generates, without completion: such a process
comes from an isonormal process on `L²([0,1])`, and for every such isonormal process every
differentiable variable is represented by the projection of its derivative on the past. -/
theorem exists_isIsonormal_and_isStochasticIntegral_condExp_of_stoppedBrownian {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t)) (hG : IsGaussianProcess B P)
    (h0 : ∀ t, ∫ ω, B t ω ∂P = 0)
    (hc : ∀ s t, cov[B s, B t; P] = ((min (min s t) 1 : ℝ≥0) : ℝ))
    (hcont : ∀ᵐ ω ∂P, Continuous (B · ω)) :
    let 𝓕 := Filtration.induced B hBm
    let R := fun ζ : Lp ℝ 2 ν₁ → Ω → ℝ ↦ IsIsonormal ζ P ∧ (∀ h, Measurable (ζ h)) ∧
      ∀ t, ∃ ht : ν₁ (Set.Ioc 0 t) ≠ ∞, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ))
    (∃ ζ, R ζ) ∧ ∀ ζ, R ζ → ∀ ξ U, HasMalliavinDerivativeProcess ζ P ξ U →
      ∃ V J : ℝ≥0 → Ω → ℝ, IsStronglyProgressive 𝓕 V ∧ Adapted 𝓕 J ∧
        MemLp (Function.uncurry V) 2 (lebesgueNNReal.prod P) ∧
        IsStochasticIntegral (𝓕.completed P) P.completion B V J ∧
        ξ =ᵐ[P] (fun ω ↦ (∫ x, ξ x ∂P) + J 1 ω) ∧
        (∀ᵐ t ∂ν₁, V t =ᵐ[P] P[U t | 𝓕 t]) ∧ ∀ t, 1 < t → V t = 0 := by
  intro 𝓕 R
  refine ⟨BrownianKernels.extend hG h0 hc, fun ζ ⟨hζ, hζm, hBζ⟩ ξ U hξ ↦ ?_⟩
  have hσ : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hν0 : ν₁ {0} = 0 :=
    le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0)) zero_le
  obtain ⟨hFcomp, hFrc, hBclm, hBcov⟩ := StoppedClark.isCompleteFor_and_covariation hBm hG h0 hc hcont
  have hξ1 : AEStronglyMeasurable[𝓕 1] ξ P := by
    obtain ⟨D, hD, -⟩ := hξ
    exact (BrownianKernels.past hν0 hBm hζ hζm hBζ 1 ξ).1.2 (hD.1.2.mono (processMeasurableSpace_le_supported ζ))
  obtain ⟨V, γ, hVp, hV2, ⟨J, hJad, rfl, hVJ⟩, hξV, hproj, hV0⟩ := ClarkOcone.identify
    (Measure.restrict_restrict_of_subset subset_rfl) hBm hcont hζ hζm hBζ
    (R' := fun V γ ↦ ∃ J : ℝ≥0 → Ω → ℝ, Adapted 𝓕 J ∧ J 1 = γ ∧
      IsStochasticIntegral (𝓕.completed P) P.completion B V J)
    (fun V h1 h2 h3 ↦ by
      obtain ⟨Y, J, h4, h5, h6, h7, h8⟩ :=
        RawTerminal.stopped hζ hζm hBζ hBm rfl h2 h1 h3 hFrc hFcomp hBclm hBcov
      exact ⟨Y, J 1, h4, h5, ⟨J, h7, rfl, h6⟩, (h7.stronglyAdapted 1).aestronglyMeasurable, h8⟩)
    hξ1 hξ
  exact ⟨V, J, hVp, hJad, hV2, hVJ, hξV, hproj, hV0⟩

end Kallenberg.Internal.MalliavinCalculus
