/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.OptionalBracketExponential
public import Kallenberg.Internal.Semimartingales.BoundedJumpDecomposition
public import Kallenberg.Internal.Semimartingales.CovariationCompensator
public import Kallenberg.Internal.Semimartingales.VariationIntegrationByParts
public import Kallenberg.Internal.Semimartingales.IntegralChainRule
public import Kallenberg.Internal.Semimartingales.FiniteVariationJumpParts
public import Kallenberg.Internal.LevyProcesses.JumpMeasureMeasurability
public import Kallenberg.Internal.Semimartingales.FiniteVariationJumps
public import Kallenberg.Internal.Semimartingales.JumpSums
public import Kallenberg.Internal.Semimartingales.LocalL2Martingales
public import Kallenberg.Internal.Semimartingales.PathIntegrals
public import Kallenberg.Internal.Semimartingales.PathJumps
public import Kallenberg.Internal.Semimartingales.PredictableJumps

/-! # The exponential super-martingale for the predictable bracket

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.ExponentialInequalities`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

section PredictableExponential

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- A jump-sum representation with the same jumps has zero continuous finite-variation part. -/
private lemma continuousPart_eq_zero_of_eq_tsum {C : ℝ≥0 → Ω → ℝ} {ω : Ω} {a : ℝ≥0 → ℝ}
    (hval : ∀ t : ℝ≥0, C t ω = ∑' s : Set.Iic t, a (s : ℝ≥0))
    (hjump : ∀ t : ℝ≥0, pathJump (fun s ↦ C s ω) t = a t) (t : ℝ≥0) :
    finiteVariationContinuousPart C t ω = 0 := by
  change C t ω - (∑' s : Set.Iic t, pathJump (fun r ↦ C r ω) (s : ℝ≥0)) = 0
  have hj : (∑' s : Set.Iic t, pathJump (fun r ↦ C r ω) (s : ℝ≥0)) =
      ∑' s : Set.Iic t, a (s : ℝ≥0) := tsum_congr fun s ↦ hjump (s : ℝ≥0)
  rw [hval t, hj, sub_self]

/-- The continuous finite-variation part of a Stieltjes integral is the integral against the
continuous part. -/
private lemma continuousPart_finiteVariationIntegral {C V : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hCfv : LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ)
    (hCrc : IsRightContinuous fun t ↦ C t ω)
    (hVint : ∀ t : ℝ≥0, IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ C s ω)) (t : ℝ≥0) :
    finiteVariationContinuousPart (finiteVariationIntegral V C) t ω =
      pathIntegral (fun s ↦ V s ω) (fun s ↦ finiteVariationContinuousPart C s ω) t := by
  have h1 := (continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum
    hCfv hCrc).2.2.2.2 (fun s ↦ V s ω) t (hVint t)
  have h2 (r : ℝ≥0) : pathJump (fun s ↦ finiteVariationIntegral V C s ω) r =
      V r ω * pathJump (fun s ↦ C s ω) r := pathJump_pathIntegral hCfv hCrc (hVint r)
  change finiteVariationIntegral V C t ω -
    (∑' s : Set.Iic t, pathJump (fun r ↦ finiteVariationIntegral V C r ω) (s : ℝ≥0)) = _
  have hj : (∑' s : Set.Iic t, pathJump (fun r ↦ finiteVariationIntegral V C r ω) (s : ℝ≥0)) =
      ∑' s : Set.Iic t, V (s : ℝ≥0) ω * pathJump (fun r ↦ C r ω) (s : ℝ≥0) :=
    tsum_congr fun s ↦ h2 (s : ℝ≥0)
  rw [hj, finiteVariationIntegral, h1]
  ring

/-- A regular local martingale with bounded jumps has a predictable quadratic variation. -/
private lemma exists_predictableCovariation_of_abs_pathJump_le (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hM₀ : ∀ᵐ ω ∂P, M 0 ω = 0) {c : ℝ}
    (hc : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ c) :
    ∃ R : ℝ≥0 → Ω → ℝ, IsPredictableCovariation 𝓕 P M M R := by
  have hsub : IsLocalL2Martingale 𝓕 P (fun t ω ↦ M t ω - M 0 ω) :=
    isLocalL2Martingale_sub_initial_of_abs_pathJump_le h𝓕 hM hcad hc
  have hind : Indistinguishable P (fun t ω ↦ M t ω - M 0 ω) M := by
    filter_upwards [hM₀] with ω hω t
    rw [hω, sub_zero]
  exact (exists_isPredictableCovariation_and_unique h𝓕
    (isLocalL2Martingale_congr h𝓕 hsub hind)
    (isLocalL2Martingale_congr h𝓕 hsub hind)).1

end PredictableExponential

end Kallenberg.Internal.Semimartingales

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

section PredictableExponentialAssembly

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The exponential with the predictable-bracket correction is a supermartingale. -/
private lemma supermartingale_exp_sub_predictableCovariation_of_isCadlag (h𝓕 : 𝓕.IsCompleteFor P)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hM₀ : ∀ᵐ ω ∂P, M 0 ω = 0) {c : ℝ}
    (hc : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ c) {R : ℝ≥0 → Ω → ℝ}
    (hR : IsPredictableCovariation 𝓕 P M M R) :
    Supermartingale (fun t ω ↦ Real.exp (M t ω - predictableExponentCoeff c * R t ω)) 𝓕 P := by
  let g := predictableExponentCoeff c
  have hc0 : 0 ≤ c := by
    obtain ⟨ω, hω⟩ := hc.exists
    have h0 := hω 0
    rw [Kallenberg.Internal.Compensator.pathJump_zero, abs_zero] at h0
    exact h0
  have hg : 1 / 2 ≤ g := (continuousOn_exponentCoeff_and_exp_le.2.2.2 c 0 (by simpa using hc0)).1
  have hg0 : 0 ≤ g := by linarith
  have hsub : IsLocalL2Martingale 𝓕 P (fun t ω ↦ M t ω - M 0 ω) :=
    isLocalL2Martingale_sub_initial_of_abs_pathJump_le h𝓕 hM hcad hc
  have hsubM : Indistinguishable P (fun t ω ↦ M t ω - M 0 ω) M := by
    filter_upwards [hM₀] with ω hω t
    rw [hω, sub_zero]
  have hMl2 : IsLocalL2Martingale 𝓕 P M := isLocalL2Martingale_congr h𝓕 hsub hsubM
  have hMsem : IsSemimartingale 𝓕 P M :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 M hM hcad
  obtain ⟨Q, hQ⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hMsem hMsem).1
  obtain ⟨hQa, hQcad, hQ₀, hQfv⟩ :=
    (exists_isOptionalCovariation_and_unique h𝓕 hMsem hMsem).2.2 Q hQ
  have hQmono : ∀ᵐ ω ∂P, Monotone fun t ↦ Q t ω := ae_monotone_of_isOptionalCovariation_self h𝓕 hQ
  have hRcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ R t ω := hR.isCadlag_compensator
  have hR₀ : ∀ᵐ ω ∂P, R 0 ω = 0 := hR.zero
  have hRfv : HasLocallyFiniteVariation P R := hR.hasLocallyIntegrableVariation.hasLocallyFiniteVariation
  have hRmono : ∀ᵐ ω ∂P, Monotone fun t ↦ R t ω :=
    ae_monotone_of_isPredictableCovariation_self h𝓕 hMl2 hR
  have hQR : IsSignedCompensator 𝓕 P Q R :=
    (isSignedCompensator_optionalCovariation h𝓕 hMl2 hMl2 hQ hR).2
  let L : ℝ≥0 → Ω → ℝ := fun t ω ↦ Q t ω - R t ω
  have hLlm : IsLocalMartingale 𝓕 P L := hQR.isLocalMartingale
  have hLcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ L t ω := by
    filter_upwards [hQcad, hRcad] with ω h1 h2
    exact h1.fun_sub h2
  have hLfv : HasLocallyFiniteVariation P L := hasLocallyFiniteVariation_sub hQfv hRfv
  have hLsem : IsSemimartingale 𝓕 P L :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 L hLlm hLcad
  let K : ℝ≥0 → Ω → ℝ := fun t ω ↦ M t ω + g * L t ω
  have hKlm : IsLocalMartingale 𝓕 P K := by
    have hgl : IsLocalMartingale 𝓕 P (fun t ω ↦ g * L t ω) := IsLocalMartingale.const_mul hLlm g
    have hglrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ g * L t ω :=
      hLcad.mono fun ω h ↦ (h.continuous_comp (continuous_const.mul continuous_id)).isRightContinuous
    exact IsLocalMartingale.add h𝓕 hM hgl (hcad.mono fun ω h ↦ h.isRightContinuous) hglrc
  have hKcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ K t ω := by
    filter_upwards [hcad, hLcad] with ω h1 h2
    exact h1.fun_add (h2.continuous_comp (continuous_const.mul continuous_id))
  have hK₀ : ∀ᵐ ω ∂P, K 0 ω = 0 := by
    filter_upwards [hM₀, hQ₀, hR₀] with ω h1 h2 h3
    simp [K, L, h1, h2, h3]
  have hKsem : IsSemimartingale 𝓕 P K :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 K hKlm hKcad
  let U : ℝ≥0 → Ω → ℝ := fun t ω ↦ g * R t ω
  have hUpred : IsPredictableProcess 𝓕 P U := isPredictableProcess_const_mul g hR.isPredictableProcess
  have hUcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ U t ω :=
    hRcad.mono fun ω h ↦ h.continuous_comp (continuous_const.mul continuous_id)
  have hUfv : HasLocallyFiniteVariation P U := hasLocallyFiniteVariation_const_mul hRfv g
  have hUmono : ∀ᵐ ω ∂P, Monotone fun t ↦ U t ω := by
    filter_upwards [hRmono] with ω h s t hst
    exact mul_le_mul_of_nonneg_left (h hst) hg0
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ 1 / (1 + pathJump (fun s ↦ U s ω) t)
  have hΔUlb : IsLocallyBoundedPredictable 𝓕 P (fun t ω ↦ pathJump (fun s ↦ U s ω) t) :=
    isLocallyBoundedPredictable_pathJump h𝓕 hUpred hUcad
  have hW01 : ∀ᵐ ω ∂P, ∀ t, W t ω ∈ Set.Ioc (0 : ℝ) 1 := by
    filter_upwards [hUmono] with ω h t
    have hy : 0 ≤ pathJump (fun s ↦ U s ω) t := pathJump_nonneg_of_monotone h t
    exact ⟨div_pos zero_lt_one (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  have hWpred : IsPredictableProcess 𝓕 P W := by
    obtain ⟨D, hD, hΔD⟩ := hΔUlb.isPredictableProcess
    refine ⟨fun t ω ↦ 1 / (1 + D t ω), ?_, ?_⟩
    · have hm : Measurable fun x : ℝ ↦ 1 / (1 + x) :=
        measurable_const.div (measurable_const.add measurable_id)
      exact (hm.comp hD.measurable).stronglyMeasurable
    · filter_upwards [hΔD] with ω hω t
      simp only [W, hω]
  have hWlb : IsLocallyBoundedPredictable 𝓕 P W := by
    refine ⟨hWpred, fun _ _ ↦ ⊤, isLocalizingSequence_const_top 𝓕 P, fun _ ↦ ⟨1, ?_⟩⟩
    filter_upwards [hW01] with ω hω t _ _
    rw [abs_of_pos (hω t).1]
    exact (hω t).2
  obtain ⟨K', hK'⟩ := (exists_isPredictableIntegral_and_unique h𝓕 hKsem hWlb).1
  have hK'lm : IsLocalMartingale 𝓕 P K' := isLocalMartingale_predictableIntegral h𝓕 hKlm hK'
  obtain ⟨hK'sem, hK'₀⟩ := (exists_isPredictableIntegral_and_unique h𝓕 hKsem hWlb).2.2 K' hK'
  have hK'cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ K' t ω := by
    obtain ⟨N, A, hN⟩ := hK'sem
    filter_upwards [hN.indistinguishable, hN.isCadlag_martingale, hN.isCadlag_variation] with ω h1 h2 h3
    rw [show (fun t ↦ K' t ω) = fun t ↦ N t ω + A t ω from funext h1]
    exact h2.fun_add h3
  have hOne : IsPredictableIntegral 𝓕 P K (fun _ _ ↦ (1 : ℝ)) K := by
    obtain ⟨h0, h0'⟩ := Kallenberg.Internal.Martingale.ambientSpace_const 𝓕 (0 : ℝ≥0)
    have h0int := isPredictableIntegral_indicator_Ioi h𝓕 hKsem
      (isStoppingTime_const 𝓕 (0 : ℝ≥0)) (ξ := fun _ ↦ (1 : ℝ)) measurable_const
    have hpos : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t →
        {ω | ((0 : ℝ≥0) : WithTop ℝ≥0) < t}.indicator (fun _ ↦ (1 : ℝ)) ω = 1 := by
      filter_upwards with ω t ht
      rw [Set.indicator_of_mem]
      exact WithTop.coe_lt_coe.2 ht
    have hout : Indistinguishable P
        (fun t ω ↦ (1 : ℝ) * (K t ω - stoppedProcess K (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) t ω)) K := by
      filter_upwards [hK₀] with ω hω t
      have hstop : stoppedProcess K (fun _ ↦ ((0 : ℝ≥0) : WithTop ℝ≥0)) t ω = K 0 ω :=
        stoppedProcess_eq_of_ge (WithTop.coe_le_coe.2 zero_le)
      rw [one_mul, hstop, hω, sub_zero]
    have hpred : IsPredictableProcess 𝓕 P (fun _ _ ↦ (1 : ℝ)) :=
      ⟨fun _ _ ↦ 1, stronglyMeasurable_const, .refl P _⟩
    exact IsPredictableIntegral.congr h𝓕 h0int (.refl P K) hpred hpos hout
  have hdiff : IsPredictableIntegral 𝓕 P K (fun t ω ↦ 1 - W t ω) (fun t ω ↦ K t ω - K' t ω) := by
    have hlin := (isPredictableIntegral_linear h𝓕 hOne hK' hK' 1 (-1)).1
    have hpred : IsPredictableProcess 𝓕 P (fun t ω ↦ 1 - W t ω) := by
      convert hlin.1.isPredictableProcess using 1
      funext t ω
      ring
    exact IsPredictableIntegral.congr h𝓕 hlin (.refl P K) hpred
      (.of_forall fun ω t _ ↦ by ring) (.of_forall fun ω t ↦ by ring)
  let J : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑' s : Set.Iic t,
    pathJump (fun r ↦ U r ω) (s : ℝ≥0) * pathJump (fun r ↦ K r ω) (s : ℝ≥0)
  have hJint : IsPredictableIntegral 𝓕 P K (fun t ω ↦ pathJump (fun s ↦ U s ω) t) J :=
    ((isPredictableIntegral_pathJump h𝓕 hKsem hUpred hUcad hUfv J).2).2 (.refl P J)
  have hJcov : IsOptionalCovariation 𝓕 P U K J :=
    ((isPredictableIntegral_pathJump h𝓕 hKsem hUpred hUcad hUfv J).1).1 hJint
  have hchain : IsPredictableIntegral 𝓕 P J W (fun t ω ↦ K t ω - K' t ω) := by
    refine (isPredictableIntegral_chain_rule h𝓕 hWlb hJint _).2 ?_
    have hpred : IsPredictableProcess 𝓕 P
        (fun t ω ↦ W t ω * pathJump (fun s ↦ U s ω) t) :=
      isPredictableProcess_mul hWpred hΔUlb.isPredictableProcess
    refine IsPredictableIntegral.congr h𝓕 hdiff (.refl P K) hpred ?_ (.refl P _)
    filter_upwards [hUmono] with ω hω t _
    have hy : 0 ≤ pathJump (fun s ↦ U s ω) t := pathJump_nonneg_of_monotone hω t
    dsimp only [W]
    field_simp [show 1 + pathJump (fun s ↦ U s ω) t ≠ 0 by linarith]
    ring
  obtain ⟨hJa, hJcad, hJ₀, hJfv⟩ :=
    (exists_isOptionalCovariation_and_unique h𝓕
      ((isSemimartingale_of_isLocalMartingale_and_linear h𝓕).2.1 U
        (stronglyAdapted_of_indistinguishable h𝓕 hUpred.choose_spec.1.stronglyAdapted
          hUpred.choose_spec.2.symm).adapted hUcad hUfv) hKsem).2.2 J hJcov
  have hdiffFV : Indistinguishable P (fun t ω ↦ K t ω - K' t ω) (finiteVariationIntegral W J) := by
    have hJad : Adapted 𝓕 J := hJa
    exact ((isPredictableIntegral_iff_isL2MartingaleIntegral_and_iff_indistinguishable
      h𝓕 hWlb).2 J _ hJad hJcad hJfv).1 hchain
  have hK'jump : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ K' s ω) t =
      W t ω * pathJump (fun s ↦ K s ω) t := ae_pathJump_predictableIntegral h𝓕 hK'
  have hΔQ : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ Q s ω) t =
      pathJump (fun s ↦ M s ω) t * pathJump (fun s ↦ M s ω) t := ae_pathJump_optionalCovariation h𝓕 hQ
  have hjumpGt : ∀ᵐ ω ∂P, ∀ t, -1 < pathJump (fun s ↦ K' s ω) t := by
    filter_upwards [hcad, hQcad, hRcad, hUmono, hW01, hK'jump, hΔQ, hc]
      with ω hMc hQc hRc hUm hW hKj hQj hj t
    have hLj : pathJump (fun s ↦ L s ω) t = pathJump (fun s ↦ Q s ω) t - pathJump (fun s ↦ R s ω) t := by
      simpa only [L, one_mul, neg_one_mul, sub_eq_add_neg] using pathJump_linear hQc hRc 1 (-1) t
    have hKj0 : pathJump (fun s ↦ K s ω) t = pathJump (fun s ↦ M s ω) t +
        g * (pathJump (fun s ↦ Q s ω) t - pathJump (fun s ↦ R s ω) t) := by
      have h := pathJump_linear hMc (hQc.fun_sub hRc) 1 g t
      simpa only [K, L, hLj, one_mul] using h
    have hUj : pathJump (fun s ↦ U s ω) t = g * pathJump (fun s ↦ R s ω) t := by
      have h := pathJump_linear hRc hRc g 0 t
      simpa only [U, zero_mul, add_zero] using h
    have hy : 0 ≤ pathJump (fun s ↦ U s ω) t := pathJump_nonneg_of_monotone hUm t
    have hexp := (continuousOn_exponentCoeff_and_exp_le.2.2.2 c
      (pathJump (fun s ↦ M s ω) t) (hj t)).2
    have hnum : 0 < 1 + pathJump (fun s ↦ M s ω) t +
        g * pathJump (fun s ↦ M s ω) t ^ 2 := by
      simpa only [g] using (Real.exp_pos (pathJump (fun s ↦ M s ω) t)).trans_le hexp
    rw [hKj t, hKj0, hQj t]
    have hden : 1 + pathJump (fun s ↦ U s ω) t ≠ 0 := by linarith
    have hid : 1 + W t ω * (pathJump (fun s ↦ M s ω) t +
        g * (pathJump (fun s ↦ M s ω) t * pathJump (fun s ↦ M s ω) t -
          pathJump (fun s ↦ R s ω) t)) =
        (1 + pathJump (fun s ↦ M s ω) t + g * pathJump (fun s ↦ M s ω) t ^ 2) /
          (1 + pathJump (fun s ↦ U s ω) t) := by
      dsimp only [W]
      rw [hUj]
      have hden' : 1 + g * pathJump (fun s ↦ R s ω) t ≠ 0 := by
        rw [← hUj]
        exact hden
      field_simp [hden']
      ring
    have hpos := div_pos hnum (show 0 < 1 + pathJump (fun s ↦ U s ω) t by linarith)
    rw [← hid] at hpos
    linarith
  have hjumpLe : ∀ᵐ ω ∂P, ∀ t, -1 ≤ pathJump (fun s ↦ K' s ω) t :=
    hjumpGt.mono fun ω h t ↦ (h t).le
  obtain ⟨CML, hCML⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hMsem hLsem).1
  obtain ⟨CLL, hCLL⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hLsem hLsem).1
  have hKM : IsOptionalCovariation 𝓕 P K M (fun t ω ↦ Q t ω + g * CML t ω) := by
    have h := isOptionalCovariation_linear h𝓕 hQ (isOptionalCovariation_comm.1 hCML) 1 g
    exact IsOptionalCovariation.congr h𝓕 h (.of_forall fun ω t ↦ by simp [K, L]) (.refl P M)
      (.of_forall fun ω t ↦ by ring)
  have hKL : IsOptionalCovariation 𝓕 P K L (fun t ω ↦ CML t ω + g * CLL t ω) := by
    have h := isOptionalCovariation_linear h𝓕 hCML hCLL 1 g
    exact IsOptionalCovariation.congr h𝓕 h
      (.of_forall fun ω t ↦ by simp [K, L]) (.refl P L) (.of_forall fun ω t ↦ by ring)
  have hCK0 : IsOptionalCovariation 𝓕 P K K (fun t ω ↦
      (Q t ω + g * CML t ω) + g * (CML t ω + g * CLL t ω)) := by
    have h := isOptionalCovariation_linear h𝓕
      (isOptionalCovariation_comm.1 hKM) (isOptionalCovariation_comm.1 hKL) 1 g
    exact IsOptionalCovariation.congr h𝓕 h
      (.of_forall fun ω t ↦ by simp [K, L]) (.refl P K) (.of_forall fun ω t ↦ by ring)
  let CK : ℝ≥0 → Ω → ℝ := fun t ω ↦ Q t ω + (2 * g) * CML t ω + (g * g) * CLL t ω
  have hCK : IsOptionalCovariation 𝓕 P K K CK := by
    refine IsOptionalCovariation.congr h𝓕 hCK0 (.refl P K) (.refl P K) ?_
    exact .of_forall fun ω t ↦ by simp only [CK]; ring
  let CK' : ℝ≥0 → Ω → ℝ := finiteVariationIntegral (fun t ω ↦ W t ω * W t ω) CK
  have hW2lb : IsLocallyBoundedPredictable 𝓕 P (fun t ω ↦ W t ω * W t ω) :=
    IsLocallyBoundedPredictable.mul hWlb hWlb
  obtain ⟨hCKa, hCKcad, hCK₀, hCKfv⟩ :=
    (exists_isOptionalCovariation_and_unique h𝓕 hKsem hKsem).2.2 CK hCK
  let C1 : ℝ≥0 → Ω → ℝ := finiteVariationIntegral W CK
  have hC1 : IsOptionalCovariation 𝓕 P K' K C1 :=
    isOptionalCovariation_predictableIntegral h𝓕 hK' hCK
  let C2 : ℝ≥0 → Ω → ℝ := finiteVariationIntegral W C1
  have hC2 : IsOptionalCovariation 𝓕 P K' K' C2 :=
    isOptionalCovariation_predictableIntegral h𝓕 hK' (isOptionalCovariation_comm.1 hC1)
  have hCeq : Indistinguishable P C2 CK' := by
    filter_upwards [hCKcad, hCKfv, ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hWlb,
      ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hW2lb]
      with ω hc hv hWi hW2i t
    exact pathIntegral_pathIntegral hv hc.isRightContinuous (hWi _ hv hc.isRightContinuous)
      (hW2i _ hv hc.isRightContinuous t)
  have hCK' : IsOptionalCovariation 𝓕 P K' K' CK' :=
    IsOptionalCovariation.congr h𝓕 hC2 (.refl P K') (.refl P K') hCeq
  obtain ⟨hZs, hZn, hZ₀⟩ := supermartingale_doleansExponential_of_neg_one_le_pathJump
    h𝓕 hK'lm hK'₀ hjumpLe hCK'
  have hform := ae_doleansExponential_eq_exp_add_tsum_of_neg_one_lt_pathJump
    h𝓕 hjumpGt hCK'
  obtain ⟨hCMLa, hCMLcad, hCML₀, hCMLfv⟩ :=
    (exists_isOptionalCovariation_and_unique h𝓕 hMsem hLsem).2.2 CML hCML
  obtain ⟨hCLLa, hCLLcad, hCLL₀, hCLLfv⟩ :=
    (exists_isOptionalCovariation_and_unique h𝓕 hLsem hLsem).2.2 CLL hCLL
  have hCMLsum := ae_optionalCovariation_eq_tsum h𝓕 hLfv hCML
  have hCLLsum := ae_optionalCovariation_eq_tsum h𝓕 hLfv hCLL
  have hCMLjump := ae_pathJump_optionalCovariation h𝓕 hCML
  have hCLLjump := ae_pathJump_optionalCovariation h𝓕 hCLL
  have hcontCK : ∀ᵐ ω ∂P, ∀ t, finiteVariationContinuousPart CK t ω =
      finiteVariationContinuousPart Q t ω := by
    filter_upwards [hQcad, hCMLcad, hCLLcad, hQfv, hCMLfv, hCLLfv,
      hCMLsum, hCLLsum, hCMLjump, hCLLjump]
      with ω hQc hMLc hLLc hQv hMLv hLLv hMLsum hLLsum hMLj hLLj t
    have hQs : Summable fun s : Set.Iic t ↦ pathJump (fun r ↦ Q r ω) (s : ℝ≥0) := by
      have h := summable_abs_pathJump hQv hQc.isRightContinuous t
      have hn : Summable fun s : Set.Iic t ↦ ‖pathJump (fun r ↦ Q r ω) (s : ℝ≥0)‖ := by
        simpa only [Real.norm_eq_abs] using h
      exact hn.of_norm
    have hMLs : Summable fun s : Set.Iic t ↦ pathJump (fun r ↦ CML r ω) (s : ℝ≥0) := by
      have h := summable_abs_pathJump hMLv hMLc.isRightContinuous t
      have hn : Summable fun s : Set.Iic t ↦ ‖pathJump (fun r ↦ CML r ω) (s : ℝ≥0)‖ := by
        simpa only [Real.norm_eq_abs] using h
      exact hn.of_norm
    have hLLs : Summable fun s : Set.Iic t ↦ pathJump (fun r ↦ CLL r ω) (s : ℝ≥0) := by
      have h := summable_abs_pathJump hLLv hLLc.isRightContinuous t
      have hn : Summable fun s : Set.Iic t ↦ ‖pathJump (fun r ↦ CLL r ω) (s : ℝ≥0)‖ := by
        simpa only [Real.norm_eq_abs] using h
      exact hn.of_norm
    have hMLzero : finiteVariationContinuousPart CML t ω = 0 :=
      continuousPart_eq_zero_of_eq_tsum (fun u ↦ (hMLsum u).2) hMLj t
    have hLLzero : finiteVariationContinuousPart CLL t ω = 0 :=
      continuousPart_eq_zero_of_eq_tsum (fun u ↦ (hLLsum u).2) hLLj t
    have hAcad : IsCadlag fun u ↦ Q u ω + (2 * g) * CML u ω :=
      hQc.fun_add (hMLc.continuous_comp (continuous_const.mul continuous_id))
    have hCKj (s : ℝ≥0) : pathJump (fun r ↦ CK r ω) s =
        (pathJump (fun r ↦ Q r ω) s + (2 * g) * pathJump (fun r ↦ CML r ω) s) +
          (g * g) * pathJump (fun r ↦ CLL r ω) s := by
      have h1 := pathJump_linear hQc hMLc 1 (2 * g) s
      have h2 := pathJump_linear hAcad hLLc 1 (g * g) s
      have h1' : pathJump (fun u ↦ Q u ω + (2 * g) * CML u ω) s =
          pathJump (fun r ↦ Q r ω) s + (2 * g) * pathJump (fun r ↦ CML r ω) s := by
        simpa only [one_mul] using h1
      rw [h1'] at h2
      simpa only [CK, one_mul] using h2
    have hsplit : (∑' s : Set.Iic t, pathJump (fun r ↦ CK r ω) (s : ℝ≥0)) =
        ((∑' s : Set.Iic t, pathJump (fun r ↦ Q r ω) (s : ℝ≥0)) +
          (2 * g) * ∑' s : Set.Iic t, pathJump (fun r ↦ CML r ω) (s : ℝ≥0)) +
          (g * g) * ∑' s : Set.Iic t, pathJump (fun r ↦ CLL r ω) (s : ℝ≥0) := by
      have hj : (∑' s : Set.Iic t, pathJump (fun r ↦ CK r ω) (s : ℝ≥0)) =
          ∑' s : Set.Iic t, ((pathJump (fun r ↦ Q r ω) (s : ℝ≥0) +
            (2 * g) * pathJump (fun r ↦ CML r ω) (s : ℝ≥0)) +
            (g * g) * pathJump (fun r ↦ CLL r ω) (s : ℝ≥0)) :=
        tsum_congr fun s ↦ hCKj (s : ℝ≥0)
      rw [hj, Summable.tsum_add (hQs.add ((hMLs).mul_left (2 * g))) ((hLLs).mul_left (g * g)),
        Summable.tsum_add hQs ((hMLs).mul_left (2 * g)), tsum_mul_left, tsum_mul_left]
    change CK t ω - (∑' s : Set.Iic t, pathJump (fun r ↦ CK r ω) (s : ℝ≥0)) = _
    rw [hsplit]
    simp only [finiteVariationContinuousPart] at hMLzero hLLzero
    dsimp only [CK]
    change _ = Q t ω - ∑' s : Set.Iic t, pathJump (fun r ↦ Q r ω) (s : ℝ≥0)
    linear_combination (2 * g) * hMLzero + (g * g) * hLLzero
  have hcontCK' : ∀ᵐ ω ∂P, ∀ t, finiteVariationContinuousPart CK' t ω =
      finiteVariationContinuousPart Q t ω := by
    filter_upwards [hcontCK, hCKcad, hCKfv,
      ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hW2lb,
      hQcad, hQfv, hQ₀, hUcad] with ω hcont hCKc hCKv hW2i hQc hQv hQ0 hUc t
    rw [continuousPart_finiteVariationIntegral hCKv hCKc.isRightContinuous
      (fun u ↦ hW2i _ hCKv hCKc.isRightContinuous u) t,
      show (fun s ↦ finiteVariationContinuousPart CK s ω) =
        (fun s ↦ finiteVariationContinuousPart Q s ω) from funext hcont]
    have hall := continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum
      hQv hQc.isRightContinuous
    have hQccont : Continuous fun u ↦ finiteVariationContinuousPart Q u ω := hall.2.1
    have hQcfv : LocallyBoundedVariationOn (fun u ↦ finiteVariationContinuousPart Q u ω) Set.univ :=
      hall.2.2.2.1
    have hQc0 : finiteVariationContinuousPart Q 0 ω = 0 := by rw [hall.2.2.1, hQ0]
    have hcount : Set.Countable {s : ℝ≥0 | W s ω * W s ω ≠ 1} := by
      refine Set.Countable.mono ?_ (Kallenberg.Internal.LevyProcesses.countable_setOf_pathJump_ne_zero hUc)
      intro s hs hUj
      apply hs
      simp [W, hUj]
    let μ : Measure ℝ≥0 := pathVariationMeasure fun u ↦ finiteVariationContinuousPart Q u ω
    have hSμ : μ {s : ℝ≥0 | W s ω * W s ω ≠ 1} = 0 := by
      rw [← Set.biUnion_of_singleton {s : ℝ≥0 | W s ω * W s ω ≠ 1}]
      exact (measure_biUnion_null_iff hcount).2 fun s _ ↦
        pathVariationMeasure_singleton hQcfv hQccont s
    have hμr : (μ.restrict (Set.Ioc 0 t)) {s : ℝ≥0 | ¬W s ω * W s ω = 1} = 0 := by
      have hle : (μ.restrict (Set.Ioc 0 t)) {s : ℝ≥0 | ¬W s ω * W s ω = 1} ≤
          μ {s : ℝ≥0 | W s ω * W s ω ≠ 1} := by
        simpa only [ne_eq] using
          (Measure.restrict_le_self (μ := μ) (s := Set.Ioc 0 t)) {s : ℝ≥0 | ¬W s ω * W s ω = 1}
      exact le_antisymm (hle.trans_eq hSμ) zero_le
    have hae : (fun s ↦ W s ω * W s ω) =ᵐ[μ.restrict (Set.Ioc 0 t)] 1 := by
      change ∀ᵐ s ∂μ.restrict (Set.Ioc 0 t), W s ω * W s ω = 1
      rw [ae_iff]
      exact hμr
    change pathIntegral (fun s ↦ W s ω * W s ω)
      (fun s ↦ finiteVariationContinuousPart Q s ω) t = finiteVariationContinuousPart Q t ω
    rw [pathIntegral_congr_ae hQcfv hQccont.isRightContinuous hae]
    change pathIntegral (fun _ : ℝ≥0 ↦ (1 : ℝ))
      (fun s ↦ finiteVariationContinuousPart Q s ω) t = finiteVariationContinuousPart Q t ω
    rw [pathIntegral_one hQcfv hQccont.isRightContinuous t, hQc0, sub_zero]
  have hdiffGood : ∀ᵐ ω ∂P,
      (∀ t, K' t ω = K t ω - ∑' s : Set.Iic t,
        (1 - W (s : ℝ≥0) ω) * pathJump (fun r ↦ K r ω) (s : ℝ≥0)) ∧
      (∀ t, Summable fun s : Set.Iic t ↦
        |(1 - W s.1 ω) * pathJump (fun r ↦ K r ω) s.1|) := by
    have hJsum := ae_optionalCovariation_eq_tsum h𝓕 hUfv (isOptionalCovariation_comm.1 hJcov)
    filter_upwards [hdiffFV, hJcad, hJfv, ae_pathJump_optionalCovariation h𝓕 hJcov,
      ae_integrableOn_pathVariationMeasure_of_isLocallyBoundedPredictable hWlb,
      hJsum, hUmono] with ω hdiff hJc hJv hJj hWi hJsum hUm
    have hWid (s : ℝ≥0) : 1 - W s ω = W s ω * pathJump (fun r ↦ U r ω) s := by
      have hy : 0 ≤ pathJump (fun r ↦ U r ω) s := pathJump_nonneg_of_monotone hUm s
      dsimp only [W]
      field_simp [show 1 + pathJump (fun r ↦ U r ω) s ≠ 0 by linarith]
      ring
    have hJcont (t : ℝ≥0) : finiteVariationContinuousPart J t ω = 0 :=
      continuousPart_eq_zero_of_eq_tsum (fun u ↦ rfl) hJj t
    have hFV (t : ℝ≥0) : finiteVariationIntegral W J t ω =
        ∑' s : Set.Iic t, W (s : ℝ≥0) ω *
          (pathJump (fun r ↦ U r ω) (s : ℝ≥0) * pathJump (fun r ↦ K r ω) (s : ℝ≥0)) := by
      have h1 := (continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum
        hJv hJc.isRightContinuous).2.2.2.2 (fun s ↦ W s ω) t
        (hWi _ hJv hJc.isRightContinuous t)
      change pathIntegral (fun s ↦ W s ω) (fun s ↦ J s ω) t = _
      rw [h1]
      have hzero : (fun s ↦ finiteVariationContinuousPart J s ω) = fun _ ↦ (0 : ℝ) :=
        funext hJcont
      rw [hzero]
      simp only [pathIntegral, pathVariation_const, pathMeasure_const, Measure.restrict_zero,
        integral_zero_measure, sub_zero, zero_add]
      exact tsum_congr fun s ↦ by rw [hJj (s : ℝ≥0)]
    constructor
    · intro t
      have h := hdiff t
      rw [hFV] at h
      have hsum : (∑' s : Set.Iic t, W (s : ℝ≥0) ω *
          (pathJump (fun r ↦ U r ω) (s : ℝ≥0) * pathJump (fun r ↦ K r ω) (s : ℝ≥0))) =
          ∑' s : Set.Iic t, (1 - W (s : ℝ≥0) ω) * pathJump (fun r ↦ K r ω) (s : ℝ≥0) := by
        exact tsum_congr fun s ↦ by
          calc
            W (s : ℝ≥0) ω * (pathJump (fun r ↦ U r ω) (s : ℝ≥0) *
                pathJump (fun r ↦ K r ω) (s : ℝ≥0)) =
                (W (s : ℝ≥0) ω * pathJump (fun r ↦ U r ω) (s : ℝ≥0)) *
                  pathJump (fun r ↦ K r ω) (s : ℝ≥0) := by ring
            _ = _ := by rw [← hWid (s : ℝ≥0)]
      rw [hsum] at h
      linarith
    · intro t
      have hmajor : Summable fun s : Set.Iic t ↦
          |pathJump (fun r ↦ U r ω) (s : ℝ≥0) * pathJump (fun r ↦ K r ω) (s : ℝ≥0)| := by
        refine (hJsum t).1.congr fun s ↦ ?_
        rw [abs_mul, abs_mul]
        ring
      refine Summable.of_nonneg_of_le (fun s ↦ abs_nonneg _) (fun s ↦ ?_) hmajor
      have hWle : |W (s : ℝ≥0) ω| ≤ 1 := by
        have hy : 0 ≤ pathJump (fun r ↦ U r ω) (s : ℝ≥0) :=
          pathJump_nonneg_of_monotone hUm (s : ℝ≥0)
        rw [abs_of_pos (div_pos zero_lt_one (by linarith : 0 < 1 + pathJump (fun r ↦ U r ω) (s : ℝ≥0)))]
        exact (div_le_one (by linarith)).2 (by linarith)
      calc
        |(1 - W (s : ℝ≥0) ω) * pathJump (fun r ↦ K r ω) (s : ℝ≥0)| =
            |W (s : ℝ≥0) ω * (pathJump (fun r ↦ U r ω) (s : ℝ≥0) *
              pathJump (fun r ↦ K r ω) (s : ℝ≥0))| := by
          rw [hWid (s : ℝ≥0)]
          congr 1
          ring
        _ = |W (s : ℝ≥0) ω| * |pathJump (fun r ↦ U r ω) (s : ℝ≥0) *
              pathJump (fun r ↦ K r ω) (s : ℝ≥0)| := abs_mul _ _
        _ ≤ 1 * |pathJump (fun r ↦ U r ω) (s : ℝ≥0) *
              pathJump (fun r ↦ K r ω) (s : ℝ≥0)| :=
          mul_le_mul_of_nonneg_right hWle (abs_nonneg _)
        _ = _ := one_mul _
  let Z : ℝ≥0 → Ω → ℝ := doleansExponential K' CK'
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ Real.exp (M t ω - g * R t ω)
  let E : ℝ≥0 → Ω → ℝ := fun t ω ↦ Y t ω / Z t ω
  let B : Ω → ℝ≥0 → ℝ := fun ω t ↦
    -(g - 1 / 2) * finiteVariationContinuousPart Q t ω +
      ∑' s : Set.Iic t, (pathJump (fun r ↦ M r ω) (s : ℝ≥0) -
        pathJump (fun r ↦ U r ω) (s : ℝ≥0) -
        Real.log (1 + pathJump (fun r ↦ K' r ω) (s : ℝ≥0)))
  have hRsa : StronglyAdapted 𝓕 R := by
    obtain ⟨R', hR', hRR'⟩ := hR.isPredictableProcess
    exact stronglyAdapted_of_indistinguishable h𝓕 hR'.stronglyAdapted hRR'.symm
  have hYsa : StronglyAdapted 𝓕 Y := by
    intro t
    exact (((hM.stronglyAdapted t).measurable.sub
      ((hRsa t).measurable.const_mul g)).exp).stronglyMeasurable
  have hEa : Adapted 𝓕 E := fun t ↦ (hYsa t).measurable.div (hZs.stronglyAdapted t).measurable
  have hgood : ∀ᵐ ω ∂P, (∀ t, E t ω = Real.exp (B ω t)) ∧ Antitone (B ω) ∧
      (∀ t, B ω t ≤ 0) ∧ ∀ t, 0 < Z t ω := by
    filter_upwards [hform, hdiffGood, hcontCK', hQmono, hQcad, hQfv, hQ₀,
      hK'jump, hΔQ, hc, hcad, hRcad, hUmono, hKcad, ae_tsum_sq_pathJump_le h𝓕 hQ]
      with ω hform hdiff hcont hQm hQc hQv hQ0 hKj hQj hj hMc hRc hUm hKc hsq
    have hQcm : Monotone fun t ↦ finiteVariationContinuousPart Q t ω :=
      monotone_finiteVariationContinuousPart hQm hQc.isRightContinuous
    have hQc0 : finiteVariationContinuousPart Q 0 ω = 0 := by
      rw [(continuous_finiteVariationContinuousPart_and_pathIntegral_eq_add_tsum
        hQv hQc.isRightContinuous).2.2.1, hQ0]
    have hQcn (t : ℝ≥0) : 0 ≤ finiteVariationContinuousPart Q t ω := by
      have h := hQcm (zero_le : (0 : ℝ≥0) ≤ t)
      change finiteVariationContinuousPart Q 0 ω ≤ finiteVariationContinuousPart Q t ω at h
      rwa [hQc0] at h
    have hL (t : ℝ≥0) : Summable fun s : Set.Iic t ↦
        Real.log (1 + pathJump (fun r ↦ K' r ω) (s : ℝ≥0)) -
          pathJump (fun r ↦ K' r ω) (s : ℝ≥0) := by
      have hn : Summable fun s : Set.Iic t ↦
          ‖Real.log (1 + pathJump (fun r ↦ K' r ω) (s : ℝ≥0)) -
            pathJump (fun r ↦ K' r ω) (s : ℝ≥0)‖ := by
        simpa only [Real.norm_eq_abs] using (hform t).2
      exact hn.of_norm
    have hS (t : ℝ≥0) : Summable fun s : Set.Iic t ↦
        (1 - W (s : ℝ≥0) ω) * pathJump (fun r ↦ K r ω) (s : ℝ≥0) := by
      have hn : Summable fun s : Set.Iic t ↦
          ‖(1 - W (s : ℝ≥0) ω) * pathJump (fun r ↦ K r ω) (s : ℝ≥0)‖ := by
        simpa only [Real.norm_eq_abs] using hdiff.2 t
      exact hn.of_norm
    have hKj0 (s : ℝ≥0) : pathJump (fun r ↦ K r ω) s = pathJump (fun r ↦ M r ω) s +
        g * (pathJump (fun r ↦ Q r ω) s - pathJump (fun r ↦ R r ω) s) := by
      have hLj : pathJump (fun r ↦ L r ω) s =
          pathJump (fun r ↦ Q r ω) s - pathJump (fun r ↦ R r ω) s := by
        simpa only [L, one_mul, neg_one_mul, sub_eq_add_neg] using
          pathJump_linear hQc hRc 1 (-1) s
      have h := pathJump_linear hMc (hQc.fun_sub hRc) 1 g s
      simpa only [K, L, hLj, one_mul] using h
    have hUj (s : ℝ≥0) : pathJump (fun r ↦ U r ω) s = g * pathJump (fun r ↦ R r ω) s := by
      have h := pathJump_linear hRc hRc g 0 s
      simpa only [U, zero_mul, add_zero] using h
    have hDsum (t : ℝ≥0) : Summable fun s : Set.Iic t ↦
        (pathJump (fun r ↦ M r ω) (s : ℝ≥0) - pathJump (fun r ↦ U r ω) (s : ℝ≥0) -
          Real.log (1 + pathJump (fun r ↦ K' r ω) (s : ℝ≥0))) := by
      refine (((hL t).neg.add (hS t)).sub ((hsq t).1.mul_left g)).congr fun s ↦ ?_
      rw [hKj, hKj0, hQj, hUj]
      ring
    have hDabs (t : ℝ≥0) : Summable fun s : Set.Iic t ↦
        |pathJump (fun r ↦ M r ω) (s : ℝ≥0) - pathJump (fun r ↦ U r ω) (s : ℝ≥0) -
          Real.log (1 + pathJump (fun r ↦ K' r ω) (s : ℝ≥0))| := (hDsum t).abs
    have hDn (s : ℝ≥0) : pathJump (fun r ↦ M r ω) s - pathJump (fun r ↦ U r ω) s -
        Real.log (1 + pathJump (fun r ↦ K' r ω) s) ≤ 0 := by
      have hy : 0 ≤ pathJump (fun r ↦ U r ω) s := pathJump_nonneg_of_monotone hUm s
      have hexp := (continuousOn_exponentCoeff_and_exp_le.2.2.2 c
        (pathJump (fun r ↦ M r ω) s) (hj s)).2
      have hnum : 0 < 1 + pathJump (fun r ↦ M r ω) s +
          g * pathJump (fun r ↦ M r ω) s ^ 2 := by
        simpa only [g] using (Real.exp_pos (pathJump (fun r ↦ M r ω) s)).trans_le hexp
      have hden : 0 < 1 + pathJump (fun r ↦ U r ω) s := by linarith
      have hid : 1 + W s ω * (pathJump (fun r ↦ M r ω) s +
          g * (pathJump (fun r ↦ M r ω) s * pathJump (fun r ↦ M r ω) s -
            pathJump (fun r ↦ R r ω) s)) =
          (1 + pathJump (fun r ↦ M r ω) s + g * pathJump (fun r ↦ M r ω) s ^ 2) /
            (1 + pathJump (fun r ↦ U r ω) s) := by
        dsimp only [W]
        rw [hUj]
        have hden' : 1 + g * pathJump (fun r ↦ R r ω) s ≠ 0 := by
          rw [← hUj]
          exact ne_of_gt hden
        field_simp [hden']
        ring
      have hlogid : Real.log (1 + pathJump (fun r ↦ K' r ω) s) =
          Real.log (1 + pathJump (fun r ↦ M r ω) s + g * pathJump (fun r ↦ M r ω) s ^ 2) -
            Real.log (1 + pathJump (fun r ↦ U r ω) s) := by
        rw [hKj s, hKj0, hQj s, hid, Real.log_div (ne_of_gt hnum) (ne_of_gt hden)]
      have hxlog : pathJump (fun r ↦ M r ω) s ≤
          Real.log (1 + pathJump (fun r ↦ M r ω) s + g * pathJump (fun r ↦ M r ω) s ^ 2) := by
        refine (Real.le_log_iff_exp_le hnum).2 ?_
        simpa only [g] using hexp
      have hylog := Real.log_le_sub_one_of_pos hden
      rw [hlogid]
      linarith
    have hDanti : Antitone fun (t : ℝ≥0) ↦ ∑' s : Set.Iic t,
        (pathJump (fun r ↦ M r ω) (s : ℝ≥0) - pathJump (fun r ↦ U r ω) (s : ℝ≥0) -
          Real.log (1 + pathJump (fun r ↦ K' r ω) (s : ℝ≥0))) :=
      antitone_tsum_Iic_of_nonpos hDn hDsum
    have hBanti : Antitone (B ω) := by
      intro s t hst
      have ha : 0 ≤ g - 1 / 2 := sub_nonneg.mpr hg
      have h1 : -(g - 1 / 2) * finiteVariationContinuousPart Q t ω ≤
          -(g - 1 / 2) * finiteVariationContinuousPart Q s ω := by
        have h2 := mul_le_mul_of_nonneg_left (hQcm hst) ha
        linarith
      have h2 := hDanti hst
      dsimp only [B]
      linarith
    have hBn : ∀ t, B ω t ≤ 0 := by
      intro t
      have ha : 0 ≤ g - 1 / 2 := sub_nonneg.mpr hg
      have h1 : -(g - 1 / 2) * finiteVariationContinuousPart Q t ω ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (hQcn t)
      have h2 : (∑' s : Set.Iic t, (pathJump (fun r ↦ M r ω) (s : ℝ≥0) -
          pathJump (fun r ↦ U r ω) (s : ℝ≥0) -
          Real.log (1 + pathJump (fun r ↦ K' r ω) (s : ℝ≥0)))) ≤ 0 :=
        tsum_nonpos fun s ↦ hDn (s : ℝ≥0)
      dsimp only [B]
      linarith
    have hDform (t : ℝ≥0) :
        (∑' s : Set.Iic t, (pathJump (fun r ↦ M r ω) (s : ℝ≥0) -
          pathJump (fun r ↦ U r ω) (s : ℝ≥0) -
          Real.log (1 + pathJump (fun r ↦ K' r ω) (s : ℝ≥0)))) =
        -(∑' s : Set.Iic t, (Real.log (1 + pathJump (fun r ↦ K' r ω) (s : ℝ≥0)) -
          pathJump (fun r ↦ K' r ω) (s : ℝ≥0))) +
        (∑' s : Set.Iic t, (1 - W (s : ℝ≥0) ω) * pathJump (fun r ↦ K r ω) (s : ℝ≥0)) -
        g * ∑' s : Set.Iic t, pathJump (fun r ↦ M r ω) (s : ℝ≥0) ^ 2 := by
      calc
        _ = ∑' s : Set.Iic t, (-(Real.log (1 + pathJump (fun r ↦ K' r ω) (s : ℝ≥0)) -
              pathJump (fun r ↦ K' r ω) (s : ℝ≥0)) +
            (1 - W (s : ℝ≥0) ω) * pathJump (fun r ↦ K r ω) (s : ℝ≥0) -
            g * pathJump (fun r ↦ M r ω) (s : ℝ≥0) ^ 2) := tsum_congr fun s ↦ by
          rw [hKj, hKj0, hQj, hUj]
          ring
        _ = (∑' s : Set.Iic t, (-(Real.log (1 + pathJump (fun r ↦ K' r ω) (s : ℝ≥0)) -
              pathJump (fun r ↦ K' r ω) (s : ℝ≥0)) +
            (1 - W (s : ℝ≥0) ω) * pathJump (fun r ↦ K r ω) (s : ℝ≥0))) -
            ∑' s : Set.Iic t, g * pathJump (fun r ↦ M r ω) (s : ℝ≥0) ^ 2 :=
          Summable.tsum_sub ((hL t).neg.add (hS t)) ((hsq t).1.mul_left g)
        _ = _ := by rw [Summable.tsum_add (hL t).neg (hS t), tsum_neg, tsum_mul_left]
    have hQcEq (t : ℝ≥0) : finiteVariationContinuousPart Q t ω = Q t ω -
        ∑' s : Set.Iic t, pathJump (fun r ↦ M r ω) (s : ℝ≥0) ^ 2 := by
      change Q t ω - (∑' s : Set.Iic t, pathJump (fun r ↦ Q r ω) (s : ℝ≥0)) = _
      congr 1
      exact tsum_congr fun s ↦ by rw [hQj (s : ℝ≥0), pow_two]
    have hEform : ∀ t, E t ω = Real.exp (B ω t) := by
      intro t
      have hZform := (hform t).1
      rw [hcont t] at hZform
      have hKrel := hdiff.1 t
      change Real.exp (M t ω - g * R t ω) / doleansExponential K' CK' t ω = Real.exp (B ω t)
      rw [hZform, ← Real.exp_sub]
      congr 1
      dsimp only [B]
      rw [hQcEq, hDform, hKrel]
      dsimp only [K, L, U]
      ring
    have hZpos : ∀ t, 0 < Z t ω := by
      intro t
      change 0 < doleansExponential K' CK' t ω
      rw [(hform t).1]
      exact Real.exp_pos _
    exact ⟨hEform, hBanti, hBn, hZpos⟩
  have hEanti : ∀ᵐ ω ∂P, Antitone fun t ↦ E t ω := by
    filter_upwards [hgood] with ω h
    intro s t hst
    change E t ω ≤ E s ω
    rw [h.1 s, h.1 t]
    exact Real.exp_le_exp.mpr (h.2.1 hst)
  have hE01 : ∀ᵐ ω ∂P, ∀ t, E t ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hgood] with ω h
    intro t
    rw [h.1 t]
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (h.2.2.1 t)⟩
  have hEZ : Supermartingale (fun t ω ↦ E t ω * Z t ω) 𝓕 P :=
    supermartingale_mul_of_antitone hZs (fun t ↦ hZn.mono fun ω h ↦ h t) hEa hEanti hE01
  have hEq : Indistinguishable P (fun t ω ↦ E t ω * Z t ω) Y := by
    filter_upwards [hgood] with ω h
    intro t
    simp only [E]
    exact div_mul_cancel₀ _ (ne_of_gt (h.2.2.2 t))
  exact hEZ.congr hYsa (fun t ↦ hEq.ae_eq_eval t)

/-- [kallenberg2021], Lemma 20.19, the process `Y`: a regular local martingale starting at zero with
jumps bounded by `c` has a predictable quadratic variation, and the exponential with its
predictable-bracket correction is a supermartingale for every version of that bracket. -/
theorem supermartingale_exp_sub_predictableCovariation (h𝓕 : 𝓕.IsCompleteFor P) {M : ℝ≥0 → Ω → ℝ}
    (hM : IsLocalMartingale 𝓕 P M) (hcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) (hM₀ : ∀ᵐ ω ∂P, M 0 ω = 0) {c : ℝ}
    (hc : ∀ᵐ ω ∂P, ∀ t, |pathJump (fun s ↦ M s ω) t| ≤ c) :
    (∃ R : ℝ≥0 → Ω → ℝ, IsPredictableCovariation 𝓕 P M M R) ∧ ∀ R : ℝ≥0 → Ω → ℝ,
      IsPredictableCovariation 𝓕 P M M R →
      Supermartingale (fun t ω ↦ Real.exp (M t ω - predictableExponentCoeff c * R t ω)) 𝓕 P := by
  refine ⟨exists_predictableCovariation_of_abs_pathJump_le h𝓕 hM hcad hM₀ hc, ?_⟩
  intro R hR
  exact supermartingale_exp_sub_predictableCovariation_of_isCadlag h𝓕 hM hcad hM₀ hc hR

end PredictableExponentialAssembly

end Kallenberg.Internal.Semimartingales
