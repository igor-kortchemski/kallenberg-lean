/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsExcursion
public import Kallenberg.Internal.LocalTime.ProcessCompositionIntegrands
public import Kallenberg.Internal.LocalTime.LeftSignOccupationMeasure
public import Kallenberg.Internal.LocalTime.SkorohodReflection
public import Kallenberg.LocalTime.TanakaFormula
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.Internal.BrownianCalculus.BrownianLinear
public import Kallenberg.Internal.BrownianCalculus.MartingaleMaps
public import Kallenberg.BrownianCalculus.TimeChange
public import Kallenberg.Internal.LevyProcesses.EuclideanLine
public import Kallenberg.Internal.Brownian.Suprema
public import Kallenberg.Internal.Brownian.Reflection
public import Kallenberg.Internal.Brownian.ArcsineLaw
import all Kallenberg.Internal.Brownian.ArcsineLaw

/-! # Auxiliary results: Lévy’s joint maximum identity

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.ReflectedMaximum`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LocalTime

open Kallenberg.Internal.StochasticCalculus

section Stochastic

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Corollary 29.3 (Lévy): let `L` be the local time at `0` of an `𝓕`-Brownian
motion `B`, and `M_t = sup_{s ≤ t} B_s`. Then the processes `(L, |B|)` and `(M, M - B)` have the
same law, as random elements of the space of all paths `ℝ≥0 → ℝ × ℝ`. The processes are those of one
and the same Brownian motion. -/
theorem identDistrib_localTime_abs_maxProcess_sub (h𝓕 : 𝓕.IsCompleteFor P) {B L : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) (hL : IsSemimartingaleLocalTime 𝓕 P B 0 L) :
    IdentDistrib (fun ω (t : ℝ≥0) ↦ (L t ω, |B t ω|)) (fun ω (t : ℝ≥0) ↦ (maxProcess B t ω, maxProcess B t ω - B t ω)) P P := by
  -- `B` is a continuous local martingale with `[B]_t = t`.
  obtain ⟨hB_lm, hB_cov⟩ := isCovariation_brownian hB hB𝓕
  -- A strongly adapted version `B'` of `B` with continuous paths everywhere.
  have hB_ad : StronglyAdapted 𝓕 B := fun s ↦ (hB𝓕.adapted s).stronglyMeasurable
  obtain ⟨B', hB'_ad, hB'_cont, hB'_ind⟩ :=
    Kallenberg.Internal.StochasticCalculus.exists_continuous_indistinguishable h𝓕 hB_ad hB.cont
  have hB'_lm : IsContinuousLocalMartingale 𝓕 P B' :=
    IsContinuousLocalMartingale.congr h𝓕 hB_lm hB'_ind
  have hB'_cov : IsCovariation 𝓕 P B' B' (fun s _ ↦ (s : ℝ)) :=
    IsCovariation.congr h𝓕 hB_cov hB'_ind hB'_ind (Indistinguishable.refl P _)
  -- The progressive version `V' = leftSign(B')` and its stochastic integral `I'`.
  let V' : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.leftSign (B' s ω)
  have hV'_prog : IsStronglyProgressive 𝓕 V' :=
    isStronglyProgressive_comp_of_continuous hB'_ad hB'_cont measurable_real_leftSign
  have hV'_mart : IsMartingaleIntegrand 𝓕 P B' V' :=
    Kallenberg.Internal.StochasticCalculus.isMartingaleIntegrand_of_bounded h𝓕 hB'_lm hV'_prog
      (Filter.Eventually.of_forall fun ω s ↦ ⟨1, fun r _ ↦ (abs_real_leftSign _).le⟩)
  obtain ⟨I', hI'_stoch, hI'_reg⟩ := exists_isStochasticIntegral h𝓕 hB'_lm hV'_mart
  have hI'_0 : ∀ ω, I' 0 ω = 0 := fun ω ↦ (hI'_reg ω).2
  -- Identify the integral `I` from `hL` with `I'`.
  have hL_orig : IsSemimartingaleLocalTime 𝓕 P B 0 L := hL
  obtain ⟨I, hI_sm, hL_ind⟩ := hL
  simp only [sub_zero] at hI_sm hL_ind
  have hI_sm_B' : IsSemimartingaleIntegral 𝓕 P B' (fun s ω ↦ Real.leftSign (B s ω)) I :=
    IsSemimartingaleIntegral.congr h𝓕 hI_sm hB'_ind (Indistinguishable.refl P I)
  have hV_eq : ∀ᵐ ω ∂P, ∀ s, Real.leftSign (B s ω) = V' s ω := by
    filter_upwards [hB'_ind] with ω hω s
    rw [hω s]
  have hI_sm_B'V' : IsSemimartingaleIntegral 𝓕 P B' V' I :=
    IsSemimartingaleIntegral.congr_integrand_ae_all hI_sm_B' hV_eq
  have hXdec : IsContinuousSemimartingaleDecomposition 𝓕 P B' B' (fun _ _ ↦ (0 : ℝ)) :=
    Kallenberg.Internal.BrownianCalculus.isContinuousSemimartingaleDecomposition_self hB'_lm
  have hAV' : IsVariationIntegrand 𝓕 P (fun _ _ ↦ (0 : ℝ)) V' := by
    refine ⟨hV'_prog, ?_⟩
    filter_upwards with ω s
    rw [Kallenberg.Internal.StochasticCalculus.pathVariationMeasure_const 0]
    simp
  have hI_ind0 : Indistinguishable P I
      fun s ω ↦ I' s ω + finiteVariationIntegral V' (fun _ _ ↦ (0 : ℝ)) s ω :=
    (isSemimartingaleIntegral_iff_of_decomposition h𝓕 hXdec hI'_stoch hAV'
      (Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl)
      (Y := I) (I' := I')).mp hI_sm_B'V'
  have hI_ind : Indistinguishable P I I' := by
    filter_upwards [hI_ind0] with ω hω s
    rw [hω s, Kallenberg.Internal.StochasticCalculus.finiteVariationIntegral_zero_right, add_zero]
  -- The quadratic variation of `I'` is `t`.
  have hI'_cov0 : IsCovariation 𝓕 P I' I'
      (finiteVariationIntegral (fun s ω ↦ V' s ω * V' s ω) (fun s _ ↦ (s : ℝ))) :=
    isCovariation_isStochasticIntegral h𝓕 hI'_stoch hI'_stoch hB'_cov
  have hI'_cov1 : IsCovariation 𝓕 P I' I'
      (finiteVariationIntegral (fun _ _ ↦ (1 : ℝ)) (fun s _ ↦ (s : ℝ))) := by
    refine IsCovariation.congr h𝓕 hI'_cov0 (Indistinguishable.refl P I')
      (Indistinguishable.refl P I') (Filter.Eventually.of_forall fun ω s ↦ ?_)
    congr 1
    funext r x
    exact (pow_two _).symm.trans (real_leftSign_sq (B' r x))
  have hI'_cov : IsCovariation 𝓕 P I' I' (fun s _ ↦ (s : ℝ)) := by
    refine IsCovariation.congr h𝓕 hI'_cov1 (Indistinguishable.refl P I')
      (Indistinguishable.refl P I') (Filter.Eventually.of_forall fun ω s ↦ ?_)
    exact (Kallenberg.Internal.Semimartingales.pathIntegral_one (locallyBoundedVariationOn_of_monotone NNReal.coe_mono)
      NNReal.continuous_coe.isRightContinuous s).trans (by simp)
  -- Define the reflected process `W = -I'`.
  let W : ℝ≥0 → Ω → ℝ := fun t ω ↦ -I' t ω
  have hI'_lm : IsLocalMartingale 𝓕 P I' := hI'_stoch.isContinuousLocalMartingale.toIsLocalMartingale
  have hW_lm : IsLocalMartingale 𝓕 P W :=
    Kallenberg.Internal.StochasticCalculus.IsLocalMartingale.neg hI'_lm
  have hW_cov0 := Kallenberg.Internal.BrownianCalculus.isCovariation_const_mul hI'_cov (-1) (-1)
  have hW_ind : Indistinguishable P (fun t ω ↦ (-1 : ℝ) * I' t ω) W :=
    Filter.Eventually.of_forall fun ω t ↦ by simp [W]
  have hW_cov : IsCovariation 𝓕 P W W (fun t _ ↦ (t : ℝ)) := by
    refine IsCovariation.congr h𝓕 hW_cov0 hW_ind hW_ind (Filter.Eventually.of_forall fun ω t ↦ ?_)
    simp
  -- View `W` in `ℝ^1` as a filtration Brownian motion.
  let T : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (-1 : ℝ) • Kallenberg.Internal.LevyProcesses.realToEuclidean
  let Wvec : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ T (I' t ω)
  have hWvec_coord : ∀ (t : ℝ≥0) (ω : Ω), Wvec t ω 0 = W t ω := by
    intro t ω
    simp [Wvec, T, W, Kallenberg.Internal.LevyProcesses.realToEuclidean_apply]
  have hWvec_lm : IsLocalMartingale 𝓕 P Wvec :=
    Kallenberg.Internal.BrownianCalculus.isLocalMartingale_comp_continuousLinearMap hI'_lm T
  have hWvec_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ Wvec t ω :=
    Filter.Eventually.of_forall fun ω ↦ T.continuous.comp (hI'_reg ω).1
  have hWvec_0 : ∀ᵐ ω ∂P, Wvec 0 ω = 0 := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    rw [show Wvec 0 ω = T (I' 0 ω) from rfl, hI'_0 ω]
    exact map_zero T
  have hWvec_cov : ∀ i j : Fin 1, IsCovariation 𝓕 P (fun t ω ↦ Wvec t ω i) (fun t ω ↦ Wvec t ω j)
      (fun t _ ↦ if i = j then (t : ℝ) else 0) := by
    intro i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi
    subst hj
    have hcoord : (fun t ω ↦ Wvec t ω 0) = W := by
      funext t ω
      exact hWvec_coord t ω
    rw [hcoord]
    simpa using hW_cov
  have hWvec_brown : IsFiltrationBrownianVec 𝓕 P Wvec :=
    (Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianVec_iff_isCovariation h𝓕 hWvec_cont hWvec_0).2
      ⟨hWvec_lm, hWvec_cov⟩
  have hW_fbr : IsFiltrationBrownianReal 𝓕 P W := by
    have hcoord := Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianReal_coord hWvec_brown 0
    have hfun : (fun t ω ↦ Wvec t ω 0) = W := by
      funext t ω
      exact hWvec_coord t ω
    rwa [hfun] at hcoord
  -- `W` and `B` have the same law on the path space.
  let Wpath : Ω → (ℝ≥0 → ℝ) := fun ω t ↦ W t ω
  let Bpath : Ω → (ℝ≥0 → ℝ) := fun ω t ↦ B t ω
  have hWpath_meas : Measurable Wpath := by
    refine measurable_pi_iff.2 fun t ↦ ?_
    have hm : StronglyMeasurable (I' t) :=
      (hI'_stoch.isContinuousLocalMartingale.stronglyAdapted t).mono (𝓕.le t)
    change Measurable fun ω ↦ -I' t ω
    exact hm.measurable.neg
  have hBpath_meas : Measurable Bpath := by
    refine measurable_pi_iff.2 fun t ↦ ?_
    have hm : Measurable (B t) := (hB𝓕.adapted t).mono (𝓕.le t) le_rfl
    exact hm
  have hmap_WB : P.map Wpath = P.map Bpath :=
    Kallenberg.Internal.Brownian.map_path_eq_of_isPreBrownianReal hW_fbr.isBrownianReal.toIsPreBrownianReal
      hB.toIsPreBrownianReal hWpath_meas.aemeasurable hBpath_meas.aemeasurable
  have hWB : IdentDistrib Wpath Bpath P P := ⟨hWpath_meas.aemeasurable, hBpath_meas.aemeasurable, hmap_WB⟩
  -- Postcompose by the coordinatewise pair of running maxima.
  let Ψ : (ℝ≥0 → ℝ) → (ℝ≥0 → ℝ × ℝ) :=
    fun w t ↦ (Kallenberg.Internal.Brownian.supOn 0 t w, Kallenberg.Internal.Brownian.supOn 0 t w - w t)
  have hΨ : Measurable Ψ := by
    refine measurable_pi_iff.2 fun t ↦ ?_
    exact (Kallenberg.Internal.Brownian.measurable_supOn 0 t).prodMk
      ((Kallenberg.Internal.Brownian.measurable_supOn 0 t).sub (measurable_pi_apply t))
  let F : Ω → (ℝ≥0 → ℝ × ℝ) := fun ω t ↦ (L t ω, |B t ω|)
  let G : Ω → (ℝ≥0 → ℝ × ℝ) := fun ω t ↦ (maxProcess W t ω, maxProcess W t ω - W t ω)
  let H : Ω → (ℝ≥0 → ℝ × ℝ) := fun ω t ↦ (maxProcess B t ω, maxProcess B t ω - B t ω)
  have hG_eq : G = Ψ ∘ Wpath := by
    funext ω t
    change (maxProcess W t ω, maxProcess W t ω - W t ω) =
      (Kallenberg.Internal.Brownian.supOn 0 t (fun s ↦ W s ω),
        Kallenberg.Internal.Brownian.supOn 0 t (fun s ↦ W s ω) - W t ω)
    have hcont : Continuous fun s ↦ W s ω := (hI'_reg ω).1.neg
    rw [Kallenberg.Internal.Brownian.maxProcess_eq_supOn (X := W) (ω := ω) hcont t]
  have hH_eq : H =ᵐ[P] Ψ ∘ Bpath := by
    filter_upwards [hB.cont] with ω hcont
    funext t
    change (maxProcess B t ω, maxProcess B t ω - B t ω) =
      (Kallenberg.Internal.Brownian.supOn 0 t (fun s ↦ B s ω),
        Kallenberg.Internal.Brownian.supOn 0 t (fun s ↦ B s ω) - B t ω)
    rw [Kallenberg.Internal.Brownian.maxProcess_eq_supOn (X := B) (ω := ω) hcont t]
  -- Identify `F` with `G` on one good event.
  have hI_sm_zero : IsSemimartingaleIntegral 𝓕 P B (fun t ω ↦ Real.leftSign (B t ω - 0)) I := by
    simpa only [sub_zero] using hI_sm
  have hL_tan : ∀ᵐ ω ∂P, ∀ t, L t ω = max (-|B 0 ω - 0| - ⨅ s : Set.Iic t, I s ω) 0 :=
    Kallenberg.Internal.LocalTime.ae_eq_max_neg_iInf_of_isSemimartingaleLocalTime h𝓕 hL_orig hI_sm_zero
  have hFG_ae : F =ᵐ[P] G := by
    filter_upwards [hB.eval_zero_ae_eq_zero, hI_ind, hL_tan, hL_ind] with ω hB0 hIω hLtan hLind
    funext t
    let g : ℝ≥0 → ℝ := fun s ↦ I' s ω
    have hgcont : Continuous g := (hI'_reg ω).1
    have hInf : (⨅ s : Set.Iic t, I s ω) = ⨅ s : Set.Iic t, g s := by
      have hfun : (fun s : Set.Iic t ↦ I s.1 ω) = fun s : Set.Iic t ↦ g s.1 := by
        funext s
        exact hIω s.1
      exact congrArg (fun f : Set.Iic t → ℝ ↦ ⨅ s, f s) hfun
    have hLtan' : L t ω = max (- ⨅ s : Set.Iic t, g s) 0 := by
      have h := hLtan t
      simp only [hB0, sub_zero, abs_zero, neg_zero, zero_sub, hInf] at h
      exact h
    have hmax_neg : max (- ⨅ s : Set.Iic t, g s) 0 = max (⨆ s : Set.Iic t, -g s) 0 := by
      have h1 : max (- ⨅ s : Set.Iic t, g s) 0 = -min (⨅ s : Set.Iic t, g s) 0 := by
        simpa using (max_neg_neg (⨅ s : Set.Iic t, g s) 0)
      have h2 := (Kallenberg.Internal.LocalTime.neg_iInf_min_eq_iSup_max hgcont t).2.1
      have h3 := (Kallenberg.Internal.LocalTime.neg_iInf_min_eq_iSup_max hgcont t).2.2
      exact h1.trans (h2.trans h3.symm)
    have hbdd : BddAbove ((fun s : ℝ≥0 ↦ -g s) '' Set.Iic t) := by
      obtain ⟨C, hC⟩ := (isCompact_Iic_nnreal t).bddBelow_image hgcont.continuousOn
      refine ⟨-C, ?_⟩
      rintro y ⟨s, hs, rfl⟩
      exact neg_le_neg (hC ⟨s, hs, rfl⟩)
    have hsup_nonneg : 0 ≤ ⨆ s : Set.Iic t, -g s := by
      have hle : -g 0 ≤ ⨆ s : Set.Iic t, -g s :=
        le_ciSup_set (f := fun s : ℝ≥0 ↦ -g s) hbdd (show (0 : ℝ≥0) ∈ Set.Iic t from (bot_le : (0 : ℝ≥0) ≤ t))
      simpa [g, hI'_0 ω] using hle
    have hLmax : L t ω = maxProcess W t ω := by
      rw [hLtan', hmax_neg, max_eq_left hsup_nonneg]
      rfl
    have hI_W : I t ω = -W t ω := by
      simp [W, hIω t]
    have hBabs : |B t ω| = maxProcess W t ω - W t ω := by
      have h := hLind t
      rw [hB0, abs_zero, sub_zero, hLmax, hI_W] at h
      linarith
    change (L t ω, |B t ω|) = (maxProcess W t ω, maxProcess W t ω - W t ω)
    rw [hLmax, hBabs]
  have hcomp : IdentDistrib (Ψ ∘ Wpath) (Ψ ∘ Bpath) P P := hWB.comp hΨ
  have hG_ae : G =ᵐ[P] Ψ ∘ Wpath := Filter.Eventually.of_forall fun ω ↦ congrFun hG_eq ω
  have hG_dist : IdentDistrib G (Ψ ∘ Wpath) P P :=
    (IdentDistrib.of_ae_eq hcomp.aemeasurable_fst hG_ae.symm).symm
  have hH_dist : IdentDistrib (Ψ ∘ Bpath) H P P :=
    IdentDistrib.of_ae_eq hcomp.aemeasurable_snd hH_eq.symm
  have hGH : IdentDistrib G H P P := hG_dist.trans (hcomp.trans hH_dist)
  have hF_meas : AEMeasurable F P :=
    AEMeasurable.congr hG_dist.aemeasurable_fst hFG_ae.symm
  have hFG_dist : IdentDistrib F G P P := IdentDistrib.of_ae_eq hF_meas hFG_ae
  change IdentDistrib F H P P
  exact hFG_dist.trans hGH

end Stochastic

end Kallenberg.Internal.LocalTime
