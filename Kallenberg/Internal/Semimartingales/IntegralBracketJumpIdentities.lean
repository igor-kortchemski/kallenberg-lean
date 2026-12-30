/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.FiniteVariationJumpParts
public import Kallenberg.Internal.Semimartingales.MartingaleIntegrandClass
public import Kallenberg.Internal.Semimartingales.PureJumpSemimartingaleProperties
public import Kallenberg.Internal.Semimartingales.OptionalCovariationExistence
public import Kallenberg.Internal.Semimartingales.CovariationJumps
public import Kallenberg.Internal.Semimartingales.SemimartingaleDefinitionChecks
public import Kallenberg.Internal.Semimartingales.Predictability

/-! # Uniqueness, bracket and jumps of the integral

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.LocalMartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.Semimartingales

open Kallenberg.Internal.StochasticCalculus

/-! ### Elementary additions -/

/-- Finite-variation integrals are unchanged by replacing their integrand by an indistinguishable
process. -/
private lemma finiteVariationIntegral_congr_integrand {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    {V V' A : ℝ≥0 → Ω → ℝ} (hVV' : Indistinguishable P V V') :
    Indistinguishable P (finiteVariationIntegral V A) (finiteVariationIntegral V' A) := by
  filter_upwards [hVV'] with ω hω t
  simp only [finiteVariationIntegral]
  rw [show (fun s ↦ V s ω) = fun s ↦ V' s ω from funext hω]

/-! ### Congruence of the class of integrals -/

section Congr

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Used for [kallenberg2021], Theorem 20.13: being the integral `V · M` is unchanged if the
integrator, the integrand and the integral are replaced by indistinguishable processes. -/
theorem IsLocalMartingaleIntegral.congr (h𝓕 : 𝓕.IsCompleteFor P) {M V I M' V' I' : ℝ≥0 → Ω → ℝ}
    (h : IsLocalMartingaleIntegral 𝓕 P M V I) (hM : Indistinguishable P M M')
    (hV : Indistinguishable P V V') (hI : Indistinguishable P I I') :
    IsLocalMartingaleIntegral 𝓕 P M' V' I' := by
  have hM'cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M' t ω := by
    filter_upwards [h.isCadlag_integrator, hM] with ω hcad hω
    rw [show (fun t ↦ M' t ω) = fun t ↦ M t ω from funext fun t ↦ (hω t).symm]
    exact hcad
  have hI'cad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ I' t ω := by
    filter_upwards [h.isCadlag, hI] with ω hcad hω
    rw [show (fun t ↦ I' t ω) = fun t ↦ I t ω from funext fun t ↦ (hω t).symm]
    exact hcad
  have hzero' : ∀ᵐ ω ∂P, I' 0 ω = 0 := by
    filter_upwards [h.zero, hI] with ω h0 hω
    rw [← hω 0, h0]
  have hpred' : IsPredictableMartingaleIntegrand 𝓕 P M' V' := by
    obtain ⟨hVpred, Q, hQ, τ, hτ, hfin⟩ := h.integrand
    refine ⟨isPredictableProcess_congr hVpred hV, Q, ?_, τ, hτ, ?_⟩
    · exact IsOptionalCovariation.congr h𝓕 hQ hM hM (.refl P Q)
    · intro n
      have hEq : (fun ω ↦ ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ n ω),
          increasingIntegral (fun s ω ↦ ‖V' s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ)) =ᵐ[P]
          fun ω ↦ ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ n ω),
            increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ) := by
        filter_upwards [hV] with ω hω
        refine iSup_congr fun t ↦ iSup_congr fun ht ↦ ?_
        congr 1
        simp only [increasingIntegral]
        exact lintegral_congr fun s ↦ by rw [show V' s ω = V s ω from (hω s).symm]
      rw [lintegral_congr_ae hEq]
      exact hfin n
  refine
    { integrator := IsLocalMartingale.congr_indistinguishable h𝓕 h.integrator hM
      isCadlag_integrator := hM'cad
      integrand := hpred'
      isLocalMartingale := IsLocalMartingale.congr_indistinguishable h𝓕 h.isLocalMartingale hI
      isCadlag := hI'cad
      zero := hzero'
      isOptionalCovariation := ?_ }
  intro N C hN hNcad hC
  have hC' : IsOptionalCovariation 𝓕 P M N C :=
    IsOptionalCovariation.congr h𝓕 hC hM.symm (.refl P N) (.refl P C)
  have h1 := h.isOptionalCovariation N C hN hNcad hC'
  exact IsOptionalCovariation.congr h𝓕 h1 hI (.refl P N) (finiteVariationIntegral_congr_integrand hV)

/-- Used for [kallenberg2021], Theorem 20.13: being the integral `V · M` is unchanged if the
integrator `M` is replaced by an indistinguishable process. -/
theorem IsLocalMartingaleIntegral.congr_integrator (h𝓕 : 𝓕.IsCompleteFor P) {M V I M' : ℝ≥0 → Ω → ℝ}
    (h : IsLocalMartingaleIntegral 𝓕 P M V I) (hM : Indistinguishable P M M') :
    IsLocalMartingaleIntegral 𝓕 P M' V I :=
  IsLocalMartingaleIntegral.congr h𝓕 h hM (.refl P V) (.refl P I)

/-- Used for [kallenberg2021], Theorem 20.13: being the integral `V · M` is unchanged if the
integrand `V` is replaced by an indistinguishable process. -/
theorem IsLocalMartingaleIntegral.congr_integrand (h𝓕 : 𝓕.IsCompleteFor P) {M V I V' : ℝ≥0 → Ω → ℝ}
    (h : IsLocalMartingaleIntegral 𝓕 P M V I) (hV : Indistinguishable P V V') :
    IsLocalMartingaleIntegral 𝓕 P M V' I :=
  IsLocalMartingaleIntegral.congr h𝓕 h (.refl P M) hV (.refl P I)

/-- Used for [kallenberg2021], Theorem 20.13: being the integral `V · M` is unchanged if the
integral `I` is replaced by an indistinguishable process. -/
theorem IsLocalMartingaleIntegral.congr_integral (h𝓕 : 𝓕.IsCompleteFor P) {M V I I' : ℝ≥0 → Ω → ℝ}
    (h : IsLocalMartingaleIntegral 𝓕 P M V I) (hI : Indistinguishable P I I') :
    IsLocalMartingaleIntegral 𝓕 P M V I' :=
  IsLocalMartingaleIntegral.congr h𝓕 h (.refl P M) (.refl P V) hI

end Congr

/-! ### Integrability and the increasing integral of `V² · [M]` -/

section Bracket

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- For `V` in `L(M)` and a version `Q` of `[M]`, almost surely `V` is integrable on `(0, t]`
against `|dQ|` for every `t`. -/
private lemma ae_integrableOn_pathVariationMeasure_of_localMartingaleIntegral
    (h𝓕 : 𝓕.IsCompleteFor P) {M V I Q : ℝ≥0 → Ω → ℝ}
    (hI : IsLocalMartingaleIntegral 𝓕 P M V I) (hQ : IsOptionalCovariation 𝓕 P M M Q) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
      (pathVariationMeasure (fun s ↦ Q s ω)) := by
  filter_upwards [ae_lintegral_enorm_optionalCovariation_lt_top h𝓕 hI.integrator hI.integrand hQ,
    ae_measurable_path_of_isPredictableProcess hI.integrand.isPredictableProcess] with ω hlin hmeas t
  exact integrableOn_of_lintegral_lt_top hmeas (hlin t)

/-- For `V` in `L(M)` and a version `Q` of `[M]`, almost surely `V²` is integrable on `(0, t]`
against `|dQ|` for every `t`. -/
private lemma ae_integrableOn_sq_pathVariationMeasure_of_localMartingaleIntegral
    (h𝓕 : 𝓕.IsCompleteFor P) {M V I Q : ℝ≥0 → Ω → ℝ}
    (hI : IsLocalMartingaleIntegral 𝓕 P M V I) (hQ : IsOptionalCovariation 𝓕 P M M Q) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntegrableOn (fun s ↦ V s ω ^ 2) (Set.Ioc 0 t)
      (pathVariationMeasure (fun s ↦ Q s ω)) := by
  have hVfin := (isPredictableMartingaleIntegrand_iff_and_of_isLocallyBoundedPredictable h𝓕 hI.integrator hQ V).2.2 hI.integrand
  filter_upwards [hVfin, ae_measurable_path_of_isPredictableProcess hI.integrand.isPredictableProcess,
    ae_isCadlag_of_isOptionalCovariation h𝓕 hQ, ae_monotone_of_isOptionalCovariation_self h𝓕 hQ] with ω hfin hmeas hcad hmono t
  have hvar : LocallyBoundedVariationOn (fun s ↦ Q s ω) Set.univ := locallyBoundedVariationOn_of_monotone hmono
  have hrc : IsRightContinuous fun s ↦ Q s ω := hcad.isRightContinuous
  have hvarEq : pathVariationMeasure (fun s ↦ Q s ω) = pathMeasure (fun s ↦ Q s ω) :=
    (pathIntegral_spec hvar hrc).2.2.2 hmono |>.1
  refine integrableOn_of_lintegral_lt_top (hmeas.pow_const 2) ?_
  rw [hvarEq]
  have hEq : ∫⁻ s in Set.Ioc 0 t, ‖V s ω ^ 2‖ₑ ∂pathMeasure (fun s ↦ Q s ω) =
      increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω := by
    simp only [increasingIntegral]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    exact enorm_pow (V s ω) 2
  rw [hEq]
  exact hfin t

/-- Step for [kallenberg2021], Theorem 20.13: for `V` in `L(M)` and a version `Q` of `[M]`, almost
surely for every `t` the finite-variation integral `V² · Q` is the increasing integral of `‖V‖ₑ²`
against `Q`. -/
theorem ae_ofReal_finiteVariationIntegral_eq_increasingIntegral (h𝓕 : 𝓕.IsCompleteFor P)
    {M V I Q : ℝ≥0 → Ω → ℝ} (hI : IsLocalMartingaleIntegral 𝓕 P M V I)
    (hQ : IsOptionalCovariation 𝓕 P M M Q) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ENNReal.ofReal (finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q t ω) =
        increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω := by
  filter_upwards [ae_measurable_path_of_isPredictableProcess hI.integrand.isPredictableProcess,
    ae_isCadlag_of_isOptionalCovariation h𝓕 hQ, ae_monotone_of_isOptionalCovariation_self h𝓕 hQ,
    ae_integrableOn_sq_pathVariationMeasure_of_localMartingaleIntegral h𝓕 hI hQ] with ω hmeas hcad hmono hint t
  let x : ℝ≥0 → ℝ := fun s ↦ Q s ω
  let f : ℝ≥0 → ℝ := fun s ↦ V s ω ^ 2
  have hxvar : LocallyBoundedVariationOn x Set.univ := locallyBoundedVariationOn_of_monotone hmono
  have hxrc : IsRightContinuous x := hcad.isRightContinuous
  have hspec := (pathIntegral_spec hxvar hxrc).2.2.2 hmono
  have hpath : finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q t ω =
      ∫ s in Set.Ioc 0 t, f s ∂pathMeasure x := by
    unfold finiteVariationIntegral
    exact hspec.2 (fun s ↦ V s ω ^ 2) t
  rw [hpath]
  rw [increasingIntegral]
  change ENNReal.ofReal (∫ s, f s ∂(pathMeasure x).restrict (Set.Ioc 0 t)) =
    ∫⁻ s, ‖V s ω‖ₑ ^ 2 ∂(pathMeasure x).restrict (Set.Ioc 0 t)
  have hint' : Integrable f ((pathMeasure x).restrict (Set.Ioc 0 t)) := by
    have h := hint t
    rw [hspec.1] at h
    exact h
  rw [ofReal_integral_eq_lintegral_ofReal hint' (Eventually.of_forall fun s ↦ sq_nonneg (V s ω))]
  change (∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (f s) ∂pathMeasure x) =
    ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ^ 2 ∂pathMeasure x
  exact setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦
    (Real.enorm_eq_ofReal (sq_nonneg (V s ω))).symm.trans (enorm_pow (V s ω) 2)

/-- For `V` in `L(M)` and a version `Q` of `[M]`, almost surely `V · (V · Q) = V² · Q` at all times.
-/
private lemma ae_finiteVariationIntegral_self_eq (h𝓕 : 𝓕.IsCompleteFor P)
    {M V I Q : ℝ≥0 → Ω → ℝ} (hI : IsLocalMartingaleIntegral 𝓕 P M V I)
    (hQ : IsOptionalCovariation 𝓕 P M M Q) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      finiteVariationIntegral V (finiteVariationIntegral V Q) t ω =
        finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q t ω := by
  filter_upwards [ae_integrableOn_pathVariationMeasure_of_localMartingaleIntegral h𝓕 hI hQ,
    ae_integrableOn_sq_pathVariationMeasure_of_localMartingaleIntegral h𝓕 hI hQ,
    ae_isCadlag_of_isOptionalCovariation h𝓕 hQ, ae_monotone_of_isOptionalCovariation_self h𝓕 hQ]
    with ω hvint hv2int hcad hmono t
  let x : ℝ≥0 → ℝ := fun s ↦ Q s ω
  let v : ℝ≥0 → ℝ := fun s ↦ V s ω
  have hxvar : LocallyBoundedVariationOn x Set.univ := locallyBoundedVariationOn_of_monotone hmono
  have hxrc : IsRightContinuous x := hcad.isRightContinuous
  have hv2 : IntegrableOn (fun s ↦ v s * v s) (Set.Ioc 0 t) (pathVariationMeasure x) := by
    have hfun : (fun s ↦ v s * v s) = (fun s ↦ V s ω ^ 2) := by
      funext s
      simp only [v, sq]
    rw [hfun]
    exact hv2int t
  have hkey := pathIntegral_pathIntegral (u := v) (v := v) (x := x) (t := t) hxvar hxrc
    (fun t ↦ hvint t) hv2
  have hLHS : pathIntegral v (pathIntegral v x) t =
      finiteVariationIntegral V (finiteVariationIntegral V Q) t ω := rfl
  have hRHS : pathIntegral (fun s ↦ v s * v s) x t =
      finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q t ω := by
    simp only [finiteVariationIntegral, x, v, sq]
  exact hLHS.symm.trans (hkey.trans hRHS)

/-- [kallenberg2021], Theorem 20.13 (iii), for `N = V · M`: `[V · M] = V² · [M]`. -/
theorem isOptionalCovariation_localMartingaleIntegral_self (h𝓕 : 𝓕.IsCompleteFor P) {M V I Q : ℝ≥0 → Ω → ℝ}
    (hI : IsLocalMartingaleIntegral 𝓕 P M V I) (hQ : IsOptionalCovariation 𝓕 P M M Q) :
    IsOptionalCovariation 𝓕 P I I (finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q) := by
  have h1 : IsOptionalCovariation 𝓕 P I M (finiteVariationIntegral V Q) :=
    hI.isOptionalCovariation M Q hI.integrator hI.isCadlag_integrator hQ
  have h2 : IsOptionalCovariation 𝓕 P M I (finiteVariationIntegral V Q) :=
    isOptionalCovariation_comm.1 h1
  have h3 : IsOptionalCovariation 𝓕 P I I (finiteVariationIntegral V (finiteVariationIntegral V Q)) :=
    hI.isOptionalCovariation I (finiteVariationIntegral V Q) hI.isLocalMartingale hI.isCadlag h2
  exact IsOptionalCovariation.congr h𝓕 h3 (.refl P I) (.refl P I) (ae_finiteVariationIntegral_self_eq h𝓕 hI hQ)

/-- Step for [kallenberg2021], Theorem 20.13 (iii): the quadratic variation of an integral
`I = V · M` is the increasing integral of `‖V‖ₑ²` against a version `Q` of `[M]`, almost surely at
all times together. -/
theorem ae_ofReal_isOptionalCovariation_localMartingaleIntegral_self (h𝓕 : 𝓕.IsCompleteFor P)
    {M V I Q R : ℝ≥0 → Ω → ℝ} (hI : IsLocalMartingaleIntegral 𝓕 P M V I)
    (hQ : IsOptionalCovariation 𝓕 P M M Q) (hR : IsOptionalCovariation 𝓕 P I I R) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ENNReal.ofReal (R t ω) = increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω := by
  have hR0 := isOptionalCovariation_localMartingaleIntegral_self h𝓕 hI hQ
  have hIsemi := (isSemimartingale_of_isOptionalCovariation hR).1
  have hRind : Indistinguishable P R (finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q) :=
    (exists_isOptionalCovariation_and_unique h𝓕 hIsemi hIsemi).2.1 R _ hR hR0
  filter_upwards [hRind, ae_ofReal_finiteVariationIntegral_eq_increasingIntegral h𝓕 hI hQ] with ω h1 h2 t
  rw [h1 t, h2 t]

/-! ### Uniqueness of the integral -/

/-- [kallenberg2021], Theorem 20.13, last assertion: the integral `V · M` is almost surely
determined by (iii). -/
theorem isLocalMartingaleIntegral_unique (h𝓕 : 𝓕.IsCompleteFor P) {M V I I' : ℝ≥0 → Ω → ℝ}
    (hI : IsLocalMartingaleIntegral 𝓕 P M V I) (hI' : IsLocalMartingaleIntegral 𝓕 P M V I') :
    Indistinguishable P I I' := by
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ I t ω - I' t ω
  have hIrc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ I t ω :=
    hI.isCadlag.mono fun ω h ↦ h.isRightContinuous
  have hI'rc : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ I' t ω :=
    hI'.isCadlag.mono fun ω h ↦ h.isRightContinuous
  have hDlm : IsLocalMartingale 𝓕 P D :=
    IsLocalMartingale.sub h𝓕 hI.isLocalMartingale hI'.isLocalMartingale hIrc hI'rc
  have hDcad : ∀ᵐ ω ∂P, IsCadlag fun t ↦ D t ω := by
    filter_upwards [hI.isCadlag, hI'.isCadlag] with ω h1 h2 using h1.fun_sub h2
  have hMsemi : IsSemimartingale 𝓕 P M :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 M hI.integrator hI.isCadlag_integrator
  have hDsemi : IsSemimartingale 𝓕 P D :=
    (isSemimartingale_of_isLocalMartingale_and_linear h𝓕).1 D hDlm hDcad
  obtain ⟨C, hC⟩ := (exists_isOptionalCovariation_and_unique h𝓕 hMsemi hDsemi).1
  have hID : IsOptionalCovariation 𝓕 P I D (finiteVariationIntegral V C) :=
    hI.isOptionalCovariation D C hDlm hDcad hC
  have hI'D : IsOptionalCovariation 𝓕 P I' D (finiteVariationIntegral V C) :=
    hI'.isOptionalCovariation D C hDlm hDcad hC
  have hDD_raw := isOptionalCovariation_linear h𝓕 hID hI'D 1 (-1)
  have hDD : IsOptionalCovariation 𝓕 P D D (fun _ _ ↦ 0) := by
    refine IsOptionalCovariation.congr h𝓕 hDD_raw ?_ (.refl P D) ?_
    · exact .of_forall fun ω t ↦ by simp only [D]; ring
    · exact .of_forall fun ω t ↦ by ring
  have hDeq : ∀ᵐ ω ∂P, ∀ t, D t ω = D 0 ω :=
    ae_eq_initial_of_isOptionalCovariation_self_zero h𝓕 hDlm hDcad hDD
  have hD0 : ∀ᵐ ω ∂P, D 0 ω = 0 := by
    filter_upwards [hI.zero, hI'.zero] with ω h1 h2
    simp only [D]
    rw [h1, h2, sub_zero]
  filter_upwards [hDeq, hD0] with ω h1 h2 t
  have h3 : I t ω - I' t ω = 0 := by simpa only [D] using (h1 t).trans h2
  exact sub_eq_zero.1 h3

/-! ### Jumps of the integral -/

/-- [kallenberg2021], Theorem 20.13 (ii), property (iv) of Theorem 20.2: `Δ(V · M) = V ΔM`, almost
surely at all times together. -/
theorem ae_pathJump_localMartingaleIntegral (h𝓕 : 𝓕.IsCompleteFor P) {M V I : ℝ≥0 → Ω → ℝ}
    (hI : IsLocalMartingaleIntegral 𝓕 P M V I) :
    ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ I s ω) t = V t ω * pathJump (fun s ↦ M s ω) t := by
  obtain ⟨Q, hQ, τ, hτ, hfin⟩ := hI.integrand.exists_localizing
  have hII : IsOptionalCovariation 𝓕 P I I (finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q) :=
    isOptionalCovariation_localMartingaleIntegral_self h𝓕 hI hQ
  have hIM : IsOptionalCovariation 𝓕 P I M (finiteVariationIntegral V Q) :=
    hI.isOptionalCovariation M Q hI.integrator hI.isCadlag_integrator hQ
  have hJII := ae_pathJump_optionalCovariation h𝓕 hII
  have hJIM := ae_pathJump_optionalCovariation h𝓕 hIM
  have hJMM := ae_pathJump_optionalCovariation h𝓕 hQ
  filter_upwards [hJII, hJIM, hJMM,
    ae_isCadlag_of_isOptionalCovariation h𝓕 hQ,
    ae_monotone_of_isOptionalCovariation_self h𝓕 hQ,
    ae_integrableOn_pathVariationMeasure_of_localMartingaleIntegral h𝓕 hI hQ,
    ae_integrableOn_sq_pathVariationMeasure_of_localMartingaleIntegral h𝓕 hI hQ]
    with ω h1 h2 h3 hcad hmono hvint hv2int
  intro t
  let x : ℝ≥0 → ℝ := fun s ↦ Q s ω
  let v : ℝ≥0 → ℝ := fun s ↦ V s ω
  have hxvar : LocallyBoundedVariationOn x Set.univ := locallyBoundedVariationOn_of_monotone hmono
  have hxrc : IsRightContinuous x := hcad.isRightContinuous
  have hjVQ : pathJump (fun s ↦ finiteVariationIntegral V Q s ω) t = V t ω * pathJump x t := by
    have h := pathJump_pathIntegral (v := v) (x := x) (t := t) hxvar hxrc (hvint t)
    simpa only [finiteVariationIntegral, v, x] using h
  have hjV2Q : pathJump (fun s ↦ finiteVariationIntegral (fun t ω ↦ V t ω ^ 2) Q s ω) t =
      V t ω ^ 2 * pathJump x t := by
    have hv2 : IntegrableOn (fun s ↦ v s ^ 2) (Set.Ioc 0 t) (pathVariationMeasure x) := by
      have hfun : (fun s ↦ v s ^ 2) = (fun s ↦ V s ω ^ 2) := by funext s; rfl
      rw [hfun]
      exact hv2int t
    have h := pathJump_pathIntegral (v := fun s ↦ v s ^ 2) (x := x) (t := t) hxvar hxrc hv2
    simpa only [finiteVariationIntegral, v, x] using h
  have h1t := h1 t
  have h2t := h2 t
  have h3t := h3 t
  have e1 : pathJump (fun s ↦ I s ω) t ^ 2 = V t ω ^ 2 * pathJump x t := by
    rw [sq, ← h1t]
    exact hjV2Q
  have e2 : pathJump (fun s ↦ I s ω) t * pathJump (fun s ↦ M s ω) t = V t ω * pathJump x t := by
    rw [← h2t]
    exact hjVQ
  have e3 : pathJump x t = pathJump (fun s ↦ M s ω) t ^ 2 := by
    rw [h3t, sq]
  have hsq : (pathJump (fun s ↦ I s ω) t - V t ω * pathJump (fun s ↦ M s ω) t) ^ 2 = 0 := by
    have hexp : (pathJump (fun s ↦ I s ω) t - V t ω * pathJump (fun s ↦ M s ω) t) ^ 2 =
        pathJump (fun s ↦ I s ω) t ^ 2 -
          2 * V t ω * (pathJump (fun s ↦ I s ω) t * pathJump (fun s ↦ M s ω) t) +
          V t ω ^ 2 * pathJump (fun s ↦ M s ω) t ^ 2 := by ring
    rw [hexp, e1, e2, e3]
    ring
  exact sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsq)

end Bracket

end Kallenberg.Internal.Semimartingales
