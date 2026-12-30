/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.StandardExtension
public import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.StochasticCalculus.QuadraticVariation
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.StochasticCalculus.PathsAndSteps
public import Kallenberg.StochasticCalculus.IntegrationByParts
public import Kallenberg.Internal.BrownianCalculus.Covariation

/-! # Auxiliary results

A standard extension preserves local martingales, covariations and integrals.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.DefinitionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

set_option linter.style.haveILetI false in
/-- Conditional expectation commutes with pull-back along a measure-preserving map. -/
theorem condExp_comp_of_measurePreserving {Ω Ω' : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'}
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {π : Ω' → Ω} {m₁ : MeasurableSpace Ω} (hm₁ : m₁ ≤ m)
    (hπ : @MeasurePreserving Ω' Ω m' m π P' P) {f : Ω → ℝ} (hf : Integrable f P) :
    P'[f ∘ π | m₁.comap π] =ᵐ[P'] (fun ω ↦ P[f | m₁] ω) ∘ π := by
  letI : MeasurableSpace Ω := m
  letI : MeasurableSpace Ω' := m'
  have hm : m₁.comap π ≤ m' := (MeasurableSpace.comap_mono hm₁).trans hπ.measurable.comap_le
  have hfπ : Integrable (f ∘ π) P' := hπ.integrable_comp_of_integrable hf
  have hg : Integrable ((fun ω ↦ P[f | m₁] ω) ∘ π) P' :=
    hπ.integrable_comp_of_integrable integrable_condExp
  have hsetint (A : Set Ω) (hA : MeasurableSet[m₁] A) (g : Ω → ℝ)
      (hg' : AEStronglyMeasurable g (P.restrict A)) :
      ∫ x in π ⁻¹' A, g (π x) ∂P' = ∫ y in A, g y ∂P := by
    let hpre : @MeasurePreserving Ω' Ω m' m π (P'.restrict (π ⁻¹' A)) (P.restrict A) :=
      hπ.restrict_preimage (hm₁ A hA)
    have hfm : AEStronglyMeasurable g (Measure.map π (P'.restrict (π ⁻¹' A))) := by
      rwa [hpre.map_eq]
    calc
      ∫ x in π ⁻¹' A, g (π x) ∂P' = ∫ x, g (π x) ∂(P'.restrict (π ⁻¹' A)) := rfl
      _ = ∫ y, g y ∂Measure.map π (P'.restrict (π ⁻¹' A)) :=
        (integral_map hpre.measurable.aemeasurable hfm).symm
      _ = ∫ y, g y ∂(P.restrict A) := by rw [hpre.map_eq]
      _ = ∫ y in A, g y ∂P := rfl
  have hcond_meas : StronglyMeasurable[m₁] (P[f | m₁]) := stronglyMeasurable_condExp
  refine (ae_eq_condExp_of_forall_setIntegral_eq (μ := P') hm hfπ
    (fun s _ _ ↦ hg.integrableOn)
    (fun s hs _ ↦ ?_) ?_).symm
  · rcases hs with ⟨A, hA, rfl⟩
    simp only [Function.comp_apply]
    calc
      ∫ x in π ⁻¹' A, P[f | m₁] (π x) ∂P' = ∫ y in A, P[f | m₁] y ∂P :=
        hsetint A hA _ ((hcond_meas.mono hm₁).aestronglyMeasurable.restrict)
      _ = ∫ y in A, f y ∂P := setIntegral_condExp hm₁ hf hA
      _ = ∫ x in π ⁻¹' A, f (π x) ∂P' :=
        (hsetint A hA f (hf.aestronglyMeasurable.restrict)).symm
  · have hcomp_meas : Measurable[m₁.comap π] (fun ω ↦ P[f | m₁] (π ω)) := by
      refine fun s hs ↦ ?_
      exact ⟨(P[f | m₁]) ⁻¹' s, hcond_meas.measurable hs, rfl⟩
    exact hcomp_meas.stronglyMeasurable.aestronglyMeasurable

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

omit [IsProbabilityMeasure P] in
set_option linter.style.haveILetI false in
/-- Pulling back a stopping time along an extension gives a stopping time for the extended
filtration. -/
private lemma isStoppingTime_comp_of_isStandardExtensionBy {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {𝓖 : Filtration ℝ≥0 m'} {P' : Measure Ω'} {π : Ω' → Ω}
    (h : @IsStandardExtensionBy Ω m Ω' m' 𝓕 P 𝓖 P' π)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsStoppingTime 𝓖 (fun ω' ↦ τ (π ω')) := by
  intro t
  have hset : MeasurableSet[(𝓕.comap π h.measurePreserving.measurable) t]
      {ω' | τ (π ω') ≤ t} :=
    ⟨{ω | τ ω ≤ t}, hτ t, rfl⟩
  exact (h.isStandardExtension.le t) _ hset

set_option linter.style.haveILetI false in
/-- A local martingale pulled back along a standard extension is a local martingale. -/
private lemma isLocalMartingale_comp_of_isStandardExtensionBy {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {𝓖 : Filtration ℝ≥0 m'} {P' : Measure Ω'} {π : Ω' → Ω}
    (h : @IsStandardExtensionBy Ω m Ω' m' 𝓕 P 𝓖 P' π)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M) :
    IsLocalMartingale 𝓖 P' (fun t ω' ↦ M t (π ω')) := by
  haveI : IsProbabilityMeasure (P'.map π) := by
    rw [h.measurePreserving.map_eq]
    infer_instance
  haveI : IsProbabilityMeasure P' :=
    Measure.isProbabilityMeasure_of_map h.measurePreserving.aemeasurable
  obtain ⟨τ, hτ, hMart⟩ := hM.exists_localizing
  let σ : ℕ → Ω' → WithTop ℝ≥0 := fun n ω' ↦ τ n (π ω')
  have hσ : IsLocalizingSequence 𝓖 σ P' := by
    refine
      { isStoppingTime := fun n ↦ isStoppingTime_comp_of_isStandardExtensionBy h (hτ.isStoppingTime n)
        tendsto_top := h.measurePreserving.quasiMeasurePreserving.ae hτ.tendsto_top
        mono := h.measurePreserving.quasiMeasurePreserving.ae hτ.mono }
  have hπmeas := h.measurePreserving.measurable
  have hadaptM : StronglyAdapted 𝓖 (fun t ω' ↦ M t (π ω')) := by
    intro t
    have hmeas : Measurable[(𝓕.comap π hπmeas) t] (fun ω' ↦ M t (π ω')) := by
      intro s hs
      exact ⟨(M t) ⁻¹' s, (hM.stronglyAdapted t).measurable hs, rfl⟩
    exact (hmeas.stronglyMeasurable).mono (h.isStandardExtension.le t)
  refine ⟨hadaptM, ⟨σ, hσ, ?_⟩⟩
  intro n
  have hfn : Martingale (fun t ω ↦ stoppedProcess M (τ n) t ω - M 0 ω) 𝓕 P := hMart n
  have hadapt : StronglyAdapted 𝓖
      (fun t ω' ↦ stoppedProcess (fun t ω' ↦ M t (π ω')) (σ n) t ω' - (fun t ω' ↦ M t (π ω')) 0 ω') := by
    intro t
    have hmeas : Measurable[(𝓕.comap π hπmeas) t]
        (fun ω' ↦ stoppedProcess M (τ n) t (π ω') - M 0 (π ω')) := by
      intro s hs
      exact ⟨(fun ω ↦ stoppedProcess M (τ n) t ω - M 0 ω) ⁻¹' s,
        (hfn.stronglyAdapted t).measurable hs, rfl⟩
    exact (hmeas.stronglyMeasurable).mono (h.isStandardExtension.le t)
  refine ⟨hadapt, fun s t hst ↦ ?_⟩
  let f : ℝ≥0 → Ω → ℝ := fun t ω ↦ stoppedProcess M (τ n) t ω - M 0 ω
  have hξmeas : StronglyMeasurable[⨆ u, (𝓕.comap π hπmeas) u] (fun ω' ↦ f t (π ω')) := by
    have hmeas0 : Measurable[(⨆ u, 𝓕 u).comap π] (fun ω' ↦ f t (π ω')) := by
      intro B hB
      refine ⟨(f t) ⁻¹' B, ?_, rfl⟩
      exact ((hfn.stronglyAdapted t).mono (le_iSup (fun u : ℝ≥0 ↦ 𝓕 u) t)).measurable hB
    have heq : (⨆ u, (𝓕.comap π hπmeas) u) = (⨆ u, 𝓕 u).comap π := by
      simpa only [Filtration.comap] using
        (MeasurableSpace.comap_iSup (m := fun u : ℝ≥0 ↦ (𝓕 u : MeasurableSpace Ω)) (g := π)).symm
    rw [heq]
    exact hmeas0.stronglyMeasurable
  have hint : Integrable (fun ω' ↦ f t (π ω')) P' :=
    h.measurePreserving.integrable_comp_of_integrable (hfn.integrable t)
  have hstd := (isStandardExtension_iff_condExp (𝓕 := 𝓕.comap π hπmeas) (𝓖 := 𝓖)
      (P := P') h.isStandardExtension.le).1 h.isStandardExtension
      (fun ω' ↦ f t (π ω')) hξmeas hint s
  have hcomp := condExp_comp_of_measurePreserving (m₁ := 𝓕 s) (𝓕.le s) h.measurePreserving (hfn.integrable t)
  have hpull := h.measurePreserving.quasiMeasurePreserving.ae_eq_comp (hfn.condExp_ae_eq hst)
  change P'[fun ω' ↦ f t (π ω') | 𝓖 s] =ᵐ[P'] fun ω' ↦ f s (π ω')
  calc
    P'[fun ω' ↦ f t (π ω') | 𝓖 s]
        =ᵐ[P'] P'[fun ω' ↦ f t (π ω') | (𝓕.comap π hπmeas) s] := hstd
    _ =ᵐ[P'] (fun ω ↦ P[f t | 𝓕 s] ω) ∘ π := hcomp
    _ =ᵐ[P'] f s ∘ π := hpull

omit [IsProbabilityMeasure P] in
set_option linter.style.haveILetI false in
/-- A strongly progressive process pulled back along a standard extension is strongly progressive.
-/
private lemma isStronglyProgressive_comp_of_isStandardExtensionBy {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {𝓖 : Filtration ℝ≥0 m'} {P' : Measure Ω'} {π : Ω' → Ω}
    (h : @IsStandardExtensionBy Ω m Ω' m' 𝓕 P 𝓖 P' π)
    {V : ℝ≥0 → Ω → ℝ} (hV : IsStronglyProgressive 𝓕 V) :
    IsStronglyProgressive 𝓖 (fun t ω' ↦ V t (π ω')) := by
  intro i
  letI : MeasurableSpace Ω' := m'
  have hπi : Measurable[𝓖 i, 𝓕 i] π := Measurable.of_comap_le (h.isStandardExtension.le i)
  have hfst : Measurable[Subtype.instMeasurableSpace.prod (𝓖 i),
      Subtype.instMeasurableSpace] (fun p : Set.Iic i × Ω' ↦ p.1) := measurable_fst
  have hsnd : Measurable[Subtype.instMeasurableSpace.prod (𝓖 i), 𝓕 i]
      (fun p : Set.Iic i × Ω' ↦ π p.2) :=
    hπi.comp measurable_snd
  have hmap : Measurable[Subtype.instMeasurableSpace.prod (𝓖 i),
      Subtype.instMeasurableSpace.prod (𝓕 i)] (fun p : Set.Iic i × Ω' ↦ (p.1, π p.2)) :=
    hfst.prodMk hsnd
  exact ((hV i).measurable.comp hmap).stronglyMeasurable

set_option linter.style.haveILetI false in
/-- A covariation pulled back along a standard extension is a covariation. -/
private lemma isCovariation_comp_of_isStandardExtensionBy {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {𝓖 : Filtration ℝ≥0 m'} {P' : Measure Ω'} {π : Ω' → Ω}
    (h : @IsStandardExtensionBy Ω m Ω' m' 𝓕 P 𝓖 P' π)
    {M N C : ℝ≥0 → Ω → ℝ} (hC : IsCovariation 𝓕 P M N C) :
    IsCovariation 𝓖 P'
      (fun t ω' ↦ M t (π ω')) (fun t ω' ↦ N t (π ω')) (fun t ω' ↦ C t (π ω')) := by
  refine ⟨h.measurePreserving.quasiMeasurePreserving.ae hC.continuous,
    h.measurePreserving.quasiMeasurePreserving.ae hC.zero,
    h.measurePreserving.quasiMeasurePreserving.ae hC.hasLocallyFiniteVariation, ?_⟩
  exact isLocalMartingale_comp_of_isStandardExtensionBy h hC.isLocalMartingale

set_option linter.style.haveILetI false in
/-- Associativity of the finite-variation integral for the square of an integrand:
`V · (V · Q) = (V * V) · Q` almost surely. -/
private lemma finiteVariationIntegral_assoc_self [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {M V Q : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hV : IsMartingaleIntegrand 𝓕 P M V) (hQ : IsCovariation 𝓕 P M M Q) :
    Indistinguishable P
      (finiteVariationIntegral V (finiteVariationIntegral V Q))
      (finiteVariationIntegral (fun t ω ↦ V t ω * V t ω) Q) := by
  have hQmono := (Kallenberg.isCovariation_self_monotone h𝓕 hM).1 Q hQ
  have hQind := (Kallenberg.isCovariation_covariation h𝓕 hM hM).2 Q hQ
  have hVvar := Kallenberg.isVariationIntegrand_covariation h𝓕 hM hM hV hQ
  have hVmeas := IsStronglyProgressive.measurable_uncurry hV.isStronglyProgressive
  filter_upwards [hQ.hasLocallyFiniteVariation, hQ.continuous, hQmono, hVvar.lt_top, hV.lt_top, hQind]
    with ω hQvarω hQcontω hQmonoω hVvarfin hVfin hQindω
  have hQrcω : IsRightContinuous fun t ↦ Q t ω := hQcontω.isRightContinuous
  have hpath_eq : pathVariationMeasure (fun t ↦ Q t ω) = pathMeasure (fun t ↦ Q t ω) :=
    ((Kallenberg.pathIntegral_spec hQvarω hQrcω).2.2.2 hQmonoω).1
  have hVsec : Measurable fun s : ℝ≥0 ↦ V s ω :=
    hVmeas.comp (measurable_id.prodMk measurable_const)
  have hVint : ∀ t : ℝ≥0, IntegrableOn (fun s ↦ V s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ Q s ω) := fun t ↦
    Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top hVsec (hVvarfin t)
  have hVfinQ : ∀ t : ℝ≥0, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω < ∞ := fun t ↦ by
    simp only [increasingIntegral]
    rw [show (fun s ↦ Q s ω) = fun s ↦ covariation 𝓕 P M M s ω from funext hQindω]
    simpa only [increasingIntegral] using hVfin t
  have hVVint : ∀ t : ℝ≥0, IntegrableOn (fun s ↦ V s ω * V s ω) (Set.Ioc 0 t)
      (pathVariationMeasure fun s ↦ Q s ω) := fun t ↦ by
    have hVVfin : ∫⁻ s in Set.Ioc 0 t, ‖V s ω * V s ω‖ₑ
        ∂pathVariationMeasure (fun s ↦ Q s ω) < ∞ := by
      rw [hpath_eq]
      refine lt_of_eq_of_lt ?_ (by simpa only [increasingIntegral] using hVfinQ t)
      congr 1
      funext s
      rw [enorm_mul, sq]
    exact Kallenberg.Internal.StochasticCalculus.integrableOn_of_lintegral_lt_top (hVsec.mul hVsec) hVVfin
  intro t
  simp only [finiteVariationIntegral]
  exact Kallenberg.Internal.StochasticCalculus.pathIntegral_pathIntegral hQvarω hQrcω hVint (hVVint t)

set_option linter.style.haveILetI false in
/-- [kallenberg2021], Theorems 19.4 and 19.13: continuous local martingales, their covariations and
their stochastic integrals are preserved by a standard extension. -/
theorem isContinuousLocalMartingale_comp_of_isStandardExtensionBy [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {𝓖 : Filtration ℝ≥0 m'} {P' : Measure Ω'} {π : Ω' → Ω}
    (h : @IsStandardExtensionBy Ω m Ω' m' 𝓕 P 𝓖 P' π) {M N V C J : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hN : IsContinuousLocalMartingale 𝓕 P N) :
    IsContinuousLocalMartingale 𝓖 P' (fun t ω ↦ M t (π ω)) ∧
      (IsCovariation 𝓕 P M N C → IsCovariation 𝓖 P' (fun t ω ↦ M t (π ω)) (fun t ω ↦ N t (π ω)) fun t ω ↦ C t (π ω)) ∧
        (IsStochasticIntegral 𝓕 P M V J →
          IsStochasticIntegral 𝓖 P' (fun t ω ↦ M t (π ω)) (fun t ω ↦ V t (π ω)) fun t ω ↦ J t (π ω)) := by
  haveI : IsProbabilityMeasure (P'.map π) := by
    rw [h.measurePreserving.map_eq]
    infer_instance
  haveI : IsProbabilityMeasure P' :=
    Measure.isProbabilityMeasure_of_map h.measurePreserving.aemeasurable
  haveI : 𝓖.IsRightContinuous := h.isRightContinuous
  have hπqp := h.measurePreserving.quasiMeasurePreserving
  have hMπ : IsContinuousLocalMartingale 𝓖 P' (fun t ω ↦ M t (π ω)) :=
    ⟨isLocalMartingale_comp_of_isStandardExtensionBy h hM.toIsLocalMartingale,
      hπqp.ae hM.continuous⟩
  have hNπ : IsContinuousLocalMartingale 𝓖 P' (fun t ω ↦ N t (π ω)) :=
    ⟨isLocalMartingale_comp_of_isStandardExtensionBy h hN.toIsLocalMartingale,
      hπqp.ae hN.continuous⟩
  refine ⟨hMπ, fun hC ↦ ?_, fun hJ ↦ ?_⟩
  · exact isCovariation_comp_of_isStandardExtensionBy h hC
  · have hJπ : IsContinuousLocalMartingale 𝓖 P' (fun t ω ↦ J t (π ω)) :=
      ⟨isLocalMartingale_comp_of_isStandardExtensionBy h hJ.isContinuousLocalMartingale.toIsLocalMartingale,
        hπqp.ae hJ.isContinuousLocalMartingale.continuous⟩
    have hJπ0 : ∀ᵐ ω' ∂P', (fun t ω' ↦ J t (π ω')) 0 ω' = 0 := hπqp.ae hJ.zero
    let Mπ : ℝ≥0 → Ω' → ℝ := fun t ω' ↦ M t (π ω')
    let Vπ : ℝ≥0 → Ω' → ℝ := fun t ω' ↦ V t (π ω')
    let Jπ : ℝ≥0 → Ω' → ℝ := fun t ω' ↦ J t (π ω')
    let Q : ℝ≥0 → Ω → ℝ := covariation 𝓕 P M M
    let Qπ : ℝ≥0 → Ω' → ℝ := fun t ω' ↦ Q t (π ω')
    let Q' : ℝ≥0 → Ω' → ℝ := covariation 𝓖 P' Mπ Mπ
    have hQ0 : IsCovariation 𝓕 P M M Q := (Kallenberg.isCovariation_covariation h𝓕 hM hM).1
    have hQπ : IsCovariation 𝓖 P' Mπ Mπ Qπ :=
      isCovariation_comp_of_isStandardExtensionBy h hQ0
    have hQind : Indistinguishable P' Qπ Q' :=
      (Kallenberg.isCovariation_covariation h.isCompleteFor hMπ hMπ).2 Qπ hQπ
    have hVprogπ : IsStronglyProgressive 𝓖 Vπ :=
      isStronglyProgressive_comp_of_isStandardExtensionBy h hJ.integrand.isStronglyProgressive
    have hVfinπ : ∀ᵐ ω' ∂P', ∀ t,
        increasingIntegral (fun s ω' ↦ ‖Vπ s ω'‖ₑ ^ 2) Q' t ω' < ∞ := by
      have hpull : ∀ᵐ ω' ∂P', ∀ t,
          increasingIntegral (fun s ω' ↦ ‖Vπ s ω'‖ₑ ^ 2) Qπ t ω' < ∞ :=
        hπqp.ae hJ.integrand.lt_top
      have hpath := (Kallenberg.Internal.StochasticCalculus.pathMeasure_congr_of_indistinguishable hQind).1
      filter_upwards [hpull, hpath] with ω' hfin hpathω t
      simp only [increasingIntegral]
      rw [← hpathω]
      exact (by simpa only [increasingIntegral] using hfin t)
    have hVπ : IsMartingaleIntegrand 𝓖 P' Mπ Vπ := ⟨hVprogπ, hVfinπ⟩
    obtain ⟨K, hK, -⟩ := Kallenberg.exists_isStochasticIntegral h.isCompleteFor hMπ hVπ
    have hKlm : IsContinuousLocalMartingale 𝓖 P' K := hK.isContinuousLocalMartingale
    let Q2 : ℝ≥0 → Ω → ℝ := finiteVariationIntegral (fun t ω ↦ V t ω * V t ω) Q
    let Q2π : ℝ≥0 → Ω' → ℝ := fun t ω' ↦ Q2 t (π ω')
    have hJJ0 : IsCovariation 𝓕 P J J Q2 :=
      Kallenberg.isCovariation_isStochasticIntegral h𝓕 hJ hJ hQ0
    have hJJπ : IsCovariation 𝓖 P' Jπ Jπ Q2π :=
      isCovariation_comp_of_isStandardExtensionBy h hJJ0
    have hKK : IsCovariation 𝓖 P' K K Q2π := by
      have h := Kallenberg.isCovariation_isStochasticIntegral h.isCompleteFor hK hK hQπ
      exact h
    let F : ℝ≥0 → Ω → ℝ := finiteVariationIntegral V Q
    let Fπ : ℝ≥0 → Ω' → ℝ := fun t ω' ↦ F t (π ω')
    have hJπMπ : IsCovariation 𝓖 P' Jπ Mπ Fπ := by
      have h0 : IsCovariation 𝓕 P J M F := hJ.isCovariation M (covariation 𝓕 P M M) hM hQ0
      exact isCovariation_comp_of_isStandardExtensionBy h h0
    have hMπJπ : IsCovariation 𝓖 P' Mπ Jπ Fπ :=
      (Kallenberg.isCovariation_comm (M := Jπ) (N := Mπ) (V := Fπ)).1 hJπMπ
    have hKJπ_raw : IsCovariation 𝓖 P' K Jπ (finiteVariationIntegral Vπ Fπ) :=
      hK.isCovariation Jπ Fπ hJπ hMπJπ
    have hJπK_raw : IsCovariation 𝓖 P' Jπ K (finiteVariationIntegral Vπ Fπ) :=
      (Kallenberg.isCovariation_comm (M := K) (N := Jπ) (V := finiteVariationIntegral Vπ Fπ)).1 hKJπ_raw
    have hAssocπ : Indistinguishable P' (finiteVariationIntegral Vπ Fπ) Q2π := by
      have hpull := hπqp.ae (finiteVariationIntegral_assoc_self h𝓕 hM hJ.integrand hQ0)
      filter_upwards [hpull] with ω' hω' t
      simpa only [Vπ, F, Fπ, Q2, Q2π, finiteVariationIntegral] using hω' t
    have hJπK : IsCovariation 𝓖 P' Jπ K Q2π :=
      Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h.isCompleteFor hJπK_raw
        (Indistinguishable.refl P' Jπ) (Indistinguishable.refl P' K) hAssocπ
    have hKJπ : IsCovariation 𝓖 P' K Jπ Q2π :=
      (Kallenberg.isCovariation_comm (M := Jπ) (N := K) (V := Q2π)).1 hJπK
    let D : ℝ≥0 → Ω' → ℝ := fun t ω' ↦ Jπ t ω' - K t ω'
    have hDlm : IsContinuousLocalMartingale 𝓖 P' D :=
      Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.sub h.isCompleteFor hJπ hKlm
    have hD0 : ∀ᵐ ω' ∂P', D 0 ω' = 0 := by
      filter_upwards [hJπ0, hK.zero] with ω' h1 h2
      simp [D, Jπ, h1, h2]
    have hDind : Indistinguishable P' (fun t ω' ↦ 1 * Jπ t ω' + (-1) * K t ω') D :=
      Eventually.of_forall fun ω' t ↦ by simp only [D]; ring
    have hzeroQ2 : Indistinguishable P' (fun t ω' ↦ 1 * Q2π t ω' + (-1) * Q2π t ω')
        (fun _ _ ↦ 0) :=
      Eventually.of_forall fun _ _ ↦ by ring
    have hDJπ0 : IsCovariation 𝓖 P' D Jπ (fun _ _ ↦ 0) := by
      have hlin := Kallenberg.isCovariation_linear h.isCompleteFor hJπ hKlm hJπ hJJπ hKJπ 1 (-1)
      exact Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h.isCompleteFor hlin hDind
        (Indistinguishable.refl P' Jπ) hzeroQ2
    have hDK0 : IsCovariation 𝓖 P' D K (fun _ _ ↦ 0) := by
      have hlin := Kallenberg.isCovariation_linear h.isCompleteFor hJπ hKlm hKlm hJπK hKK 1 (-1)
      exact Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h.isCompleteFor hlin hDind
        (Indistinguishable.refl P' K) hzeroQ2
    have hJπD0 : IsCovariation 𝓖 P' Jπ D (fun _ _ ↦ 0) :=
      (Kallenberg.isCovariation_comm (M := D) (N := Jπ) (V := fun _ _ ↦ (0 : ℝ))).1 hDJπ0
    have hKD0 : IsCovariation 𝓖 P' K D (fun _ _ ↦ 0) :=
      (Kallenberg.isCovariation_comm (M := D) (N := K) (V := fun _ _ ↦ (0 : ℝ))).1 hDK0
    have hDzeroCov : IsCovariation 𝓖 P' D D (fun _ _ ↦ 0) := by
      have hlin := Kallenberg.isCovariation_linear h.isCompleteFor hJπ hKlm hDlm hJπD0 hKD0 1 (-1)
      have hzeroV : Indistinguishable P'
          (fun (t : ℝ≥0) (ω' : Ω') ↦ 1 * (0 : ℝ) + (-1) * 0) (fun (_ : ℝ≥0) (_ : Ω') ↦ 0) :=
        Eventually.of_forall fun _ _ ↦ by simp
      exact Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h.isCompleteFor hlin hDind
        (Indistinguishable.refl P' D) hzeroV
    have hDzero := indistinguishable_zero_of_isCovariation_zero h.isCompleteFor hDlm hD0 hDzeroCov
    have hJKind : Indistinguishable P' Jπ K := by
      filter_upwards [hDzero] with ω' hω' t
      have h := hω' t
      simp only [D] at h
      exact sub_eq_zero.1 h
    exact Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_congr h.isCompleteFor hK
      (Indistinguishable.refl P' Mπ) hJKind.symm

set_option linter.style.haveILetI false in
/-- A Brownian motion with independent future increments is a martingale. -/
private lemma martingale_of_isFiltrationBrownianReal {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {𝓖 : Filtration ℝ≥0 m'} {P' : Measure Ω'} {W : ℝ≥0 → Ω' → ℝ}
    (hW : IsFiltrationBrownianReal 𝓖 P' W) : Martingale W 𝓖 P' := by
  haveI : IsProbabilityMeasure P' :=
    (hW.isBrownianReal.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hWm : ∀ t, Measurable (W t) := fun t ↦ (hW.hasIndepFutureIncrements.adapted t).mono (𝓖.le t) le_rfl
  have hWmem : ∀ t, MemLp (W t) 2 P' := fun t ↦
    (hW.isBrownianReal.toIsPreBrownianReal.hasLaw_eval t).memLp
      (memLp_id_gaussianReal' (μ := 0) (v := t) 2 (by norm_num))
  have hWint : ∀ t, Integrable (W t) P' := fun t ↦ (hWmem t).integrable (by norm_num)
  refine ⟨hW.hasIndepFutureIncrements.adapted.stronglyAdapted, fun s t hst ↦ ?_⟩
  let D := fun ω : Ω' ↦ W t ω - W s ω
  have hDm : Measurable D := (hWm t).sub (hWm s)
  have hDind : Indep (MeasurableSpace.comap D inferInstance) (𝓖 s) P' := by
    refine indep_of_indep_of_le_left (hW.hasIndepFutureIncrements.indep s) ?_
    have e : D = (fun y : ℝ≥0 → ℝ ↦ y (t - s)) ∘ fun ω (u : ℝ≥0) ↦ W (s + u) ω - W s ω := by
      funext ω
      simp only [Function.comp_apply, D, add_tsub_cancel_of_le hst]
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (t - s)).comap_le
  have hDlaw : HasLaw D (gaussianReal 0 (t - s)) P' := by
    have h1 := hW.isBrownianReal.toIsPreBrownianReal.hasLaw_sub t s
    have h2 : nndist t.1 s.1 = t - s := by
      ext
      rw [coe_nndist, NNReal.coe_sub hst, Real.dist_eq]
      exact abs_of_nonneg (sub_nonneg.2 hst)
    rwa [h2] at h1
  have hDaemeas : AEMeasurable D P' := hDm.aemeasurable
  have hDsm : StronglyMeasurable[MeasurableSpace.comap D inferInstance] D :=
    (comap_measurable D).stronglyMeasurable
  have hDcond : P'[D | 𝓖 s] =ᵐ[P'] fun _ ↦ 0 := by
    have h := condExp_indep_eq (μ := P') (m₁ := MeasurableSpace.comap D inferInstance)
      (m₂ := 𝓖 s) (f := D) hDm.comap_le (𝓖.le s) hDsm hDind
    refine h.trans ?_
    filter_upwards with ω
    rw [hDlaw.integral_eq, integral_id_gaussianReal]
  have hsub := condExp_sub (hWint t) (hWint s) (𝓖 s)
  have hWs_eq := condExp_of_stronglyMeasurable (𝓖.le s)
    ((hW.hasIndepFutureIncrements.adapted s).stronglyMeasurable) (hWint s)
  filter_upwards [hsub, hDcond] with ω hsubω hDω
  have hDω' : P'[W t - W s | 𝓖 s] ω = 0 := hDω
  have h0 : (P'[W t | 𝓖 s] - P'[W s | 𝓖 s]) ω = 0 := by
    rw [← hsubω, hDω']
  simpa [Pi.sub_apply, hWs_eq, sub_eq_zero] using h0

/-- The second moment of `N(0, v)` is `v`. -/
private lemma integral_sq_gaussianReal_zero (v : ℝ≥0) :
    ∫ x, x * x ∂(gaussianReal 0 v) = (v : ℝ) := by
  have h := variance_of_integral_eq_zero (μ := gaussianReal 0 v) (X := id) aemeasurable_id
    (by simp)
  rw [variance_id_gaussianReal] at h
  simpa [pow_two] using h.symm

set_option linter.style.haveILetI false in
/-- The square of a Brownian increment has expectation equal to its time length. -/
private lemma integral_sq_sub_of_isFiltrationBrownianReal {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {𝓖 : Filtration ℝ≥0 m'} {P' : Measure Ω'} {W : ℝ≥0 → Ω' → ℝ}
    (hW : IsFiltrationBrownianReal 𝓖 P' W) {s t : ℝ≥0} (hst : s ≤ t) :
    ∫ ω, (W t ω - W s ω) ^ 2 ∂P' = ((t - s : ℝ≥0) : ℝ) := by
  haveI : IsProbabilityMeasure P' :=
    (hW.isBrownianReal.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hWmart := martingale_of_isFiltrationBrownianReal hW
  have hWmem : ∀ t, MemLp (W t) 2 P' := fun t ↦
    (hW.isBrownianReal.toIsPreBrownianReal.hasLaw_eval t).memLp
      (memLp_id_gaussianReal' (μ := 0) (v := t) 2 (by norm_num))
  have hsq (r : ℝ≥0) : ∫ ω, W r ω ^ 2 ∂P' = (r : ℝ) := by
    have hcomp := (hW.isBrownianReal.toIsPreBrownianReal.hasLaw_eval r).integral_comp
      (f := fun x : ℝ ↦ x * x) (by fun_prop)
    simpa [Function.comp_apply, pow_two, integral_sq_gaussianReal_zero r] using hcomp
  have hts := Kallenberg.Internal.StochasticCalculus.integral_sq_eq_add_integral_sub_sq hWmart hWmem hst
  rw [hsq t, hsq s] at hts
  have hsub : ((t : ℝ) - (s : ℝ)) = ((t - s : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_sub hst]
  linarith

set_option linter.style.haveILetI false in
/-- Products of Brownian increments over disjoint time intervals have zero expectation. -/
private lemma integral_increment_mul_increment_eq_zero {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {𝓖 : Filtration ℝ≥0 m'} {P' : Measure Ω'} {W : ℝ≥0 → Ω' → ℝ}
    (hW : IsFiltrationBrownianReal 𝓖 P' W) {a b c d : ℝ≥0} (hab : a ≤ b) (hbc : b ≤ c)
    (hcd : c ≤ d) :
    ∫ ω, (W b ω - W a ω) * (W d ω - W c ω) ∂P' = 0 := by
  haveI : IsProbabilityMeasure P' :=
    (hW.isBrownianReal.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  have hWmart := martingale_of_isFiltrationBrownianReal hW
  have hWmem : ∀ t, MemLp (W t) 2 P' := fun t ↦
    (hW.isBrownianReal.toIsPreBrownianReal.hasLaw_eval t).memLp
      (memLp_id_gaussianReal' (μ := 0) (v := t) 2 (by norm_num))
  have hXsm : StronglyMeasurable[𝓖 c] (fun ω ↦ W b ω - W a ω) :=
    (((hW.hasIndepFutureIncrements.adapted b).stronglyMeasurable).mono (𝓖.mono hbc)).sub
      (((hW.hasIndepFutureIncrements.adapted a).stronglyMeasurable).mono (𝓖.mono (hab.trans hbc)))
  exact Kallenberg.Internal.StochasticCalculus.integral_mul_increment_eq_zero hWmart hWmem hcd hXsm
    ((hWmem b).sub (hWmem a))

/-- If `X` and `Y` are square integrable and orthogonal, then `E[(X + Y)²] = E[X²] + E[Y²]`. -/
private lemma integral_add_sq_of_orthogonal {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (horth : ∫ ω, X ω * Y ω ∂P = 0) :
    ∫ ω, (X ω + Y ω) ^ 2 ∂P = ∫ ω, X ω ^ 2 ∂P + ∫ ω, Y ω ^ 2 ∂P := by
  have hX2 : Integrable (fun ω ↦ X ω ^ 2) P := hX.integrable_sq
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) P := hY.integrable_sq
  have hXY : Integrable (fun ω ↦ X ω * Y ω) P := hX.integrable_mul hY
  have hXY2 : Integrable (fun ω ↦ 2 * (X ω * Y ω)) P := hXY.const_mul 2
  calc
    ∫ ω, (X ω + Y ω) ^ 2 ∂P
        = ∫ ω, (X ω ^ 2 + Y ω ^ 2) + 2 * (X ω * Y ω) ∂P := by
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          ring
    _ = ∫ ω, X ω ^ 2 + Y ω ^ 2 ∂P + ∫ ω, 2 * (X ω * Y ω) ∂P :=
          integral_add (hX2.add hY2) hXY2
    _ = (∫ ω, X ω ^ 2 ∂P + ∫ ω, Y ω ^ 2 ∂P) + 2 * ∫ ω, X ω * Y ω ∂P := by
          rw [integral_add hX2 hY2, integral_const_mul]
    _ = ∫ ω, X ω ^ 2 ∂P + ∫ ω, Y ω ^ 2 ∂P := by rw [horth]; ring

set_option linter.style.haveILetI false in
/-- Sums of expected squared increments of a square-integrable martingale telescope. -/
private lemma integral_sum_sq_increments_eq {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {A : ℝ≥0 → Ω → ℝ}
    (hA : Martingale A 𝓕 P) (hL2 : ∀ t, MemLp (A t) 2 P)
    {u : ℕ → ℝ≥0} (hu : Monotone u) (K : ℕ) :
    ∑ k ∈ Finset.range K, ∫ ω, (A (u (k + 1)) ω - A (u k) ω) ^ 2 ∂P =
      ∫ ω, (A (u K) ω - A (u 0) ω) ^ 2 ∂P := by
  induction K with
  | zero =>
      simp
  | succ K ih =>
      rw [Finset.sum_range_succ, ih]
      let X : Ω → ℝ := fun ω ↦ A (u K) ω - A (u 0) ω
      let Y : Ω → ℝ := fun ω ↦ A (u (K + 1)) ω - A (u K) ω
      have hX : MemLp X 2 P := (hL2 _).sub (hL2 _)
      have hY : MemLp Y 2 P := (hL2 _).sub (hL2 _)
      have hXsm : StronglyMeasurable[𝓕 (u K)] X :=
        ((hA.stronglyAdapted (u K))).sub
          ((hA.stronglyAdapted (u 0)).mono (𝓕.mono (hu (Nat.zero_le K))))
      have horth : ∫ ω, X ω * Y ω ∂P = 0 :=
        Kallenberg.Internal.StochasticCalculus.integral_mul_increment_eq_zero hA hL2 (hu K.le_succ) hXsm hX
      have hadd := integral_add_sq_of_orthogonal hX hY horth
      have hfun : (fun ω ↦ (X ω + Y ω) ^ 2) = fun ω ↦ (A (u (K + 1)) ω - A (u 0) ω) ^ 2 := by
        funext ω
        simp only [X, Y]
        ring
      rw [hfun] at hadd
      rw [hadd]

set_option linter.style.haveILetI false in
/-- The squared sum of products of independent sequences, when the second sequence is orthogonal,
reduces to the sum of diagonal expectations. -/
private lemma integral_sq_sum_mul_eq_sum_diag {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {U V : ι → Ω' → ℝ} {μ : ι → ℝ}
    (hTint : ∀ k ∈ s, ∀ l ∈ s,
      Integrable (fun ω ↦ (U k ω * U l ω) * (V k ω * V l ω)) P')
    (hfactor : ∀ k ∈ s, ∀ l ∈ s,
      ∫ ω, (U k ω * U l ω) * (V k ω * V l ω) ∂P' =
        (∫ ω, U k ω * U l ω ∂P') * (∫ ω, V k ω * V l ω ∂P'))
    (horth : ∀ k ∈ s, ∀ l ∈ s, k ≠ l → ∫ ω, V k ω * V l ω ∂P' = 0)
    (hdiag : ∀ k ∈ s, ∫ ω, V k ω * V k ω ∂P' = μ k) :
    ∫ ω, (∑ k ∈ s, U k ω * V k ω) ^ 2 ∂P' =
      ∑ k ∈ s, (∫ ω, U k ω * U k ω ∂P') * μ k := by
  have hsquare : (fun ω ↦ (∑ k ∈ s, U k ω * V k ω) ^ 2) =
      fun ω ↦ ∑ k ∈ s, ∑ l ∈ s, (U k ω * U l ω) * (V k ω * V l ω) := by
    funext ω
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hsquare]
  have hinner (k : ι) (hk : k ∈ s) :
      Integrable (fun ω ↦ ∑ l ∈ s, (U k ω * U l ω) * (V k ω * V l ω)) P' :=
    integrable_finsetSum s fun l hl ↦ hTint k hk l hl
  rw [integral_finsetSum s hinner]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_finsetSum s fun l hl ↦ hTint k hk l hl]
  rw [Finset.sum_eq_single k]
  · rw [hfactor k hk k hk, hdiag k hk]
  · intro l hl hlk
    rw [hfactor k hk l hl, horth k hk l hl hlk.symm, mul_zero]
  · intro hknot
    exact absurd hk hknot

/-- Change of variables for a measure-preserving map, in integral form. -/
private lemma integral_comp_of_measurePreserving {Ω Ω' : Type*} {m : MeasurableSpace Ω}
    {m' : MeasurableSpace Ω'} {P : Measure Ω} {P' : Measure Ω'} {π : Ω' → Ω}
    (hπ : @MeasurePreserving Ω' Ω m' m π P' P) {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) :
    ∫ ω', f (π ω') ∂P' = ∫ ω, f ω ∂P := by
  rw [← hπ.map_eq]
  exact (integral_map hπ.aemeasurable (by rwa [hπ.map_eq])).symm

set_option linter.style.haveILetI false in
/-- For a bounded martingale `A` independent of a Brownian motion `W`, the expected square of the
sum of products of increments along the uniform partition of `[0, t]` is at most a constant times
the mesh. -/
private lemma integral_sq_uniform_sum_le {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {𝓖 : Filtration ℝ≥0 m'} {P' : Measure Ω'} {π : Ω' → Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} {A : ℝ≥0 → Ω → ℝ} {C : ℝ}
    (hA : Martingale A 𝓕 P) (hL2 : ∀ t, MemLp (A t) 2 P)
    (hAbdd : ∀ᵐ ω ∂P, ∀ t, |A t ω| ≤ C)
    (hπ : @MeasurePreserving Ω' Ω m' m π P' P)
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsFiltrationBrownianReal 𝓖 P' W)
    (hind : IndepFun (fun ω t ↦ W t ω) π P') (t : ℝ≥0) (n : ℕ) :
    ∫ ω', (∑ k ∈ Finset.range (n + 1),
      (A ((k + 1 : ℕ) * t / ((n + 1 : ℕ) : ℝ≥0)) (π ω') -
          A ((k : ℕ) * t / ((n + 1 : ℕ) : ℝ≥0)) (π ω')) *
        (W ((k + 1 : ℕ) * t / ((n + 1 : ℕ) : ℝ≥0)) ω' -
          W ((k : ℕ) * t / ((n + 1 : ℕ) : ℝ≥0)) ω')) ^ 2 ∂P' ≤
      ((t / ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) * (4 * |C| ^ 2) := by
  haveI : IsProbabilityMeasure P' :=
    (hW.isBrownianReal.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  let N : ℕ := n + 1
  let p : ℕ → ℝ≥0 := fun k ↦ (k : ℝ≥0) * t / (N : ℝ≥0)
  have hNpos : (0 : ℝ≥0) < (N : ℝ≥0) := by exact_mod_cast Nat.succ_pos n
  have hpmono : Monotone p := by
    intro i j hij
    simp only [p]
    gcongr
  have hpstep (k : ℕ) : p (k + 1) - p k = t / (N : ℝ≥0) := by
    simp only [p, Nat.cast_add, Nat.cast_one]
    rw [← NNReal.sub_div]
    congr 1
    rw [add_mul, one_mul, add_comm (↑k * t) t]
    exact add_tsub_cancel_right t (↑k * t)
  have hp0 : p 0 = 0 := by simp [p]
  have hpN : p N = t := by
    simp only [p]
    field_simp
  let U : ℕ → Ω' → ℝ := fun k ω' ↦ A (p (k + 1)) (π ω') - A (p k) (π ω')
  let V : ℕ → Ω' → ℝ := fun k ω' ↦ W (p (k + 1)) ω' - W (p k) ω'
  let μ : ℕ → ℝ := fun _ ↦ ((t / (N : ℝ≥0) : ℝ≥0) : ℝ)
  have hWmem : ∀ r : ℝ≥0, MemLp (W r) 2 P' := fun r ↦
    (hW.isBrownianReal.toIsPreBrownianReal.hasLaw_eval r).memLp
      (memLp_id_gaussianReal' (μ := 0) (v := r) 2 (by norm_num))
  have hVmem : ∀ k, MemLp (V k) 2 P' := fun k ↦ (hWmem _).sub (hWmem _)
  have hAmeas (r : ℝ≥0) : Measurable (A r) :=
    ((hA.stronglyAdapted r).mono (𝓕.le r)).measurable
  have hWmeas (r : ℝ≥0) : Measurable (W r) :=
    (hW.hasIndepFutureIncrements.adapted r).mono (𝓖.le r) le_rfl
  have hWfun_meas : Measurable (fun ω' (r : ℝ≥0) ↦ W r ω') :=
    measurable_pi_iff.mpr hWmeas
  have hUmeas : ∀ k, Measurable (U k) := fun k ↦
    ((hAmeas _).sub (hAmeas _)).comp hπ.measurable
  have hdiag : ∀ k ∈ Finset.range N, ∫ ω', V k ω' * V k ω' ∂P' = μ k := by
    intro k _
    have h := integral_sq_sub_of_isFiltrationBrownianReal hW (hpmono (Nat.le_succ k))
    calc
      ∫ ω', V k ω' * V k ω' ∂P'
          = ∫ ω', (W (p (k + 1)) ω' - W (p k) ω') ^ 2 ∂P' := by
            refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
            simp only [V, sq]
      _ = ((p (k + 1) - p k : ℝ≥0) : ℝ) := h
      _ = μ k := by rw [hpstep k]
  have horth : ∀ k ∈ Finset.range N, ∀ l ∈ Finset.range N, k ≠ l →
      ∫ ω', V k ω' * V l ω' ∂P' = 0 := by
    intro k _ l _ hkl
    rcases lt_or_gt_of_ne hkl with hkl | hlk
    · have hle : p (k + 1) ≤ p l := hpmono (Nat.succ_le_of_lt hkl)
      have h := integral_increment_mul_increment_eq_zero hW (hpmono (Nat.le_succ k)) hle
        (hpmono (Nat.le_succ l))
      simpa only [V] using h
    · have hle : p (l + 1) ≤ p k := hpmono (Nat.succ_le_of_lt hlk)
      have h := integral_increment_mul_increment_eq_zero hW (hpmono (Nat.le_succ l)) hle
        (hpmono (Nat.le_succ k))
      have hcomm : (fun ω' ↦ V k ω' * V l ω') = fun ω' ↦ V l ω' * V k ω' := by
        funext ω'
        ring
      rw [hcomm]
      simpa only [V] using h
  have hfactor : ∀ k ∈ Finset.range N, ∀ l ∈ Finset.range N,
      ∫ ω', (U k ω' * U l ω') * (V k ω' * V l ω') ∂P' =
        (∫ ω', U k ω' * U l ω' ∂P') * (∫ ω', V k ω' * V l ω' ∂P') := by
    intro k _ l _
    let φ : (ℝ≥0 → ℝ) → ℝ := fun w ↦
      (w (p (k + 1)) - w (p k)) * (w (p (l + 1)) - w (p l))
    let ψ : Ω → ℝ := fun ω ↦
      (A (p (k + 1)) ω - A (p k) ω) * (A (p (l + 1)) ω - A (p l) ω)
    have hφ : Measurable φ := by
      have h1 : Measurable (fun w : ℝ≥0 → ℝ ↦ w (p (k + 1)) - w (p k)) :=
        (measurable_pi_apply (p (k + 1))).sub (measurable_pi_apply (p k))
      have h2 : Measurable (fun w : ℝ≥0 → ℝ ↦ w (p (l + 1)) - w (p l)) :=
        (measurable_pi_apply (p (l + 1))).sub (measurable_pi_apply (p l))
      exact h1.mul h2
    have hψ : Measurable ψ := by
      exact ((hAmeas _).sub (hAmeas _)).mul ((hAmeas _).sub (hAmeas _))
    have hInd : IndepFun (φ ∘ fun ω' (r : ℝ≥0) ↦ W r ω') (ψ ∘ π) P' :=
      hind.comp hφ hψ
    have h1 : AEStronglyMeasurable (φ ∘ fun ω' (r : ℝ≥0) ↦ W r ω') P' :=
      (hφ.comp hWfun_meas).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (ψ ∘ π) P' :=
      (hψ.comp hπ.measurable).aestronglyMeasurable
    calc
      ∫ ω', (U k ω' * U l ω') * (V k ω' * V l ω') ∂P'
          = ∫ ω', (φ ∘ fun ω' (r : ℝ≥0) ↦ W r ω') ω' * (ψ ∘ π) ω' ∂P' := by
            refine integral_congr_ae (.of_forall fun ω' ↦ ?_)
            simp only [Function.comp_apply, φ, ψ, U, V]
            ring
      _ = (∫ ω', (φ ∘ fun ω' (r : ℝ≥0) ↦ W r ω') ω' ∂P') *
            (∫ ω', (ψ ∘ π) ω' ∂P') := hInd.integral_mul_eq_mul_integral h1 h2
      _ = (∫ ω', (ψ ∘ π) ω' ∂P') *
            (∫ ω', (φ ∘ fun ω' (r : ℝ≥0) ↦ W r ω') ω' ∂P') := by rw [mul_comm]
      _ = (∫ ω', U k ω' * U l ω' ∂P') * (∫ ω', V k ω' * V l ω' ∂P') := rfl
  have hTint : ∀ k ∈ Finset.range N, ∀ l ∈ Finset.range N,
      Integrable (fun ω' ↦ (U k ω' * U l ω') * (V k ω' * V l ω')) P' := by
    intro k _ l _
    have hVint : Integrable (fun ω' ↦ V k ω' * V l ω') P' :=
      (hVmem k).integrable_mul (hVmem l)
    have hUae : AEStronglyMeasurable (fun ω' ↦ U k ω' * U l ω') P' :=
      ((hUmeas k).mul (hUmeas l)).aestronglyMeasurable
    have hUbdd : ∀ᵐ ω' ∂P', ‖U k ω' * U l ω'‖ ≤ (2 * |C|) * (2 * |C|) := by
      filter_upwards [hπ.quasiMeasurePreserving.ae hAbdd] with ω' hb
      have hk : |A (p (k + 1)) (π ω') - A (p k) (π ω')| ≤ 2 * |C| := by
        calc
          |A (p (k + 1)) (π ω') - A (p k) (π ω')|
              ≤ |A (p (k + 1)) (π ω')| + |A (p k) (π ω')| := abs_sub _ _
          _ ≤ |C| + |C| := add_le_add (le_trans (hb _) (le_abs_self C))
              (le_trans (hb _) (le_abs_self C))
          _ = 2 * |C| := by ring
      have hl : |A (p (l + 1)) (π ω') - A (p l) (π ω')| ≤ 2 * |C| := by
        calc
          |A (p (l + 1)) (π ω') - A (p l) (π ω')|
              ≤ |A (p (l + 1)) (π ω')| + |A (p l) (π ω')| := abs_sub _ _
          _ ≤ |C| + |C| := add_le_add (le_trans (hb _) (le_abs_self C))
              (le_trans (hb _) (le_abs_self C))
          _ = 2 * |C| := by ring
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul hk hl (abs_nonneg _) (by positivity)
    exact hVint.bdd_mul hUae hUbdd
  have hsum := integral_sq_sum_mul_eq_sum_diag (Finset.range N) hTint hfactor horth hdiag
  have hsum' : ∫ ω', (∑ k ∈ Finset.range N, U k ω' * V k ω') ^ 2 ∂P' =
      (∑ k ∈ Finset.range N, ∫ ω', U k ω' ^ 2 ∂P') * μ 0 := by
    simpa only [μ, sq, Finset.sum_mul] using hsum
  have hpullU (k : ℕ) :
      ∫ ω', U k ω' ^ 2 ∂P' =
        ∫ ω, (A (p (k + 1)) ω - A (p k) ω) ^ 2 ∂P := by
    have hf : AEStronglyMeasurable (fun ω ↦ (A (p (k + 1)) ω - A (p k) ω) ^ 2) P :=
      ((hAmeas _).sub (hAmeas _)).pow_const 2 |>.aestronglyMeasurable
    exact integral_comp_of_measurePreserving hπ hf
  have htelescope := integral_sum_sq_increments_eq hA hL2 hpmono N
  have hAbound : ∫ ω, (A (p N) ω - A (p 0) ω) ^ 2 ∂P ≤ 4 * |C| ^ 2 := by
    have hint : Integrable (fun ω ↦ (A (p N) ω - A (p 0) ω) ^ 2) P :=
      ((hL2 _).sub (hL2 _)).integrable_sq
    have hpoint : ∀ᵐ ω ∂P, (A (p N) ω - A (p 0) ω) ^ 2 ≤ 4 * |C| ^ 2 := by
      filter_upwards [hAbdd] with ω hω
      have hdiff : |A (p N) ω - A (p 0) ω| ≤ 2 * |C| := by
        calc
          |A (p N) ω - A (p 0) ω| ≤ |A (p N) ω| + |A (p 0) ω| := abs_sub _ _
          _ ≤ |C| + |C| := add_le_add (le_trans (hω _) (le_abs_self C))
              (le_trans (hω _) (le_abs_self C))
          _ = 2 * |C| := by ring
      calc
        (A (p N) ω - A (p 0) ω) ^ 2 = |A (p N) ω - A (p 0) ω| ^ 2 := by rw [sq_abs]
        _ ≤ (2 * |C|) ^ 2 := by gcongr
        _ = 4 * |C| ^ 2 := by ring
    have hmono := integral_mono_ae hint (integrable_const (4 * |C| ^ 2)) hpoint
    simpa using hmono
  calc
    ∫ ω', (∑ k ∈ Finset.range (n + 1),
        (A ((k + 1 : ℕ) * t / ((n + 1 : ℕ) : ℝ≥0)) (π ω') -
            A ((k : ℕ) * t / ((n + 1 : ℕ) : ℝ≥0)) (π ω')) *
          (W ((k + 1 : ℕ) * t / ((n + 1 : ℕ) : ℝ≥0)) ω' -
            W ((k : ℕ) * t / ((n + 1 : ℕ) : ℝ≥0)) ω')) ^ 2 ∂P'
        = ∫ ω', (∑ k ∈ Finset.range N, U k ω' * V k ω') ^ 2 ∂P' := by rfl
    _ = (∑ k ∈ Finset.range N, ∫ ω', U k ω' ^ 2 ∂P') * μ 0 := hsum'
    _ = (∑ k ∈ Finset.range N,
          ∫ ω, (A (p (k + 1)) ω - A (p k) ω) ^ 2 ∂P) * μ 0 := by
        simp_rw [hpullU]
    _ = (∫ ω, (A (p N) ω - A (p 0) ω) ^ 2 ∂P) * μ 0 := by rw [htelescope]
    _ = (∫ ω, (A t ω - A 0 ω) ^ 2 ∂P) * ((t / (N : ℝ≥0) : ℝ≥0) : ℝ) := by
        rw [hpN, hp0]
    _ = ((t / ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) * ∫ ω, (A t ω - A 0 ω) ^ 2 ∂P := by
        ring
    _ ≤ ((t / ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) * (4 * |C| ^ 2) := by
        gcongr
        simpa only [hpN, hp0] using hAbound

set_option linter.style.haveILetI false in
/-- A sequence converging to `0` in `L²` converges to `0` in probability. -/
private lemma tendstoInMeasure_zero_of_integral_sq_tendsto_zero {Ω : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : ℕ → Ω → ℝ}
    (hf_meas : ∀ n, AEStronglyMeasurable (f n) μ)
    (hf_sq_int : ∀ n, Integrable (fun ω ↦ (f n ω) ^ 2) μ)
    (hlim : Tendsto (fun n ↦ ∫ ω, (f n ω) ^ 2 ∂μ) atTop (𝓝 0)) :
    TendstoInMeasure μ f atTop (fun _ ↦ 0) := by
  have hG : Tendsto (fun n ↦ ENNReal.ofReal (∫ ω, (f n ω) ^ 2 ∂μ)) atTop (𝓝 0) := by
    have hcont : Tendsto ENNReal.ofReal (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ≥0∞)) := by
      simpa using ENNReal.continuous_ofReal.tendsto 0
    simpa [Function.comp_def] using hcont.comp hlim
  refine tendstoInMeasure_of_ne_top fun ε hε hε_top ↦ ?_
  rw [ENNReal.tendsto_nhds_zero]
  have hεpow_pos : 0 < ε ^ (2 : ℝ) := ENNReal.rpow_pos hε hε_top
  have hεpow_top : ε ^ (2 : ℝ) ≠ ∞ := by finiteness
  intro δ hδ
  have hGδ : ∀ᶠ n in atTop, ENNReal.ofReal (∫ ω, (f n ω) ^ 2 ∂μ) ≤ ε ^ (2 : ℝ) * δ :=    (ENNReal.tendsto_nhds_zero.1 hG) (ε ^ (2 : ℝ) * δ) (ENNReal.mul_pos hεpow_pos.ne' hδ.ne')
  refine hGδ.mono fun n hn ↦ ?_
  have hset : {x | ε ≤ edist (f n x) 0} = {x | ε ≤ ‖f n x‖ₑ} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [edist_eq_enorm_sub, sub_zero]
  rw [hset]
  have hmarkov := MeasureTheory.mul_meas_ge_le_pow_eLpNorm' (μ := μ) (p := (2 : ℝ≥0∞))
    (by norm_num) (by norm_num) (f := f n) ε
  have hELp : eLpNorm (f n) (2 : ℝ≥0∞) μ ^ (2 : ℝ) =
      ENNReal.ofReal (∫ ω, (f n ω) ^ 2 ∂μ) := by
    have h0 := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f n) (p := (2 : ℝ≥0))
      (by norm_num) (hf_meas n)
    have h0' : eLpNorm (f n) (2 : ℝ≥0∞) μ ^ (2 : ℝ) =
        ∫⁻ x, ‖f n x‖ₑ ^ (2 : ℝ) ∂μ := by
      simpa using h0
    rw [h0']
    calc
      ∫⁻ x, ‖f n x‖ₑ ^ (2 : ℝ) ∂μ
          = ∫⁻ x, ENNReal.ofReal ((f n x) ^ 2) ∂μ := by
            refine lintegral_congr fun x ↦ ?_
            rw [ENNReal.rpow_two, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
              sq_abs]
      _ = ENNReal.ofReal (∫ x, (f n x) ^ 2 ∂μ) :=
            (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hf_sq_int n)
              (.of_forall fun x ↦ sq_nonneg _)).symm
  have hineq : ε ^ (2 : ℝ) * μ {x | ε ≤ ‖f n x‖ₑ} ≤ ε ^ (2 : ℝ) * δ := by
    calc
      ε ^ (2 : ℝ) * μ {x | ε ≤ ‖f n x‖ₑ}
          ≤ eLpNorm (f n) (2 : ℝ≥0∞) μ ^ (2 : ℝ) := hmarkov
      _ = ENNReal.ofReal (∫ ω, (f n ω) ^ 2 ∂μ) := hELp
      _ ≤ ε ^ (2 : ℝ) * δ := hn
  exact (ENNReal.mul_le_mul_iff_right hεpow_pos.ne' hεpow_top).1 hineq

set_option linter.style.haveILetI false in
/-- If `A` is a bounded martingale independent of a Brownian motion `W`, then `[A ∘ π, W] = 0`. -/
private lemma isCovariation_zero_of_indep_of_bounded_martingale [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {Ω' : Type*} {m' : MeasurableSpace Ω'}
    {𝓖 : Filtration ℝ≥0 m'} {P' : Measure Ω'} {π : Ω' → Ω}
    (h : @IsStandardExtensionBy Ω m Ω' m' 𝓕 P 𝓖 P' π)
    {A : ℝ≥0 → Ω → ℝ} {C : ℝ} (hA : Martingale A 𝓕 P) (hL2 : ∀ t, MemLp (A t) 2 P)
    (hAcont : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω)
    (hAbdd : ∀ᵐ ω ∂P, ∀ t, |A t ω| ≤ C)
    {W : ℝ≥0 → Ω' → ℝ} (hW : IsFiltrationBrownianReal 𝓖 P' W)
    (hind : IndepFun (fun ω t ↦ W t ω) π P') :
    IsCovariation 𝓖 P' (fun t ω' ↦ A t (π ω')) W (fun _ _ ↦ 0) := by
  haveI : IsProbabilityMeasure P' :=
    (hW.isBrownianReal.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  haveI : 𝓖.IsRightContinuous := h.isRightContinuous
  have hAclm : IsContinuousLocalMartingale 𝓕 P A :=
    ⟨Kallenberg.Internal.StochasticCalculus.isLocalMartingale_of_martingale hA, hAcont⟩
  have hAπclm : IsContinuousLocalMartingale 𝓖 P' (fun t ω' ↦ A t (π ω')) :=
    (isContinuousLocalMartingale_comp_of_isStandardExtensionBy
      (M := A) (N := A) (V := A) (C := A) (J := A) h𝓕 h hAclm hAclm).1
  have hWclm : IsContinuousLocalMartingale 𝓖 P' W :=
    (Kallenberg.isCovariation_brownian hW.isBrownianReal hW.hasIndepFutureIncrements).1
  obtain ⟨Cov, hCov, -⟩ := Kallenberg.exists_isCovariation h.isCompleteFor hAπclm hWclm
  have hCovzero (t : ℝ≥0) : Cov t =ᵐ[P'] fun _ ↦ 0 := by
    let p : ℕ → ℕ → ℝ≥0 := fun n k ↦ (k : ℝ≥0) * t / ((n + 1 : ℕ) : ℝ≥0)
    let U : ℕ → ℕ → Ω' → ℝ := fun n k ω' ↦ A (p n (k + 1)) (π ω') - A (p n k) (π ω')
    let V : ℕ → ℕ → Ω' → ℝ := fun n k ω' ↦ W (p n (k + 1)) ω' - W (p n k) ω'
    let S : ℕ → Ω' → ℝ := fun n ω' ↦ ∑ k ∈ Finset.range (n + 1), U n k ω' * V n k ω'
    have hAmeas (r : ℝ≥0) : Measurable (A r) :=
      ((hA.stronglyAdapted r).mono (𝓕.le r)).measurable
    have hWmeas (r : ℝ≥0) : Measurable (W r) :=
      (hW.hasIndepFutureIncrements.adapted r).mono (𝓖.le r) le_rfl
    have hWmem : ∀ r : ℝ≥0, MemLp (W r) 2 P' := fun r ↦
      (hW.isBrownianReal.toIsPreBrownianReal.hasLaw_eval r).memLp
        (memLp_id_gaussianReal' (μ := 0) (v := r) 2 (by norm_num))
    have hSmeas (n : ℕ) : Measurable (S n) := by
      refine Finset.measurable_sum _ fun k _ ↦ ?_
      exact (((hAmeas _).sub (hAmeas _)).comp h.measurePreserving.measurable).mul
        ((hWmeas _).sub (hWmeas _))
    have hbddπ : ∀ᵐ ω' ∂P', ∀ r, |A r (π ω')| ≤ C :=
      h.measurePreserving.quasiMeasurePreserving.ae hAbdd
    have hUmem (n k : ℕ) : MemLp (U n k) 2 P' := by
      have hmeas : Measurable (U n k) :=
        ((hAmeas _).sub (hAmeas _)).comp h.measurePreserving.measurable
      refine MemLp.of_bound hmeas.aestronglyMeasurable (2 * |C|) ?_
      filter_upwards [hbddπ] with ω' hb
      rw [Real.norm_eq_abs]
      calc
        |A (p n (k + 1)) (π ω') - A (p n k) (π ω')|
            ≤ |A (p n (k + 1)) (π ω')| + |A (p n k) (π ω')| := abs_sub _ _
        _ ≤ |C| + |C| := add_le_add (le_trans (hb _) (le_abs_self C))
            (le_trans (hb _) (le_abs_self C))
        _ = 2 * |C| := by ring
    have hVmem (n k : ℕ) : MemLp (V n k) 2 P' := (hWmem _).sub (hWmem _)
    have hS_L2 (n : ℕ) : MemLp (S n) 2 P' := by
      have hterm (k : ℕ) : MemLp (fun ω' ↦ U n k ω' * V n k ω') 2 P' := by
        have hUbdd : ∀ᵐ ω' ∂P', ‖U n k ω'‖ ≤ 2 * |C| := by
          filter_upwards [hbddπ] with ω' hb
          rw [Real.norm_eq_abs]
          calc
            |A (p n (k + 1)) (π ω') - A (p n k) (π ω')|
                ≤ |A (p n (k + 1)) (π ω')| + |A (p n k) (π ω')| := abs_sub _ _
            _ ≤ |C| + |C| := add_le_add (le_trans (hb _) (le_abs_self C))
                (le_trans (hb _) (le_abs_self C))
            _ = 2 * |C| := by ring
        have hUVae : AEStronglyMeasurable (fun ω' ↦ U n k ω' * V n k ω') P' := by
          have hmeas : Measurable (U n k) :=
            ((hAmeas _).sub (hAmeas _)).comp h.measurePreserving.measurable
          have hVmeas : Measurable (V n k) := (hWmeas _).sub (hWmeas _)
          exact (hmeas.mul hVmeas).aestronglyMeasurable
        refine MemLp.of_le_enorm ((hVmem n k).const_mul (2 * |C|)) hUVae ?_
        have hconst_nn : 0 ≤ 2 * |C| := by positivity
        filter_upwards [hUbdd] with ω' hb
        rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
          ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)]
        rw [abs_mul (U n k ω') (V n k ω'), abs_mul (2 * |C|) (V n k ω'),
          abs_of_nonneg hconst_nn]
        exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      have hsum := memLp_finsetSum (Finset.range (n + 1)) (fun k _ ↦ hterm k)
      simpa only [S] using hsum
    have hbound (n : ℕ) : ∫ ω', S n ω' ^ 2 ∂P' ≤
        ((t / ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) * (4 * C ^ 2) := by
      have h := integral_sq_uniform_sum_le hA hL2 hAbdd h.measurePreserving hW hind t n
      simpa only [S, U, V, p, sq_abs] using h
    have hmesh : Tendsto (fun n : ℕ ↦ ((t / ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ))
        atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := (t : ℝ))).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      simp only [mul_zero, div_eq_mul_inv] at h
      exact Tendsto.congr (fun n ↦ by push_cast; ring) h
    have hupper : Tendsto (fun n : ℕ ↦
        ((t / ((n + 1 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) * (4 * C ^ 2)) atTop (𝓝 0) := by
      have h := hmesh.mul_const (4 * C ^ 2)
      simpa only [zero_mul] using h
    have hlim_int : Tendsto (fun n : ℕ ↦ ∫ ω', S n ω' ^ 2 ∂P') atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper ?_ ?_
      · intro n
        exact integral_nonneg fun ω' ↦ sq_nonneg (S n ω')
      · intro n
        exact hbound n
    have hzero : TendstoInMeasure P' S atTop (fun _ ↦ 0) :=
      tendstoInMeasure_zero_of_integral_sq_tendsto_zero
        (fun n ↦ (hSmeas n).aestronglyMeasurable)
        (fun n ↦ (hS_L2 n).integrable_sq) hlim_int
    have hpstep (n k : ℕ) : p n (k + 1) - p n k = t / ((n + 1 : ℕ) : ℝ≥0) := by
      simp only [p, Nat.cast_add, Nat.cast_one]
      rw [← NNReal.sub_div]
      congr 1
      rw [add_mul, one_mul, add_comm (↑k * t) t]
      exact add_tsub_cancel_right t (↑k * t)
    have hmesh_eq (n : ℕ) :
        (Finset.range (n + 1)).sup (fun k ↦ p n (k + 1) - p n k) =
          t / ((n + 1 : ℕ) : ℝ≥0) := by
      have hconst : (Finset.range (n + 1)).sup (fun k ↦ p n (k + 1) - p n k) =
          (Finset.range (n + 1)).sup (fun _ : ℕ ↦ t / ((n + 1 : ℕ) : ℝ≥0)) := by
        refine Finset.sup_congr rfl fun k _ ↦ ?_
        exact hpstep n k
      rw [hconst]
      apply le_antisymm
      · exact Finset.sup_le fun _ _ ↦ le_rfl
      · exact Finset.le_sup (f := fun _ : ℕ ↦ t / ((n + 1 : ℕ) : ℝ≥0))
          (Finset.mem_range.mpr (Nat.succ_pos n))
    have hmesh' : Tendsto (fun n : ℕ ↦
        (Finset.range (n + 1)).sup (fun k ↦ p n (k + 1) - p n k)) atTop (𝓝 0) := by
      have hmeshNN : Tendsto (fun n : ℕ ↦ t / ((n + 1 : ℕ) : ℝ≥0)) atTop (𝓝 0) := by
        exact NNReal.tendsto_coe.1 (by simpa using hmesh)
      exact Tendsto.congr' (Eventually.of_forall fun n => (hmesh_eq n).symm) hmeshNN
    have hCsm := isSemimartingaleCovariation_of_isCovariation hAπclm hWclm hCov
    have hFisk : TendstoInMeasure P' S atTop (fun ω' ↦ Cov t ω') := by
      have h := Kallenberg.tendstoInMeasure_sum_increments (𝓕 := 𝓖) (P := P')
        (X := fun t ω' ↦ A t (π ω')) (Y := W)
        h.isCompleteFor hCsm (κ := fun n ↦ n + 1) (s := p) (t := t)
        (fun n ↦ by simp [p]) (fun n ↦ by simp only [p]; field_simp)
        (fun n k hk ↦ by
          simp only [p]
          gcongr
          exact_mod_cast Nat.le_succ k)
        hmesh' 
      simpa only [S, U, V] using h
    exact tendstoInMeasure_ae_unique hFisk hzero
  have hCovind : Indistinguishable P' Cov (fun _ _ ↦ 0) :=
    Kallenberg.Internal.StochasticCalculus.indistinguishable_of_forall_ae_eq hCov.continuous
      (.of_forall fun _ ↦ continuous_const) hCovzero
  exact Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h.isCompleteFor hCov
    (Indistinguishable.refl P' _) (Indistinguishable.refl P' W) hCovind

set_option linter.style.haveILetI false in
/-- If `N` is a continuous local martingale on `Ω` and `W` is a real Brownian motion on `Ω'`
independent of the projection `π`, then `[N ∘ π, W] = 0`. -/
theorem isCovariation_zero_of_indep [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {𝓖 : Filtration ℝ≥0 m'} {P' : Measure Ω'} {π : Ω' → Ω}
    (h : @IsStandardExtensionBy Ω m Ω' m' 𝓕 P 𝓖 P' π)
    {N : ℝ≥0 → Ω → ℝ} {W : ℝ≥0 → Ω' → ℝ}
    (hN : IsContinuousLocalMartingale 𝓕 P N)
    (hW : IsFiltrationBrownianReal 𝓖 P' W)
    (hind : IndepFun (fun ω t ↦ W t ω) π P') :
    IsCovariation 𝓖 P' (fun t ω' ↦ N t (π ω')) W (fun _ _ ↦ 0) := by
  haveI : IsProbabilityMeasure P' :=
    (hW.isBrownianReal.toIsPreBrownianReal.hasLaw_eval 0).isProbabilityMeasure
  haveI : 𝓖.IsRightContinuous := h.isRightContinuous
  have hNπclm : IsContinuousLocalMartingale 𝓖 P' (fun t ω' ↦ N t (π ω')) :=
    (isContinuousLocalMartingale_comp_of_isStandardExtensionBy
      (M := N) (N := N) (V := N) (C := N) (J := N) h𝓕 h hN hN).1
  have hWclm : IsContinuousLocalMartingale 𝓖 P' W :=
    (Kallenberg.isCovariation_brownian hW.isBrownianReal hW.hasIndepFutureIncrements).1
  obtain ⟨Cov, hCov, -⟩ := Kallenberg.exists_isCovariation h.isCompleteFor hNπclm hWclm
  obtain ⟨τ, hτ, hMartN⟩ := Kallenberg.Internal.StochasticCalculus.exists_isLocalizingSequence_bounded h𝓕 hN
  let A : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω ↦ stoppedProcess N (τ n) t ω - N 0 ω
  have hA_mart (n : ℕ) : Martingale (A n) 𝓕 P := (hMartN n).1
  have hA_cont (n : ℕ) : ∀ᵐ ω ∂P, Continuous fun t ↦ A n t ω := by
    filter_upwards [hN.continuous] with ω hω
    exact (Kallenberg.Internal.StochasticCalculus.continuous_stoppedProcess hω (τ n)).sub continuous_const
  have hA_bdd (n : ℕ) : ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ t, |A n t ω| ≤ C := (hMartN n).2
  have hN0meas : Measurable[𝓖 0] (fun ω' ↦ N 0 (π ω')) := by
    have hcomp : Measurable[(𝓕.comap π h.measurePreserving.measurable) 0]
        (fun ω' ↦ N 0 (π ω')) := by
      intro s hs
      exact ⟨(N 0) ⁻¹' s, (hN.stronglyAdapted 0).measurable hs, rfl⟩
    exact hcomp.mono (h.isStandardExtension.le 0) le_rfl
  have hconstcov : IsCovariation 𝓖 P' (fun _ ω' ↦ N 0 (π ω')) W (fun _ _ ↦ 0) :=
    (Kallenberg.isCovariation_const hN0meas).2.2 W hWclm
  have hAπclm (n : ℕ) : IsContinuousLocalMartingale 𝓖 P' (fun t ω' ↦ A n t (π ω')) := by
    have hAclm : IsContinuousLocalMartingale 𝓕 P (A n) :=
      ⟨Kallenberg.Internal.StochasticCalculus.isLocalMartingale_of_martingale (hA_mart n), hA_cont n⟩
    exact (isContinuousLocalMartingale_comp_of_isStandardExtensionBy
      (M := A n) (N := A n) (V := A n) (C := A n) (J := A n) h𝓕 h hAclm hAclm).1
  have hNn_cov (n : ℕ) : IsCovariation 𝓖 P'
      (fun t ω' ↦ stoppedProcess N (τ n) t (π ω')) W (fun _ _ ↦ 0) := by
    obtain ⟨C, hCbdd⟩ := hA_bdd n
    have hAL2 : ∀ t, MemLp (A n t) 2 P := fun t ↦
      MemLp.of_bound ((hA_mart n).integrable t).aestronglyMeasurable C
        (by filter_upwards [hCbdd] with ω hω; rw [Real.norm_eq_abs]; exact hω t)
    have hAnπcov : IsCovariation 𝓖 P' (fun t ω' ↦ A n t (π ω')) W (fun _ _ ↦ 0) :=
      isCovariation_zero_of_indep_of_bounded_martingale h𝓕 h (hA_mart n) hAL2
        (hA_cont n) hCbdd hW hind
    have hconst_clm : IsContinuousLocalMartingale 𝓖 P' (fun _ ω' ↦ N 0 (π ω')) :=
      (Kallenberg.isCovariation_const hN0meas).1
    have hlin := Kallenberg.isCovariation_linear h.isCompleteFor (hAπclm n) hconst_clm hWclm
      hAnπcov hconstcov 1 1
    have hproc_ind : Indistinguishable P'
        (fun t ω' ↦ 1 * (A n t (π ω')) + 1 * (N 0 (π ω')))
        (fun t ω' ↦ stoppedProcess N (τ n) t (π ω')) := by
      refine Eventually.of_forall fun ω' t ↦ ?_
      simp only [A]
      ring
    have hzero_ind : Indistinguishable P'
        (fun (_ : ℝ≥0) (_ : Ω') ↦ 1 * (0 : ℝ) + 1 * 0) (fun _ _ ↦ 0) :=
      Eventually.of_forall fun _ _ ↦ by simp
    exact Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h.isCompleteFor hlin
      hproc_ind (Indistinguishable.refl P' W) hzero_ind
  have hσn (n : ℕ) : IsStoppingTime 𝓖 (fun ω' ↦ τ n (π ω')) :=
    isStoppingTime_comp_of_isStandardExtensionBy h (hτ.isStoppingTime n)
  have hCovStopped_n (n : ℕ) : IsCovariation 𝓖 P'
      (fun t ω' ↦ stoppedProcess N (τ n) t (π ω')) W
      (stoppedProcess Cov (fun ω' ↦ τ n (π ω'))) := by
    have h := Kallenberg.isCovariation_stoppedProcess h.isCompleteFor hNπclm hWclm hCov (hσn n)
    exact h.1
  have hNnclm (n : ℕ) : IsContinuousLocalMartingale 𝓖 P'
      (fun t ω' ↦ stoppedProcess N (τ n) t (π ω')) := by
    have h := Kallenberg.Internal.StochasticCalculus.isContinuousLocalMartingale_stoppedProcess
      h.isCompleteFor hNπclm (hσn n)
    have hfun : stoppedProcess (fun t ω' ↦ N t (π ω')) (fun ω' ↦ τ n (π ω')) =
        fun t ω' ↦ stoppedProcess N (τ n) t (π ω') := by
      funext t ω'
      rfl
    rwa [hfun] at h
  have hCovStopped_zero (n : ℕ) :
      Indistinguishable P' (stoppedProcess Cov (fun ω' ↦ τ n (π ω'))) (fun _ _ ↦ 0) :=
    Kallenberg.isCovariation_unique h.isCompleteFor (hNnclm n) hWclm
      (hCovStopped_n n) (hNn_cov n)
  have hCovind : Indistinguishable P' Cov (fun _ _ ↦ 0) := by
    have hall : ∀ᵐ ω' ∂P', ∀ n : ℕ, ∀ t,
        stoppedProcess Cov (fun ω' ↦ τ n (π ω')) t ω' = 0 :=
      ae_all_iff.2 hCovStopped_zero
    have htop : ∀ᵐ ω' ∂P', Tendsto (fun n ↦ τ n (π ω')) atTop (𝓝 ⊤) :=
      h.measurePreserving.quasiMeasurePreserving.ae hτ.tendsto_top
    filter_upwards [hall, htop] with ω' hzero hlim t
    obtain ⟨n, hn⟩ := (hlim.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
    have hEq : stoppedProcess Cov (fun ω' ↦ τ n (π ω')) t ω' = Cov t ω' :=
      stoppedProcess_eq_of_le (le_of_lt hn)
    rw [← hEq]
    exact hzero n t
  exact Kallenberg.Internal.StochasticCalculus.IsCovariation.congr h.isCompleteFor hCov
    (Indistinguishable.refl P' _) (Indistinguishable.refl P' W) hCovind

end Kallenberg.Internal.BrownianCalculus
