/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsExchangeableLimits
public import Kallenberg.FunctionalConvergence.DefinitionsPaths

import Kallenberg.Internal.VagueConvergence.MeasureVersion
import Kallenberg.Internal.VagueConvergence.WeakVagueTopology
import Kallenberg.VagueConvergence.VagueTopology
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Map

/-! # Auxiliary results: Constant laws and the compactified line

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.DirectingPairs`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Kallenberg.Internal.Exchangeability

attribute [local instance] Kallenberg.Internal.VagueConvergence.metrizableSpace_finiteMeasure
  Kallenberg.Internal.VagueConvergence.secondCountableTopology_finiteMeasure Kallenberg.Internal.VagueConvergence.borelSpace_finiteMeasure

/-- For constant pairs, `TendstoInLawProdWeak` is the convergence of the points in `ℝ` together with
the weak convergence of the finite measures on `ℝ`. -/
theorem tendstoInLawProdWeak_const_iff {ι : Type*} {l : Filter ι} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P'] {a : ι → ℝ} {b : ℝ}
    {μ : ι → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ} :
    TendstoInLawProdWeak (fun i _ ↦ a i) (fun i _ ↦ (μ i : Measure ℝ)) l (fun _ ↦ b) (fun _ ↦ (ν : Measure ℝ)) P P' ↔
      Tendsto a l (𝓝 b) ∧ Tendsto μ l (𝓝 ν) := by
  have hfin : ∀ η : FiniteMeasure ℝ, ((η : Measure ℝ).finiteVersion : FiniteMeasure ℝ) = η :=
    fun η ↦ Subtype.ext (Kallenberg.Internal.VagueConvergence.coe_finiteVersion_of_isFiniteMeasure inferInstance)
  have hint : ∀ (F : (ℝ × FiniteMeasure ℝ) →ᵇ ℝ) (i : ι),
      ∫ ω, F (a i, ((μ i : Measure ℝ).finiteVersion)) ∂P i = F (a i, μ i) := by
    intro F i
    have hconst : (fun ω : Ω i ↦ F (a i, ((μ i : Measure ℝ).finiteVersion))) = fun _ ↦ F (a i, μ i) := by
      funext ω
      rw [hfin (μ i)]
    rw [hconst, integral_const, probReal_univ, one_smul]
  have hequiv : TendstoInLawProdWeak (fun i _ ↦ a i) (fun i _ ↦ (μ i : Measure ℝ)) l (fun _ ↦ b) (fun _ ↦ (ν : Measure ℝ)) P P' ↔
      ∀ F : (ℝ × FiniteMeasure ℝ) →ᵇ ℝ, Tendsto (fun i ↦ F (a i, μ i)) l (𝓝 (F (b, ν))) := by
    simp only [TendstoInLawProdWeak, TendstoInLaw]
    refine forall_congr' fun F ↦ ?_
    have hR : ∫ ω, F (b, ((ν : Measure ℝ).finiteVersion)) ∂P' = F (b, ν) := by
      have hconst : (fun ω : Ω' ↦ F (b, ((ν : Measure ℝ).finiteVersion))) = fun _ ↦ F (b, ν) := by
        funext ω
        rw [hfin ν]
      rw [hconst, integral_const, probReal_univ, one_smul]
    rw [hR]
    simp_rw [hint F]
  rw [hequiv]
  constructor
  · intro h
    have hdirac : Tendsto (fun i ↦ diracProba (a i, μ i)) l (𝓝 (diracProba (b, ν))) := by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro F
      simpa [diracProba, integral_dirac] using h F
    have hpair : Tendsto (fun i ↦ (a i, μ i)) l (𝓝 (b, ν)) :=
      (isEmbedding_diracProba (X := ℝ × FiniteMeasure ℝ)).tendsto_nhds_iff.mpr hdirac
    exact (Prod.tendsto_iff (fun i ↦ (a i, μ i)) (f := l) (b, ν)).mp hpair
  · rintro ⟨ha, hμ⟩ F
    have hpair : Tendsto (fun i ↦ (a i, μ i)) l (𝓝 (b, ν)) :=
      (Prod.tendsto_iff (fun i ↦ (a i, μ i)) (f := l) (b, ν)).mpr ⟨ha, hμ⟩
    have hdirac : Tendsto (fun i ↦ diracProba (a i, μ i)) l (𝓝 (diracProba (b, ν))) :=
      (isEmbedding_diracProba (X := ℝ × FiniteMeasure ℝ)).tendsto_nhds_iff.mp hpair
    have hF := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hdirac) F
    simpa [diracProba, integral_dirac] using hF

/-- [kallenberg2021], before Theorem 27.12: weak convergence of finite measures on `ℝ` is
equivalent to weak convergence of their images in `FiniteMeasure EReal` under the inclusion
`ℝ → EReal`. -/
theorem tendsto_finiteMeasure_real_iff_tendsto_map_ereal {ι : Type*} {l : Filter ι} {μ : ι → FiniteMeasure ℝ} {ν : FiniteMeasure ℝ} :
    Tendsto μ l (𝓝 ν) ↔ Tendsto (fun i ↦ (μ i).map ((↑) : ℝ → EReal)) l (𝓝 (ν.map ((↑) : ℝ → EReal))) := by
  let ρ : ℝ → EReal := ((↑) : ℝ → EReal)
  have hρ_cont : Continuous ρ := continuous_coe_real_ereal
  constructor
  · intro h
    exact FiniteMeasure.tendsto_map_of_tendsto_of_continuous μ ν h hρ_cont
  · intro h
    have hmass_map : ∀ η : FiniteMeasure ℝ, (η.map ρ).mass = η.mass := by
      intro η
      apply ENNReal.coe_injective
      rw [FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass]
      rw [show ((η.map ρ : FiniteMeasure EReal) : Measure EReal) = (η : Measure ℝ).map ρ from rfl]
      rw [Measure.map_apply hρ_cont.measurable MeasurableSet.univ]
      simp
    have h_mass : Tendsto (fun i ↦ (μ i).mass) l (𝓝 ν.mass) := by
      have hm : Tendsto (fun i ↦ ((μ i).map ρ).mass) l (𝓝 ((ν.map ρ).mass)) :=
        h.mass
      simpa [hmass_map] using hm
    have h_vague : Tendsto (fun i ↦ Kallenberg.Internal.VagueConvergence.boundedlyFiniteOfFinite (μ i)) l
        (𝓝 (Kallenberg.Internal.VagueConvergence.boundedlyFiniteOfFinite ν)) := by
      rw [Kallenberg.tendsto_boundedlyFiniteMeasure_iff]
      intro f hf
      let F : EReal → ℝ≥0 := fun x ↦ if x = ⊥ ∨ x = ⊤ then 0 else f x.toReal
      have hK_compact : IsCompact (closure (Function.support f)) := hf.isBounded_support.isCompact_closure
      have hU_open : IsOpen (((ρ '' closure (Function.support f))ᶜ)) :=
        (hK_compact.image hρ_cont).isClosed.isOpen_compl
      have hF_zero_on_U : ∀ x ∈ (ρ '' closure (Function.support f))ᶜ, F x = 0 := by
        intro x hx
        by_cases hx_top : x = ⊤
        · simp [F, hx_top]
        by_cases hx_bot : x = ⊥
        · simp [F, hx_bot]
        have hx_coe : (x.toReal : EReal) = x := EReal.coe_toReal hx_top hx_bot
        have hx_not_supp : x.toReal ∉ Function.support f := by
          intro hmem
          apply hx
          rw [← hx_coe]
          exact ⟨x.toReal, subset_closure hmem, rfl⟩
        have hf0 : f x.toReal = 0 := by
          by_contra hne
          exact hx_not_supp (by simpa [Function.mem_support] using hne)
        simp [F, hx_top, hx_bot, hf0]
      have htop_U : (⊤ : EReal) ∈ (ρ '' closure (Function.support f))ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
        intro r _ hr
        exact EReal.coe_ne_top r hr
      have hbot_U : (⊥ : EReal) ∈ (ρ '' closure (Function.support f))ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
        intro r _ hr
        exact EReal.coe_ne_bot r hr
      have hF_coe : ∀ r : ℝ, F (r : EReal) = f r := by
        intro r
        simp [F, EReal.coe_ne_bot, EReal.coe_ne_top, EReal.toReal_coe]
      have hF_cont : Continuous F := by
        rw [continuous_iff_continuousAt]
        intro x
        induction x using EReal.rec with
        | bot =>
            have hev : (fun _ : EReal ↦ (0 : ℝ≥0)) =ᶠ[𝓝 (⊥ : EReal)] F := by
              filter_upwards [hU_open.mem_nhds hbot_U] with y hy
              exact (hF_zero_on_U y hy).symm
            exact ContinuousAt.congr continuousAt_const hev
        | coe r =>
            have hbot : ∀ᶠ y in 𝓝 (r : EReal), y ≠ ⊥ := by
              filter_upwards [compl_singleton_mem_nhds (x := (⊥ : EReal)) (y := (r : EReal)) (EReal.coe_ne_bot r)] with y hy
              exact hy
            have htop : ∀ᶠ y in 𝓝 (r : EReal), y ≠ ⊤ := by
              filter_upwards [compl_singleton_mem_nhds (x := (⊤ : EReal)) (y := (r : EReal)) (EReal.coe_ne_top r)] with y hy
              exact hy
            have hcont_f : ContinuousAt (fun y : EReal ↦ f y.toReal) (r : EReal) := by
              have htr : Tendsto EReal.toReal (𝓝 (r : EReal)) (𝓝 r) :=
                EReal.tendsto_toReal (EReal.coe_ne_top r) (EReal.coe_ne_bot r)
              have h2 : Tendsto (fun y : EReal ↦ f y.toReal) (𝓝 (r : EReal)) (𝓝 (f r)) :=
                (hf.continuous.continuousAt (x := r)).tendsto.comp htr
              simpa [ContinuousAt, EReal.toReal_coe] using h2
            have hev : (fun y : EReal ↦ f y.toReal) =ᶠ[𝓝 (r : EReal)] F := by
              filter_upwards [hbot, htop] with y hyb hyt
              simp [F, hyb, hyt]
            exact ContinuousAt.congr hcont_f hev
        | top =>
            have hev : (fun _ : EReal ↦ (0 : ℝ≥0)) =ᶠ[𝓝 (⊤ : EReal)] F := by
              filter_upwards [hU_open.mem_nhds htop_U] with y hy
              exact (hF_zero_on_U y hy).symm
            exact ContinuousAt.congr continuousAt_const hev
      let F_bc : EReal →ᵇ ℝ≥0 := BoundedContinuousFunction.mkOfCompact ⟨F, hF_cont⟩
      have hF_bc_coe : ∀ x : EReal, F_bc x = F x := fun x ↦ rfl
      have hlim_F := (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp h) F_bc
      have hmap_int : ∀ η : FiniteMeasure ℝ,
          ∫⁻ s, (F_bc s : ℝ≥0∞) ∂((η.map ρ : FiniteMeasure EReal) : Measure EReal) =
            ∫⁻ x, (f x : ℝ≥0∞) ∂(η : Measure ℝ) := by
        intro η
        have hη : ((η.map ρ : FiniteMeasure EReal) : Measure EReal) = (η : Measure ℝ).map ρ := rfl
        rw [hη]
        have hmeas : Measurable (fun s : EReal ↦ (F_bc s : ℝ≥0∞)) :=
          (ENNReal.continuous_coe.comp F_bc.continuous).measurable
        rw [lintegral_map hmeas hρ_cont.measurable]
        refine lintegral_congr fun x => ?_
        rw [hF_bc_coe, hF_coe x]
      have hleft : (fun i ↦ ∫⁻ s, (F_bc s : ℝ≥0∞) ∂((μ i).map ρ : Measure EReal)) =
          fun i ↦ ∫⁻ x, (f x : ℝ≥0∞) ∂(μ i : Measure ℝ) := by
        funext i
        exact hmap_int (μ i)
      have hright : (∫⁻ s, (F_bc s : ℝ≥0∞) ∂((ν.map ρ : FiniteMeasure EReal) : Measure EReal)) =
          ∫⁻ x, (f x : ℝ≥0∞) ∂(ν : Measure ℝ) := hmap_int ν
      rw [hleft, hright] at hlim_F
      exact hlim_F
    exact (Kallenberg.Internal.VagueConvergence.tendsto_finiteMeasure_iff_tendsto_boundedlyFiniteOfFinite_and_mass).2
      ⟨h_vague, h_mass⟩

end Kallenberg.Internal.Exchangeability
