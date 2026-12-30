/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.IncrementDefinitions
public import Kallenberg.RandomWalk.LadderDefinitions
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Internal.FunctionalConvergence.SymmetricWalkArcsineLaws
-- `import all` for the private `identDistrib_firstMaxTime_of_diffuse`, `tendstoInDistribution_of_identDistrib`
import all Kallenberg.Internal.FunctionalConvergence.SymmetricWalkArcsineLaws
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.DiffuseTimes
public import Kallenberg.Internal.LevyProcesses.JumpMesh

import Kallenberg.Internal.Brownian.ArcsineLaw
import Kallenberg.Internal.RandomWalk.FirstMaximum
import Kallenberg.Internal.RandomWalk.Walks
import Kallenberg.Feller.Characteristics
import Kallenberg.FunctionalConvergence.FunctionalLimitTheorems
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-! # Auxiliary results: Arcsine limits for the changing grid walks

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.ArcsineLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses.GridLaws

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- If either the scaled number of positive grid values or the scaled first grid maximum time of a
real Lévy process with càdlàg paths and symmetric diffuse positive-time marginals converges almost
surely to `Y`, then `Y` has the arcsine law. -/
theorem hasLaw_arcsineLaw_of_tendsto (h : IsLevyProcess X P) (c : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (s : IdentDistrib (fun ω ↦ -X 1 ω) (X 1) P P) (z : ∀ᵐ ω ∂P, X 1 ω ≠ 0) (Y : Ω → ℝ) :
    ((∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        (((Finset.Icc 1 n).filter fun k : ℕ ↦ 0 < X ((k : ℝ≥0) / n) ω).card : ℝ)) atTop (𝓝 (Y ω))) ∨
      (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ *
        firstMaxTime (fun k ↦ X ((k : ℝ≥0) / n) ω) n) atTop (𝓝 (Y ω)))) →
    HasLaw Y arcsineLaw P := by
  intro hconv
  obtain ⟨hprob, hmeas⟩ := Kallenberg.IsLevyProcess.isProbabilityMeasure_and_aemeasurable h
  have gridLawsArcsineProbability : IsProbabilityMeasure arcsineLaw :=
    Kallenberg.Internal.Brownian.isProbabilityMeasure_arcsineLaw
  have hmarg := Kallenberg.Internal.LevyProcesses.DiffuseTimes.symm_and_nullSingleton h c s z
  have hmarg1 := hmarg 1 (by norm_num)
  let W : ℕ → Ω → ℝ := fun k ↦ X k
  have hW : IsRandomWalk W P := by
    simpa [W] using Kallenberg.Internal.LevyProcesses.JumpMesh.walk h 1
  have hX1_symm : IdentDistrib (X 1) (fun ω ↦ -X 1 ω) P P := hmarg1.1
  have hX1_diff : NullSingletonClass (P.map (X 1)) := hmarg1.2
  have hgrid_max_id : ∀ n : ℕ, 0 < n →
      IdentDistrib (fun ω ↦ firstMaxTime (fun k ↦ X ((k : ℝ≥0) / n) ω) n)
        (fun ω ↦ firstMaxTime (fun k ↦ W k ω) n) P P := by
    intro n hn
    let S : ℕ → Ω → ℝ := fun k ↦ X ((k : ℝ≥0) / n)
    have hS : IsRandomWalk S P := by
      simpa [S] using Kallenberg.Internal.LevyProcesses.JumpMesh.walk h n
    have ht : 0 < (1 : ℝ≥0) / (n : ℝ≥0) := by
      rw [one_div_pos]
      exact Nat.cast_pos.mpr hn
    have hmargn := hmarg ((1 : ℝ≥0) / (n : ℝ≥0)) ht
    have hSs : IdentDistrib (S 1) (fun ω ↦ -S 1 ω) P P := by
      simpa [S] using hmargn.1
    have hSd : NullSingletonClass (P.map (S 1)) := by
      simpa [S] using hmargn.2
    have hWs : IdentDistrib (W 1) (fun ω ↦ -W 1 ω) P P := by
      simpa [W] using hX1_symm
    have hWd : NullSingletonClass (P.map (W 1)) := by
      simpa [W] using hX1_diff
    exact Kallenberg.Internal.FunctionalConvergence.identDistrib_firstMaxTime_of_diffuse
      hS hSs hSd hW hWs hWd n
  have hgrid_count_max_id : ∀ n : ℕ,
      IdentDistrib (fun ω ↦ ((Finset.Icc 1 n).filter fun k : ℕ ↦ 0 < X ((k : ℝ≥0) / n) ω).card)
        (fun ω ↦ firstMaxTime (fun k ↦ X ((k : ℝ≥0) / n) ω) n) P P := by
    intro n
    let S : ℕ → Ω → ℝ := fun k ↦ X ((k : ℝ≥0) / n)
    have hS : IsRandomWalk S P := by
      simpa [S] using Kallenberg.Internal.LevyProcesses.JumpMesh.walk h n
    let ξn : ℕ → Ω → ℝ := fun k ω ↦ S (k + 1) ω - S k ω
    have hξn_indep : iIndepFun ξn P := hS.iIndepFun_step
    have hξn_id : ∀ k, IdentDistrib (ξn k) (ξn 0) P P := hS.identDistrib_step
    let Tn : ℕ → Ω → ℝ := fun k ω ↦ ∑ j ∈ Finset.range k, ξn j ω
    have hcard_max_exact : IdentDistrib
        (fun ω ↦ ((Finset.Icc 1 n).filter fun k ↦ 0 < Tn k ω).card)
        (fun ω ↦ firstMaxTime (fun k ↦ Tn k ω) n) P P :=
      Kallenberg.Internal.FunctionalConvergence.identDistrib_card_pos_firstMaxTime
        hξn_indep hξn_id (fun _ _ ↦ rfl) n
    have hS_Tn : ∀ᵐ ω ∂P, ∀ k, S k ω = Tn k ω :=
      Kallenberg.Internal.RandomWalk.ae_eq_sum_steps hS
    have hf : (fun ω ↦ ((Finset.Icc 1 n).filter fun k ↦ 0 < Tn k ω).card) =ᵐ[P]
        (fun ω ↦ ((Finset.Icc 1 n).filter fun k ↦ 0 < S k ω).card) := by
      filter_upwards [hS_Tn] with ω hω
      exact congrArg Finset.card (Finset.filter_congr fun k _ ↦ by rw [hω k])
    have hg : (fun ω ↦ firstMaxTime (fun k ↦ Tn k ω) n) =ᵐ[P]
        (fun ω ↦ firstMaxTime (fun k ↦ S k ω) n) := by
      filter_upwards [hS_Tn] with ω hω
      have hfun : (fun k ↦ Tn k ω) = (fun k ↦ S k ω) := funext fun k ↦ (hω k).symm
      rw [hfun]
    exact Kallenberg.Internal.RandomWalk.identDistrib_congr_ae hcard_max_exact hf hg
  let ξ : ℕ → Ω → ℝ := fun k ω ↦ W (k + 1) ω - W k ω
  have hξ_indep : iIndepFun ξ P := by
    simpa [ξ] using hW.iIndepFun_step
  have hξ_id : ∀ k, IdentDistrib (ξ k) (ξ 0) P P := by
    intro k
    simpa [ξ] using hW.identDistrib_step k
  have hξ0_ae : (fun ω ↦ ξ 0 ω) =ᵐ[P] X 1 := by
    filter_upwards [h.zero] with ω hω
    simp [ξ, W, hω]
  have hm1 : AEMeasurable (X 1) P := hmeas 1
  have hξ_ne : ¬ ∃ c, ξ 0 =ᵐ[P] fun _ ↦ c := by
    rintro ⟨c, hc⟩
    have hXc : (fun ω ↦ X 1 ω) =ᵐ[P] fun _ ↦ c := hξ0_ae.symm.trans hc
    have h1 : P {ω | X 1 ω = c} = 1 := by
      have hset : {ω | X 1 ω = c} =ᵐ[P] Set.univ := by
        filter_upwards [hXc] with ω hω
        simp [hω]
      rw [measure_congr hset, measure_univ]
    have h0 : P {ω | X 1 ω = c} = 0 := by
      have hpre : {ω | X 1 ω = c} = (X 1) ⁻¹' {c} := by ext ω; simp
      rw [hpre, ← Measure.map_apply_of_aemeasurable hm1 (measurableSet_singleton c)]
      exact hX1_diff.measure_singleton c
    exact one_ne_zero (h1.symm.trans h0)
  have hξ_symm : IdentDistrib (ξ 0) (fun ω ↦ -ξ 0 ω) P P := by
    have hξ0_id : IdentDistrib (X 1) (ξ 0) P P :=
      IdentDistrib.of_ae_eq hm1 hξ0_ae.symm
    have hneg_ae : (fun ω ↦ -ξ 0 ω) =ᵐ[P] (fun ω ↦ -X 1 ω) :=
      hξ0_ae.mono fun ω hω ↦ by simp [hω]
    have hneg_id : IdentDistrib (fun ω ↦ -X 1 ω) (fun ω ↦ -ξ 0 ω) P P :=
      IdentDistrib.of_ae_eq hm1.neg hneg_ae.symm
    exact hξ0_id.symm.trans (hX1_symm.trans hneg_id)
  let S_exact : ℕ → Ω → ℝ := fun n ω ↦ ∑ k ∈ Finset.range n, ξ k ω
  have harc := _root_.Kallenberg.tendstoInDistribution_arcsineLaw_of_identDistrib_neg
    (P := P) (P' := arcsineLaw) (ξ := ξ) (S := S_exact) (Y := id)
    hξ_indep hξ_id hξ_ne (fun _ _ ↦ rfl) hξ_symm HasLaw.id
  have hlim_exact_max : TendstoInDistribution
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * (firstMaxTime (fun k ↦ S_exact k ω) n : ℝ))
      atTop id (fun _ ↦ P) arcsineLaw := harc.2
  let V : ℕ → Ω → ℝ := fun n ω ↦ (n : ℝ)⁻¹ * (firstMaxTime (fun k ↦ W k ω) n : ℝ)
  have hV_id : ∀ n : ℕ, IdentDistrib (V n)
      (fun ω ↦ (n : ℝ)⁻¹ * (firstMaxTime (fun k ↦ S_exact k ω) n : ℝ)) P P := by
    intro n
    have hmax_ae : (fun ω ↦ firstMaxTime (fun k ↦ W k ω) n) =ᵐ[P]
        (fun ω ↦ firstMaxTime (fun k ↦ S_exact k ω) n) := by
      filter_upwards [Kallenberg.Internal.RandomWalk.ae_eq_sum_steps hW] with ω hω
      have hfun : (fun k ↦ W k ω) = (fun k ↦ S_exact k ω) := funext fun k ↦ hω k
      rw [hfun]
    have hmax_aemeas : AEMeasurable (fun ω ↦ firstMaxTime (fun k ↦ W k ω) n) P :=
      (Kallenberg.Internal.RandomWalk.measurable_firstMaxTime n).comp_aemeasurable
        (Kallenberg.Internal.RandomWalk.aemeasurable_seq_of_isRandomWalk hW)
    let scale : ℕ → ℝ := fun m ↦ (n : ℝ)⁻¹ * (m : ℝ)
    have hscale : Measurable scale := measurable_from_top
    exact (IdentDistrib.of_ae_eq hmax_aemeas hmax_ae).comp hscale
  have hlim_V : TendstoInDistribution V atTop id (fun _ ↦ P) arcsineLaw :=
    Kallenberg.Internal.FunctionalConvergence.tendstoInDistribution_of_identDistrib
      (P₁ := P) hV_id hlim_exact_max
  let Gcount : ℕ → Ω → ℝ := fun n ω ↦
    (n : ℝ)⁻¹ * (((Finset.Icc 1 n).filter fun k : ℕ ↦ 0 < X ((k : ℝ≥0) / n) ω).card : ℝ)
  let Gmax : ℕ → Ω → ℝ := fun n ω ↦
    (n : ℝ)⁻¹ * (firstMaxTime (fun k ↦ X ((k : ℝ≥0) / n) ω) n : ℝ)
  have hV0 : V 0 = fun _ ↦ (0 : ℝ) := by
    funext ω
    simp [V]
  have hGcount0 : Gcount 0 = fun _ ↦ (0 : ℝ) := by
    funext ω
    simp [Gcount]
  have hGmax0 : Gmax 0 = fun _ ↦ (0 : ℝ) := by
    funext ω
    simp [Gmax]
  have hG_V_count : ∀ n : ℕ, IdentDistrib (Gcount n) (V n) P P := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hGcount0, hV0]
      exact IdentDistrib.refl aemeasurable_const
    · let scale : ℕ → ℝ := fun m ↦ (n : ℝ)⁻¹ * (m : ℝ)
      have hscale : Measurable scale := measurable_from_top
      have h1 : IdentDistrib (Gcount n)
          (fun ω ↦ (n : ℝ)⁻¹ * (firstMaxTime (fun k ↦ X ((k : ℝ≥0) / n) ω) n : ℝ)) P P :=
        (hgrid_count_max_id n).comp hscale
      have h2 : IdentDistrib
          (fun ω ↦ (n : ℝ)⁻¹ * (firstMaxTime (fun k ↦ X ((k : ℝ≥0) / n) ω) n : ℝ))
          (V n) P P := (hgrid_max_id n hn).comp hscale
      exact h1.trans h2
  have hG_V_max : ∀ n : ℕ, IdentDistrib (Gmax n) (V n) P P := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hGmax0, hV0]
      exact IdentDistrib.refl aemeasurable_const
    · let scale : ℕ → ℝ := fun m ↦ (n : ℝ)⁻¹ * (m : ℝ)
      have hscale : Measurable scale := measurable_from_top
      exact (hgrid_max_id n hn).comp hscale
  rcases hconv with hconv_count | hconv_max
  · have hlim_G : TendstoInDistribution Gcount atTop id (fun _ ↦ P) arcsineLaw :=
      Kallenberg.Internal.FunctionalConvergence.tendstoInDistribution_of_identDistrib
        (P₁ := P) hG_V_count hlim_V
    have hG_meas : ∀ n : ℕ, AEMeasurable (Gcount n) P := fun n ↦ (hG_V_count n).aemeasurable_fst
    have hconv' : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Gcount n ω) atTop (𝓝 (Y ω)) := by
      simpa [Gcount] using hconv_count
    have htim : TendstoInMeasure P Gcount atTop Y :=
      tendstoInMeasure_of_tendsto_ae (fun n ↦ (hG_meas n).aestronglyMeasurable) hconv'
    have hlim_Y : TendstoInDistribution Gcount atTop Y (fun _ ↦ P) P :=
      TendstoInMeasure.tendstoInDistribution htim hG_meas
    have huniq := tendstoInDistribution_unique (μ' := P) (μ'' := arcsineLaw) Gcount hlim_Y hlim_G
    exact ⟨hlim_Y.aemeasurable_limit, by simpa using huniq⟩
  · have hlim_G : TendstoInDistribution Gmax atTop id (fun _ ↦ P) arcsineLaw :=
      Kallenberg.Internal.FunctionalConvergence.tendstoInDistribution_of_identDistrib
        (P₁ := P) hG_V_max hlim_V
    have hG_meas : ∀ n : ℕ, AEMeasurable (Gmax n) P := fun n ↦ (hG_V_max n).aemeasurable_fst
    have hconv' : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ Gmax n ω) atTop (𝓝 (Y ω)) := by
      simpa [Gmax] using hconv_max
    have htim : TendstoInMeasure P Gmax atTop Y :=
      tendstoInMeasure_of_tendsto_ae (fun n ↦ (hG_meas n).aestronglyMeasurable) hconv'
    have hlim_Y : TendstoInDistribution Gmax atTop Y (fun _ ↦ P) P :=
      TendstoInMeasure.tendstoInDistribution htim hG_meas
    have huniq := tendstoInDistribution_unique (μ' := P) (μ'' := arcsineLaw) Gmax hlim_Y hlim_G
    exact ⟨hlim_Y.aemeasurable_limit, by simpa using huniq⟩

end Kallenberg.Internal.LevyProcesses.GridLaws
