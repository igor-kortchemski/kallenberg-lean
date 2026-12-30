/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ChaosDuality
public import Kallenberg.MalliavinCalculus.AdaptedDerivatives
public import Kallenberg.MalliavinCalculus.BrownianIntegration
import Kallenberg.StochasticCalculus.Approximation
import Kallenberg.StochasticCalculus.SemimartingaleIntegral
import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.Internal.StochasticCalculus.IntegralStopping
import all Kallenberg.Internal.StochasticCalculus.IntegralStopping -- private stopping helpers
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
import all Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks -- private zero-integrand helpers
import Kallenberg.Internal.StochasticCalculus.StochasticIntegralAlgebra

/-! # Auxiliary results: Progressive integral rows and stopping

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.StochasticGradients`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.MalliavinCalculus

open Kallenberg.Internal.StochasticCalculus

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {F : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ}

/-- Stopping a stochastic integral at a deterministic time `c` stops both the integrand and the
integral. -/
theorem IntegralRows.stop [IsProbabilityMeasure P] [F.IsRightContinuous] (hc : F.IsCompleteFor P)
    {V I : ℝ≥0 → Ω → ℝ} (hi : IsStochasticIntegral F P B V I) (c : ℝ≥0) :
    IsStochasticIntegral F P B (fun r ω ↦ if r ≤ c then V r ω else 0) (fun t ↦ I (min t c)) := by
  let τ : Ω → WithTop ℝ≥0 := fun _ ↦ (c : WithTop ℝ≥0)
  have hτ : IsStoppingTime F τ := isStoppingTime_const F c
  have hMV : IsMartingaleIntegrand F P B (fun r ω ↦ {ω | (r : WithTop ℝ≥0) ≤ τ ω}.indicator (V r) ω) :=
    isMartingaleIntegrand_indicator_stoppingTime hi.integrand hτ
  have h := isStochasticIntegral_indicator_stoppingTime hc hi hτ hMV
  have hfun1 : (fun r ω ↦ if r ≤ c then V r ω else 0) =
      fun (t : ℝ≥0) ω ↦ {ω | (t : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)}.indicator (V t) ω := by
    funext r ω
    simp only [Set.indicator, Set.mem_ofPred_eq]
    by_cases hrc : r ≤ c
    · rw [ite_eq_left hrc, ite_eq_left (WithTop.coe_le_coe.2 hrc)]
    · rw [ite_eq_right hrc, ite_eq_right (fun h => hrc (WithTop.coe_le_coe.1 h))]
  have hfun2 : (fun t ↦ I (min t c)) = stoppedProcess I (fun _ ↦ (c : WithTop ℝ≥0)) := by
    funext t ω
    simp only [stoppedProcess]
    rw [Kallenberg.Internal.StochasticCalculus.untopA_min_coe]
  rw [hfun1, hfun2]
  exact h

/-- A parameterized family of stochastic integrals can be chosen so that each integral vanishes up
to its parameter. -/
theorem IntegralRows.joint [IsProbabilityMeasure P] [F.IsRightContinuous] (hc : F.IsCompleteFor P)
    {W : ℝ≥0 → ℝ≥0 → Ω → ℝ} (hw : IsParamProgressive F W)
    (hz : ∀ s r, r ≤ s → ∀ ω, W s r ω = 0)
    (hi : ∀ s, ∃ I, IsStochasticIntegral F P B (W s) I) :
    ∃ K, IsParamProgressive F K ∧ (∀ s t, t ≤ s → ∀ ω, K s t ω = 0) ∧
      ∀ s, IsStochasticIntegral F P B (W s) (K s) := by
  obtain ⟨I₀, hI₀⟩ := hi 0
  have hB : IsContinuousLocalMartingale F P B := hI₀.integrator
  have hWB (s : ℝ≥0) : IsMartingaleIntegrand F P B (W s) := (hi s).choose_spec.integrand
  have hdec : IsContinuousSemimartingaleDecomposition F P B B (fun _ _ ↦ (0 : ℝ)) :=
    { adapted := hB.toIsLocalMartingale.stronglyAdapted.adapted
      isContinuousLocalMartingale := hB
      adapted_variation := adapted_const F (0 : ℝ)
      continuous_variation := .of_forall fun _ ↦ continuous_const
      zero_variation := .of_forall fun _ ↦ rfl
      hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero (P := P)
      indistinguishable := .of_forall fun _ _ ↦ by simp }
  have hWV (s : ℝ≥0) : IsSemimartingaleIntegrand F P B (W s) :=
    ⟨B, fun _ _ ↦ (0 : ℝ), hdec, hWB s,
      isVariationIntegrand_zero_of_stronglyProgressive (hWB s).isStronglyProgressive⟩
  obtain ⟨Y, hYprog, hYsem⟩ :=
    exists_isParamProgressive_integral hc ⟨B, fun _ _ ↦ (0 : ℝ), hdec⟩ hw hWV
  have hYI (s : ℝ≥0) : IsStochasticIntegral F P B (W s) (Y s) :=
    ((isSemimartingaleIntegral_special_cases hc).1 B hB (hWB s)).1 (hYsem s).2
  let K : ℝ≥0 → ℝ≥0 → Ω → ℝ := fun s t ω ↦ if s < t then Y s t ω else 0
  refine ⟨K, ?_, ?_, ?_⟩
  · intro n
    let _ : MeasurableSpace Ω := F n
    have hs : MeasurableSet {p : (ℝ≥0 × Set.Iic n) × Ω | p.1.1 < (p.1.2 : ℝ≥0)} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    exact Measurable.ite hs (hYprog n) measurable_const
  · intro s t hts ω
    simp only [K]
    rw [ite_eq_right (not_lt.2 hts)]
  · intro s
    have hstop := stop hc (hYI s) s
    have hzero : (fun r ω ↦ if r ≤ s then W s r ω else 0) = fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ) := by
      funext r ω
      by_cases h : r ≤ s
      · simp [h, hz s r h ω]
      · simp [h]
    rw [hzero] at hstop
    have h0 : IsStochasticIntegral F P B (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) :=
      isStochasticIntegral_zero_integrand hc hB
    have hind := Kallenberg.isStochasticIntegral_unique hc hstop h0
    have hYK : Indistinguishable P (Y s) (K s) := by
      filter_upwards [hind] with ω hω t
      by_cases hts : s < t
      · simp only [K]
        rw [ite_eq_left hts]
      · have ht_le_s : t ≤ s := not_lt.1 hts
        have hzero_t : Y s t ω = 0 := by
          simpa only [min_eq_left ht_le_s] using hω t
        simp only [K]
        rw [ite_eq_right hts, hzero_t]
    exact isStochasticIntegral_congr hc (hYI s) (Indistinguishable.refl P B) hYK

/-- A process with a parameter that is progressive jointly with the parameter is jointly measurable
in the parameter, the time and the sample point. -/
theorem IntegralRows.measurable {S : Type*} [MeasurableSpace S] {V : S → ℝ≥0 → Ω → ℝ} (hv : IsParamProgressive F V) :
    Measurable (fun p : (S × ℝ≥0) × Ω ↦ V p.1.1 p.1.2 p.2) := by
  let f : ℕ → (S × ℝ≥0) × Ω → ℝ := fun n p ↦ V p.1.1 (min p.1.2 (n : ℝ≥0)) p.2
  have hf (n : ℕ) : Measurable (f n) := by
    have hle : (inferInstance : MeasurableSpace (S × Set.Iic (n : ℝ≥0))).prod (F n) ≤
        (inferInstance : MeasurableSpace (S × Set.Iic (n : ℝ≥0))).prod m := by
      rw [MeasurableSpace.prod, MeasurableSpace.prod]
      exact sup_le_sup le_rfl (MeasurableSpace.comap_mono (F.le n))
    have hg : Measurable (fun p : (S × ℝ≥0) × Ω ↦
        ((p.1.1, (⟨min p.1.2 (n : ℝ≥0), min_le_right _ _⟩ : Set.Iic (n : ℝ≥0))), p.2)) := by
      refine Measurable.prodMk ?_ measurable_snd
      refine Measurable.prodMk (measurable_fst.comp measurable_fst) ?_
      exact ((measurable_snd.comp measurable_fst).min measurable_const).subtype_mk
    have hcomp := ((hv n).mono hle le_rfl).comp hg
    simpa only [Function.comp_def, f, Subtype.coe_mk] using hcomp
  have hlim : Tendsto f atTop (𝓝 (fun p : (S × ℝ≥0) × Ω ↦ V p.1.1 p.1.2 p.2)) := by
    rw [tendsto_pi_nhds]
    intro p
    obtain ⟨n, hn⟩ := exists_nat_ge p.1.2
    refine (tendsto_const_nhds (x := V p.1.1 p.1.2 p.2)).congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    simp only [f]
    rw [min_eq_left (hn.trans (Nat.cast_le.2 hm))]
  exact measurable_of_tendsto_metrizable hf hlim

end Kallenberg.Internal.MalliavinCalculus
