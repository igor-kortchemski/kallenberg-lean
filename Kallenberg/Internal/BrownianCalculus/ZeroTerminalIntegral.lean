/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.BrownianFiltration
public import Kallenberg.Martingale.HittingTimes
public import Kallenberg.Brownian.ArcsineLaws
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Compensator.PredictableTimes
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.StochasticCalculus.LocalMartingales
public import Kallenberg.StochasticCalculus.MartingaleIntegral
public import Kallenberg.StochasticCalculus.QuadraticVariation
public import Kallenberg.Internal.StochasticCalculus.Stopped
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralAlgebra
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.BrownianCalculus.EuclideanOne
public import Kallenberg.Internal.StochasticCalculus.TimeChangeFlatness

/-! # Auxiliary results: a nonzero integrand with terminal integral zero

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Representation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

open Kallenberg.Internal.Martingale Kallenberg.Internal.StochasticCalculus

namespace Kallenberg.Internal.BrownianCalculus

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m}

/-- A real Brownian motion whose induced complete filtration is given is a Brownian motion for that
filtration; the filtration is complete and right-continuous. -/
private theorem isFiltrationBrownianReal_of_isCompleteInducedFiltration
    {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P) (h𝓕 : IsCompleteInducedFiltration 𝓕 P W) :
    𝓕.IsCompleteFor P ∧ 𝓕.IsRightContinuous ∧ IsFiltrationBrownianReal 𝓕 P W := by
  let B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) := fun t ω ↦ realToEuclideanOne (W t ω)
  have hBvec : IsBrownianVec B P := by
    refine ⟨fun i => ?_, iIndepFun.of_subsingleton⟩
    simpa [B, realToEuclideanOne_apply] using hW
  have h𝓕B : IsCompleteInducedFiltration 𝓕 P B := by
    refine ⟨h𝓕.isComplete, fun t => ?_⟩
    rw [h𝓕.eq_sup t]
    congr 1
    refine iSup_congr fun s => iSup_congr fun _ => ?_
    have hcomap : MeasurableSpace.comap (B s) (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin 1))) =
        MeasurableSpace.comap (W s) (inferInstance : MeasurableSpace ℝ) := by
      have hBeq : B s = (realToEuclideanOne : ℝ → EuclideanSpace ℝ (Fin 1)) ∘ W s := rfl
      rw [hBeq, ← MeasurableSpace.comap_comp]
      rw [realToEuclideanOne.measurableEmbedding.comap_eq]
    exact hcomap.symm
  obtain ⟨hcomp, hrc, hBfil⟩ :=
    isRightContinuous_of_isCompleteInducedFiltration (P := P) hBvec h𝓕B
  refine ⟨hcomp, hrc, ⟨hW, ?_⟩⟩
  refine ⟨?_, fun s => ?_⟩
  · intro t
    have hBt : Measurable[𝓕 t] (B t) := hBfil.hasIndepFutureIncrements.adapted t
    have hproj : Measurable (fun y : EuclideanSpace ℝ (Fin 1) => y 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
    have hWt : W t = (fun y : EuclideanSpace ℝ (Fin 1) => y 0) ∘ B t := by
      funext ω
      simp [B, realToEuclideanOne_apply]
    rw [hWt]
    exact hproj.comp hBt
  · let WPath : Ω → (ℝ≥0 → ℝ) := fun ω t ↦ W (s + t) ω - W s ω
    let BPath : Ω → (ℝ≥0 → EuclideanSpace ℝ (Fin 1)) := fun ω t ↦ B (s + t) ω - B s ω
    have hPathEq : BPath = realPathToEuclideanOne ∘ WPath := by
      funext ω t
      simp only [BPath, WPath, Function.comp_apply, realPathToEuclideanOne_apply, B]
      exact (realToEuclideanOne_sub _ _).symm
    have hcomap : MeasurableSpace.comap BPath inferInstance =
        MeasurableSpace.comap WPath inferInstance := by
      rw [hPathEq, ← MeasurableSpace.comap_comp]
      rw [realPathToEuclideanOne.measurableEmbedding.comap_eq]
    have hind := hBfil.hasIndepFutureIncrements.indep s
    rw [hcomap] at hind
    exact hind

/-- The denominator in the law of the iterated logarithm tends to infinity. -/
private lemma tendsto_lil_atTop :
    Tendsto (fun t : ℝ≥0 => Real.sqrt (2 * (t : ℝ) * Real.log (Real.log (t : ℝ)))) atTop atTop := by
  rw [tendsto_atTop]
  intro M
  have hcoe : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hlog : Tendsto (fun t : ℝ≥0 => Real.log (Real.log (t : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp hcoe)
  filter_upwards [hlog.eventually (eventually_ge_atTop 1),
    hcoe.eventually (eventually_ge_atTop (max 1 (M ^ 2)))] with t h1 h2
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := le_trans (le_max_left _ _) h2
  have hM2 : M ^ 2 ≤ (t : ℝ) := le_trans (le_max_right _ _) h2
  have htpos : 0 < (t : ℝ) := lt_of_lt_of_le zero_lt_one ht1
  have hlogpos : 0 < Real.log (Real.log (t : ℝ)) := lt_of_lt_of_le zero_lt_one h1
  have hprod : 0 ≤ 2 * (t : ℝ) * Real.log (Real.log (t : ℝ)) := by positivity
  have hM2le : M ^ 2 ≤ 2 * (t : ℝ) * Real.log (Real.log (t : ℝ)) := by
    calc M ^ 2 ≤ (t : ℝ) := hM2
      _ ≤ 2 * (t : ℝ) := by linarith
      _ = 2 * (t : ℝ) * 1 := by ring
      _ ≤ 2 * (t : ℝ) * Real.log (Real.log (t : ℝ)) := by gcongr
  by_cases hM : 0 ≤ M
  · exact (Real.le_sqrt hM hprod).2 hM2le
  · linarith [Real.sqrt_nonneg (2 * (t : ℝ) * Real.log (Real.log (t : ℝ)))]

/-- A real Brownian motion reaches every positive level almost surely. -/
private lemma ae_exists_ge_of_isBrownianReal
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, 0 < c → ∃ t : ℝ≥0, c ≤ B t ω := by
  filter_upwards [Kallenberg.Internal.Brownian.ae_limsup_div_sqrt_log_log_eq_one hB] with ω hω
  have hω := hω.2
  intro c hc
  by_contra hno
  push Not at hno
  let lil : ℝ≥0 → ℝ := fun t => Real.sqrt (2 * (t : ℝ) * Real.log (Real.log (t : ℝ)))
  let f : ℝ≥0 → EReal := fun t => ((B t ω / lil t : ℝ) : EReal)
  have hlim : limsup f atTop = 1 := by simpa [f, lil] using hω
  have hev : ∀ᶠ t : ℝ≥0 in atTop, f t ≤ ((1 / 2 : ℝ) : EReal) := by
    have hlarge := tendsto_lil_atTop.eventually (eventually_ge_atTop (max (2 * c) 1))
    filter_upwards [hlarge] with t ht
    have hposlil : 0 < lil t := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht)
    have h2c : 2 * c ≤ lil t := le_trans (le_max_left _ _) ht
    have hdiv : B t ω / lil t < c / lil t := div_lt_div_of_pos_right (hno t) hposlil
    have hcdiv : c / lil t ≤ 1 / 2 := (div_le_iff₀ hposlil).2 (by linarith)
    have hle : B t ω / lil t ≤ 1 / 2 := le_of_lt (hdiv.trans_le hcdiv)
    exact EReal.coe_le_coe_iff.2 hle
  have hle : limsup f atTop ≤ ((1 / 2 : ℝ) : EReal) := limsup_le_of_le (h := hev)
  have h12 : (1 : EReal) ≤ ((1 / 2 : ℝ) : EReal) := by
    rw [← hlim]
    exact hle
  have h12' : (1 : ℝ) ≤ (1 / 2 : ℝ) := EReal.coe_le_coe_iff.1 h12
  norm_num at h12'

/-- The first time a continuous path `Y` reaches a level `c > Y 0` is finite, positive, and the
path takes the value `c` there, provided it reaches `c` at some time. -/
private lemma hit_level_properties {Y : ℝ≥0 → Ω → ℝ} {c : ℝ} {ω : Ω}
    (hcont : Continuous fun t => Y t ω) (h0 : Y 0 ω < c)
    (hex : ∃ t : ℝ≥0, c ≤ Y t ω) :
    debut {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2} ω < ⊤ ∧
      0 < debut {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2} ω ∧
        Y (debut {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2} ω).untopA ω = c := by
  let S : Set ℝ≥0 := {t | c ≤ Y t ω}
  let t₀ : ℝ≥0 := sInf S
  have hSne : S.Nonempty := hex
  have hSbdd : BddBelow S := OrderBot.bddBelow S
  have hclosed : IsClosed S := isClosed_Ici.preimage hcont
  have hdebut : debut {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2} ω = (t₀ : WithTop ℝ≥0) := by
    unfold debut
    change sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' S) = (t₀ : WithTop ℝ≥0)
    exact (WithTop.coe_sInf' hSne hSbdd).symm
  have hmem : t₀ ∈ S := hclosed.csInf_mem hSne hSbdd
  have hpos : 0 < t₀ := by
    by_contra hle
    have ht0 : t₀ = 0 := le_antisymm (not_lt.1 hle) bot_le
    have hc_le : c ≤ Y t₀ ω := hmem
    rw [ht0] at hc_le
    exact not_le.2 h0 hc_le
  have hle : Y t₀ ω ≤ c := by
    have hcont_within : Tendsto (fun t : ℝ≥0 => Y t ω) (𝓝[<] t₀) (𝓝 (Y t₀ ω)) :=
      hcont.continuousWithinAt (s := Set.Iio t₀) (x := t₀)
    have hne : NeBot (𝓝[<] t₀) := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
    refine le_of_tendsto (hx := hne) hcont_within ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hnot : t ∉ S := fun hmem' => not_lt_of_ge (csInf_le hSbdd hmem') ht
    exact le_of_lt (lt_of_not_ge hnot)
  have hval : Y t₀ ω = c := le_antisymm hle hmem
  have hunt : (debut {p : ℝ≥0 × Ω | c ≤ Y p.1 p.2} ω).untopA = t₀ := by
    rw [hdebut, WithTop.untopA_eq_untop (WithTop.coe_ne_top)]
    exact WithTop.untop_coe t₀ (WithTop.coe_ne_top)
  refine ⟨?_, ?_, ?_⟩
  · rw [hdebut]
    exact WithTop.coe_lt_top t₀
  · rw [hdebut]
    exact WithTop.coe_lt_coe.2 hpos
  · rw [hunt]
    exact hval

/-- The indicator of `{0 < t ≤ c}` as a function of `(t, ω)`. -/
private noncomputable def levelIndicator (c : Ω → WithTop ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  fun t ω => if 0 < t ∧ (t : WithTop ℝ≥0) ≤ c ω then (1 : ℝ) else 0

/-- For a right-continuous filtration, a stopping time `τ` satisfies `{t ≤ τ} ∈ 𝓕 t` for `t > 0`. -/
private lemma measurableSet_ge_of_isStoppingTime {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) (ht : 0 < t) :
    MeasurableSet[𝓕 t] {ω | (t : WithTop ℝ≥0) ≤ τ ω} := by
  have hlt : MeasurableSet[𝓕 t] {ω | τ ω < (t : WithTop ℝ≥0)} := by
    let q : ℕ → ℝ≥0 := fun n => t * (n : ℝ≥0) / ((n : ℝ≥0) + 1)
    have hq_le : ∀ n, q n ≤ t := by
      intro n
      have h : (n : ℝ≥0) / ((n : ℝ≥0) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact le_add_of_nonneg_right (by positivity)
      calc q n = t * ((n : ℝ≥0) / ((n : ℝ≥0) + 1)) := by simp [q, mul_div_assoc]
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left h (by positivity)
        _ = t := mul_one t
    have hset : {ω | τ ω < (t : WithTop ℝ≥0)} = ⋃ n : ℕ, {ω | τ ω ≤ (q n : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h
        cases hτω : τ ω with
        | top =>
          rw [hτω] at h
          exact absurd h not_top_lt
        | coe s =>
          rw [hτω] at h
          have hs_nn : s < t := WithTop.coe_lt_coe.1 h
          have hs : (s : ℝ) < (t : ℝ) := by exact_mod_cast hs_nn
          have hδ : 0 < (t : ℝ) - (s : ℝ) := sub_pos.2 hs
          obtain ⟨n, hn⟩ := exists_nat_gt ((s : ℝ) / ((t : ℝ) - (s : ℝ)))
          refine ⟨n, ?_⟩
          have hn' : (s : ℝ) < (n : ℝ) * ((t : ℝ) - (s : ℝ)) := by
            rw [div_lt_iff₀ hδ] at hn
            simpa [mul_comm] using hn
          have hreal : (s : ℝ) ≤ (t : ℝ) * (n : ℝ) / ((n : ℝ) + 1) := by
            rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
            nlinarith
          have hqcast : (q n : ℝ) = (t : ℝ) * (n : ℝ) / ((n : ℝ) + 1) := by
            simp [q]
          exact WithTop.coe_le_coe.2 (NNReal.coe_le_coe.1 (by rw [hqcast]; exact hreal))
      · rintro ⟨n, hn⟩
        have hq_lt : (q n : ℝ) < (t : ℝ) := by
          have hratio : (n : ℝ) / ((n : ℝ) + 1) < 1 := by
            rw [div_lt_one (by positivity)]
            linarith
          have hmul : (t : ℝ) * ((n : ℝ) / ((n : ℝ) + 1)) < (t : ℝ) * 1 :=
            mul_lt_mul_of_pos_left hratio (by exact_mod_cast ht)
          have hqcast : (q n : ℝ) = (t : ℝ) * ((n : ℝ) / ((n : ℝ) + 1)) := by
            simp [q, mul_div_assoc]
          simpa [hqcast] using hmul
        have hq_lt_nn : q n < t := NNReal.coe_lt_coe.1 hq_lt
        exact lt_of_le_of_lt hn (WithTop.coe_lt_coe.2 hq_lt_nn)
    rw [hset]
    exact MeasurableSet.iUnion fun n =>
      𝓕.mono (hq_le n) _ (hτ.measurableSet_le (q n))
  have hcomp : {ω | (t : WithTop ℝ≥0) ≤ τ ω} = {ω | τ ω < (t : WithTop ℝ≥0)}ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    exact not_lt.symm
  rw [hcomp]
  exact hlt.compl

/-- The process `levelIndicator c` is strongly adapted for a stopping time `c`. -/
private lemma stronglyAdapted_levelIndicator {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {c : Ω → WithTop ℝ≥0} (hc : IsStoppingTime 𝓕 c) :
    StronglyAdapted 𝓕 (levelIndicator c) := by
  intro t
  by_cases ht : 0 < t
  · have hmeas : MeasurableSet[𝓕 t] {ω | (t : WithTop ℝ≥0) ≤ c ω} :=
      measurableSet_ge_of_isStoppingTime hc t ht
    have hfun : levelIndicator c t =
        ({ω | (t : WithTop ℝ≥0) ≤ c ω}.indicator fun _ => (1 : ℝ)) := by
      funext ω
      by_cases h : (t : WithTop ℝ≥0) ≤ c ω
      · rw [levelIndicator, ite_eq_left (show 0 < t ∧ (t : WithTop ℝ≥0) ≤ c ω from ⟨ht, h⟩)]
        rw [Set.indicator_of_mem (show ω ∈ {ω | (t : WithTop ℝ≥0) ≤ c ω} from h)]
      · rw [levelIndicator, ite_eq_right (show ¬ (0 < t ∧ (t : WithTop ℝ≥0) ≤ c ω) from
            fun h' => h h'.2)]
        rw [Set.indicator_of_notMem (show ω ∉ {ω | (t : WithTop ℝ≥0) ≤ c ω} from h)]
    rw [hfun]
    exact stronglyMeasurable_const.indicator hmeas
  · have ht0 : t = 0 := le_antisymm (not_lt.1 ht) bot_le
    have hfun : levelIndicator c t = fun _ => (0 : ℝ) := by
      funext ω
      simp [levelIndicator, ht0]
    rw [hfun]
    exact stronglyMeasurable_const

/-- The function `t ↦ 1_{0 < t ≤ c}` is left-continuous. -/
private lemma isLeftContinuous_levelIndicator (c : WithTop ℝ≥0) :
    IsLeftContinuous fun t : ℝ≥0 =>
      if 0 < t ∧ (t : WithTop ℝ≥0) ≤ c then (1 : ℝ) else 0 := by
  let F : ℝ≥0 → ℝ := fun t => if 0 < t ∧ (t : WithTop ℝ≥0) ≤ c then (1 : ℝ) else 0
  change ∀ a : ℝ≥0, ContinuousWithinAt F (Set.Iio a) a
  intro a
  by_cases ha : a = 0
  · subst a
    have hempty : Set.Iio (0 : ℝ≥0) = ∅ := by simp
    rw [ContinuousWithinAt, hempty, nhdsWithin_empty]
    exact tendsto_bot
  · have hapos : 0 < a := pos_of_ne_zero ha
    cases c with
    | top =>
      have hev : ∀ᶠ s in 𝓝[<] a, F s = F a := by
        filter_upwards [Ioo_mem_nhdsLT hapos] with s hs
        simp only [F]
        rw [ite_eq_left (show 0 < s ∧ (s : WithTop ℝ≥0) ≤ ⊤ from ⟨hs.1, le_top⟩),
          ite_eq_left (show 0 < a ∧ (a : WithTop ℝ≥0) ≤ ⊤ from ⟨hapos, le_top⟩)]
      exact tendsto_nhds_of_eventually_eq hev
    | coe c =>
      by_cases hle : a ≤ c
      · have hev : ∀ᶠ s in 𝓝[<] a, F s = F a := by
          filter_upwards [Ioo_mem_nhdsLT hapos, self_mem_nhdsWithin] with s hs hsa
          have hsle : s ≤ c := (le_of_lt hs.2).trans hle
          simp only [F]
          rw [ite_eq_left (show 0 < s ∧ (s : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0) by
              exact ⟨hs.1, WithTop.coe_le_coe.2 hsle⟩),
            ite_eq_left (show 0 < a ∧ (a : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0) by
              exact ⟨hapos, WithTop.coe_le_coe.2 hle⟩)]
        exact tendsto_nhds_of_eventually_eq hev
      · have hca : c < a := lt_of_not_ge hle
        have hev : ∀ᶠ s in 𝓝[<] a, F s = F a := by
          filter_upwards [Ioo_mem_nhdsLT hca] with s hs
          have hnot : ¬ ((s : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)) :=
            not_le.mpr (WithTop.coe_lt_coe.2 hs.1)
          have hnota : ¬ ((a : WithTop ℝ≥0) ≤ (c : WithTop ℝ≥0)) :=
            not_le.mpr (WithTop.coe_lt_coe.2 hca)
          simp only [F]
          rw [ite_eq_right (fun h => hnot h.2), ite_eq_right (fun h => hnota h.2)]
        exact tendsto_nhds_of_eventually_eq hev

/-- The set `{0 < s ≤ c}` in `ℝ≥0` is Borel measurable. -/
private lemma measurableSet_levelTime (c : WithTop ℝ≥0) :
    MeasurableSet {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ c} := by
  have h1 : Set.OrdConnected {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ c} := by
    refine ⟨fun p hp q hq r hr => ?_⟩
    exact ⟨hp.1.trans_le hr.1, (WithTop.coe_le_coe.2 hr.2).trans hq.2⟩
  exact h1.measurableSet

/-- The integral of the level indicator against a right-continuous path of locally bounded variation
starting at `0` is the stopped path value. -/
private lemma pathIntegral_levelIndicator {x : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ)
    (hrc : IsRightContinuous x) (h0 : x 0 = 0) (c : WithTop ℝ≥0) (t : ℝ≥0) :
    pathIntegral (fun s : ℝ≥0 => if 0 < s ∧ (s : WithTop ℝ≥0) ≤ c then (1 : ℝ) else 0) x t
      = x (min (t : WithTop ℝ≥0) c).untopA := by
  have hcongr : ∀ s : ℝ≥0, 0 < s → s ≤ t →
      (if 0 < s ∧ (s : WithTop ℝ≥0) ≤ c then (1 : ℝ) else 0) =
        ({s : ℝ≥0 | (0 : WithTop ℝ≥0) < (s : ℝ≥0) ∧ (s : ℝ≥0) ≤ c}.indicator
          (fun _ => (1 : ℝ)) s) := by
    intro s hs _
    have hs' : (0 : WithTop ℝ≥0) < (s : WithTop ℝ≥0) := WithTop.coe_lt_coe.2 hs
    by_cases hle : (s : WithTop ℝ≥0) ≤ c
    · rw [ite_eq_left (show 0 < s ∧ (s : WithTop ℝ≥0) ≤ c from ⟨hs, hle⟩)]
      rw [Set.indicator_of_mem (show s ∈ {s : ℝ≥0 | (0 : WithTop ℝ≥0) < (s : ℝ≥0) ∧
          (s : ℝ≥0) ≤ c} from ⟨hs', hle⟩)]
    · rw [ite_eq_right (show ¬ (0 < s ∧ (s : WithTop ℝ≥0) ≤ c) from fun h => hle h.2)]
      rw [Set.indicator_of_notMem (show s ∉ {s : ℝ≥0 | (0 : WithTop ℝ≥0) < (s : ℝ≥0) ∧
          (s : ℝ≥0) ≤ c} from fun h => hle h.2)]
  rw [pathIntegral_congr x hcongr]
  have h := pathIntegral_indicator_Ioc hx hrc (a := (0 : WithTop ℝ≥0)) (b := c) (by simp) t
  have hmin0 : (min (t : WithTop ℝ≥0) (0 : WithTop ℝ≥0)).untopA = (0 : ℝ≥0) := by
    rw [show (0 : WithTop ℝ≥0) = ((0 : ℝ≥0) : WithTop ℝ≥0) from rfl, ← WithTop.coe_min,
      min_eq_right (show (0 : ℝ≥0) ≤ t from zero_le)]
    rw [WithTop.untopA_eq_untop (WithTop.coe_ne_top)]
    exact WithTop.untop_coe _ _
  rw [h, hmin0, h0, sub_zero]

/-- The path integral of `2 · 1_{(0, σ]} - 1_{(0, τ]}` against a path `x` starting at `0` is
`2 x^σ - x^τ`. -/
private lemma pathIntegral_two_level {x : ℝ≥0 → ℝ} (hx : LocallyBoundedVariationOn x Set.univ)
    (hrc : IsRightContinuous x) (h0 : x 0 = 0) (σ τ : WithTop ℝ≥0) (t : ℝ≥0) :
    pathIntegral (fun s : ℝ≥0 =>
      2 * (if 0 < s ∧ (s : WithTop ℝ≥0) ≤ σ then (1 : ℝ) else 0) -
        (if 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ then (1 : ℝ) else 0)) x t
      = 2 * x (min (t : WithTop ℝ≥0) σ).untopA - x (min (t : WithTop ℝ≥0) τ).untopA := by
  let f : ℝ≥0 → ℝ := fun s => if 0 < s ∧ (s : WithTop ℝ≥0) ≤ σ then (1 : ℝ) else 0
  let g : ℝ≥0 → ℝ := fun s => if 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ then (1 : ℝ) else 0
  have hconst : IntegrableOn (fun _ : ℝ≥0 => (1 : ℝ)) (Set.Ioc 0 t) (pathVariationMeasure x) :=
    integrableOn_const (pathVariationMeasure_Ioc_lt_top hx hrc t).ne
  have hf : f = ({s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ σ}).indicator (fun _ => (1 : ℝ)) := by
    funext s
    by_cases h : 0 < s ∧ (s : WithTop ℝ≥0) ≤ σ
    · rw [show f s = (1 : ℝ) from ite_eq_left h]
      exact (Set.indicator_of_mem (show s ∈ {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ σ} from h)
        (fun _ => (1 : ℝ))).symm
    · rw [show f s = (0 : ℝ) from ite_eq_right h]
      exact (Set.indicator_of_notMem (show s ∉ {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ σ} from h)
        (fun _ => (1 : ℝ))).symm
  have hg : g = ({s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ}).indicator (fun _ => (1 : ℝ)) := by
    funext s
    by_cases h : 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ
    · rw [show g s = (1 : ℝ) from ite_eq_left h]
      exact (Set.indicator_of_mem (show s ∈ {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ} from h)
        (fun _ => (1 : ℝ))).symm
    · rw [show g s = (0 : ℝ) from ite_eq_right h]
      exact (Set.indicator_of_notMem (show s ∉ {s : ℝ≥0 | 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ} from h)
        (fun _ => (1 : ℝ))).symm
  have hf_int : IntegrableOn f (Set.Ioc 0 t) (pathVariationMeasure x) := by
    rw [hf]
    exact hconst.indicator (measurableSet_levelTime σ)
  have hg_int : IntegrableOn g (Set.Ioc 0 t) (pathVariationMeasure x) := by
    rw [hg]
    exact hconst.indicator (measurableSet_levelTime τ)
  have h2f_int : IntegrableOn (fun s : ℝ≥0 => 2 * f s) (Set.Ioc 0 t) (pathVariationMeasure x) :=
    hf_int.const_mul 2
  have hlin : pathIntegral (fun s : ℝ≥0 => 2 * f s - g s) x t =
      pathIntegral (fun s : ℝ≥0 => 2 * f s) x t - pathIntegral g x t :=
    pathIntegral_sub hx hrc h2f_int hg_int
  have hmul : pathIntegral (fun s : ℝ≥0 => 2 * f s) x t = 2 * pathIntegral f x t :=
    pathIntegral_const_mul 2 f x t
  have hlevσ := pathIntegral_levelIndicator hx hrc h0 σ t
  have hlevτ := pathIntegral_levelIndicator hx hrc h0 τ t
  calc pathIntegral (fun s : ℝ≥0 => 2 * f s - g s) x t
      = pathIntegral (fun s : ℝ≥0 => 2 * f s) x t - pathIntegral g x t := hlin
    _ = 2 * pathIntegral f x t - pathIntegral g x t := by rw [hmul]
    _ = 2 * x (min (t : WithTop ℝ≥0) σ).untopA - x (min (t : WithTop ℝ≥0) τ).untopA := by
          rw [hlevσ, hlevτ]

/-- The integrand `2 · 1_{(0, σ]} - 1_{(0, τ]}`. -/
private noncomputable def twoLevelIntegrand (σ τ : Ω → WithTop ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  fun t ω => 2 * levelIndicator σ t ω - levelIndicator τ t ω

/-- The stopped process `2 W^σ - W^τ`. -/
private noncomputable def twoLevelStopped (W : ℝ≥0 → Ω → ℝ) (σ τ : Ω → WithTop ℝ≥0) :
    ℝ≥0 → Ω → ℝ :=
  fun t ω => 2 * stoppedProcess W σ t ω - stoppedProcess W τ t ω

/-- The integrand `twoLevelIntegrand σ τ` is strongly progressive for stopping times `σ`, `τ`. -/
private lemma isStronglyProgressive_twoLevelIntegrand {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {σ τ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) :
    IsStronglyProgressive 𝓕 (twoLevelIntegrand σ τ) := by
  have hpred : IsStronglyPredictable 𝓕 (twoLevelIntegrand σ τ) := by
    refine isStronglyPredictable_of_isLeftContinuous ?_ ?_
    · intro t
      exact ((stronglyAdapted_levelIndicator hσ t).const_mul 2).sub
        (stronglyAdapted_levelIndicator hτ t)
    · intro ω
      have h2 : IsLeftContinuous fun t : ℝ≥0 => 2 * levelIndicator σ t ω :=
        IsLeftContinuous.const.mul (isLeftContinuous_levelIndicator (σ ω))
      have h3 : IsLeftContinuous fun t : ℝ≥0 => levelIndicator τ t ω :=
        isLeftContinuous_levelIndicator (τ ω)
      exact h2.sub h3
  exact hpred.isStronglyProgressive

omit [IsProbabilityMeasure P] in
/-- The integrand `twoLevelIntegrand σ τ` is bounded on every finite time interval. -/
private lemma ae_bounded_twoLevelIntegrand (σ τ : Ω → WithTop ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ C : ℝ, ∀ s ≤ t, |twoLevelIntegrand σ τ s ω| ≤ C := by
  filter_upwards with ω t
  refine ⟨3, fun s _ => ?_⟩
  unfold twoLevelIntegrand levelIndicator
  split_ifs <;> norm_num

omit [IsProbabilityMeasure P] in
/-- For a right-continuous path of locally bounded variation `C` starting at `0`, the Stieltjes
integral of `twoLevelIntegrand σ τ` is `2 C^σ - C^τ`. -/
private lemma ae_finiteVariationIntegral_twoLevel {𝓕 : Filtration ℝ≥0 m} {W N C : ℝ≥0 → Ω → ℝ}
    {σ τ : Ω → WithTop ℝ≥0} (hC : IsCovariation 𝓕 P W N C) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      finiteVariationIntegral (twoLevelIntegrand σ τ) C t ω =
        2 * stoppedProcess C σ t ω - stoppedProcess C τ t ω := by
  filter_upwards [hC.hasLocallyFiniteVariation, hC.continuous, hC.zero] with ω hvar hcont hzero t
  have hrc : IsRightContinuous fun s : ℝ≥0 => C s ω := hcont.isRightContinuous
  have h := pathIntegral_two_level (x := fun s : ℝ≥0 => C s ω) hvar hrc hzero (σ ω) (τ ω) t
  simpa [finiteVariationIntegral, twoLevelIntegrand, levelIndicator, stoppedProcess] using h

/-- If `σ` and `τ` are almost surely finite and `W` takes the values `1` and `2` at them, then
`2 W^σ - W^τ` tends to `0` at infinity. -/
private lemma ae_tendsto_twoLevelStopped_zero {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} {σ τ : Ω → WithTop ℝ≥0}
    (hσfin : ∀ᵐ ω ∂P, σ ω < ⊤) (hτfin : ∀ᵐ ω ∂P, τ ω < ⊤)
    (hWσ : ∀ᵐ ω ∂P, W (σ ω).untopA ω = 1) (hWτ : ∀ᵐ ω ∂P, W (τ ω).untopA ω = 2) :
    ∀ᵐ ω ∂P, Tendsto (fun t => twoLevelStopped W σ τ t ω) atTop (𝓝 0) := by
  filter_upwards [hσfin, hτfin, hWσ, hWτ] with ω hσf hτf hWσ hWτ
  let s : ℝ≥0 := (σ ω).untopA
  let u : ℝ≥0 := (τ ω).untopA
  have hσeq : σ ω = (s : WithTop ℝ≥0) := by
    have hne : σ ω ≠ ⊤ := ne_of_lt hσf
    rw [show s = (σ ω).untopA from rfl, WithTop.untopA_eq_untop hne]
    exact (WithTop.coe_untop (σ ω) hne).symm
  have hτeq : τ ω = (u : WithTop ℝ≥0) := by
    have hne : τ ω ≠ ⊤ := ne_of_lt hτf
    rw [show u = (τ ω).untopA from rfl, WithTop.untopA_eq_untop hne]
    exact (WithTop.coe_untop (τ ω) hne).symm
  have hev : ∀ᶠ t : ℝ≥0 in atTop, twoLevelStopped W σ τ t ω = 0 := by
    filter_upwards [eventually_ge_atTop (max s u)] with t ht
    have hst : s ≤ t := le_trans (le_max_left _ _) ht
    have hut : u ≤ t := le_trans (le_max_right _ _) ht
    have hminσ : min (t : WithTop ℝ≥0) (σ ω) = (s : WithTop ℝ≥0) := by
      rw [hσeq, ← WithTop.coe_min, min_eq_right hst]
    have hminτ : min (t : WithTop ℝ≥0) (τ ω) = (u : WithTop ℝ≥0) := by
      rw [hτeq, ← WithTop.coe_min, min_eq_right hut]
    have hSσ : stoppedProcess W σ t ω = 1 := by
      simp only [stoppedProcess, hminσ, WithTop.untopA_coe_nnreal]
      exact hWσ
    have hSτ : stoppedProcess W τ t ω = 2 := by
      simp only [stoppedProcess, hminτ, WithTop.untopA_coe_nnreal]
      exact hWτ
    simp only [twoLevelStopped, hSσ, hSτ]
    norm_num
  exact tendsto_const_nhds.congr' (hev.mono fun t ht => ht.symm)

/-- If a stopping time is almost surely strictly positive, then some positive deterministic time
belongs to `{t ≤ τ}` with positive probability. -/
private lemma exists_pos_measure_stoppingTime_ge {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ)
    (hpos : ∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < τ ω) :
    ∃ t : ℝ≥0, 0 < t ∧ 0 < P {ω | (t : WithTop ℝ≥0) ≤ τ ω} := by
  let A : ℕ → Set Ω := fun n => {ω | (((1 : ℝ≥0) / ((n : ℝ≥0) + 1)) : WithTop ℝ≥0) ≤ τ ω}
  have hAmeas : ∀ n, MeasurableSet (A n) := fun n =>
    𝓕.le (1 / ((n : ℝ≥0) + 1)) _ (measurableSet_ge_of_isStoppingTime hτ _ (by positivity))
  have hUnion : {ω | (0 : WithTop ℝ≥0) < τ ω} = ⋃ n : ℕ, A n := by
    ext ω
    constructor
    · intro h
      simp only [Set.mem_ofPred_eq] at h
      cases hτω : τ ω with
      | top =>
        refine Set.mem_iUnion.2 ⟨0, ?_⟩
        simp only [A, Set.mem_ofPred_eq]
        rw [hτω]
        exact le_top
      | coe s =>
        rw [hτω] at h
        have hs : (0 : ℝ≥0) < s := WithTop.coe_lt_coe.1 (by simpa using h)
        have hsreal : 0 < (s : ℝ) := by exact_mod_cast hs
        obtain ⟨N, hN⟩ := exists_nat_gt ((1 : ℝ) / (s : ℝ))
        have hNs : (1 : ℝ) < (N : ℝ) * (s : ℝ) := (div_lt_iff₀ hsreal).1 hN
        have hNpos : (0 : ℝ) < (N : ℝ) := by
          by_contra hneg
          have hN0 : (N : ℝ) ≤ 0 := le_of_not_gt hneg
          nlinarith
        have hle : (1 : ℝ) / ((N : ℝ) + 1) ≤ (s : ℝ) := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
          nlinarith
        have hsle_nn : ((1 : ℝ≥0) / ((N : ℝ≥0) + 1)) ≤ s :=
          NNReal.coe_le_coe.1 (by simpa using hle)
        refine Set.mem_iUnion.2 ⟨N, ?_⟩
        simp only [A, Set.mem_ofPred_eq]
        rw [hτω]
        exact WithTop.coe_le_coe.2 hsle_nn
    · intro hmem
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hmem
      simp only [A, Set.mem_ofPred_eq] at hn
      have htpos : (0 : WithTop ℝ≥0) < (((1 : ℝ≥0) / ((n : ℝ≥0) + 1)) : WithTop ℝ≥0) :=
        WithTop.coe_lt_coe.2 (by positivity)
      exact lt_of_lt_of_le htpos hn
  have hmeasPos : MeasurableSet {ω | (0 : WithTop ℝ≥0) < τ ω} := by
    rw [hUnion]
    exact MeasurableSet.iUnion hAmeas
  have hcompl : P ({ω | (0 : WithTop ℝ≥0) < τ ω}ᶜ) = 0 := by
    have := ae_iff.1 hpos
    simpa [Set.compl_ofPred] using this
  have hOne : P {ω | (0 : WithTop ℝ≥0) < τ ω} = 1 := by
    have hcomp := measure_compl hmeasPos (measure_ne_top P _)
    rw [hcompl, measure_univ] at hcomp
    have hle : P {ω | (0 : WithTop ℝ≥0) < τ ω} ≤ 1 := by
      simpa using measure_mono (μ := P) (Set.subset_univ _)
    have hge : 1 ≤ P {ω | (0 : WithTop ℝ≥0) < τ ω} :=
      tsub_eq_zero_iff_le.1 (by simpa using hcomp.symm)
    exact le_antisymm hle hge
  have hmono : Monotone A := by
    intro n m hnm
    refine Set.ofPred_subset_ofPred.2 fun ω hω => ?_
    have hle : ((1 : ℝ≥0) / ((m : ℝ≥0) + 1)) ≤ ((1 : ℝ≥0) / ((n : ℝ≥0) + 1)) := by
      gcongr
    exact le_trans (WithTop.coe_le_coe.2 hle) hω
  have hsup_ne : (⨆ n : ℕ, P (A n)) ≠ 0 := by
    rw [← hmono.measure_iUnion, ← hUnion, hOne]
    norm_num
  by_contra hno
  have hlezero : ∀ n, P (A n) ≤ 0 := fun n => by
    have h := hno
    push Not at h
    exact h (((1 : ℝ≥0) / ((n : ℝ≥0) + 1))) (by positivity)
  have hzero_n : ∀ n, P (A n) = 0 := fun n => le_antisymm (hlezero n) zero_le
  have hsup0 : (⨆ n : ℕ, P (A n)) = 0 :=
    le_antisymm (iSup_le fun n => le_of_eq (hzero_n n)) zero_le
  exact hsup_ne hsup0

/-- The first entry time into `{c ≤ W}` is monotone in the level `c`. -/
private lemma debut_le_debut_of_level_le (W' : ℝ≥0 → Ω → ℝ) {c d : ℝ} (hcd : c ≤ d) (ω : Ω) :
    debut {p : ℝ≥0 × Ω | c ≤ W' p.1 p.2} ω ≤ debut {p : ℝ≥0 × Ω | d ≤ W' p.1 p.2} ω := by
  unfold debut
  let Sc : Set (WithTop ℝ≥0) := (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | c ≤ W' t ω}
  let Sd : Set (WithTop ℝ≥0) := (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' {t | d ≤ W' t ω}
  change sInf Sc ≤ sInf Sd
  have hsub : Sd ⊆ Sc := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, hcd.trans ht, rfl⟩
  by_cases hne : Sd.Nonempty
  · exact csInf_le_csInf' hne hsub
  · have hempty : Sd = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    rw [hempty, WithTop.sInf_empty]
    exact le_top

/-- [kallenberg2021], footnote to Lemma 19.12: without the moment condition the uniqueness fails.
For a real Brownian motion `B` there is a process `V` in `L(B)` with `∫_0^∞ V dB = 0` almost surely,
although `V` does not vanish almost everywhere for `P ⊗ λ`. -/
theorem exists_isTerminalIntegral_zero_not_ae_eq_zero {W : ℝ≥0 → Ω → ℝ} (hW : IsBrownianReal W P)
    (h𝓕 : IsCompleteInducedFiltration 𝓕 P W) :
    ∃ V : ℝ≥0 → Ω → ℝ, IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ W) (fun _ ↦ V) (fun _ ↦ 0) ∧
      ¬ ∀ᵐ p ∂P.prod lebesgueNNReal, V p.2 p.1 = 0 := by
  obtain ⟨hcomp, hrc, hfil⟩ := isFiltrationBrownianReal_of_isCompleteInducedFiltration hW h𝓕
  have hrc' : 𝓕.IsRightContinuous := hrc
  obtain ⟨hWclm, -⟩ := isCovariation_brownian hW hfil.hasIndepFutureIncrements
  obtain ⟨W', hW'strong, hW'cont, hW'ind⟩ :=
    exists_continuous_indistinguishable hcomp hWclm.stronglyAdapted hW.cont
  have hW'clm : IsContinuousLocalMartingale 𝓕 P W' :=
    IsContinuousLocalMartingale.congr hcomp hWclm hW'ind
  have hW'B : IsBrownianReal W' P :=
    { toIsPreBrownianReal := hW.toIsPreBrownianReal.congr fun t =>
        hW'ind.mono fun ω h => h t
      cont := ae_of_all P hW'cont }
  let σ : Ω → WithTop ℝ≥0 := debut {p : ℝ≥0 × Ω | (1 : ℝ) ≤ W' p.1 p.2}
  let τ : Ω → WithTop ℝ≥0 := debut {p : ℝ≥0 × Ω | (2 : ℝ) ≤ W' p.1 p.2}
  have hσ : IsStoppingTime 𝓕 σ := isStoppingTime_firstLevel hcomp hW'strong hW'cont 1
  have hτ : IsStoppingTime 𝓕 τ := isStoppingTime_firstLevel hcomp hW'strong hW'cont 2
  have hWzero : ∀ᵐ ω ∂P, W' 0 ω = 0 := hW'B.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hhit : ∀ᵐ ω ∂P, ∀ c : ℝ, 0 < c → ∃ t : ℝ≥0, c ≤ W' t ω :=
    ae_exists_ge_of_isBrownianReal hW'B
  have hσ_props : ∀ᵐ ω ∂P, σ ω < ⊤ ∧ 0 < σ ω ∧ W' (σ ω).untopA ω = 1 := by
    filter_upwards [hhit, hWzero] with ω hhitω hzeroω
    have h0lt1 : W' 0 ω < (1 : ℝ) := by rw [hzeroω]; norm_num
    exact hit_level_properties (Y := W') (c := (1 : ℝ)) (ω := ω) (hW'cont ω) h0lt1
      (hhitω 1 zero_lt_one)
  have hτ_props : ∀ᵐ ω ∂P, τ ω < ⊤ ∧ 0 < τ ω ∧ W' (τ ω).untopA ω = 2 := by
    filter_upwards [hhit, hWzero] with ω hhitω hzeroω
    have h0lt2 : W' 0 ω < (2 : ℝ) := by rw [hzeroω]; norm_num
    exact hit_level_properties (Y := W') (c := (2 : ℝ)) (ω := ω) (hW'cont ω) h0lt2
      (hhitω 2 (by norm_num))
  have hσfin : ∀ᵐ ω ∂P, σ ω < ⊤ := hσ_props.mono fun _ h => h.1
  have hσpos : ∀ᵐ ω ∂P, (0 : WithTop ℝ≥0) < σ ω := hσ_props.mono fun _ h => h.2.1
  have hWσ : ∀ᵐ ω ∂P, W' (σ ω).untopA ω = 1 := hσ_props.mono fun _ h => h.2.2
  have hτfin : ∀ᵐ ω ∂P, τ ω < ⊤ := hτ_props.mono fun _ h => h.1
  have hWτ : ∀ᵐ ω ∂P, W' (τ ω).untopA ω = 2 := hτ_props.mono fun _ h => h.2.2
  let V : ℝ≥0 → Ω → ℝ := twoLevelIntegrand σ τ
  let J : ℝ≥0 → Ω → ℝ := twoLevelStopped W' σ τ
  have hVprog : IsStronglyProgressive 𝓕 V := isStronglyProgressive_twoLevelIntegrand hσ hτ
  have hVbound : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∃ C : ℝ, ∀ s ≤ t, |V s ω| ≤ C :=
    ae_bounded_twoLevelIntegrand σ τ
  have hVint : IsMartingaleIntegrand 𝓕 P W' V :=
    isMartingaleIntegrand_of_bounded hcomp hW'clm hVprog hVbound
  have hσclm : IsContinuousLocalMartingale 𝓕 P (stoppedProcess W' σ) :=
    isContinuousLocalMartingale_stoppedProcess hcomp hW'clm hσ
  have hτclm : IsContinuousLocalMartingale 𝓕 P (stoppedProcess W' τ) :=
    isContinuousLocalMartingale_stoppedProcess hcomp hW'clm hτ
  have hJclm : IsContinuousLocalMartingale 𝓕 P J := by
    have h2σ : IsContinuousLocalMartingale 𝓕 P (fun t ω => 2 * stoppedProcess W' σ t ω) :=
      IsContinuousLocalMartingale.const_mul hσclm 2
    have hsub : IsContinuousLocalMartingale 𝓕 P
        (fun t ω => 2 * stoppedProcess W' σ t ω - stoppedProcess W' τ t ω) :=
      Kallenberg.Internal.StochasticCalculus.IsContinuousLocalMartingale.sub hcomp h2σ hτclm
    exact hsub
  have hJ0 : ∀ᵐ ω ∂P, J 0 ω = 0 := by
    filter_upwards [hWzero] with ω hω
    simp [J, twoLevelStopped, stoppedProcess_zero_time, hω]
  have hJcov : ∀ N C : ℝ≥0 → Ω → ℝ, IsContinuousLocalMartingale 𝓕 P N →
      IsCovariation 𝓕 P W' N C → IsCovariation 𝓕 P J N (finiteVariationIntegral V C) := by
    intro N C hN hC
    have hCσ := (isCovariation_stoppedProcess hcomp hW'clm hN hC hσ).1
    have hCτ := (isCovariation_stoppedProcess hcomp hW'clm hN hC hτ).1
    have hlin := isCovariation_linear hcomp hσclm hτclm hN hCσ hCτ 2 (-1)
    have hJeq : Indistinguishable P J
        (fun t ω => 2 * stoppedProcess W' σ t ω + (-1) * stoppedProcess W' τ t ω) :=
      Filter.Eventually.of_forall fun ω t => by
        simp [J, twoLevelStopped]
        ring
    have hlinJ := IsCovariation.congr hcomp hlin hJeq.symm (Indistinguishable.refl P N)
      (Indistinguishable.refl P _)
    have hfin_eq : Indistinguishable P
        (fun t ω => 2 * stoppedProcess C σ t ω + (-1) * stoppedProcess C τ t ω)
        (finiteVariationIntegral V C) := by
      filter_upwards [ae_finiteVariationIntegral_twoLevel (C := C) hC] with ω hω t
      have h := hω t
      rw [h]
      ring
    exact IsCovariation.congr hcomp hlinJ (Indistinguishable.refl P J) (Indistinguishable.refl P N)
      hfin_eq
  have hI' : IsStochasticIntegral 𝓕 P W' V J :=
    { integrator := hW'clm
      integrand := hVint
      isContinuousLocalMartingale := hJclm
      zero := hJ0
      isCovariation := hJcov }
  have hI : IsStochasticIntegral 𝓕 P W V J :=
    isStochasticIntegral_congr hcomp hI' hW'ind.symm (Indistinguishable.refl P J)
  have hterm : IsTerminalIntegral 𝓕 P (fun _ : Unit ↦ W) (fun _ ↦ V) (fun _ ↦ 0) := by
    refine ⟨fun _ => J, ?_, ?_⟩
    · intro _
      exact hI
    · filter_upwards [ae_tendsto_twoLevelStopped_zero hσfin hτfin hWσ hWτ] with ω hω
      simpa using hω
  have hστ : ∀ ω, σ ω ≤ τ ω := fun ω => debut_le_debut_of_level_le W' (by norm_num) ω
  refine ⟨V, hterm, ?_⟩
  obtain ⟨t, htpos, htmeas⟩ := exists_pos_measure_stoppingTime_ge hσ hσpos
  let E : Set (Ω × ℝ≥0) := {ω | (t : WithTop ℝ≥0) ≤ σ ω} ×ˢ Set.Ioc 0 t
  have hEmeas : MeasurableSet E :=
    (𝓕.le t _ (measurableSet_ge_of_isStoppingTime hσ t htpos)).prod measurableSet_Ioc
  have hsfSigma : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hEpos : 0 < P.prod lebesgueNNReal E := by
    rw [Measure.prod_prod (μ := P) (ν := lebesgueNNReal), Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ioc 0 t]
    simp only [ENNReal.coe_zero, tsub_zero]
    exact ENNReal.mul_pos htmeas.ne' (ENNReal.coe_pos.2 htpos).ne'
  have hEsub : E ⊆ {p : Ω × ℝ≥0 | V p.2 p.1 ≠ 0} := by
    rintro ⟨ω, s⟩ ⟨hωσ, hs⟩
    simp only [Set.mem_ofPred_eq, ne_eq]
    have hστω := hστ ω
    have hs0 : 0 < s := hs.1
    have hst : (s : WithTop ℝ≥0) ≤ σ ω := le_trans (WithTop.coe_le_coe.2 hs.2) hωσ
    have hstτ : (s : WithTop ℝ≥0) ≤ τ ω := hst.trans hστω
    have hIσ : levelIndicator σ s ω = 1 := by
      simp only [levelIndicator]
      rw [ite_eq_left (show 0 < s ∧ (s : WithTop ℝ≥0) ≤ σ ω from ⟨hs0, hst⟩)]
    have hIτ : levelIndicator τ s ω = 1 := by
      simp only [levelIndicator]
      rw [ite_eq_left (show 0 < s ∧ (s : WithTop ℝ≥0) ≤ τ ω from ⟨hs0, hstτ⟩)]
    unfold V twoLevelIntegrand
    rw [hIσ, hIτ]
    norm_num
  rintro hzero
  have hnull : (P.prod lebesgueNNReal) {p : Ω × ℝ≥0 | V p.2 p.1 ≠ 0} = 0 := by
    have h := ae_iff.1 hzero
    simpa only [ne_eq] using h
  have hle : P.prod lebesgueNNReal E ≤ (P.prod lebesgueNNReal) {p : Ω × ℝ≥0 | V p.2 p.1 ≠ 0} :=
    measure_mono hEsub
  rw [hnull] at hle
  exact hEpos.not_ge hle

end Kallenberg.Internal.BrownianCalculus
