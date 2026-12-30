/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.DefinitionsClusters
import Kallenberg.Internal.JumpProcess.GenealogyLaw
import Kallenberg.Internal.JumpProcess.GenealogyGeneratingFunctions
import Kallenberg.Internal.JumpProcess.GenealogyMarkov
-- `import all` for the private `birthTime_nonneg`
import all Kallenberg.Internal.JumpProcess.GenealogyMarkov
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Topology.Order.IntermediateValue

/-! # Auxiliary results: Integrated hazard and birth times

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.BrownianBranching`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ParticleSystems

section RateInverse

variable {r : ℝ → ℝ}

private lemma strictMono_integral_primitive (hr : Continuous r) (hpos : ∀ s, 0 < r s) :
    StrictMono fun s : ℝ => ∫ v in (0 : ℝ)..s, r v :=
  strictMono_of_deriv_pos fun x => by
    rw [(hr.integral_hasStrictDerivAt 0 x).hasDerivAt.deriv]
    exact hpos x

private lemma nonempty_rateInverse
    (hint : Tendsto (fun s : ℝ => ∫ v in (0 : ℝ)..s, r v) atTop atTop) (a : ℝ) :
    {s : ℝ | 0 ≤ s ∧ a ≤ ∫ v in (0 : ℝ)..s, r v}.Nonempty := by
  have h1 : ∀ᶠ s in atTop, (0 : ℝ) ≤ s := eventually_ge_atTop (0 : ℝ)
  have h2 : ∀ᶠ s in atTop, a ≤ ∫ v in (0 : ℝ)..s, r v :=
    hint.eventually (eventually_ge_atTop a)
  have h3 : ∀ᶠ s in atTop, 0 ≤ s ∧ a ≤ ∫ v in (0 : ℝ)..s, r v := by
    filter_upwards [h1, h2] with s hs0 hsa
    exact ⟨hs0, hsa⟩
  obtain ⟨s, hs0, hsa⟩ := h3.exists
  exact ⟨s, hs0, hsa⟩

private lemma rateInverse_nonneg (r : ℝ → ℝ) (a : ℝ) : 0 ≤ rateInverse r a := by
  unfold rateInverse
  rcases Set.eq_empty_or_nonempty {s : ℝ | 0 ≤ s ∧ a ≤ ∫ v in (0 : ℝ)..s, r v} with h | h
  · rw [h, Real.sInf_empty]
  · exact le_csInf h (fun s hs => hs.1)

private lemma rateInverse_eq_zero_of_nonpos (r : ℝ → ℝ) {a : ℝ} (ha : a ≤ 0) :
    rateInverse r a = 0 := by
  have hmem : (0 : ℝ) ∈ {s : ℝ | 0 ≤ s ∧ a ≤ ∫ v in (0 : ℝ)..s, r v} := by
    refine ⟨le_rfl, ?_⟩
    simpa using ha
  have hle : rateInverse r a ≤ 0 := by
    unfold rateInverse
    exact csInf_le ⟨0, fun s hs => hs.1⟩ hmem
  exact le_antisymm hle (rateInverse_nonneg r a)

private lemma rateInverse_mono
    (hint : Tendsto (fun s : ℝ => ∫ v in (0 : ℝ)..s, r v) atTop atTop)
    {a b : ℝ} (hab : a ≤ b) : rateInverse r a ≤ rateInverse r b := by
  unfold rateInverse
  refine csInf_le_csInf ⟨0, fun s hs => hs.1⟩ (nonempty_rateInverse hint b) ?_
  intro s hs
  exact ⟨hs.1, le_trans hab hs.2⟩

private lemma rateInverse_spec (hr : Continuous r) (hpos : ∀ s, 0 < r s)
    (hint : Tendsto (fun s : ℝ => ∫ v in (0 : ℝ)..s, r v) atTop atTop)
    {a : ℝ} (ha : 0 ≤ a) :
    ∫ v in (0 : ℝ)..rateInverse r a, r v = a := by
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ a ≤ ∫ v in (0 : ℝ)..s, r v}
  have hSne : S.Nonempty := nonempty_rateInverse hint a
  have hSbdd : BddBelow S := ⟨0, fun s hs => hs.1⟩
  have hclosed : IsClosed S := by
    have hcont : Continuous fun s : ℝ => ∫ v in (0 : ℝ)..s, r v := intervalIntegral.continuous_primitive (fun a b => hr.intervalIntegrable a b) 0
    have hS_eq : S = Set.Ici 0 ∩ {s : ℝ | a ≤ ∫ v in (0 : ℝ)..s, r v} := by
      ext s; simp [S]
    rw [hS_eq]
    exact isClosed_Ici.inter (isClosed_le continuous_const hcont)
  have hxmem : rateInverse r a ∈ S := by
    unfold rateInverse
    exact hclosed.csInf_mem hSne hSbdd
  have hxnonneg : 0 ≤ rateInverse r a := hxmem.1
  have hale : a ≤ ∫ v in (0 : ℝ)..rateInverse r a, r v := hxmem.2
  refine le_antisymm ?_ hale
  by_contra hnot
  have hga : a < ∫ v in (0 : ℝ)..rateInverse r a, r v := lt_of_not_ge hnot
  have hxpos : 0 < rateInverse r a := by
    by_contra hxle
    push Not at hxle
    have hx0 : rateInverse r a = 0 := le_antisymm hxle hxnonneg
    have : ∫ v in (0 : ℝ)..rateInverse r a, r v = 0 := by simp [hx0]
    linarith
  have hmem_a : a ∈ Set.Icc (∫ v in (0 : ℝ)..(0 : ℝ), r v) (∫ v in (0 : ℝ)..rateInverse r a, r v) := by
    refine ⟨?_, le_of_lt hga⟩
    simpa using ha
  have hsub := intermediate_value_Icc hxpos.le (intervalIntegral.continuous_primitive (fun a b => hr.intervalIntegrable a b) 0).continuousOn
    hmem_a
  obtain ⟨t, htIcc, htR⟩ := hsub
  have htS : t ∈ S := ⟨htIcc.1, le_of_eq htR.symm⟩
  have hxt : rateInverse r a ≤ t := by
    unfold rateInverse
    exact csInf_le hSbdd htS
  have hle' : ∫ v in (0 : ℝ)..rateInverse r a, r v ≤ a := by
    calc
      ∫ v in (0 : ℝ)..rateInverse r a, r v ≤ ∫ v in (0 : ℝ)..t, r v :=
        (strictMono_integral_primitive hr hpos).monotone hxt
      _ = a := htR
  linarith

private lemma rateInverse_le_iff (hr : Continuous r) (hpos : ∀ s, 0 < r s)
    (hint : Tendsto (fun s : ℝ => ∫ v in (0 : ℝ)..s, r v) atTop atTop)
    {s : ℝ} (hs : 0 ≤ s) (a : ℝ) :
    rateInverse r a ≤ s ↔ a ≤ ∫ v in (0 : ℝ)..s, r v := by
  constructor
  · intro hle
    by_cases ha : a ≤ 0
    · have hRnonneg : 0 ≤ ∫ v in (0 : ℝ)..s, r v := by
        have h := (strictMono_integral_primitive hr hpos).monotone hs
        simpa using h
      exact le_trans ha hRnonneg
    · push Not at ha
      have hspec := rateInverse_spec hr hpos hint ha.le
      rw [← hspec]
      exact (strictMono_integral_primitive hr hpos).monotone hle
  · intro h
    unfold rateInverse
    exact csInf_le ⟨0, fun t ht => ht.1⟩ ⟨hs, h⟩

private lemma rateInverse_lt_of_nonneg_lt (hr : Continuous r) (hpos : ∀ s, 0 < r s)
    (hint : Tendsto (fun s : ℝ => ∫ v in (0 : ℝ)..s, r v) atTop atTop)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    rateInverse r a < rateInverse r b := by
  have hle : rateInverse r a ≤ rateInverse r b := rateInverse_mono hint hab.le
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hspec_a := rateInverse_spec hr hpos hint ha
  have hspec_b := rateInverse_spec hr hpos hint (le_trans ha hab.le)
  have hEq : ∫ v in (0 : ℝ)..rateInverse r a, r v = ∫ v in (0 : ℝ)..rateInverse r b, r v := by
    rw [heq]
  rw [hspec_a, hspec_b] at hEq
  linarith

private lemma rateInverse_const_one (a : ℝ) :
    rateInverse (fun _ : ℝ => (1 : ℝ)) a = max a 0 := by
  unfold rateInverse
  have h : {s : ℝ | 0 ≤ s ∧ a ≤ ∫ v in (0 : ℝ)..s, (1 : ℝ)} = Set.Ici (max a 0) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, max_le_iff]
    simp [intervalIntegral.integral_const, and_comm]
  rw [h, csInf_Ici]

end RateInverse

section AncestralRate

private lemma continuous_ancestralRate (t : ℝ≥0) : Continuous (ancestralRate t) := by
  have hmin : Continuous fun s : ℝ => min s (t : ℝ) := continuous_id.min continuous_const
  have hden : Continuous fun s : ℝ => (1 + (t : ℝ)) - min s (t : ℝ) :=
    continuous_const.sub hmin
  have hinv : Continuous fun s : ℝ => ((1 + (t : ℝ)) - min s (t : ℝ))⁻¹ :=
    hden.inv₀ fun s => by
      have hminle : min s (t : ℝ) ≤ (t : ℝ) := min_le_right _ _
      linarith [t.coe_nonneg]
  change Continuous fun s : ℝ => (1 + (t : ℝ) - min s (t : ℝ))⁻¹
  exact hinv

private lemma pos_ancestralRate (t : ℝ≥0) (s : ℝ) : 0 < ancestralRate t s := by
  unfold ancestralRate
  have h : 0 < 1 + (t : ℝ) - min s (t : ℝ) := by
    have := min_le_right s (t : ℝ)
    linarith [t.coe_nonneg]
  exact inv_pos.mpr h

private lemma integral_ancestralRate_bounded (t : ℝ≥0) {s : ℝ} (hs0 : 0 ≤ s)
    (hst : s ≤ (t : ℝ)) :
    ∫ v in (0 : ℝ)..s, ancestralRate t v =
      Real.log (1 + (t : ℝ)) - Real.log (1 + (t : ℝ) - s) := by
  have hcongr : ∀ v ∈ Set.uIcc (0 : ℝ) s, ancestralRate t v = (1 + (t : ℝ) - v)⁻¹ := by
    intro v hv
    rw [Set.uIcc_of_le hs0] at hv
    unfold ancestralRate
    rw [min_eq_left (le_trans hv.2 hst)]
  rw [intervalIntegral.integral_congr hcongr]
  have hexp := Kallenberg.Internal.JumpProcess.exp_neg_integral_inv (s := (0 : ℝ≥0))
    (s' := NNReal.mk s hs0) (t := t) (by exact bot_le) (by exact_mod_cast hst)
  simp only [NNReal.coe_zero, NNReal.coe_mk, sub_zero] at hexp
  have hnum : 0 < 1 + (t : ℝ) - s := by
    linarith [t.coe_nonneg]
  have hden : 0 < 1 + (t : ℝ) := by
    linarith [t.coe_nonneg]
  have hlog := congrArg Real.log hexp
  rw [Real.log_exp, Real.log_div (ne_of_gt hnum) (ne_of_gt hden)] at hlog
  linarith

private lemma integral_ancestralRate (t : ℝ≥0) {s : ℝ} (hs : 0 ≤ s) :
    ∫ v in (0 : ℝ)..s, ancestralRate t v =
      Real.log (1 + (t : ℝ)) - Real.log (1 + (t : ℝ) - min s (t : ℝ)) +
        max (s - (t : ℝ)) 0 := by
  by_cases hst : s ≤ (t : ℝ)
  · rw [min_eq_left hst, max_eq_right (sub_nonpos.mpr hst), add_zero]
    exact integral_ancestralRate_bounded t hs hst
  · push Not at hst
    have hts : (t : ℝ) ≤ s := le_of_lt hst
    rw [min_eq_right hts, max_eq_left (sub_nonneg.mpr hts)]
    have h1 : IntervalIntegrable (ancestralRate t) volume (0 : ℝ) (t : ℝ) :=
      (continuous_ancestralRate t).intervalIntegrable _ _
    have h2 : IntervalIntegrable (ancestralRate t) volume (t : ℝ) s :=
      (continuous_ancestralRate t).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    have h0t : ∫ v in (0 : ℝ)..(t : ℝ), ancestralRate t v = Real.log (1 + (t : ℝ)) := by
      rw [integral_ancestralRate_bounded t t.coe_nonneg le_rfl]
      have h1' : (1 : ℝ) + (t : ℝ) - (t : ℝ) = 1 := by ring
      rw [h1', Real.log_one, sub_zero]
    have hts' : ∫ v in (t : ℝ)..s, ancestralRate t v = s - (t : ℝ) := by
      have hcongr : ∀ v ∈ Set.uIcc (t : ℝ) s, ancestralRate t v = (1 : ℝ) := by
        intro v hv
        rw [Set.uIcc_of_le hts] at hv
        unfold ancestralRate
        rw [min_eq_right hv.1]
        norm_num
      rw [intervalIntegral.integral_congr hcongr]
      simp [intervalIntegral.integral_const]
    rw [h0t, hts']
    have h1' : (1 : ℝ) + (t : ℝ) - (t : ℝ) = 1 := by ring
    rw [h1', Real.log_one, sub_zero]

private lemma measurable_integral_ancestralRate (s : ℝ) (hs : 0 ≤ s) :
    Measurable fun t : ℝ≥0 => ∫ v in (0 : ℝ)..s, ancestralRate t v := by
  have hformula : (fun t : ℝ≥0 => ∫ v in (0 : ℝ)..s, ancestralRate t v) =
      fun t : ℝ≥0 => Real.log (1 + (t : ℝ)) - Real.log (1 + (t : ℝ) - min s (t : ℝ)) +
        max (s - (t : ℝ)) 0 := by
    funext t
    exact integral_ancestralRate t hs
  rw [hformula]
  have hcoe : Measurable fun t : ℝ≥0 => (t : ℝ) := measurable_coe_nnreal_real
  have h1 : Measurable fun t : ℝ≥0 => 1 + (t : ℝ) := measurable_const.add hcoe
  have hmin : Measurable fun t : ℝ≥0 => min s (t : ℝ) := measurable_const.min hcoe
  have h2 : Measurable fun t : ℝ≥0 => 1 + (t : ℝ) - min s (t : ℝ) := h1.sub hmin
  have hlog1 : Measurable fun t : ℝ≥0 => Real.log (1 + (t : ℝ)) :=
    Real.measurable_log.comp h1
  have hlog2 : Measurable fun t : ℝ≥0 => Real.log (1 + (t : ℝ) - min s (t : ℝ)) :=
    Real.measurable_log.comp h2
  have hmax : Measurable fun t : ℝ≥0 => max (s - (t : ℝ)) 0 :=
    (measurable_const.sub hcoe).max measurable_const
  exact (hlog1.sub hlog2).add hmax

private lemma tendsto_integral_ancestralRate (t : ℝ≥0) :
    Tendsto (fun s : ℝ => ∫ v in (0 : ℝ)..s, ancestralRate t v) atTop atTop := by
  have hformula : ∀ s : ℝ, (t : ℝ) ≤ s →
      ∫ v in (0 : ℝ)..s, ancestralRate t v = Real.log (1 + (t : ℝ)) + (s - (t : ℝ)) := by
    intro s hs
    have hs0 : 0 ≤ s := le_trans t.coe_nonneg hs
    rw [integral_ancestralRate t hs0, min_eq_right hs, max_eq_left (sub_nonneg.mpr hs)]
    have h1 : (1 : ℝ) + (t : ℝ) - (t : ℝ) = 1 := by ring
    rw [h1, Real.log_one, sub_zero]
  have hEq : (fun s : ℝ => ∫ v in (0 : ℝ)..s, ancestralRate t v) =ᶠ[atTop]
      (fun s : ℝ => Real.log (1 + (t : ℝ)) + (s - (t : ℝ))) :=
    (eventually_ge_atTop (t : ℝ)).mono fun s hs => hformula s hs
  have hsub : Tendsto (fun s : ℝ => s - (t : ℝ)) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(t : ℝ)) tendsto_id
  have h2 : Tendsto (fun s : ℝ => Real.log (1 + (t : ℝ)) + (s - (t : ℝ))) atTop atTop := by
    simpa [add_comm] using tendsto_atTop_add_const_right atTop (Real.log (1 + (t : ℝ))) hsub
  exact Tendsto.congr' hEq.symm h2

private lemma ancestralRate_shift (t : ℝ≥0) {s : ℝ} (hst : s ≤ (t : ℝ)) (v : ℝ) :
    ancestralRate t (v + s) = ancestralRate ((t : ℝ) - s).toNNReal v := by
  have hτ : (((t : ℝ) - s).toNNReal : ℝ) = (t : ℝ) - s :=
    Real.coe_toNNReal _ (by linarith [t.coe_nonneg])
  unfold ancestralRate
  rw [hτ]
  by_cases h : v + s ≤ (t : ℝ)
  · have hv : v ≤ (t : ℝ) - s := by linarith
    rw [min_eq_left h, min_eq_left hv]
    congr 1
    ring
  · push Not at h
    have hv : (t : ℝ) - s ≤ v := by linarith
    rw [min_eq_right (le_of_lt h), min_eq_right hv]
    ring_nf

private lemma integral_ancestralRate_shift (t : ℝ≥0) {s v : ℝ} (hst : s ≤ (t : ℝ)) :
    (∫ x in (0 : ℝ)..(s + v), ancestralRate t x) - (∫ x in (0 : ℝ)..s, ancestralRate t x) =
      (∫ x in (0 : ℝ)..v, ancestralRate ((t : ℝ) - s).toNNReal x) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (ancestralRate t) volume a b :=
    fun a b => (continuous_ancestralRate t).intervalIntegrable a b
  rw [intervalIntegral.integral_interval_sub_left (hint 0 (s + v)) (hint 0 s)]
  have hcomp : ∫ x in s..(s + v), ancestralRate t x =
      ∫ x in (0 : ℝ)..v, ancestralRate t (x + s) := by
    have h := intervalIntegral.integral_comp_add_right (f := ancestralRate t) (a := (0 : ℝ)) (b := v) (d := s)
    simp [add_comm]
  rw [hcomp]
  exact intervalIntegral.integral_congr fun x _ => ancestralRate_shift t hst x

private lemma rateInverse_ancestralRate_shift (t : ℝ≥0) {s : ℝ} (hs0 : 0 ≤ s)
    (hst : s ≤ (t : ℝ)) {a : ℝ} (ha : 0 ≤ a) :
    rateInverse (ancestralRate t) ((∫ x in (0 : ℝ)..s, ancestralRate t x) + a) =
      s + rateInverse (ancestralRate ((t : ℝ) - s).toNNReal) a := by
  let τ : ℝ≥0 := ((t : ℝ) - s).toNNReal
  let Rs : ℝ := ∫ x in (0 : ℝ)..s, ancestralRate t x
  let a' : ℝ := Rs + a
  have hRs_nonneg : 0 ≤ Rs := by
    have h := (strictMono_integral_primitive (continuous_ancestralRate t) (pos_ancestralRate t)).monotone hs0
    simpa [Rs] using h
  have ha' : 0 ≤ a' := add_nonneg hRs_nonneg ha
  let v : ℝ := rateInverse (ancestralRate τ) a
  have hv_nonneg : 0 ≤ v := rateInverse_nonneg _ _
  have hRv : ∫ x in (0 : ℝ)..v, ancestralRate τ x = a :=
    rateInverse_spec (continuous_ancestralRate τ) (pos_ancestralRate τ)
      (tendsto_integral_ancestralRate τ) ha
  have hRsv := integral_ancestralRate_shift (t := t) (s := s) (v := v) hst
  have hR_sv : ∫ x in (0 : ℝ)..(s + v), ancestralRate t x = a' := by
    dsimp [a', Rs, τ] at hRv ⊢
    linarith [hRsv, hRv]
  have hx_spec : ∫ x in (0 : ℝ)..rateInverse (ancestralRate t) a', ancestralRate t x = a' :=
    rateInverse_spec (continuous_ancestralRate t) (pos_ancestralRate t)
      (tendsto_integral_ancestralRate t) ha'
  have heq : rateInverse (ancestralRate t) a' = s + v :=
    (strictMono_integral_primitive (continuous_ancestralRate t) (pos_ancestralRate t)).injective (by
      rw [hx_spec, hR_sv])
  simpa [τ, a', Rs, v] using heq

private lemma measurable_rateInverse_ancestralRate (t : ℝ≥0) :
    Measurable (rateInverse (ancestralRate t)) := by
  apply measurable_of_Iic
  intro s
  change MeasurableSet {a : ℝ | rateInverse (ancestralRate t) a ≤ s}
  by_cases hs : s < 0
  · have h : {a : ℝ | rateInverse (ancestralRate t) a ≤ s} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le hs (rateInverse_nonneg _ a)
    rw [h]
    exact MeasurableSet.empty
  · push Not at hs
    have h : {a : ℝ | rateInverse (ancestralRate t) a ≤ s} =
        Set.Iic (∫ v in (0 : ℝ)..s, ancestralRate t v) := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_Iic]
      exact rateInverse_le_iff (continuous_ancestralRate t) (pos_ancestralRate t)
        (tendsto_integral_ancestralRate t) hs a
    rw [h]
    exact measurableSet_Iic

private lemma rho_Iic_of_nonneg (t : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) :
    ((expMeasure 1).map (rateInverse (ancestralRate t))) (Set.Iic x) =
      ENNReal.ofReal (1 - Real.exp (- ∫ v in (0 : ℝ)..x, ancestralRate t v)) := by
  have hmeas := measurable_rateInverse_ancestralRate t
  rw [Measure.map_apply hmeas measurableSet_Iic]
  have hset : rateInverse (ancestralRate t) ⁻¹' Set.Iic x =
      Set.Iic (∫ v in (0 : ℝ)..x, ancestralRate t v) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_Iic]
    exact rateInverse_le_iff (continuous_ancestralRate t) (pos_ancestralRate t)
      (tendsto_integral_ancestralRate t) hx a
  rw [hset]
  have hRx : 0 ≤ ∫ v in (0 : ℝ)..x, ancestralRate t v := by
    have h := (strictMono_integral_primitive (continuous_ancestralRate t) (pos_ancestralRate t)).monotone hx
    simpa using h
  rw [← ProbabilityTheory.ofReal_cdf (expMeasure 1) (∫ v in (0 : ℝ)..x, ancestralRate t v),
    ProbabilityTheory.cdf_expMeasure_eq (by norm_num : (0 : ℝ) < 1)]
  simp [hRx]

private lemma one_sub_exp_neg_integral_ancestralRate {t : ℝ≥0} {x : ℝ} (hx : 0 ≤ x)
    (hxt : x ≤ (t : ℝ)) :
    1 - Real.exp (- ∫ v in (0 : ℝ)..x, ancestralRate t v) = x / (1 + (t : ℝ)) := by
  have hpos1 : 0 < 1 + (t : ℝ) := by linarith [t.coe_nonneg]
  have hpos2 : 0 < 1 + (t : ℝ) - x := by linarith [t.coe_nonneg]
  rw [integral_ancestralRate_bounded t hx hxt]
  have hexp : Real.exp (-(Real.log (1 + (t : ℝ)) - Real.log (1 + (t : ℝ) - x))) =
      (1 + (t : ℝ) - x) / (1 + (t : ℝ)) := by
    rw [neg_sub, Real.exp_sub, Real.exp_log hpos2, Real.exp_log hpos1]
  rw [hexp]
  field_simp [hpos1.ne']
  ring

private lemma rho_Iic_of_nonneg_of_le (t : ℝ≥0) {x : ℝ} (hx : 0 ≤ x) (hxt : x ≤ (t : ℝ)) :
    ((expMeasure 1).map (rateInverse (ancestralRate t))) (Set.Iic x) =
      ENNReal.ofReal (x / (1 + (t : ℝ))) := by
  rw [rho_Iic_of_nonneg t hx, one_sub_exp_neg_integral_ancestralRate hx hxt]

private lemma rho_Iic_zero (t : ℝ≥0) :
    ((expMeasure 1).map (rateInverse (ancestralRate t))) (Set.Iic 0) = 0 := by
  have h := rho_Iic_of_nonneg_of_le (t := t) (x := 0) le_rfl (by linarith [t.coe_nonneg])
  simpa using h

end AncestralRate

section BirthTime

private lemma birthTime_timeChangedLife_eq_rateInverse {r : ℝ → ℝ} {e : List Bool → ℝ}
    (u : List Bool) :
    birthTime (timeChangedLife r e) u = rateInverse r (birthTime e u) := by
  induction u using List.reverseRecOn with
  | nil =>
      simp [birthTime, rateInverse_eq_zero_of_nonpos r le_rfl]
  | append_singleton v j ih =>
      have hl := Kallenberg.Internal.JumpProcess.birthTime_append (timeChangedLife r e) v [j]
      have he := Kallenberg.Internal.JumpProcess.birthTime_append e v [j]
      simp only [List.length_singleton, Finset.sum_range_one, List.take_zero, List.append_nil] at hl he
      rw [hl, he, ih]
      simp [timeChangedLife]

end BirthTime

namespace ClockChange

/-- The map `(t, e) ↦ timeChangedLife (ancestralRate t) e u` is jointly measurable. -/
theorem joint (u : List Bool) :
    Measurable (fun z : ℝ≥0 × (List Bool → ℝ) => timeChangedLife (ancestralRate z.1) z.2 u) := by
  have hrate : Measurable fun p : ℝ≥0 × ℝ => rateInverse (ancestralRate p.1) p.2 := by
    apply measurable_of_Iic
    intro s
    change MeasurableSet {p : ℝ≥0 × ℝ | rateInverse (ancestralRate p.1) p.2 ≤ s}
    by_cases hs : s < 0
    · have h : {p : ℝ≥0 × ℝ | rateInverse (ancestralRate p.1) p.2 ≤ s} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact lt_of_lt_of_le hs (rateInverse_nonneg _ p.2)
      rw [h]
      exact MeasurableSet.empty
    · push Not at hs
      have hF : Measurable fun t : ℝ≥0 => ∫ v in (0 : ℝ)..s, ancestralRate t v :=
        measurable_integral_ancestralRate s hs
      have h : {p : ℝ≥0 × ℝ | rateInverse (ancestralRate p.1) p.2 ≤ s} =
          {p : ℝ≥0 × ℝ | p.2 ≤ ∫ v in (0 : ℝ)..s, ancestralRate p.1 v} := by
        ext p
        simp only [Set.mem_ofPred_eq]
        exact rateInverse_le_iff (continuous_ancestralRate p.1) (pos_ancestralRate p.1)
          (tendsto_integral_ancestralRate p.1) hs p.2
      rw [h]
      exact measurableSet_le measurable_snd (hF.comp measurable_fst)
  have hB : Measurable fun z : ℝ≥0 × (List Bool → ℝ) => birthTime z.2 u := by
    unfold birthTime
    exact Finset.measurable_sum _ fun k _ => (measurable_pi_apply (u.take k)).comp measurable_snd
  have hE : Measurable fun z : ℝ≥0 × (List Bool → ℝ) => z.2 u :=
    (measurable_pi_apply u).comp measurable_snd
  have h1 : Measurable fun z : ℝ≥0 × (List Bool → ℝ) =>
      rateInverse (ancestralRate z.1) (birthTime z.2 u + z.2 u) :=
    hrate.comp (measurable_fst.prodMk (hB.add hE))
  have h2 : Measurable fun z : ℝ≥0 × (List Bool → ℝ) =>
      rateInverse (ancestralRate z.1) (birthTime z.2 u) :=
    hrate.comp (measurable_fst.prodMk hB)
  unfold timeChangedLife
  exact h1.sub h2

/-- Restarting the clock change at the first birth time. -/
theorem restart (t : ℝ≥0) {e : List Bool → ℝ} (he : ∀ u, 0 < e u) {s : ℝ}
    (hs : s = rateInverse (ancestralRate t) (e [])) (ht : s ≤ t) (j : Bool) (u : List Bool) :
    timeChangedLife (ancestralRate t) e (j :: u) =
      timeChangedLife (ancestralRate ((t : ℝ) - s).toNNReal) (fun v => e (j :: v)) u := by
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact rateInverse_nonneg _ _
  have hRs : ∫ x in (0 : ℝ)..s, ancestralRate t x = e [] := by
    rw [hs]
    exact rateInverse_spec (continuous_ancestralRate t) (pos_ancestralRate t)
      (tendsto_integral_ancestralRate t) (le_of_lt (he []))
  let e' : List Bool → ℝ := fun v => e (j :: v)
  have hb0 : 0 ≤ birthTime e' u := Kallenberg.Internal.JumpProcess.TreeMarkov.birthTime_nonneg (fun v => he (j :: v)) u
  have hbu : 0 ≤ birthTime e' u + e' u := add_nonneg hb0 (le_of_lt (he (j :: u)))
  have h1 := rateInverse_ancestralRate_shift (t := t) hs0 (by simpa using ht) hbu
  have h2 := rateInverse_ancestralRate_shift (t := t) hs0 (by simpa using ht) hb0
  have hbc : birthTime e (j :: u) = e [] + birthTime e' u :=
    Kallenberg.Internal.JumpProcess.birthTime_cons e j u
  unfold timeChangedLife
  rw [hbc]
  change rateInverse (ancestralRate t) (e [] + birthTime e' u + e' u) -
      rateInverse (ancestralRate t) (e [] + birthTime e' u) =
    rateInverse (ancestralRate ((t : ℝ) - s).toNNReal) (birthTime e' u + e' u) -
      rateInverse (ancestralRate ((t : ℝ) - s).toNNReal) (birthTime e' u)
  rw [← hRs, add_assoc, h1, h2]
  ring

/-- The law of the first jump time: on `[0, t]` it is uniform with density `(1 + t)⁻¹`, and the tail
above `t` has mass `(1 + t)⁻¹`. -/
theorem death (t : ℝ≥0) :
    let ρ := (expMeasure 1).map (rateInverse (ancestralRate t))
    ρ.restrict (Set.Ioc 0 (t:ℝ)) = ENNReal.ofReal (1+(t:ℝ))⁻¹ • volume.restrict (Set.Ioc 0 (t:ℝ)) ∧
      ρ (Set.Ioi (t:ℝ)) = ENNReal.ofReal (1+(t:ℝ))⁻¹ := by
  dsimp only
  let ρ : Measure ℝ := (expMeasure 1).map (rateInverse (ancestralRate t))
  change ρ.restrict (Set.Ioc 0 (t : ℝ)) = ENNReal.ofReal (1 + (t : ℝ))⁻¹ • volume.restrict (Set.Ioc 0 (t : ℝ)) ∧
    ρ (Set.Ioi (t : ℝ)) = ENNReal.ofReal (1 + (t : ℝ))⁻¹
  have hrestrict : ρ.restrict (Set.Ioc (0 : ℝ) (t : ℝ)) =
      ENNReal.ofReal (1 + (t : ℝ))⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ)) := by
    refine Measure.ext_of_Iic _ _ ?_
    intro x
    by_cases hx : x ≤ 0
    · have hinter : Set.Iic x ∩ Set.Ioc (0 : ℝ) (t : ℝ) = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false, not_and]
        intro hyx hy0 _
        linarith
      rw [Measure.restrict_apply measurableSet_Iic, hinter, measure_empty]
      rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Iic, hinter, measure_empty, smul_zero]
    · push Not at hx
      let m : ℝ := min x (t : ℝ)
      have hm0 : 0 ≤ m := le_min hx.le t.coe_nonneg
      have hmt : m ≤ (t : ℝ) := min_le_right _ _
      have hinter : Set.Iic x ∩ Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 m := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
        constructor
        · rintro ⟨hyx, hy0, hyt⟩
          exact ⟨hy0, le_min hyx hyt⟩
        · rintro ⟨hy0, hym⟩
          exact ⟨le_trans hym (min_le_left _ _), hy0, le_trans hym (min_le_right _ _)⟩
      have hL : (ρ.restrict (Set.Ioc (0 : ℝ) (t : ℝ))) (Set.Iic x) =
          ENNReal.ofReal (m / (1 + (t : ℝ))) := by
        rw [Measure.restrict_apply measurableSet_Iic, hinter]
        have hIoc : Set.Ioc (0 : ℝ) m = Set.Iic m \ Set.Iic (0 : ℝ) := by
          ext y
          simp [Set.Ioc, Set.Iic, and_comm]
        rw [hIoc]
        rw [measure_sdiff (Set.Iic_subset_Iic.mpr hm0) measurableSet_Iic.nullMeasurableSet (measure_ne_top ρ _)]
        rw [rho_Iic_of_nonneg_of_le (t := t) hm0 hmt, rho_Iic_zero t, tsub_zero]
      have hR : (ENNReal.ofReal (1 + (t : ℝ))⁻¹ • volume.restrict (Set.Ioc (0 : ℝ) (t : ℝ))) (Set.Iic x) =
          ENNReal.ofReal (m / (1 + (t : ℝ))) := by
        rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Iic, hinter, Real.volume_Ioc]
        rw [sub_zero, smul_eq_mul]
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (by linarith [t.coe_nonneg]))]
        congr 1
        ring
      rw [hL, hR]
  refine ⟨hrestrict, ?_⟩
  have hIoi : ρ (Set.Ioi (t : ℝ)) = 1 - ρ (Set.Iic (t : ℝ)) := by
    have hcompl : Set.Ioi (t : ℝ) = (Set.Iic (t : ℝ))ᶜ := by
      ext y; simp [Set.Ioi, Set.Iic]
    rw [hcompl]
    exact prob_compl_eq_one_sub measurableSet_Iic
  rw [hIoi, rho_Iic_of_nonneg_of_le (t := t) t.coe_nonneg le_rfl]
  have ha : 0 ≤ (t : ℝ) / (1 + (t : ℝ)) :=
    div_nonneg t.coe_nonneg (by linarith [t.coe_nonneg])
  rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_sub 1 ha]
  congr 1
  field_simp [show (1 : ℝ) + (t : ℝ) ≠ 0 by linarith [t.coe_nonneg]]
  ring

end ClockChange

/-- Check of `timeChangedLife`: let `r` be a continuous, positive rate function with an infinite
integral on `[0, ∞)`, and let the clocks `e` be positive. The birth times `b` in the tree with life
lengths `timeChangedLife r e` are nonnegative, and `∫_0^b r` is the birth time in the tree with life
lengths `e`. The life lengths are positive, and for `r = 1` they are the clocks. -/
theorem birthTime_timeChangedLife {r : ℝ → ℝ} (hr : Continuous r) (hpos : ∀ s, 0 < r s)
    (hint : Tendsto (fun s ↦ ∫ v in (0 : ℝ)..s, r v) atTop atTop)
    {e : List Bool → ℝ} (he : ∀ u, 0 < e u) (u : List Bool) :
    0 ≤ birthTime (timeChangedLife r e) u ∧ ∫ v in (0 : ℝ)..birthTime (timeChangedLife r e) u, r v = birthTime e u ∧
      0 < timeChangedLife r e u ∧ timeChangedLife (fun _ ↦ 1) e u = e u := by
  have hbt : birthTime (timeChangedLife r e) u = rateInverse r (birthTime e u) :=
    birthTime_timeChangedLife_eq_rateInverse u
  have hbe0 : 0 ≤ birthTime e u :=
    Kallenberg.Internal.JumpProcess.TreeMarkov.birthTime_nonneg he u
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hbt]
    exact rateInverse_nonneg r _
  · rw [hbt]
    exact rateInverse_spec hr hpos hint hbe0
  · unfold timeChangedLife
    exact sub_pos.mpr (rateInverse_lt_of_nonneg_lt hr hpos hint hbe0 (by linarith [he u]))
  · unfold timeChangedLife
    rw [rateInverse_const_one, rateInverse_const_one]
    have hmax1 : max (birthTime e u + e u) 0 = birthTime e u + e u :=
      max_eq_left (by linarith [hbe0, he u])
    have hmax0 : max (birthTime e u) 0 = birthTime e u := max_eq_left hbe0
    rw [hmax1, hmax0]
    ring

/-- For `t ≥ 0`, `ancestralRate t` is continuous and strictly positive on `ℝ`, and its integral from
`0` to `s` tends to infinity as `s → ∞`. These are the conditions of `birthTime_timeChangedLife`.
For every real `s ≤ t`, it equals `(1 + t - s)⁻¹`, the ancestral rate on `[0, t]` in
[kallenberg2021]. -/
theorem ancestralRate_spec (t : ℝ≥0) :
    Continuous (ancestralRate t) ∧ (∀ s, 0 < ancestralRate t s) ∧ Tendsto (fun s ↦ ∫ v in (0 : ℝ)..s, ancestralRate t v) atTop atTop ∧
      ∀ s : ℝ, s ≤ t → ancestralRate t s = (1 + (t : ℝ) - s)⁻¹ := by
  refine ⟨continuous_ancestralRate t, pos_ancestralRate t, tendsto_integral_ancestralRate t, ?_⟩
  intro s hs
  unfold ancestralRate
  rw [min_eq_left hs]

end Kallenberg.Internal.ParticleSystems
