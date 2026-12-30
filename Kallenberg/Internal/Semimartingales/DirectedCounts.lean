/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics

import Kallenberg.Compensator.PredictableCriteria
-- `import all` for the private `node_measurable_stoppedProcess_of_rightContinuous`, `node_stronglyAdapted_stoppedProcess_of_rightContinuous`
import all Kallenberg.Internal.Compensator.DualPredictable
import Kallenberg.Internal.StochasticIntegrators.IntegratorIncreasingProcesses
import Kallenberg.Internal.PointProcesses.IndependentMarkedIncrements
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Order.Cadlag

/-! # Auxiliary results: Stopped counts under a conditional random measure law

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialConstruction`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.Semimartingales.DirectedCounts

/-! ### Joint measurability of stopped cumulative counts -/

/-- For an `a`-measurable random time `r ≤ t`, there is a function measurable for `a` and the
Giry σ-field on measures that agrees with `μ ↦ μ ((s, r ω] × B)` on boundedly finite measures. -/
private lemma measurable_measure_Ioc_of_measurable
    {Ω : Type u} {S : Type v} [MeasurableSpace S] [Bornology S]
    {a : MeasurableSpace Ω} {r : Ω → ℝ≥0} (hr : Measurable[a] r) {t : ℝ≥0} (hrt : ∀ ω, r ω ≤ t)
    {B : Set S} (hb : MeasurableSet B) (hbd : Bornology.IsBounded B) (s : ℝ≥0) :
    ∃ G : Ω × Measure (ℝ≥0 × S) → ℝ≥0∞,
      Measurable[MeasurableSpace.prod a (inferInstance : MeasurableSpace (Measure (ℝ≥0 × S)))] G ∧
      ∀ (ω : Ω) (μ : Measure (ℝ≥0 × S)), μ.IsBoundedlyFinite →
        G (ω, μ) = μ (Set.Ioc s (r ω) ×ˢ B) := by
  classical
  obtain ⟨q0, hq0t, hq0t1⟩ := exists_rat_btwn (show (t : ℝ) < (t : ℝ) + 1 by linarith)
  let qnn : ℚ → ℝ≥0 := fun q => Real.toNNReal (q : ℝ)
  have hq0nn_gt_t : t < qnn q0 := by
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.coe_nonneg
    have hq0pos : (0 : ℝ) ≤ (q0 : ℝ) := le_of_lt (lt_of_le_of_lt ht0 hq0t)
    change (t : ℝ) < (Real.toNNReal (q0 : ℝ) : ℝ)
    rw [Real.coe_toNNReal (q0 : ℝ) hq0pos]
    exact hq0t
  let G : Ω × Measure (ℝ≥0 × S) → ℝ≥0∞ := fun p =>
    ⨅ q : ℚ, if r p.1 < qnn q ∧ qnn q ≤ qnn q0 then p.2 (Set.Ioc s (qnn q) ×ˢ B) else ⊤
  refine ⟨G, ?_, ?_⟩
  · refine Measurable.iInf fun q => ?_
    have hp1 : Measurable[MeasurableSpace.prod a (inferInstance : MeasurableSpace (Measure (ℝ≥0 × S)))]
        (fun p : Ω × Measure (ℝ≥0 × S) => r p.1) :=
      hr.comp measurable_fst
    have hcond : MeasurableSet[MeasurableSpace.prod a (inferInstance : MeasurableSpace (Measure (ℝ≥0 × S)))]
        {p : Ω × Measure (ℝ≥0 × S) | r p.1 < qnn q ∧ qnn q ≤ qnn q0} :=
      (measurableSet_lt hp1 measurable_const).inter (MeasurableSet.const _)
    have hmeasure : Measurable[MeasurableSpace.prod a (inferInstance : MeasurableSpace (Measure (ℝ≥0 × S)))]
        (fun p : Ω × Measure (ℝ≥0 × S) => p.2 (Set.Ioc s (qnn q) ×ˢ B)) :=
      (Measure.measurable_coe (measurableSet_Ioc.prod hb)).comp measurable_snd
    exact Measurable.ite hcond hmeasure measurable_const
  · intro ω μ hμ
    let ι := {q : ℚ // r ω < qnn q ∧ qnn q ≤ qnn q0}
    have hq0mem : r ω < qnn q0 ∧ qnn q0 ≤ qnn q0 :=
      ⟨lt_of_le_of_lt (hrt ω) hq0nn_gt_t, le_rfl⟩
    have hdir : Directed (· ⊇ ·) (fun q : ι => Set.Ioc s (qnn q.1) ×ˢ B) := by
      intro q1 q2
      rcases le_total q1.1 q2.1 with hle | hle
      · refine ⟨q1, subset_rfl, ?_⟩
        have hle' : (q1.1 : ℝ) ≤ (q2.1 : ℝ) := by exact_mod_cast hle
        exact Set.prod_mono (Set.Ioc_subset_Ioc_right (Real.toNNReal_mono hle')) subset_rfl
      · refine ⟨q2, ?_, subset_rfl⟩
        have hle' : (q2.1 : ℝ) ≤ (q1.1 : ℝ) := by exact_mod_cast hle
        exact Set.prod_mono (Set.Ioc_subset_Ioc_right (Real.toNNReal_mono hle')) subset_rfl
    have hfin : ∃ q : ι, μ (Set.Ioc s (qnn q.1) ×ˢ B) ≠ ∞ := by
      refine ⟨⟨q0, hq0mem⟩, ?_⟩
      have hbdd1 : Bornology.IsBounded (Set.Ioc s (qnn q0)) :=
        (Metric.isBounded_Icc 0 (qnn q0)).subset (fun x hx => ⟨bot_le, hx.2⟩)
      have hbdd : Bornology.IsBounded (Set.Ioc s (qnn q0) ×ˢ B) := hbdd1.prod hbd
      exact (hμ.measure_lt_top_of_isBounded hbdd).ne
    have hinter : (⋂ q : ι, Set.Ioc s (qnn q.1) ×ˢ B) = Set.Ioc s (r ω) ×ˢ B := by
      ext p
      constructor
      · intro hp
        have hp' : ∀ q : ι, p ∈ Set.Ioc s (qnn q.1) ×ˢ B := Set.mem_iInter.mp hp
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact (hp' ⟨q0, hq0mem⟩).1.1
        · by_contra hgt
          have hlt : r ω < p.1 := lt_of_not_ge hgt
          obtain ⟨q, hrq, hqp⟩ := exists_rat_btwn
            (show (r ω : ℝ) < (p.1 : ℝ) from by exact_mod_cast hlt)
          have hqpos : (0 : ℝ) ≤ (q : ℝ) :=
            le_of_lt (lt_of_le_of_lt (by exact_mod_cast (r ω).coe_nonneg) hrq)
          have hqnn_eq : (qnn q : ℝ) = (q : ℝ) := Real.coe_toNNReal _ hqpos
          have hp_le : p.1 ≤ qnn q0 := (hp' ⟨q0, hq0mem⟩).1.2
          have hqp' : (q : ℝ) < (qnn q0 : ℝ) := by
            have hp_eq : (p.1 : ℝ) ≤ (qnn q0 : ℝ) := by exact_mod_cast hp_le
            exact lt_of_lt_of_le hqp hp_eq
          have hq0pos : (0 : ℝ) ≤ (q0 : ℝ) := le_of_lt (lt_of_le_of_lt t.coe_nonneg hq0t)
          have hq0nn_eq : (qnn q0 : ℝ) = (q0 : ℝ) := Real.coe_toNNReal _ hq0pos
          have hqp'' : (q : ℝ) ≤ (q0 : ℝ) := le_of_lt (by rwa [hq0nn_eq] at hqp')
          have hq_le : qnn q ≤ qnn q0 := Real.toNNReal_mono hqp''
          have hrq_nn : r ω < qnn q := by
            rw [← NNReal.coe_lt_coe, hqnn_eq]
            exact hrq
          have hqmem : r ω < qnn q ∧ qnn q ≤ qnn q0 := ⟨hrq_nn, hq_le⟩
          have hmem := hp' ⟨q, hqmem⟩
          have hmem' : ((qnn q : ℝ) < (p.1 : ℝ)) := by
            rw [hqnn_eq]; exact hqp
          have hmem_ge : (p.1 : ℝ) ≤ (qnn q : ℝ) := by exact_mod_cast hmem.1.2
          exact (not_lt_of_ge hmem_ge) hmem'
        · exact (hp' ⟨q0, hq0mem⟩).2
      · intro hp
        exact Set.mem_iInter.mpr fun q =>
          ⟨⟨hp.1.1, le_trans hp.1.2 (le_of_lt q.2.1)⟩, hp.2⟩
    have hmeasure_iInter := hdir.measure_iInter (μ := μ)
      (fun q => ((measurableSet_Ioc.prod hb)).nullMeasurableSet) hfin
    rw [hinter] at hmeasure_iInter
    rw [hmeasure_iInter]
    apply le_antisymm
    · refine le_iInf fun q : ι => ?_
      have h1 : (⨅ q' : ℚ, (if r ω < qnn q' ∧ qnn q' ≤ qnn q0 then μ (Set.Ioc s (qnn q') ×ˢ B) else ⊤))
          ≤ (if r ω < qnn q.1 ∧ qnn q.1 ≤ qnn q0 then μ (Set.Ioc s (qnn q.1) ×ˢ B) else ⊤) :=
        iInf_le _ q.1
      simpa only [ite_eq_left q.2] using h1
    · refine le_iInf fun q : ℚ => ?_
      change (⨅ q' : ι, μ (Set.Ioc s (qnn q'.1) ×ˢ B))
        ≤ (if r ω < qnn q ∧ qnn q ≤ qnn q0 then μ (Set.Ioc s (qnn q) ×ˢ B) else ⊤)
      by_cases hq : r ω < qnn q ∧ qnn q ≤ qnn q0
      · rw [ite_eq_left hq]
        exact iInf_le (fun q' : ι => μ (Set.Ioc s (qnn q'.1) ×ˢ B)) ⟨q, hq⟩
      · rw [ite_eq_right hq]
        exact le_top

/-! ### Adaptedness of stopped right-continuous processes -/

/-! ### Factorisation of increments under a random measure with independent marked masses -/

open Classical in
private lemma inner_indep_factor
    {S : Type v} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {κ : Measure (Measure (ℝ≥0 × S))} [IsProbabilityMeasure κ]
    (hκrm : IsRandomMeasure id κ) (hκind : HasIndepMarkedMasses id κ)
    {ηω : Measure (ℝ≥0 × S)} (hκbind : κ.bind id = ηω)
    {s r : ℝ≥0} {B : Set S} (hb : MeasurableSet B)
    {C : Set (Measure (ℝ≥0 × S))} (hC : MeasurableSet C) :
    ∫⁻ μ, (if μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C then (1 : ℝ≥0∞) else 0) *
        μ (Set.Ioc s r ×ˢ B) ∂κ
      = κ {μ | μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C} * (ηω (Set.Ioc s r ×ˢ B)) := by
  classical
  let Bt : Fin 2 → Set ℝ≥0 := ![Set.Iic s, Set.Ioc s r]
  have hBt_meas : ∀ i, MeasurableSet (Bt i) := by
    intro i; fin_cases i <;> simp [Bt, measurableSet_Iic, measurableSet_Ioc]
  have hBt_disj : Pairwise (Function.onFun Disjoint Bt) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Bt, Set.disjoint_left]
  have h_indep_restr : iIndepFun (fun i μ => μ.restrict (Bt i ×ˢ Set.univ)) κ :=
    Kallenberg.Internal.PointProcesses.iIndepFun_restrict_of_hasIndepMarkedMasses (S := ℝ≥0) (T := S)
      (ξ := id) hκrm hκind hBt_meas hBt_disj
  have h_pair : IndepFun (fun μ : Measure (ℝ≥0 × S) => μ.restrict (Set.Iic s ×ˢ Set.univ))
      (fun μ : Measure (ℝ≥0 × S) => μ.restrict (Set.Ioc s r ×ˢ Set.univ)) κ := by
    have h01 := h_indep_restr.indepFun (by decide : (0 : Fin 2) ≠ 1)
    simpa [Bt] using h01
  let φ : Measure (ℝ≥0 × S) → ℝ≥0∞ := fun ν => if ν ∈ C then 1 else 0
  let ψ : Measure (ℝ≥0 × S) → ℝ≥0∞ := fun ν => ν (Set.Ioc s r ×ˢ B)
  have hφ : Measurable φ := by
    have : φ = C.indicator (fun _ : Measure (ℝ≥0 × S) => (1 : ℝ≥0∞)) := by
      funext ν; simp [φ, Set.indicator]
    rw [this]
    exact Measurable.indicator measurable_const hC
  have hψ : Measurable ψ := Measure.measurable_coe (measurableSet_Ioc.prod hb)
  have hψ_point : ∀ μ : Measure (ℝ≥0 × S),
      ψ (μ.restrict (Set.Ioc s r ×ˢ Set.univ)) = μ (Set.Ioc s r ×ˢ B) := by
    intro μ
    simp only [ψ]
    rw [Measure.restrict_apply (measurableSet_Ioc.prod hb)]
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_Ioc]
    tauto
  have h_indep_fun : (fun μ : Measure (ℝ≥0 × S) =>
        (if μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C then (1 : ℝ≥0∞) else 0)) ⟂ᵢ[κ]
      (fun μ : Measure (ℝ≥0 × S) => μ (Set.Ioc s r ×ˢ B)) := by
    have h := h_pair.comp hφ hψ
    refine h.congr (Filter.Eventually.of_forall fun _ => rfl)
      (Filter.Eventually.of_forall fun μ => ?_)
    exact hψ_point μ
  have hf_meas : Measurable fun μ : Measure (ℝ≥0 × S) =>
      (if μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C then (1 : ℝ≥0∞) else 0) := by
    have : (fun μ : Measure (ℝ≥0 × S) =>
        (if μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C then (1 : ℝ≥0∞) else 0))
        = C.indicator (fun _ => (1 : ℝ≥0∞)) ∘ (fun μ : Measure (ℝ≥0 × S) =>
            μ.restrict (Set.Iic s ×ˢ Set.univ)) := by
      funext μ; simp [Set.indicator]
    rw [this]
    exact (Measurable.indicator measurable_const hC).comp
      (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_Iic.prod MeasurableSet.univ))
  have hg_meas : Measurable fun μ : Measure (ℝ≥0 × S) => μ (Set.Ioc s r ×ˢ B) :=
    Measure.measurable_coe (measurableSet_Ioc.prod hb)
  have h_factor := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hf_meas hg_meas h_indep_fun
  have h_f0 : ∫⁻ μ : Measure (ℝ≥0 × S),
      (if μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C then (1 : ℝ≥0∞) else 0) ∂κ
      = κ {μ : Measure (ℝ≥0 × S) | μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C} := by
    have hset : MeasurableSet {μ : Measure (ℝ≥0 × S) | μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C} :=
      (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_Iic.prod MeasurableSet.univ)) hC
    have hfun : (fun μ : Measure (ℝ≥0 × S) =>
        (if μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C then (1 : ℝ≥0∞) else 0))
        = ({μ : Measure (ℝ≥0 × S) | μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C}).indicator
            (fun _ => (1 : ℝ≥0∞)) := by
      funext μ; simp [Set.indicator]
    rw [hfun]
    exact lintegral_indicator_one hset
  have h_f1 : ∫⁻ μ : Measure (ℝ≥0 × S), μ (Set.Ioc s r ×ˢ B) ∂κ
      = ηω (Set.Ioc s r ×ˢ B) := by
    have hbind := Measure.bind_apply (m := κ) (f := id) (s := Set.Ioc s r ×ˢ B)
      (measurableSet_Ioc.prod hb) (measurable_id (α := Measure (ℝ≥0 × S))).aemeasurable
    rw [hκbind] at hbind
    exact hbind.symm
  have h_factor' : ∫⁻ μ : Measure (ℝ≥0 × S),
      (if μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C then (1 : ℝ≥0∞) else 0) *
        μ (Set.Ioc s r ×ˢ B) ∂κ
      = (∫⁻ μ : Measure (ℝ≥0 × S),
          (if μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C then (1 : ℝ≥0∞) else 0) ∂κ) *
        (∫⁻ μ : Measure (ℝ≥0 × S), μ (Set.Ioc s r ×ˢ B) ∂κ) := by
    simpa only [Pi.mul_apply] using h_factor
  rw [h_factor', h_f0, h_f1]

/-! ### Conditioning on a sub-σ-field -/

private lemma lintegral_weighted_eq
    {Ω : Type u} {S : Type v} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {a : MeasurableSpace Ω} {m : MeasurableSpace Ω} (ha : a ≤ m)
    {P : Measure Ω}
    {ζ : Ω → Measure (ℝ≥0 × S)} (hζ : Measurable ζ)
    {K : Ω → Measure (Measure (ℝ≥0 × S))} (hK : Measurable K)
    (hl : ∀ D, MeasurableSet[a] D → (P.restrict D).map ζ = (P.restrict D).bind K)
    {F : Measure (ℝ≥0 × S) → ℝ≥0∞} (hF : Measurable F)
    {h : Ω → ℝ≥0∞} (hh : Measurable[a] h) :
    ∫⁻ ω, h ω * F (ζ ω) ∂P = ∫⁻ ω, h ω * (∫⁻ μ, F μ ∂K ω) ∂P := by
  classical
  let inst : MeasurableSpace Ω := m
  have hinner : Measurable fun ω => ∫⁻ μ, F μ ∂K ω := by
    let κ : Kernel Ω (Measure (ℝ≥0 × S)) := ⟨K, hK⟩
    exact Measurable.lintegral_kernel (κ := κ) hF
  let ν₁ := P.withDensity (fun ω => F (ζ ω))
  let ν₂ := P.withDensity (fun ω => ∫⁻ μ, F μ ∂K ω)
  have hFζ : Measurable fun ω => F (ζ ω) := hF.comp hζ
  have hν : ν₁.trim ha = ν₂.trim ha := by
    refine @Measure.ext Ω a (ν₁.trim ha) (ν₂.trim ha) (fun D hD => ?_)
    have hDm : MeasurableSet D := ha D hD
    rw [trim_measurableSet_eq ha hD, trim_measurableSet_eq ha hD]
    simp only [ν₁, ν₂]
    rw [withDensity_apply _ hDm, withDensity_apply _ hDm]
    have hm := congrArg (fun ν => ∫⁻ μ, F μ ∂ν) (hl D hD)
    rw [lintegral_map hF hζ, Measure.lintegral_bind hK.aemeasurable hF.aemeasurable] at hm
    exact hm
  have hhm : Measurable h := hh.mono ha le_rfl
  have hwith : ∫⁻ ω, h ω * F (ζ ω) ∂P = ∫⁻ ω, h ω ∂ν₁ := by
    have := lintegral_withDensity_eq_lintegral_mul P hFζ hhm
    rw [mul_comm] at this
    exact this.symm
  calc
    ∫⁻ ω, h ω * F (ζ ω) ∂P = ∫⁻ ω, h ω ∂ν₁ := hwith
    _ = ∫⁻ ω, h ω ∂(ν₁.trim ha) := (lintegral_trim ha hh).symm
    _ = ∫⁻ ω, h ω ∂(ν₂.trim ha) := by rw [hν]
    _ = ∫⁻ ω, h ω ∂ν₂ := lintegral_trim ha hh
    _ = ∫⁻ ω, h ω * (∫⁻ μ, F μ ∂K ω) ∂P := by
      have := lintegral_withDensity_eq_lintegral_mul P hinner hhm
      rw [mul_comm] at this
      exact this

private lemma lintegral_prod_eq
    {Ω : Type u} {S : Type v} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {a : MeasurableSpace Ω} {m : MeasurableSpace Ω} (ha : a ≤ m)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ : Ω → Measure (ℝ≥0 × S)} (hζ : Measurable ζ)
    {K' : Ω → Measure (Measure (ℝ≥0 × S))} (hK'a : Measurable[a] K')
    (hK'prob : ∀ ω, IsProbabilityMeasure (K' ω))
    (hl' : ∀ D, MeasurableSet[a] D → (P.restrict D).map ζ = (P.restrict D).bind K')
    {D : Set Ω} (hD : MeasurableSet[a] D)
    {F : Ω × Measure (ℝ≥0 × S) → ℝ≥0∞}
    (hF : Measurable[MeasurableSpace.prod a (inferInstance : MeasurableSpace (Measure (ℝ≥0 × S)))] F) :
    ∫⁻ ω in D, F (ω, ζ ω) ∂P = ∫⁻ ω in D, ∫⁻ μ, F (ω, μ) ∂K' ω ∂P := by
  classical
  let inst : MeasurableSpace Ω := m
  have hK'm : Measurable K' := hK'a.mono ha le_rfl
  have hDm : MeasurableSet D := ha D hD
  let X := Measure (ℝ≥0 × S)
  let mX : MeasurableSpace X := inferInstance
  let hprod : MeasurableSpace.prod a mX ≤ MeasurableSpace.prod m mX :=
    sup_le_sup (MeasurableSpace.comap_mono ha) le_rfl
  have hFm : Measurable[MeasurableSpace.prod m mX] F := hF.mono hprod le_rfl
  let κm : Kernel Ω X := ⟨K', hK'a.mono ha le_rfl⟩
  have hκm_fin : IsFiniteKernel κm :=
    ⟨⟨1, ENNReal.one_lt_top, fun ω => by
      let inst : IsProbabilityMeasure (K' ω) := hK'prob ω
      exact prob_le_one⟩⟩
  let instFin : IsFiniteKernel κm := hκm_fin
  let diracK : Ω → Measure (Ω × X) := fun ω => (Measure.dirac ω).prod (K' ω)
  have hdiracK : Measurable diracK := by
    refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
    have h1 : (fun ω => diracK ω t) = fun ω => (K' ω) (Prod.mk ω ⁻¹' t) := by
      funext ω
      change ((Measure.dirac ω).prod (K' ω)) t = _
      rw [Measure.dirac_prod ω, Measure.map_apply measurable_prodMk_left ht]
    rw [h1]
    exact Kernel.measurable_kernel_prodMk_left (κ := κm) ht
  let ν₁ := (P.restrict D).map (fun ω : Ω => (ω, ζ ω))
  let ν₂ := (P.restrict D).bind diracK
  have hν₁_fin : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map _ _
  have hν₂_fin : IsFiniteMeasure ν₂ := by
    refine ⟨?_⟩
    change ((P.restrict D).bind diracK) Set.univ < ∞
    rw [Measure.bind_apply MeasurableSet.univ hdiracK.aemeasurable]
    have hdirac_univ : ∀ ω, diracK ω Set.univ = 1 := by
      intro ω
      change ((Measure.dirac ω).prod (K' ω)) Set.univ = 1
      rw [← Set.univ_prod_univ, Measure.prod_prod]
      have hd : (Measure.dirac ω) Set.univ = 1 := by simp
      have hk : (K' ω) Set.univ = 1 := by
        let inst : IsProbabilityMeasure (K' ω) := hK'prob ω
        exact measure_univ
      rw [hd, hk, one_mul]
    simp only [hdirac_univ, lintegral_const, one_mul]
    exact measure_lt_top _ _
  have hν₁a_fin : IsFiniteMeasure (ν₁.trim hprod) := inferInstance
  have hν₂a_fin : IsFiniteMeasure (ν₂.trim hprod) := inferInstance
  have h_trim : ν₁.trim hprod = ν₂.trim hprod := by
    refine @Measure.ext_prod Ω X a mX (ν₁.trim hprod) (ν₂.trim hprod) hν₁a_fin ?_
    intro s t hs ht
    have hsm : MeasurableSet s := ha s hs
    have hrect : ν₁ (s ×ˢ t) = ν₂ (s ×ˢ t) := by
      have hν₁_rect : ν₁ (s ×ˢ t) = (P.restrict (D ∩ s)) (ζ ⁻¹' t) := by
        change ((P.restrict D).map (fun ω : Ω => (ω, ζ ω))) (s ×ˢ t) = _
        rw [Measure.map_apply (f := fun ω : Ω => (ω, ζ ω)) (measurable_id.prodMk hζ) (hsm.prod ht)]
        have hpre : (fun ω : Ω => (ω, ζ ω)) ⁻¹' (s ×ˢ t) = s ∩ ζ ⁻¹' t := by
          ext ω; simp [Set.mem_prod]
        rw [hpre, Measure.restrict_apply (hsm.inter (hζ ht)),
          Measure.restrict_apply (hζ ht)]
        congr 1
        ext ω; simp only [Set.mem_inter_iff]; tauto
      have hbind_Ds : ((P.restrict (D ∩ s)).bind K') t = ∫⁻ ω in D ∩ s, K' ω t ∂P := by
        rw [show ((P.restrict (D ∩ s)).bind K') t =
            ∫⁻ ω, K' ω t ∂(P.restrict (D ∩ s)) from
          Measure.bind_apply (m := P.restrict (D ∩ s)) (f := K') ht hK'm.aemeasurable]
      have hν₂_rect : ν₂ (s ×ˢ t) = ((P.restrict (D ∩ s)).bind K') t := by
        change ((P.restrict D).bind diracK) (s ×ˢ t) = _
        rw [Measure.bind_apply (hsm.prod ht) hdiracK.aemeasurable]
        have hdirac : ∀ ω, diracK ω (s ×ˢ t) = (Measure.dirac ω s) * (K' ω t) := by
          intro ω
          change ((Measure.dirac ω).prod (K' ω)) (s ×ˢ t) = _
          exact Measure.prod_prod s t
        simp_rw [hdirac, Measure.dirac_apply' _ hsm]
        change ∫⁻ ω in D, s.indicator (1 : Ω → ℝ≥0∞) ω * (K' ω) t ∂P = _
        rw [hbind_Ds]
        rw [← lintegral_indicator hDm, ← lintegral_indicator (hDm.inter hsm)]
        congr 1
        funext ω
        by_cases hω : ω ∈ D ∩ s
        · simp [Set.indicator, hω, hω.1, hω.2]
        · by_cases hωs : ω ∈ s
          · have hωD : ω ∉ D := fun h => hω ⟨h, hωs⟩
            simp [Set.indicator, hωD]
          · simp [Set.indicator, hωs]
      have hmap : ((P.restrict (D ∩ s)).map ζ) t = ((P.restrict (D ∩ s)).bind K') t :=
        congrArg (fun ν => ν t) (hl' (D ∩ s) (hD.inter hs))
      have hmapζ : ((P.restrict (D ∩ s)).map ζ) t = (P.restrict (D ∩ s)) (ζ ⁻¹' t) :=
        Measure.map_apply (f := ζ) hζ ht
      calc
        ν₁ (s ×ˢ t) = (P.restrict (D ∩ s)) (ζ ⁻¹' t) := hν₁_rect
        _ = ((P.restrict (D ∩ s)).map ζ) t := hmapζ.symm
        _ = ((P.restrict (D ∩ s)).bind K') t := hmap
        _ = ν₂ (s ×ˢ t) := hν₂_rect.symm
    rw [trim_measurableSet_eq hprod (hs.prod ht), trim_measurableSet_eq hprod (hs.prod ht)]
    exact hrect
  have h_int_eq : ∫⁻ p, F p ∂ν₁ = ∫⁻ p, F p ∂ν₂ := by
    calc
      ∫⁻ p, F p ∂ν₁ = ∫⁻ p, F p ∂ν₁.trim hprod := (lintegral_trim hprod hF).symm
      _ = ∫⁻ p, F p ∂ν₂.trim hprod := by rw [h_trim]
      _ = ∫⁻ p, F p ∂ν₂ := lintegral_trim hprod hF
  calc
    ∫⁻ ω in D, F (ω, ζ ω) ∂P = ∫⁻ p, F p ∂ν₁ := by
      dsimp only [ν₁]
      rw [lintegral_map (f := F) (g := fun ω : Ω => (ω, ζ ω)) hFm (measurable_id.prodMk hζ)]
    _ = ∫⁻ p, F p ∂ν₂ := h_int_eq
    _ = ∫⁻ ω in D, ∫⁻ μ, F (ω, μ) ∂K' ω ∂P := by
      dsimp only [ν₂]
      rw [Measure.lintegral_bind (μ := diracK) hdiracK.aemeasurable hFm.aemeasurable]
      congr 1
      funext ω
      change ∫⁻ p, F p ∂((Measure.dirac ω).prod (K' ω)) = _
      rw [Measure.dirac_prod ω, lintegral_map (f := F) (g := Prod.mk ω) hFm measurable_prodMk_left]

/-! ### Increments of stopped cumulative counts -/

private lemma ofReal_stoppedProcess_sub_eq
    {Ω : Type u} {S : Type v} [MeasurableSpace S] [Bornology S] [MeasurableSpace Ω]
    {ξ : Ω → Measure (ℝ≥0 × S)} (hξ : IsMarkedRandomMeasure ξ)
    {B : Set S} (hb : MeasurableSet B) (hbd : Bornology.IsBounded B)
    {ρ : Ω → WithTop ℝ≥0} {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    ENNReal.ofReal (stoppedProcess (markProcess ξ B) ρ t ω - stoppedProcess (markProcess ξ B) ρ s ω)
      = if s < ρ ω then ξ ω (Set.Ioc s ((min (t : WithTop ℝ≥0) (ρ ω)).untopA) ×ˢ B) else 0 := by
  let rt : ℝ≥0 := (min (t : WithTop ℝ≥0) (ρ ω)).untopA
  let rs : ℝ≥0 := (min (s : WithTop ℝ≥0) (ρ ω)).untopA
  have hstop (u : ℝ≥0) : stoppedProcess (markProcess ξ B) ρ u ω =
      (ξ ω (Set.Ioc 0 ((min (u : WithTop ℝ≥0) (ρ ω)).untopA) ×ˢ B)).toReal := rfl
  have hrt_le : rt ≤ t := by
    exact (WithTop.untopA_le_iff (ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_left _ _))).mpr
      (min_le_left _ _)
  have hrs_le : rs ≤ s := by
    exact (WithTop.untopA_le_iff (ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_left _ _))).mpr
      (min_le_left _ _)
  have hfin_rt : ξ ω (Set.Ioc 0 rt ×ˢ B) ≠ ∞ := by
    have hbdd : Bornology.IsBounded (Set.Ioc 0 rt ×ˢ B) :=
      ((Metric.isBounded_Icc 0 t).subset (fun x hx => ⟨bot_le, hx.2.trans hrt_le⟩)).prod hbd
    exact (hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded hbdd |>.ne
  have hfin_rs : ξ ω (Set.Ioc 0 rs ×ˢ B) ≠ ∞ := by
    have hbdd : Bornology.IsBounded (Set.Ioc 0 rs ×ˢ B) :=
      ((Metric.isBounded_Icc 0 s).subset (fun x hx => ⟨bot_le, hx.2.trans hrs_le⟩)).prod hbd
    exact (hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded hbdd |>.ne
  by_cases hsρ : s < ρ ω
  · have hmin_s : (min (s : WithTop ℝ≥0) (ρ ω)).untopA = s := by
      rw [min_eq_left hsρ.le]
      exact WithTop.untopD_coe 0 s
    have hsr : s ≤ rt := by
      exact (WithTop.le_untopA_iff (ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_left _ _))).mpr
        (le_min (WithTop.coe_le_coe.mpr hst) hsρ.le)
    have hsub : Set.Ioc (0 : ℝ≥0) s ×ˢ B ⊆ Set.Ioc (0 : ℝ≥0) rt ×ˢ B :=
      Set.prod_mono (Set.Ioc_subset_Ioc_right hsr) subset_rfl
    have hsub_set : Set.Ioc (0 : ℝ≥0) rt ×ˢ B \ (Set.Ioc (0 : ℝ≥0) s ×ˢ B) =
        Set.Ioc s rt ×ˢ B := by
      ext p
      simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Ioc]
      constructor
      · rintro ⟨⟨⟨h0, hpr⟩, hB⟩, hnot⟩
        refine ⟨⟨?_, hpr⟩, hB⟩
        by_contra hle
        exact hnot ⟨⟨h0, le_of_not_gt hle⟩, hB⟩
      · rintro ⟨⟨hsr', hpr⟩, hB⟩
        exact ⟨⟨⟨lt_of_le_of_lt (bot_le : (0 : ℝ≥0) ≤ s) hsr', hpr⟩, hB⟩,
          fun h => (not_le_of_gt hsr') h.1.2⟩
    have hrs' : rs = s := by simp only [rs, hmin_s]
    have hfin_s0 : ξ ω (Set.Ioc 0 s ×ˢ B) ≠ ∞ := by rwa [← hrs']
    have hle_meas : ξ ω (Set.Ioc 0 s ×ˢ B) ≤ ξ ω (Set.Ioc 0 rt ×ˢ B) := measure_mono hsub
    have hdiff : ξ ω (Set.Ioc 0 rt ×ˢ B) - ξ ω (Set.Ioc 0 s ×ˢ B) =
        ξ ω (Set.Ioc s rt ×ˢ B) := by
      rw [← measure_sdiff hsub (measurableSet_Ioc.prod hb).nullMeasurableSet hfin_s0, hsub_set]
    have hfin_s : ξ ω (Set.Ioc s rt ×ˢ B) ≠ ∞ := by
      have hbdd : Bornology.IsBounded (Set.Ioc s rt ×ˢ B) :=
        ((Metric.isBounded_Icc 0 t).subset (fun x hx => ⟨bot_le, hx.2.trans hrt_le⟩)).prod hbd
      exact (hξ.isBoundedlyFinite ω).measure_lt_top_of_isBounded hbdd |>.ne
    rw [hstop t, hstop s, ite_eq_left hsρ, hmin_s,
      ← ENNReal.toReal_sub_of_le hle_meas hfin_rt, hdiff]
    exact ENNReal.ofReal_toReal hfin_s
  · have hρs : ρ ω ≤ (s : WithTop ℝ≥0) := le_of_not_gt hsρ
    have hρt : ρ ω ≤ (t : WithTop ℝ≥0) := hρs.trans (WithTop.coe_le_coe.mpr hst)
    have hrt_eq : rt = (ρ ω).untopA := by
      have hmin : min (t : WithTop ℝ≥0) (ρ ω) = ρ ω := min_eq_right hρt
      simp only [rt, hmin]
    have hrs_eq : rs = (ρ ω).untopA := by
      have hmin : min (s : WithTop ℝ≥0) (ρ ω) = ρ ω := min_eq_right hρs
      simp only [rs, hmin]
    rw [hstop t, hstop s, ite_eq_right hsρ]
    change ENNReal.ofReal ((ξ ω (Set.Ioc 0 rt ×ˢ B)).toReal -
      (ξ ω (Set.Ioc 0 rs ×ˢ B)).toReal) = 0
    have hrt_rs : rt = rs := hrt_eq.trans hrs_eq.symm
    rw [hrt_rs, sub_self, ENNReal.ofReal_zero]

open Classical in
private lemma increment_lintegral_eq
    {Ω : Type u} {S : Type v} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {a : MeasurableSpace Ω} {m : MeasurableSpace Ω} (ha : a ≤ m)
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ζ η : Ω → Measure (ℝ≥0 × S)} (hz : IsMarkedRandomMeasure ζ) (he : IsMarkedRandomMeasure η)
    (hm : Measurable[a] η)
    {K' : Ω → Measure (Measure (ℝ≥0 × S))} (hK'a : Measurable[a] K')
    (hK'prob : ∀ ω, IsProbabilityMeasure (K' ω))
    (hK'rm : ∀ᵐ ω ∂P, IsRandomMeasure id (K' ω))
    (hK'ind : ∀ᵐ ω ∂P, HasIndepMarkedMasses id (K' ω))
    (hK'bind : ∀ᵐ ω ∂P, (K' ω).bind id = η ω)
    (hl' : ∀ D, MeasurableSet[a] D → (P.restrict D).map ζ = (P.restrict D).bind K')
    {B : Set S} (hb : MeasurableSet B) (hbd : Bornology.IsBounded B)
    {ρ : Ω → WithTop ℝ≥0} (hr : Measurable[a] ρ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ {D : Set Ω}, MeasurableSet[a] D → ∀ {C : Set (Measure (ℝ≥0 × S))}, MeasurableSet C →
      ∫⁻ ω in D, (if (ζ ω).restrict (Set.Iic s ×ˢ Set.univ) ∈ C then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (stoppedProcess (markProcess ζ B) ρ t ω - stoppedProcess (markProcess ζ B) ρ s ω) ∂P
        = ∫⁻ ω in D, (if (ζ ω).restrict (Set.Iic s ×ˢ Set.univ) ∈ C then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (stoppedProcess (markProcess η B) ρ t ω - stoppedProcess (markProcess η B) ρ s ω) ∂P := by
  classical
  let inst : MeasurableSpace Ω := m
  let X := Measure (ℝ≥0 × S)
  let mX : MeasurableSpace X := inferInstance
  have hζ : Measurable ζ := hz.measurable
  have hK'm : Measurable K' := hK'a.mono ha le_rfl
  intro D hD C hC
  have hDm : MeasurableSet D := ha D hD
  let r : Ω → ℝ≥0 := fun ω => (min (t : WithTop ℝ≥0) (ρ ω)).untopA
  have hr_a : Measurable[a] r := by
    have hmin : Measurable[a] (fun ω => min (t : WithTop ℝ≥0) (ρ ω)) :=
      Measurable.min measurable_const hr
    exact hmin.untopA
  have hrt : ∀ ω, r ω ≤ t := by
    intro ω
    exact (WithTop.untopA_le_iff (ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_left _ _))).mpr
      (min_le_left _ _)
  obtain ⟨G, hG, hG_eq⟩ := measurable_measure_Ioc_of_measurable hr_a hrt hb hbd s
  let F_C : X → ℝ≥0∞ := fun μ => if μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C then 1 else 0
  let F_inc : Ω × X → ℝ≥0∞ := fun p => if s < ρ p.1 then G p else 0
  let F : Ω × X → ℝ≥0∞ := fun p => F_C p.2 * F_inc p
  have hF_C : Measurable F_C := by
    have : F_C = C.indicator (fun _ : X => (1 : ℝ≥0∞)) ∘
        (fun μ : X => μ.restrict (Set.Iic s ×ˢ Set.univ)) := by
      funext μ; simp [F_C, Set.indicator]
    rw [this]
    exact (Measurable.indicator measurable_const hC).comp
      (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_Iic.prod MeasurableSet.univ))
  have hF_inc : Measurable[MeasurableSpace.prod a mX] F_inc := by
    have hcond : MeasurableSet[MeasurableSpace.prod a mX] {p : Ω × X | s < ρ p.1} :=
      measurableSet_lt measurable_const (hr.comp measurable_fst)
    exact Measurable.ite hcond hG measurable_const
  have hF : Measurable[MeasurableSpace.prod a mX] F :=
    (hF_C.comp measurable_snd).mul hF_inc
  have hζ_bf : ∀ ω, (ζ ω).IsBoundedlyFinite := fun ω => hz.isBoundedlyFinite ω
  have hη_bf : ∀ ω, (η ω).IsBoundedlyFinite := fun ω => he.isBoundedlyFinite ω
  have hL : ∀ ω, F_C (ζ ω) * ENNReal.ofReal (stoppedProcess (markProcess ζ B) ρ t ω -
      stoppedProcess (markProcess ζ B) ρ s ω) = F (ω, ζ ω) := by
    intro ω
    rw [ofReal_stoppedProcess_sub_eq hz hb hbd hst ω]
    simp only [F, F_inc, F_C, r, hG_eq ω (ζ ω) (hζ_bf ω)]
  have hR : ∀ ω, ENNReal.ofReal (stoppedProcess (markProcess η B) ρ t ω -
      stoppedProcess (markProcess η B) ρ s ω) =
      if s < ρ ω then η ω (Set.Ioc s (r ω) ×ˢ B) else 0 := by
    intro ω
    rw [ofReal_stoppedProcess_sub_eq he hb hbd hst ω]
  have hmain : ∫⁻ ω in D, F (ω, ζ ω) ∂P =
      ∫⁻ ω in D, ∫⁻ μ, F (ω, μ) ∂K' ω ∂P :=
    lintegral_prod_eq ha hζ hK'a hK'prob hl' hD hF
  have hGood : ∀ᵐ ω ∂P, IsRandomMeasure id (K' ω) ∧ HasIndepMarkedMasses id (K' ω) ∧
      (K' ω).bind id = η ω := by
    filter_upwards [hK'rm, hK'ind, hK'bind] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hinner : ∀ᵐ ω ∂P, ∫⁻ μ, F (ω, μ) ∂K' ω =
      if s < ρ ω then K' ω {μ : X | μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C} *
        (η ω (Set.Ioc s (r ω) ×ˢ B)) else 0 := by
    filter_upwards [hGood] with ω hgood
    by_cases hsρ : s < ρ ω
    · rw [ite_eq_left hsρ]
      have hfun : (fun μ : X => F (ω, μ)) = fun μ : X => F_C μ * G (ω, μ) := by
        funext μ; simp only [F, F_inc, ite_eq_left hsρ]
      rw [hfun]
      have hae : (fun μ : X => F_C μ * G (ω, μ)) =ᵐ[K' ω]
          fun μ : X => F_C μ * μ (Set.Ioc s (r ω) ×ˢ B) := by
        filter_upwards [hgood.1.ae_isBoundedlyFinite] with μ hμ
        rw [hG_eq ω μ hμ]
      rw [lintegral_congr_ae hae]
      exact inner_indep_factor hgood.1 hgood.2.1 hgood.2.2 hb hC
    · rw [ite_eq_right hsρ]
      have hfun : (fun μ : X => F (ω, μ)) = fun _ : X => 0 := by
        funext μ; simp only [F, F_inc, ite_eq_right hsρ, mul_zero]
      rw [hfun, lintegral_zero]
  have hstep3 : ∫⁻ ω in D, ∫⁻ μ, F (ω, μ) ∂K' ω ∂P =
      ∫⁻ ω in D, (if s < ρ ω then K' ω {μ : X | μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C} *
        (η ω (Set.Ioc s (r ω) ×ˢ B)) else 0) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hinner] with ω hω
    exact hω
  let w : Ω → ℝ≥0∞ := fun ω => if ω ∈ D then (if s < ρ ω then G (ω, η ω) else 0) else 0
  have hpair : @Measurable Ω (Ω × X) a (MeasurableSpace.prod a mX) (fun ω : Ω => (ω, η ω)) :=
    @Measurable.prodMk Ω a Ω X a mX (fun ω => ω) (fun ω => η ω) (@measurable_id Ω a) hm
  have hGη : Measurable[a] (fun ω => G (ω, η ω)) := hG.comp hpair
  have hw : Measurable[a] w := by
    have hcondρ : MeasurableSet[a] {ω : Ω | s < ρ ω} :=
      measurableSet_lt measurable_const hr
    exact Measurable.ite hD (Measurable.ite hcondρ hGη measurable_const) measurable_const
  let F' : Ω × X → ℝ≥0∞ := fun p => w p.1 * F_C p.2
  have hF' : Measurable[MeasurableSpace.prod a mX] F' := by
    have hw' : Measurable[MeasurableSpace.prod a mX] (fun p : Ω × X => w p.1) :=
      hw.comp measurable_fst
    exact hw'.mul (hF_C.comp measurable_snd)
  have hF_C_eq : F_C = ({μ : X | μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C}).indicator
      (1 : X → ℝ≥0∞) := by
    funext μ; simp [F_C, Set.indicator]
  have hsel : MeasurableSet {μ : X | μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C} :=
    (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_Iic.prod MeasurableSet.univ)) hC
  have hrev : ∫⁻ ω, w ω * F_C (ζ ω) ∂P =
      ∫⁻ ω, w ω * (K' ω {μ : X | μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C}) ∂P := by
    have h := lintegral_prod_eq ha hζ hK'a hK'prob hl' MeasurableSet.univ hF'
    simp only [Measure.restrict_univ] at h
    rw [h]
    congr 1
    funext ω
    change ∫⁻ μ, w ω * F_C μ ∂K' ω = w ω * K' ω {μ : X | μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C}
    rw [lintegral_const_mul (w ω) hF_C]
    congr 1
    rw [hF_C_eq]
    exact lintegral_indicator_one (μ := K' ω) hsel
  have hrev' : ∫⁻ ω in D, (if s < ρ ω then K' ω {μ : X | μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C} *
      (η ω (Set.Ioc s (r ω) ×ˢ B)) else 0) ∂P =
      ∫⁻ ω in D, F_C (ζ ω) * (if s < ρ ω then η ω (Set.Ioc s (r ω) ×ˢ B) else 0) ∂P := by
    have hw_eq : ∀ ω, w ω * F_C (ζ ω) =
        if ω ∈ D then F_C (ζ ω) * (if s < ρ ω then η ω (Set.Ioc s (r ω) ×ˢ B) else 0) else 0 := by
      intro ω
      simp only [w, hG_eq ω (η ω) (hη_bf ω)]
      by_cases hω : ω ∈ D
      · rw [ite_eq_left hω, ite_eq_left hω]
        by_cases hsρ : s < ρ ω
        · rw [ite_eq_left hsρ, mul_comm]
        · rw [ite_eq_right hsρ, zero_mul, mul_zero]
      · rw [ite_eq_right hω, ite_eq_right hω, zero_mul]
    have hw_eq' : ∀ ω, w ω * K' ω {μ : X | μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C} =
        if ω ∈ D then (if s < ρ ω then K' ω {μ : X | μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C} *
          (η ω (Set.Ioc s (r ω) ×ˢ B)) else 0) else 0 := by
      intro ω
      simp only [w, hG_eq ω (η ω) (hη_bf ω)]
      by_cases hω : ω ∈ D
      · rw [ite_eq_left hω, ite_eq_left hω]
        by_cases hsρ : s < ρ ω
        · rw [ite_eq_left hsρ, ite_eq_left hsρ, mul_comm]
        · rw [ite_eq_right hsρ, ite_eq_right hsρ, zero_mul]
      · rw [ite_eq_right hω, ite_eq_right hω, zero_mul]
    have hK : ∫⁻ ω in D, (if s < ρ ω then K' ω {μ : X | μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C} *
        (η ω (Set.Ioc s (r ω) ×ˢ B)) else 0) ∂P =
        ∫⁻ ω, w ω * K' ω {μ : X | μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C} ∂P := by
      let fK : Ω → ℝ≥0∞ := fun ω => if s < ρ ω then
        K' ω {μ : X | μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C} *
          (η ω (Set.Ioc s (r ω) ×ˢ B)) else 0
      calc
        ∫⁻ ω in D, fK ω ∂P = ∫⁻ ω, D.indicator fK ω ∂P :=
          (lintegral_indicator (μ := P) hDm fK).symm
        _ = ∫⁻ ω, w ω * K' ω {μ : X | μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C} ∂P := by
          congr 1
          funext ω
          rw [Set.indicator_apply, hw_eq' ω]
    have hF : ∫⁻ ω in D, F_C (ζ ω) * (if s < ρ ω then η ω (Set.Ioc s (r ω) ×ˢ B) else 0) ∂P =
        ∫⁻ ω, w ω * F_C (ζ ω) ∂P := by
      let fF : Ω → ℝ≥0∞ := fun ω => F_C (ζ ω) *
        (if s < ρ ω then η ω (Set.Ioc s (r ω) ×ˢ B) else 0)
      calc
        ∫⁻ ω in D, fF ω ∂P = ∫⁻ ω, D.indicator fF ω ∂P :=
          (lintegral_indicator (μ := P) hDm fF).symm
        _ = ∫⁻ ω, w ω * F_C (ζ ω) ∂P := by
          congr 1
          funext ω
          rw [Set.indicator_apply, hw_eq ω]
    rw [hK, hF, hrev]
  have hL_eq : ∫⁻ ω in D, F_C (ζ ω) * ENNReal.ofReal (stoppedProcess (markProcess ζ B) ρ t ω -
        stoppedProcess (markProcess ζ B) ρ s ω) ∂P =
      ∫⁻ ω in D, F (ω, ζ ω) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards with ω
    exact hL ω
  have hR_eq : ∫⁻ ω in D, F_C (ζ ω) * (if s < ρ ω then η ω (Set.Ioc s (r ω) ×ˢ B) else 0) ∂P =
      ∫⁻ ω in D, F_C (ζ ω) * ENNReal.ofReal (stoppedProcess (markProcess η B) ρ t ω -
        stoppedProcess (markProcess η B) ρ s ω) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards with ω
    rw [hR ω]
  calc
    ∫⁻ ω in D, (if (ζ ω).restrict (Set.Iic s ×ˢ Set.univ) ∈ C then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (stoppedProcess (markProcess ζ B) ρ t ω - stoppedProcess (markProcess ζ B) ρ s ω) ∂P
      = ∫⁻ ω in D, F_C (ζ ω) * ENNReal.ofReal (stoppedProcess (markProcess ζ B) ρ t ω -
          stoppedProcess (markProcess ζ B) ρ s ω) ∂P := rfl
    _ = ∫⁻ ω in D, F (ω, ζ ω) ∂P := hL_eq
    _ = ∫⁻ ω in D, ∫⁻ μ, F (ω, μ) ∂K' ω ∂P := hmain
    _ = ∫⁻ ω in D, (if s < ρ ω then K' ω {μ : X | μ.restrict (Set.Iic s ×ˢ Set.univ) ∈ C} *
          (η ω (Set.Ioc s (r ω) ×ˢ B)) else 0) ∂P := hstep3
    _ = ∫⁻ ω in D, F_C (ζ ω) * (if s < ρ ω then η ω (Set.Ioc s (r ω) ×ˢ B) else 0) ∂P := hrev'
    _ = ∫⁻ ω in D, F_C (ζ ω) * ENNReal.ofReal (stoppedProcess (markProcess η B) ρ t ω -
          stoppedProcess (markProcess η B) ρ s ω) ∂P := hR_eq
    _ = ∫⁻ ω in D, (if (ζ ω).restrict (Set.Iic s ×ˢ Set.univ) ∈ C then (1 : ℝ≥0∞) else 0) *
          ENNReal.ofReal (stoppedProcess (markProcess η B) ρ t ω - stoppedProcess (markProcess η B) ρ s ω) ∂P := rfl

private lemma untopA_mono_of_le {x y : WithTop ℝ≥0} (hxy : x ≤ y) (hy : y ≠ ⊤) :
    x.untopA ≤ y.untopA :=
  WithTop.untopA_mono (x := y) (y := x) hy hxy

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
variable {S : Type v} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-- Helper for the proof of [kallenberg2021], Lemma 16.21, stopped counts under a conditional random
measure law: if the Cox random measure `ζ` has conditional law `K` given the σ-field `a`, with
independent marked masses and intensity `η`, and the filtration is generated by `a` and the past of
`ζ`, then the stopped difference of the cumulative counts of `ζ` and `η` is a martingale. -/
theorem stopped {ζ η : Ω → Measure (ℝ≥0 × S)} (hz : IsMarkedRandomMeasure ζ) (he : IsMarkedRandomMeasure η) (hza : IsAdaptedMeasure 𝓕 ζ) (hea : IsAdaptedMeasure 𝓕 η) {a : MeasurableSpace Ω} (ha : a ≤ m) (hm : Measurable[a] η)
 (hp : ∀ s D, MeasurableSet[𝓕 s] D → ∃ E, MeasurableSet[a ⊔ timePast ζ s] E ∧ D =ᵐ[P] E)
 {K : Ω → Measure (Measure (ℝ≥0 × S))} (hk : Measurable[a] K)
 (hl : letI : MeasurableSpace Ω := m
    ∀ D, MeasurableSet[a] D → (P.restrict D).map ζ = (P.restrict D).bind K)
 (hs : ∀ᵐ ω ∂P, IsProbabilityMeasure (K ω) ∧ IsRandomMeasure id (K ω) ∧ HasIndepMarkedMasses id (K ω) ∧ (K ω).bind id = η ω)
 {B : Set S} (hb : MeasurableSet B) (hbd : Bornology.IsBounded B)
 {ρ : Ω → WithTop ℝ≥0} (ht : IsStoppingTime 𝓕 ρ) (hr : Measurable[a] ρ)
 (hi : HasIntegrableLimit P (stoppedProcess (markProcess η B) ρ)) :
 Martingale (stoppedProcess (fun t ω ↦ markProcess ζ B t ω - markProcess η B t ω) ρ) 𝓕 P := by
  classical
  let inst : MeasurableSpace Ω := m
  -- Redefine `K` to a probability kernel off the measurable probability locus.
  have hprobMeas : MeasurableSet[a] {ω | IsProbabilityMeasure (K ω)} :=
    hk (ProbabilityMeasure.measurableSet_isProbabilityMeasure (Ω := Measure (ℝ≥0 × S)))
  let K' : Ω → Measure (Measure (ℝ≥0 × S)) := fun ω =>
    if IsProbabilityMeasure (K ω) then K ω else Measure.dirac (0 : Measure (ℝ≥0 × S))
  have hK'a : Measurable[a] K' := Measurable.ite hprobMeas hk measurable_const
  have hK'prob : ∀ ω, IsProbabilityMeasure (K' ω) := by
    intro ω
    by_cases h : IsProbabilityMeasure (K ω)
    · have hK'eq : K' ω = K ω := by simp [K', h]
      rwa [hK'eq]
    · simp only [K', h, ite_false]
      exact inferInstance
  have hK'ae : K' =ᵐ[P] K := by
    filter_upwards [hs] with ω hω
    simp only [K', hω.1, ite_true]
  have hK'rm_ae : ∀ᵐ ω ∂P, IsRandomMeasure id (K' ω) := by
    filter_upwards [hK'ae, hs] with ω hωK hω
    rw [hωK]; exact hω.2.1
  have hK'ind_ae : ∀ᵐ ω ∂P, HasIndepMarkedMasses id (K' ω) := by
    filter_upwards [hK'ae, hs] with ω hωK hω
    rw [hωK]; exact hω.2.2.1
  have hK'bind_ae : ∀ᵐ ω ∂P, (K' ω).bind id = η ω := by
    filter_upwards [hK'ae, hs] with ω hωK hω
    rw [hωK]; exact hω.2.2.2
  have hl' : ∀ D, MeasurableSet[a] D → (P.restrict D).map ζ = (P.restrict D).bind K' := by
    intro D hD
    have h1 := hl D hD
    have h2 : (P.restrict D).bind K' = (P.restrict D).bind K :=
      Measure.bind_congr_right (ae_restrict_of_ae hK'ae)
    exact h1.trans h2.symm
  -- Basic processes
  let Z : ℝ≥0 → Ω → ℝ := markProcess ζ B
  let N : ℝ≥0 → Ω → ℝ := markProcess η B
  let X : ℝ≥0 → Ω → ℝ := fun t ω => Z t ω - N t ω
  have hZinc : IsIncreasingProcess 𝓕 Z := Kallenberg.isIncreasingProcess_markProcess hz hza hb hbd
  have hNinc : IsIncreasingProcess 𝓕 N := Kallenberg.isIncreasingProcess_markProcess he hea hb hbd
  have hXa : Adapted 𝓕 X := hZinc.adapted.sub hNinc.adapted
  have hXrc : ∀ ω, IsRightContinuous fun t => X t ω :=
    fun ω => (hZinc.isRightContinuous ω).sub (hNinc.isRightContinuous ω)
  have hXsa : StronglyAdapted 𝓕 (stoppedProcess X ρ) :=
    Kallenberg.Internal.Compensator.node_stronglyAdapted_stoppedProcess_of_rightContinuous hXa hXrc ht
  let Zρ : ℝ≥0 → Ω → ℝ := fun u => stoppedProcess Z ρ u
  let Nρ : ℝ≥0 → Ω → ℝ := fun u => stoppedProcess N ρ u
  have hZsa : StronglyAdapted 𝓕 Zρ :=
    Kallenberg.Internal.Compensator.node_stronglyAdapted_stoppedProcess_of_rightContinuous hZinc.adapted hZinc.isRightContinuous ht
  have hZmeas_all : ∀ u, AEStronglyMeasurable (Zρ u) P := fun u =>
    ((hZsa u).mono (𝓕.le u)).measurable.aestronglyMeasurable
  have hNsa : StronglyAdapted 𝓕 Nρ :=
    Kallenberg.Internal.Compensator.node_stronglyAdapted_stoppedProcess_of_rightContinuous hNinc.adapted hNinc.isRightContinuous ht
  have hZnn_pt : ∀ u ω, 0 ≤ Zρ u ω := fun u ω =>
    (le_of_eq (hZinc.zero ω).symm).trans (hZinc.mono ω bot_le)
  have hNnn_pt : ∀ u ω, 0 ≤ Nρ u ω := fun u ω =>
    (le_of_eq (hNinc.zero ω).symm).trans (hNinc.mono ω bot_le)
  have hZnn_all : ∀ u, 0 ≤ᵐ[P] Zρ u := fun u =>
    Filter.Eventually.of_forall (hZnn_pt u)
  have hNint : ∀ u, Integrable (Nρ u) P := fun u =>
    Kallenberg.Internal.StochasticIntegrators.integrable_stoppedProcess hNinc ht hi u
  have hNnn_all : ∀ u, 0 ≤ᵐ[P] Nρ u := fun u =>
    Filter.Eventually.of_forall (hNnn_pt u)
  have hN_ofReal_lt : ∀ u, ∫⁻ ω, ENNReal.ofReal (Nρ u ω) ∂P < ∞ := fun u =>
    (hasFiniteIntegral_iff_ofReal (hNnn_all u)).mp (hNint u).hasFiniteIntegral
  have hZint_aux : ∀ u, Integrable (Zρ u) P := by
    intro u
    have hlin := increment_lintegral_eq ha hz he hm hK'a hK'prob hK'rm_ae hK'ind_ae hK'bind_ae hl'
      hb hbd hr (s := 0) (t := u) (bot_le : (0 : ℝ≥0) ≤ u) (D := Set.univ)
      (show MeasurableSet[a] (Set.univ) from MeasurableSet.univ) (C := Set.univ) MeasurableSet.univ
    have hZ0 : ∀ ω, stoppedProcess (markProcess ζ B) ρ 0 ω = 0 := fun ω => by
      simpa [stoppedProcess] using hZinc.zero ω
    have hN0 : ∀ ω, stoppedProcess (markProcess η B) ρ 0 ω = 0 := fun ω => by
      simpa [stoppedProcess] using hNinc.zero ω
    simp only [Set.mem_univ, ite_true, one_mul, Measure.restrict_univ, hZ0, hN0, sub_zero] at hlin
    have hZfin : ∫⁻ ω, ENNReal.ofReal (Zρ u ω) ∂P < ∞ := by
      rw [hlin]; exact hN_ofReal_lt u
    exact (lintegral_ofReal_ne_top_iff_integrable (hZmeas_all u) (hZnn_all u)).mp hZfin.ne
  have hX_eq : ∀ u, stoppedProcess X ρ u = fun ω => Zρ u ω - Nρ u ω := fun u => rfl
  have hXint : ∀ u, Integrable (stoppedProcess X ρ u) P := by
    intro u
    rw [hX_eq u]
    exact (hZint_aux u).sub (hNint u)
  refine ⟨hXsa, fun s t hst => ?_⟩
  -- Stopped process adaptedness at `s` for the conditional expectation equation
  have hXmeas_s : AEStronglyMeasurable[𝓕 s] (stoppedProcess X ρ s) P :=
    (hXsa s).aestronglyMeasurable
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le s) (hXint t) ?_ ?_ hXmeas_s
  · intro A _ _
    exact (hXint s).integrableOn
  · intro A hA _
    -- π-system at time `s`
    have hsub : a ⊔ timePast ζ s ≤ m := by
      refine sup_le ha ?_
      have hζr : Measurable fun ω : Ω => (ζ ω).restrict (Set.Iic s ×ˢ Set.univ) :=
        (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_Iic.prod MeasurableSet.univ)).comp hz.measurable
      exact hζr.comap_le
    let f0 : Ω → Measure (ℝ≥0 × S) := fun ω => (ζ ω).restrict (Set.Iic s ×ˢ Set.univ)
    let fZ : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Zρ t ω - Zρ s ω)
    let fN : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal (Nρ t ω - Nρ s ω)
    have hfZ_m : Measurable fZ :=
      ENNReal.continuous_ofReal.measurable.comp
        (((hZsa t).mono (𝓕.le t)).measurable.sub ((hZsa s).mono (𝓕.le s)).measurable)
    have hfN_m : Measurable fN :=
      ENNReal.continuous_ofReal.measurable.comp
        (((hNsa t).mono (𝓕.le t)).measurable.sub ((hNsa s).mono (𝓕.le s)).measurable)
    have hf0_m : Measurable f0 :=
      (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_Iic.prod MeasurableSet.univ)).comp hz.measurable
    let Pset : Set (Set Ω) := {B | ∃ (D : Set Ω) (C : Set (Measure (ℝ≥0 × S))),
      MeasurableSet[a] D ∧ MeasurableSet C ∧ B = D ∩ f0 ⁻¹' C}
    have hgen : a ⊔ timePast ζ s = MeasurableSpace.generateFrom Pset := by
      apply le_antisymm
      · refine sup_le ?_ ?_
        · intro D hD
          have hmem : D ∩ f0 ⁻¹' (Set.univ : Set (Measure (ℝ≥0 × S))) ∈ Pset :=
            ⟨D, Set.univ, hD, MeasurableSet.univ, rfl⟩
          simpa using MeasurableSpace.measurableSet_generateFrom hmem
        · intro B hB
          rw [show timePast ζ s = MeasurableSpace.comap f0 inferInstance from rfl] at hB
          obtain ⟨C, hC, hBC⟩ := MeasurableSpace.measurableSet_comap.mp hB
          rw [← hBC]
          have hmem : Set.univ ∩ f0 ⁻¹' C ∈ Pset :=
            ⟨Set.univ, C, MeasurableSet.univ, hC, rfl⟩
          simpa using MeasurableSpace.measurableSet_generateFrom hmem
      · refine MeasurableSpace.generateFrom_le fun B hB => ?_
        obtain ⟨D, C, hD, hC, rfl⟩ := hB
        exact ((le_sup_left : a ≤ a ⊔ timePast ζ s) D hD).inter
          ((le_sup_right : timePast ζ s ≤ a ⊔ timePast ζ s) (f0 ⁻¹' C)
            (MeasurableSpace.measurableSet_comap.mpr ⟨C, hC, rfl⟩))
    have hpi : IsPiSystem Pset := by
      rintro _ ⟨D₁, C₁, hD₁, hC₁, rfl⟩ _ ⟨D₂, C₂, hD₂, hC₂, rfl⟩ _
      refine ⟨D₁ ∩ D₂, C₁ ∩ C₂, hD₁.inter hD₂, hC₁.inter hC₂, ?_⟩
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage]
      tauto
    let νZ := (P.withDensity fZ).trim hsub
    let νN := (P.withDensity fN).trim hsub
    have hνZ_univ : νZ Set.univ = ∫⁻ ω, fZ ω ∂P := by
      calc
        νZ Set.univ = (P.withDensity fZ) Set.univ :=
          trim_measurableSet_eq hsub (show MeasurableSet[a ⊔ timePast ζ s] (Set.univ) from MeasurableSet.univ)
        _ = ∫⁻ ω in Set.univ, fZ ω ∂P := withDensity_apply _ MeasurableSet.univ
        _ = ∫⁻ ω, fZ ω ∂P := by simp
    have hνN_univ : νN Set.univ = ∫⁻ ω, fN ω ∂P := by
      calc
        νN Set.univ = (P.withDensity fN) Set.univ :=
          trim_measurableSet_eq hsub (show MeasurableSet[a ⊔ timePast ζ s] (Set.univ) from MeasurableSet.univ)
        _ = ∫⁻ ω in Set.univ, fN ω ∂P := withDensity_apply _ MeasurableSet.univ
        _ = ∫⁻ ω, fN ω ∂P := by simp
    have hlin_univ : ∫⁻ ω, fZ ω ∂P = ∫⁻ ω, fN ω ∂P := by
      have h := increment_lintegral_eq ha hz he hm hK'a hK'prob hK'rm_ae hK'ind_ae hK'bind_ae hl'
        hb hbd hr (s := s) (t := t) hst (D := Set.univ)
        (show MeasurableSet[a] (Set.univ) from MeasurableSet.univ) (C := Set.univ) MeasurableSet.univ
      simpa [fZ, fN] using h
    have hNfin : ∫⁻ ω, fN ω ∂P < ∞ := by
      have hle : ∀ ω, fN ω ≤ ENNReal.ofReal (Nρ t ω) := by
        intro ω
        have h1 : Nρ s ω ≤ Nρ t ω :=
          hNinc.mono ω (untopA_mono_of_le (min_le_min (WithTop.coe_le_coe.mpr hst) le_rfl)
            (ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_left _ _)))
        have h2 : 0 ≤ Nρ s ω := hNnn_pt s ω
        simp only [fN]
        apply ENNReal.ofReal_le_ofReal
        linarith
      exact lt_of_le_of_lt (lintegral_mono hle) (hN_ofReal_lt t)
    have hνZ_fin : IsFiniteMeasure νZ := ⟨by rw [hνZ_univ, hlin_univ]; exact hNfin⟩
    have hνN_fin : IsFiniteMeasure νN := ⟨by rw [hνN_univ]; exact hNfin⟩
    have h_eq_pi : ∀ B ∈ Pset, νZ B = νN B := by
      rintro B ⟨D, C, hD, hC, rfl⟩
      have hDm : MeasurableSet D := ha D hD
      have hBsub : MeasurableSet[a ⊔ timePast ζ s] (D ∩ f0 ⁻¹' C) :=
        ((le_sup_left : a ≤ a ⊔ timePast ζ s) D hD).inter
          ((le_sup_right : timePast ζ s ≤ a ⊔ timePast ζ s) (f0 ⁻¹' C)
            (MeasurableSpace.measurableSet_comap.mpr ⟨C, hC, rfl⟩))
      have hBm : MeasurableSet (D ∩ f0 ⁻¹' C) := hDm.inter (hC.preimage hf0_m)
      have hνZ_B : νZ (D ∩ f0 ⁻¹' C) =
          ∫⁻ ω in D, (if f0 ω ∈ C then (1 : ℝ≥0∞) else 0) * fZ ω ∂P := by
        calc
          νZ (D ∩ f0 ⁻¹' C) = (P.withDensity fZ) (D ∩ f0 ⁻¹' C) :=
            trim_measurableSet_eq hsub hBsub
          _ = ∫⁻ ω in D ∩ f0 ⁻¹' C, fZ ω ∂P := withDensity_apply _ (hsub (D ∩ f0 ⁻¹' C) hBsub)
          _ = ∫⁻ ω, (D ∩ f0 ⁻¹' C).indicator fZ ω ∂P :=
            (lintegral_indicator (μ := P) hBm fZ).symm
          _ = ∫⁻ ω in D, (if f0 ω ∈ C then (1 : ℝ≥0∞) else 0) * fZ ω ∂P := by
            rw [← lintegral_indicator (μ := P) hDm]
            congr 1
            funext ω
            by_cases hω : ω ∈ D <;> by_cases hωC : f0 ω ∈ C <;>
              simp [Set.indicator, hω, hωC]
      have hνN_B : νN (D ∩ f0 ⁻¹' C) =
          ∫⁻ ω in D, (if f0 ω ∈ C then (1 : ℝ≥0∞) else 0) * fN ω ∂P := by
        calc
          νN (D ∩ f0 ⁻¹' C) = (P.withDensity fN) (D ∩ f0 ⁻¹' C) :=
            trim_measurableSet_eq hsub hBsub
          _ = ∫⁻ ω in D ∩ f0 ⁻¹' C, fN ω ∂P := withDensity_apply _ (hsub (D ∩ f0 ⁻¹' C) hBsub)
          _ = ∫⁻ ω, (D ∩ f0 ⁻¹' C).indicator fN ω ∂P :=
            (lintegral_indicator (μ := P) hBm fN).symm
          _ = ∫⁻ ω in D, (if f0 ω ∈ C then (1 : ℝ≥0∞) else 0) * fN ω ∂P := by
            rw [← lintegral_indicator (μ := P) hDm]
            congr 1
            funext ω
            by_cases hω : ω ∈ D <;> by_cases hωC : f0 ω ∈ C <;>
              simp [Set.indicator, hω, hωC]
      rw [hνZ_B, hνN_B]
      simpa only [f0] using increment_lintegral_eq ha hz he hm hK'a hK'prob hK'rm_ae hK'ind_ae hK'bind_ae hl'
        hb hbd hr (s := s) (t := t) hst (D := D) hD (C := C) hC
    have hν_eq : νZ = νN := by
      refine @Measure.ext_of_generateFrom_of_iUnion Ω (a ⊔ timePast ζ s) νZ νN Pset (fun _ => Set.univ)
        hgen hpi ?_ ?_ ?_ h_eq_pi
      · exact Set.iUnion_const Set.univ
      · intro i
        exact ⟨Set.univ, Set.univ, MeasurableSet.univ, MeasurableSet.univ, by ext; simp⟩
      · intro i
        exact hνZ_fin.measure_univ_lt_top.ne
    -- Transfer to `A` using `hp`
    obtain ⟨E, hE, hAae⟩ := hp s A hA
    have hEm : MeasurableSet E := hsub E hE
    have hZ_E : νZ E = ∫⁻ ω in E, fZ ω ∂P := by
      rw [show νZ E = (P.withDensity fZ) E from trim_measurableSet_eq hsub hE]
      exact withDensity_apply _ hEm
    have hN_E : νN E = ∫⁻ ω in E, fN ω ∂P := by
      rw [show νN E = (P.withDensity fN) E from trim_measurableSet_eq hsub hE]
      exact withDensity_apply _ hEm
    have hrest_congr : P.restrict A = P.restrict E := Measure.restrict_congr_set hAae
    have hAE : ∫⁻ ω in A, fZ ω ∂P = ∫⁻ ω in A, fN ω ∂P := by
      calc
        ∫⁻ ω in A, fZ ω ∂P = ∫⁻ ω in E, fZ ω ∂P := by
          rw [hrest_congr]
        _ = νZ E := hZ_E.symm
        _ = νN E := congrArg (fun ν => ν E) hν_eq
        _ = ∫⁻ ω in E, fN ω ∂P := hN_E
        _ = ∫⁻ ω in A, fN ω ∂P := by
          rw [hrest_congr]
    -- Convert to real integrals and then to differences of `Zρ` and `Nρ`
    have hA_m : MeasurableSet A := (𝓕.le s) A hA
    have hdiffZ_int : Integrable (fun ω => Zρ t ω - Zρ s ω) P := (hZint_aux t).sub (hZint_aux s)
    have hdiffN_int : Integrable (fun ω => Nρ t ω - Nρ s ω) P := (hNint t).sub (hNint s)
    have hZmono_st : ∀ ω, Zρ s ω ≤ Zρ t ω := fun ω =>
      hZinc.mono ω (untopA_mono_of_le (min_le_min (WithTop.coe_le_coe.mpr hst) le_rfl)
        (ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_left _ _)))
    have hNmono_st : ∀ ω, Nρ s ω ≤ Nρ t ω := fun ω =>
      hNinc.mono ω (untopA_mono_of_le (min_le_min (WithTop.coe_le_coe.mpr hst) le_rfl)
        (ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_left _ _)))
    have hdiffZ_nn : 0 ≤ᵐ[P] fun ω => Zρ t ω - Zρ s ω :=
      Filter.Eventually.of_forall fun ω => sub_nonneg.mpr (hZmono_st ω)
    have hdiffN_nn : 0 ≤ᵐ[P] fun ω => Nρ t ω - Nρ s ω :=
      Filter.Eventually.of_forall fun ω => sub_nonneg.mpr (hNmono_st ω)
    have hreal_eq : ∫ ω in A, (Zρ t ω - Zρ s ω) ∂P =
        ∫ ω in A, (Nρ t ω - Nρ s ω) ∂P := by
      have h1 : ENNReal.ofReal (∫ ω in A, (Zρ t ω - Zρ s ω) ∂P) =
          ENNReal.ofReal (∫ ω in A, (Nρ t ω - Nρ s ω) ∂P) := by
        rw [ofReal_integral_eq_lintegral_ofReal hdiffZ_int.integrableOn (ae_restrict_of_ae hdiffZ_nn),
          ofReal_integral_eq_lintegral_ofReal hdiffN_int.integrableOn (ae_restrict_of_ae hdiffN_nn)]
        exact hAE
      have hZnnA : 0 ≤ ∫ ω in A, (Zρ t ω - Zρ s ω) ∂P :=
        setIntegral_nonneg hA_m (fun ω _ => sub_nonneg.mpr (hZmono_st ω))
      have hNnnA : 0 ≤ ∫ ω in A, (Nρ t ω - Nρ s ω) ∂P :=
        setIntegral_nonneg hA_m (fun ω _ => sub_nonneg.mpr (hNmono_st ω))
      exact (ENNReal.ofReal_eq_ofReal_iff hZnnA hNnnA).mp h1
    have hX_sub_zero : ∫ ω in A, (stoppedProcess X ρ t ω - stoppedProcess X ρ s ω) ∂P = 0 := by
      have hfun : (fun ω => stoppedProcess X ρ t ω - stoppedProcess X ρ s ω) =
          fun ω => (Zρ t ω - Zρ s ω) - (Nρ t ω - Nρ s ω) := by
        funext ω
        rw [hX_eq t, hX_eq s]
        ring
      rw [hfun, integral_sub hdiffZ_int.integrableOn hdiffN_int.integrableOn, hreal_eq, sub_self]
    have hsub_int : ∫ ω in A, (stoppedProcess X ρ t ω - stoppedProcess X ρ s ω) ∂P =
        (∫ ω in A, stoppedProcess X ρ t ω ∂P) - (∫ ω in A, stoppedProcess X ρ s ω ∂P) :=
      integral_sub (hXint t).integrableOn (hXint s).integrableOn
    rw [hsub_int] at hX_sub_zero
    linarith
