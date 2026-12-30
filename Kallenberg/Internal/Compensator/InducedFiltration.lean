/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Compensator.Definitions
public import Kallenberg.Compensator.RandomMeasureDefinitions
public import Kallenberg.Martingale.ContinuousTime
public import Kallenberg.Internal.Compensator.NullSets
public import Kallenberg.Internal.Compensator.Augmentation
public import Kallenberg.Internal.Compensator.PredictableSigmaField
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Continuity

/-! # Auxiliary results ([kallenberg2021], 10.23)

Lemmas for the proofs of the statements of `Kallenberg.Compensator.RandomMeasures`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Classical

set_option linter.style.longFile 2100

namespace Kallenberg.Internal.Compensator

section InducedTargets

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}

/-- [kallenberg2021], Proposition 10.23, the denominator in (5): almost surely `μ ([r, ∞] × S) > 0`
for all `r ≤ τ` together, where `μ` is the law of `(τ, χ)`. -/
theorem ae_forall_le_measure_Ici_pos (hτ : Measurable τ) (hχ : Measurable χ) :
    ∀ᵐ ω ∂P, ∀ r ≤ τ ω, 0 < P.map (fun ω ↦ (τ ω, χ ω)) (Set.Ici r ×ˢ Set.univ) := by
  let μ : Measure (WithTop ℝ≥0 × S) := P.map (fun ω ↦ (τ ω, χ ω))
  have hmeas : Measurable (fun ω ↦ (τ ω, χ ω)) := hτ.prodMk hχ
  have hsurv : ∀ r : WithTop ℝ≥0, μ (Set.Ici r ×ˢ Set.univ) = P {ω | r ≤ τ ω} := by
    intro r
    rw [Measure.map_apply hmeas (measurableSet_Ici.prod MeasurableSet.univ)]
    congr 1
    ext ω
    simp [Set.mem_prod]
  have hanti : Antitone fun r : WithTop ℝ≥0 ↦ μ (Set.Ici r ×ˢ Set.univ) := by
    intro r s hrs
    refine measure_mono ?_
    intro p hp
    exact ⟨hrs.trans hp.1, hp.2⟩
  let A : Set (WithTop ℝ≥0) := {r | 0 < μ (Set.Ici r ×ˢ Set.univ)}
  let r₀ : WithTop ℝ≥0 := sSup A
  have h0 : (0 : WithTop ℝ≥0) ∈ A := by
    change 0 < μ (Set.Ici (0 : WithTop ℝ≥0) ×ˢ Set.univ)
    have hIci : Set.Ici (0 : WithTop ℝ≥0) = Set.univ := by
      ext x; simp
    rw [hIci]
    simp
  have hAne : A.Nonempty := ⟨0, h0⟩
  have hlt : ∀ r < r₀, 0 < μ (Set.Ici r ×ˢ Set.univ) := by
    intro r hr
    obtain ⟨s, hsA, hrs⟩ := exists_lt_of_lt_csSup hAne hr
    exact lt_of_lt_of_le hsA (hanti hrs.le)
  have hgt : ∀ r > r₀, μ (Set.Ici r ×ˢ Set.univ) = 0 := by
    intro r hr
    have hnot : ¬ 0 < μ (Set.Ici r ×ˢ Set.univ) := by
      intro hpos
      have hrA : r ∈ A := hpos
      exact not_lt_of_ge (le_csSup (OrderTop.bddAbove A) hrA) hr
    exact le_antisymm (le_of_not_gt hnot) zero_le
  by_cases hpos₀ : 0 < μ (Set.Ici r₀ ×ˢ Set.univ)
  · have hle : ∀ᵐ ω ∂P, τ ω ≤ r₀ := by
      rw [ae_iff]
      cases hr0 : r₀ with
      | top =>
        have hempty : {ω : Ω | ¬ τ ω ≤ (⊤ : WithTop ℝ≥0)} = ∅ := by
          ext ω; simp
        rw [hempty, measure_empty]
      | coe a =>
        have hsub : {ω : Ω | ¬ τ ω ≤ (a : WithTop ℝ≥0)} ⊆
            ⋃ n : ℕ, {ω | ((a + (2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω} := by
          intro ω hω
          rw [Set.mem_ofPred_eq, not_le] at hω
          cases hτω : τ ω with
          | top =>
            refine Set.mem_iUnion.mpr ⟨0, ?_⟩
            change ((a + (2 : ℝ≥0)⁻¹ ^ 0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω
            rw [hτω]
            exact le_top
          | coe b =>
            rw [hτω, WithTop.coe_lt_coe] at hω
            have hb : 0 < b - a := tsub_pos_of_lt hω
            have hlim : Tendsto (fun n : ℕ => (2 : ℝ≥0)⁻¹ ^ n) atTop (𝓝 0) :=
              NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2 : ℝ≥0)⁻¹ < 1)
            have hev : ∀ᶠ n : ℕ in atTop, (2 : ℝ≥0)⁻¹ ^ n ≤ b - a :=
              hlim.eventually (Iic_mem_nhds (by simpa using hb))
            obtain ⟨n, hn⟩ := hev.exists
            refine Set.mem_iUnion.mpr ⟨n, ?_⟩
            change ((a + (2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω
            rw [hτω]
            exact WithTop.coe_le_coe.mpr (by
              calc a + (2 : ℝ≥0)⁻¹ ^ n ≤ a + (b - a) := by gcongr
                _ = b := add_tsub_cancel_of_le hω.le)
        refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
        rw [← hsurv]
        refine hgt _ ?_
        rw [hr0]
        exact WithTop.coe_lt_coe.mpr (lt_add_of_pos_right a (by positivity))
    filter_upwards [hle] with ω hω r hr
    exact lt_of_lt_of_le hpos₀ (hanti (hr.trans hω))
  · have hlt_ae : ∀ᵐ ω ∂P, τ ω < r₀ := by
      have hzero : P {ω | r₀ ≤ τ ω} = 0 := by
        rw [← hsurv]
        exact le_antisymm (le_of_not_gt hpos₀) zero_le
      rw [ae_iff]
      have hset : {ω | ¬ τ ω < r₀} = {ω | r₀ ≤ τ ω} := by
        ext ω; simp
      rw [hset]
      exact hzero
    filter_upwards [hlt_ae] with ω hω r hr
    exact hlt r (hr.trans_lt hω)

end InducedTargets

section AbstractCompensatorLemmas

variable {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {Q : Measure Ω₁} [IsProbabilityMeasure Q]
  {𝓖 : Filtration ℝ≥0 m₁}

/-- The stopped value `(min t σ).untopD 0` is at most `t`. -/
private lemma untopD_min_le (t : ℝ≥0) (x : WithTop ℝ≥0) :
    WithTop.untopD (0 : ℝ≥0) (min (t : WithTop ℝ≥0) x) ≤ t := by
  cases h : min (t : WithTop ℝ≥0) x with
  | top =>
      exfalso
      have hle : (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := by
        rw [← h]; exact min_le_left _ _
      exact WithTop.not_top_le_coe t hle
  | coe a =>
      have hle : (a : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := by
        rw [← h]; exact min_le_left _ _
      rw [WithTop.untopD_coe]
      exact WithTop.coe_le_coe.mp hle

/-- The coercion of `(min t x).untopD 0` back to `WithTop ℝ≥0` is `min t x`. -/
private lemma coe_untopD_min (t : ℝ≥0) (x : WithTop ℝ≥0) :
    (((WithTop.untopD (0 : ℝ≥0) (min (t : WithTop ℝ≥0) x)) : ℝ≥0) : WithTop ℝ≥0) =
      min (t : WithTop ℝ≥0) x := by
  cases h : min (t : WithTop ℝ≥0) x with
  | top =>
      exfalso
      have hle : (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) := by
        rw [← h]; exact min_le_left _ _
      exact WithTop.not_top_le_coe t hle
  | coe a =>
      rw [WithTop.untopD_coe]

/-- An indicator of `Ici r` is right-continuous. -/
private lemma isRightContinuous_indicator_Ici (r : ℝ≥0) :
    IsRightContinuous fun t : ℝ≥0 => (Set.Ici r).indicator (fun _ => (1 : ℝ)) t := by
  intro t₀
  change Tendsto (fun t : ℝ≥0 => (Set.Ici r).indicator (fun _ => (1 : ℝ)) t) (𝓝[>] t₀)
    (𝓝 ((Set.Ici r).indicator (fun _ => (1 : ℝ)) t₀))
  by_cases h : r ≤ t₀
  · have hev : ∀ᶠ t in 𝓝[>] t₀, r ≤ t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact h.trans ht.le
    have hfun : (fun t : ℝ≥0 => (Set.Ici r).indicator (fun _ => (1 : ℝ)) t)
        =ᶠ[𝓝[>] t₀] fun _ => (1 : ℝ) := by
      filter_upwards [hev] with t ht
      simp [Set.indicator, ht]
    have htgt : (Set.Ici r).indicator (fun _ => (1 : ℝ)) t₀ = 1 := by
      simp [Set.indicator, h]
    rw [htgt]
    exact Tendsto.congr' hfun.symm tendsto_const_nhds
  · have hlt : t₀ < r := lt_of_not_ge h
    have hmem : Set.Iio r ∈ 𝓝 t₀ := isOpen_Iio.mem_nhds hlt
    have hev : ∀ᶠ t in 𝓝[>] t₀, t < r := nhdsWithin_le_nhds hmem
    have hfun : (fun t : ℝ≥0 => (Set.Ici r).indicator (fun _ => (1 : ℝ)) t)
        =ᶠ[𝓝[>] t₀] fun _ => (0 : ℝ) := by
      filter_upwards [hev] with t ht
      simp [Set.indicator, not_le.mpr ht]
    have htgt : (Set.Ici r).indicator (fun _ => (1 : ℝ)) t₀ = 0 := by
      simp [Set.indicator, not_le.mpr hlt]
    rw [htgt]
    exact Tendsto.congr' hfun.symm tendsto_const_nhds

/-- For a stopping time `σ`, the process `t ↦ g ((min t σ).untopD 0)` is strongly predictable. -/
private lemma isStronglyPredictable_stoppedValue_untopD
    {σ : Ω₁ → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓖 σ)
    {g : ℝ≥0 → ℝ} (hg : Measurable g) :
    IsStronglyPredictable 𝓖
      (fun (t : ℝ≥0) (ω : Ω₁) => g ((min (t : WithTop ℝ≥0) (σ ω)).untopD 0)) := by
  let Z : ℝ≥0 → Ω₁ → ℝ≥0 :=
    fun t ω => WithTop.untopD (0 : ℝ≥0) (min (t : WithTop ℝ≥0) (σ ω))
  have hZ_adapted : Adapted 𝓖 Z := by
    intro t
    refine measurable_of_Iic (fun r => ?_)
    change MeasurableSet[𝓖 t] {ω : Ω₁ | Z t ω ≤ r}
    by_cases hrt : r < t
    · have hset : {ω : Ω₁ | Z t ω ≤ r} = {ω : Ω₁ | σ ω ≤ (r : WithTop ℝ≥0)} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        constructor
        · intro hle
          have hle' : (↑(Z t ω) : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hle
          rw [show (↑(Z t ω) : WithTop ℝ≥0) = min (t : WithTop ℝ≥0) (σ ω) from
            coe_untopD_min t (σ ω)] at hle'
          by_contra hnot
          have hrσ : (r : WithTop ℝ≥0) < σ ω := lt_of_not_ge hnot
          have hrt' : (r : WithTop ℝ≥0) < (t : WithTop ℝ≥0) := WithTop.coe_lt_coe.mpr hrt
          exact not_le.mpr (lt_min hrt' hrσ) hle'
        · intro hσr
          have hmin : min (t : WithTop ℝ≥0) (σ ω) ≤ (r : WithTop ℝ≥0) :=
            min_le_of_right_le hσr
          rw [← coe_untopD_min t (σ ω), WithTop.coe_le_coe] at hmin
          exact hmin
      rw [hset]
      exact (𝓖.mono hrt.le) _ (hσ r)
    · have hset : {ω : Ω₁ | Z t ω ≤ r} = Set.univ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact (untopD_min_le t (σ ω)).trans (le_of_not_gt hrt)
      rw [hset]
      exact MeasurableSet.univ
  have hZ_strong : StronglyAdapted 𝓖 Z := Adapted.stronglyAdapted hZ_adapted
  have hZ_lc : ∀ ω : Ω₁, IsLeftContinuous fun t : ℝ≥0 => Z t ω := by
    intro ω s
    have hcont : Continuous fun t : ℝ≥0 => min (t : WithTop ℝ≥0) (σ ω) :=
      continuous_min.comp ((WithTop.continuous_coe.comp continuous_id).prodMk continuous_const)
    have hmin : Tendsto (fun t : ℝ≥0 => min (t : WithTop ℝ≥0) (σ ω)) (𝓝[<] s)
        (𝓝 (min (s : WithTop ℝ≥0) (σ ω))) :=
      (hcont.tendsto s).mono_left nhdsWithin_le_nhds
    have hne : min (s : WithTop ℝ≥0) (σ ω) ≠ ⊤ :=
      ne_top_of_le_ne_top (WithTop.coe_ne_top) (min_le_left _ _)
    exact (WithTop.tendsto_untopD (0 : ℝ≥0) hne).comp hmin
  have hZ_pred : IsStronglyPredictable 𝓖 Z :=
    isStronglyPredictable_of_isLeftContinuous hZ_strong hZ_lc
  have hmeasZ : Measurable[𝓖.predictable] (Function.uncurry Z) := hZ_pred.measurable
  have hg_strong : StronglyMeasurable g := hg.stronglyMeasurable
  exact hg_strong.comp_measurable hmeasZ

omit [IsProbabilityMeasure Q] in
/-- An increasing process with an integrable limit has integrable values. -/
private lemma integrable_of_isIncreasingProcess_of_hasIntegrableLimit
    {𝓖 : Filtration ℝ≥0 m₁} {A : ℝ≥0 → Ω₁ → ℝ}
    (hA : IsIncreasingProcess 𝓖 A) (hint : HasIntegrableLimit Q A) (t : ℝ≥0) :
    Integrable (A t) Q := by
  have hmeasM : Measurable (A t) := (hA.adapted t).mono (𝓖.le t) le_rfl
  have hmeas : AEStronglyMeasurable (A t) Q := hmeasM.aestronglyMeasurable
  have hnn : 0 ≤ᵐ[Q] A t := Eventually.of_forall fun ω => by
    have h0 : A 0 ω = 0 := hA.zero ω
    simpa [h0] using hA.mono ω zero_le
  have hle : ∫⁻ ω, ENNReal.ofReal (A t ω) ∂Q ≤ ∫⁻ ω, terminalValue A ω ∂Q :=
    lintegral_mono fun ω => le_iSup (fun s : ℝ≥0 => ENNReal.ofReal (A s ω)) t
  have hne : ∫⁻ ω, ENNReal.ofReal (A t ω) ∂Q ≠ ∞ :=
    ne_top_of_le_ne_top hint.ne hle
  exact (lintegral_ofReal_ne_top_iff_integrable hmeas hnn).mp hne

/-- An increasing process with an integrable limit is dominated almost surely at every time by a
single integrable function. -/
private lemma exists_integrable_bound_of_isIncreasingProcess
    {𝓖 : Filtration ℝ≥0 m₁} {A : ℝ≥0 → Ω₁ → ℝ}
    (hA : IsIncreasingProcess 𝓖 A) (hint : HasIntegrableLimit Q A) :
    ∃ D : Ω₁ → ℝ, Integrable D Q ∧ ∀ t, ∀ᵐ ω ∂Q, |A t ω| ≤ D ω := by
  let f : Ω₁ → ℝ≥0∞ := fun ω => ⨆ n : ℕ, ENNReal.ofReal (A n ω)
  have hmeas_n : ∀ n : ℕ, Measurable fun ω => A n ω :=
    fun n => (hA.adapted n).mono (𝓖.le n) le_rfl
  have hf_meas : Measurable f :=
    Measurable.iSup fun n => ENNReal.measurable_ofReal.comp (hmeas_n n)
  have hf_ne : ∫⁻ ω, f ω ∂Q ≠ ∞ := by
    have hle : ∫⁻ ω, f ω ∂Q ≤ ∫⁻ ω, terminalValue A ω ∂Q := by
      refine lintegral_mono fun ω => ?_
      exact iSup_le fun n => le_iSup (fun t : ℝ≥0 => ENNReal.ofReal (A t ω)) (n : ℝ≥0)
    exact ne_top_of_le_ne_top hint.ne hle
  have hD1 : Integrable (fun ω => (f ω).toReal) Q :=
    integrable_toReal_of_lintegral_ne_top hf_meas.aemeasurable hf_ne
  refine ⟨fun ω => 1 + (f ω).toReal, (integrable_const 1).add hD1, ?_⟩
  have hf_lt : ∀ᵐ ω ∂Q, f ω < ∞ := ae_lt_top hf_meas hf_ne
  intro t
  filter_upwards [hf_lt] with ω hfin
  have hA0 : 0 ≤ A t ω := by
    have h0 : A 0 ω = 0 := hA.zero ω
    simpa [h0] using hA.mono ω zero_le
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have ht_le : A t ω ≤ A n ω := hA.mono ω (by exact_mod_cast hn)
  have hAn_le : A n ω ≤ (f ω).toReal := by
    have hle : ENNReal.ofReal (A n ω) ≤ f ω := le_iSup (fun n : ℕ => ENNReal.ofReal (A n ω)) n
    have hAn0 : 0 ≤ A n ω := hA0.trans ht_le
    have hle' : (ENNReal.ofReal (A n ω)).toReal ≤ (f ω).toReal :=
      ENNReal.toReal_mono hfin.ne hle
    rwa [ENNReal.toReal_ofReal hAn0] at hle'
  have hnonneg : 0 ≤ 1 + (f ω).toReal := by positivity
  rw [abs_of_nonneg hA0]
  exact ht_le.trans (by linarith)

/-- A uniformly dominated, integrable, right-continuous process which is constant after a random
time `σ` and has mean zero is a martingale, under the hypothesis that events of `𝓖 s` decide
`{u < σ}`. -/
private lemma martingale_of_ae_constant_after_stopped
    {σ : Ω₁ → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓖 σ)
    {N : ℝ≥0 → Ω₁ → ℝ}
    (hN_int : ∀ t, Integrable (N t) Q)
    (hD : ∃ D : Ω₁ → ℝ, Integrable D Q ∧ ∀ t, ∀ᵐ ω ∂Q, |N t ω| ≤ D ω)
    (hN_adapt : StronglyAdapted 𝓖 N)
    (hN_rc : ∀ᵐ ω ∂Q, IsRightContinuous fun t => N t ω)
    (hN_const : ∀ ω, ∀ s t : ℝ≥0, σ ω ≤ (s : WithTop ℝ≥0) → s ≤ t → N t ω = N s ω)
    (hN_mean : ∀ t, ∫ ω, N t ω ∂Q = 0)
    (hH : ∀ s u : ℝ≥0, s < u → ∀ E : Set Ω₁, MeasurableSet[𝓖 s] E →
      Q (E ∩ {ω | (u : WithTop ℝ≥0) < σ ω}) = 0 ∨
      Q ({ω | (u : WithTop ℝ≥0) < σ ω} \ E) = 0) :
    Martingale N 𝓖 Q := by
  refine ⟨hN_adapt, fun s t hst => ?_⟩
  by_cases heq : s = t
  · subst t
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (𝓖.le s) (hN_adapt s) (hN_int s))
  · have hlt : s < t := lt_of_le_of_ne hst heq
    have hset_int_eq : ∀ (u : ℝ≥0), s < u → u ≤ t → ∀ E : Set Ω₁, MeasurableSet[𝓖 s] E →
        ∫ x in E, N t x ∂Q = ∫ x in E, N u x ∂Q := by
      intro u hsu hut E hE
      have hEamb : MeasurableSet E := (𝓖.le s) E hE
      have hAmeas : MeasurableSet {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω} := by
        have hle : MeasurableSet[𝓖 u] {ω : Ω₁ | σ ω ≤ (u : WithTop ℝ≥0)} := hσ u
        have hamb : MeasurableSet {ω : Ω₁ | σ ω ≤ (u : WithTop ℝ≥0)} := (𝓖.le u) _ hle
        have hcompl : MeasurableSet ({ω : Ω₁ | σ ω ≤ (u : WithTop ℝ≥0)}ᶜ) :=
          MeasurableSet.compl hamb
        convert hcompl using 1
        ext ω
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
        exact lt_iff_not_ge
      have hFmeas : MeasurableSet (E ∩ {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω}) :=
        hEamb.inter hAmeas
      have hdiff_eq : ∫ x in E, (N t x - N u x) ∂Q =
          ∫ x in E ∩ {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω}, (N t x - N u x) ∂Q := by
        have hind : E.indicator (fun x => N t x - N u x) =
            (E ∩ {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω}).indicator (fun x => N t x - N u x) := by
          funext x
          rw [Set.indicator_apply, Set.indicator_apply]
          by_cases hxE : x ∈ E
          · by_cases hxA : (u : WithTop ℝ≥0) < σ x
            · have hxI : x ∈ E ∩ {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω} := ⟨hxE, hxA⟩
              simp only [hxE, hxI, ite_true]
            · have hxI : x ∉ E ∩ {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω} := by
                intro h; exact hxA h.2
              have hle : σ x ≤ (u : WithTop ℝ≥0) := le_of_not_gt hxA
              have hzero : N t x - N u x = 0 := by
                rw [hN_const x u t hle hut, sub_self]
              simp only [hxE, hxI, ite_true, ite_false, hzero]
          · have hxI : x ∉ E ∩ {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω} := fun h => hxE h.1
            simp only [hxE, hxI, ite_false]
        rw [← integral_indicator hEamb, ← integral_indicator hFmeas]
        exact congrArg (fun f => ∫ x, f x ∂Q) hind
      have hFint : ∫ x in E ∩ {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω}, (N t x - N u x) ∂Q = 0 := by
        rcases hH s u hsu E hE with hnull | hnull
        · refine setIntegral_eq_zero_of_ae_eq_zero ?_
          have hcompl : ∀ᵐ x ∂Q, x ∉ (E ∩ {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω}) := by
            rw [ae_iff]
            rw [show {a : Ω₁ | ¬ a ∉ (E ∩ {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω})} =
                E ∩ {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω} by
              ext a
              simp only [Set.mem_ofPred_eq, not_not, Set.mem_inter_iff]]
            exact hnull
          filter_upwards [hcompl] with x hx hxmem
          exact absurd hxmem hx
        · let F : Set Ω₁ := E ∩ {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω}
          have hsub : F ⊆ {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω} := Set.inter_subset_right
          have hAamb : NullMeasurableSet {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω} Q :=
            hAmeas.nullMeasurableSet
          have h' : ∀ᵐ x ∂Q, x ∈ {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω} \ F → N t x - N u x = 0 := by
            have hcompl : ∀ᵐ x ∂Q, x ∉ ({ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω} \ E) := by
              rw [ae_iff]
              rw [show {a : Ω₁ | ¬ a ∉ ({ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω} \ E)} =
                  {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω} \ E by
                ext a
                simp only [Set.mem_ofPred_eq, not_not]]
              exact hnull
            filter_upwards [hcompl] with x hx hxmem
            exact absurd ⟨hxmem.1, fun hxE => hxmem.2 ⟨hxE, hxmem.1⟩⟩ hx
          have heq_int := setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
            (μ := Q) (f := fun x => N t x - N u x) hAamb hsub h'
          have hind : (fun x : Ω₁ => (if x ∈ {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω}
              then N t x - N u x else 0)) = fun x => N t x - N u x := by
            funext x
            by_cases hx : (u : WithTop ℝ≥0) < σ x
            · have hx' : x ∈ {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω} := hx
              simp only [hx', ite_true]
            · have hx' : x ∉ {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω} := by simpa using hx
              have hle : σ x ≤ (u : WithTop ℝ≥0) := le_of_not_gt hx
              have hzero : N t x - N u x = 0 := by
                rw [hN_const x u t hle hut, sub_self]
              simp only [hx', ite_false, hzero]
          have hzero : ∫ x, N t x - N u x ∂Q = 0 := by
            rw [integral_sub (hN_int t) (hN_int u), hN_mean t, hN_mean u, sub_self]
          have hindicator : ∫ x, (if x ∈ {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω}
              then N t x - N u x else 0) ∂Q =
              ∫ x in {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω}, (N t x - N u x) ∂Q := by
            have hfun : (fun x : Ω₁ => if x ∈ {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω}
                then N t x - N u x else 0) =
                ({ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω}.indicator (fun x => N t x - N u x)) := by
              funext x
              exact (Set.indicator_apply {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω}
                (fun x => N t x - N u x) x).symm
            rw [hfun, integral_indicator hAmeas]
          calc ∫ x in F, (N t x - N u x) ∂Q
              = ∫ x in {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω}, (N t x - N u x) ∂Q := heq_int.symm
            _ = ∫ x, (if x ∈ {ω : Ω₁ | (u : WithTop ℝ≥0) < σ ω}
                  then N t x - N u x else 0) ∂Q := hindicator.symm
            _ = ∫ x, N t x - N u x ∂Q := by rw [hind]
            _ = 0 := hzero
      have hsub_int : ∫ x in E, (N t x - N u x) ∂Q = 0 := by
        rw [hdiff_eq, hFint]
      rw [integral_sub (hN_int t).integrableOn (hN_int u).integrableOn] at hsub_int
      exact sub_eq_zero.mp hsub_int
    -- Approximate `s` from the right by `u n`
    let u : ℕ → ℝ≥0 := fun n => s + (t - s) * ((2 : ℝ≥0)⁻¹) ^ n
    have hts : 0 < t - s := tsub_pos_of_lt hlt
    have hu_pos : ∀ n, 0 < (t - s) * ((2 : ℝ≥0)⁻¹) ^ n := by
      intro n
      have hpow : 0 < ((2 : ℝ≥0)⁻¹) ^ n := by positivity
      positivity
    have hsu : ∀ n, s < u n := fun n => lt_add_of_pos_right s (hu_pos n)
    have hut : ∀ n, u n ≤ t := by
      intro n
      have hpow_le : ((2 : ℝ≥0)⁻¹) ^ n ≤ 1 := by
        exact pow_le_one₀ (by positivity) (by norm_num)
      have hmul : (t - s) * ((2 : ℝ≥0)⁻¹) ^ n ≤ t - s := by
        simpa [mul_one] using mul_le_mul_of_nonneg_left hpow_le hts.le
      calc s + (t - s) * ((2 : ℝ≥0)⁻¹) ^ n ≤ s + (t - s) := by gcongr
        _ = t := add_tsub_cancel_of_le hst
    have hu_tendsto : Tendsto u atTop (𝓝 s) := by
      have hpow : Tendsto (fun n : ℕ => ((2 : ℝ≥0)⁻¹) ^ n) atTop (𝓝 0) :=
        NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (2 : ℝ≥0)⁻¹ < 1)
      have hmul : Tendsto (fun n : ℕ => (t - s) * ((2 : ℝ≥0)⁻¹) ^ n) atTop (𝓝 0) := by
        simpa using Tendsto.const_mul (t - s) hpow
      have hadd : Tendsto (fun n : ℕ => s + (t - s) * ((2 : ℝ≥0)⁻¹) ^ n) atTop (𝓝 (s + 0)) :=
        tendsto_const_nhds.add hmul
      simpa [u, add_zero] using hadd
    have hu_within : Tendsto u atTop (𝓝[>] s) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hu_tendsto, ?_⟩
      exact Eventually.of_forall fun n => hsu n
    -- Integrability and domination
    obtain ⟨D, hDint, hDbound⟩ := hD
    have hDnonneg : ∀ᵐ ω ∂Q, 0 ≤ D ω := by
      filter_upwards [hDbound 0] with ω hω
      exact (abs_nonneg _).trans hω
    have hEmeas_ss : ∀ E : Set Ω₁, MeasurableSet[𝓖 s] E → MeasurableSet E :=
      fun E hE => (𝓖.le s) E hE
    have h_forall_E : ∀ E : Set Ω₁, MeasurableSet[𝓖 s] E → Q E < ∞ →
        ∫ x in E, N s x ∂Q = ∫ x in E, N t x ∂Q := by
      intro E hE _
      have hEamb : MeasurableSet E := hEmeas_ss E hE
      have hFmeas : ∀ n, AEStronglyMeasurable (E.indicator (N (u n))) Q := by
        intro n
        exact (hN_int (u n)).indicator hEamb |>.aestronglyMeasurable
      have hbound : ∀ n, ∀ᵐ a ∂Q, ‖E.indicator (N (u n)) a‖ ≤ D a := by
        intro n
        filter_upwards [hDbound (u n), hDnonneg] with a ha hD0a
        by_cases haE : a ∈ E
        · simp [Set.indicator, haE, Real.norm_eq_abs, ha]
        · simp [Set.indicator, haE, hD0a]
      have hlim : ∀ᵐ a ∂Q, Tendsto (fun n => E.indicator (N (u n)) a) atTop
          (𝓝 (E.indicator (N s) a)) := by
        filter_upwards [hN_rc] with a hrc
        by_cases ha : a ∈ E
        · have hlim_n : Tendsto (fun n : ℕ => N (u n) a) atTop (𝓝 (N s a)) :=
            (hrc s).tendsto.comp hu_within
          simpa [Set.indicator, ha] using hlim_n
        · simp [Set.indicator, ha]
      have hdom := tendsto_integral_of_dominated_convergence (μ := Q) (F := fun n => E.indicator (N (u n)))
        (f := E.indicator (N s)) (bound := D) hFmeas hDint hbound hlim
      have hconst : (fun n : ℕ => ∫ a, E.indicator (N (u n)) a ∂Q) = fun _ => ∫ x in E, N t x ∂Q := by
        funext n
        rw [integral_indicator hEamb, hset_int_eq (u n) (hsu n) (hut n) E hE]
      rw [hconst] at hdom
      have hlim_val : Tendsto (fun _ : ℕ => ∫ x in E, N t x ∂Q) atTop
          (𝓝 (∫ x in E, N s x ∂Q)) := by
        simpa [integral_indicator hEamb] using hdom
      exact (tendsto_const_nhds_iff.mp hlim_val).symm
    have hcond := ae_eq_condExp_of_forall_setIntegral_eq (μ := Q) (m := 𝓖 s) (m₀ := m₁) (𝓖.le s)
      (f := N t) (g := N s) (hN_int t)
      (fun E hE _ => (hN_int s).integrableOn)
      (fun E hE hEfin => h_forall_E E hE hEfin)
      (hN_adapt s).aestronglyMeasurable
    exact hcond.symm

end AbstractCompensatorLemmas

section InducedCompensator

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  {τ : Ω → WithTop ℝ≥0} {χ : Ω → S}

private noncomputable abbrev nodeLaw (P : Measure Ω) (τ : Ω → WithTop ℝ≥0) (χ : Ω → S) :
    Measure (WithTop ℝ≥0 × S) :=
  P.map fun ω ↦ (τ ω, χ ω)

private noncomputable def nodeSurv (μ : Measure (WithTop ℝ≥0 × S)) (r : WithTop ℝ≥0) : ℝ≥0∞ :=
  μ (Set.Ici r ×ˢ Set.univ)

private noncomputable def nodeDens (μ : Measure (WithTop ℝ≥0 × S)) (p : WithTop ℝ≥0 × S) : ℝ≥0∞ :=
  (nodeSurv μ p.1)⁻¹

private noncomputable def nodeG (μ : Measure (WithTop ℝ≥0 × S)) (B : Set S) (s : ℝ≥0) : ℝ :=
  (∫⁻ p in Set.Ioc (0 : WithTop ℝ≥0) (s : WithTop ℝ≥0) ×ˢ B, nodeDens μ p ∂μ).toReal

private noncomputable def nodeToFin (p : WithTop ℝ≥0 × S) : ℝ≥0 × S :=
  (p.1.untopD 0, p.2)

private noncomputable def nodeWeight (μ : Measure (WithTop ℝ≥0 × S)) (τ : Ω → WithTop ℝ≥0) (ω : Ω)
    (p : WithTop ℝ≥0 × S) : ℝ≥0∞ :=
  if 0 < p.1 ∧ p.1 < ⊤ ∧ p.1 ≤ τ ω then nodeDens μ p else 0

private noncomputable def nodeGood (μ : Measure (WithTop ℝ≥0 × S)) (τ : Ω → WithTop ℝ≥0) : Set Ω :=
  {ω | ∀ r ≤ τ ω, 0 < nodeSurv μ r}

private noncomputable def nodeEta (μ : Measure (WithTop ℝ≥0 × S)) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    Measure (ℝ≥0 × S) :=
  if ω ∈ nodeGood μ τ then (μ.withDensity (nodeWeight μ τ ω)).map nodeToFin else 0

private lemma nodeSurv_antitone (μ : Measure (WithTop ℝ≥0 × S)) :
    Antitone (nodeSurv μ) := by
  intro r s hrs
  refine measure_mono ?_
  intro p hp
  exact ⟨hrs.trans hp.1, hp.2⟩

private lemma nodeSurv_measurable (μ : Measure (WithTop ℝ≥0 × S)) :
    Measurable (nodeSurv μ) :=
  (nodeSurv_antitone μ).measurable

private lemma nodeDens_measurable (μ : Measure (WithTop ℝ≥0 × S)) :
    Measurable (nodeDens μ) := by
  change Measurable fun p : WithTop ℝ≥0 × S => (nodeSurv μ p.1)⁻¹
  exact ((nodeSurv_measurable μ).comp measurable_fst).inv

private lemma nodeG_measurable (μ : Measure (WithTop ℝ≥0 × S)) {B : Set S} (hB : MeasurableSet B) :
    Measurable (nodeG μ B) := by
  let ν : Measure (WithTop ℝ≥0 × S) := μ.withDensity (nodeDens μ)
  have hEq : (fun s : ℝ≥0 => (∫⁻ p in Set.Ioc (0 : WithTop ℝ≥0) (s : WithTop ℝ≥0) ×ˢ B,
      nodeDens μ p ∂μ).toReal) =
      fun s : ℝ≥0 => (ν (Set.Ioc (0 : WithTop ℝ≥0) (s : WithTop ℝ≥0) ×ˢ B)).toReal := by
    funext s
    rw [withDensity_apply _ (measurableSet_Ioc.prod hB)]
  change Measurable (fun s : ℝ≥0 => (∫⁻ p in Set.Ioc (0 : WithTop ℝ≥0) (s : WithTop ℝ≥0) ×ˢ B,
      nodeDens μ p ∂μ).toReal)
  rw [hEq]
  refine ENNReal.measurable_toReal.comp (Monotone.measurable ?_)
  intro s t hst
  refine measure_mono ?_
  intro p hp
  exact ⟨⟨hp.1.1, hp.1.2.trans (WithTop.coe_le_coe.mpr hst)⟩, hp.2⟩

private lemma nodeToFin_measurable : Measurable (nodeToFin (S := S)) := by
  change Measurable fun p : WithTop ℝ≥0 × S => (p.1.untopD 0, p.2)
  exact (measurable_fst.untopD 0).prodMk measurable_snd

private lemma nodeWeight_measurable (μ : Measure (WithTop ℝ≥0 × S)) {τ : Ω → WithTop ℝ≥0}
    (hτ : Measurable τ) :
    Measurable (Function.uncurry (nodeWeight μ τ)) := by
  have hset : MeasurableSet {q : Ω × (WithTop ℝ≥0 × S) |
      0 < q.2.1 ∧ q.2.1 < ⊤ ∧ q.2.1 ≤ τ q.1} := by
    have h1 : Measurable fun q : Ω × (WithTop ℝ≥0 × S) => q.2.1 :=
      measurable_fst.comp measurable_snd
    have h2 : Measurable fun q : Ω × (WithTop ℝ≥0 × S) => τ q.1 :=
      hτ.comp measurable_fst
    exact (measurableSet_lt measurable_const h1).inter
      ((measurableSet_lt h1 measurable_const).inter (measurableSet_le h1 h2))
  have hdens : Measurable fun q : Ω × (WithTop ℝ≥0 × S) => nodeDens μ q.2 :=
    (nodeDens_measurable μ).comp measurable_snd
  exact Measurable.ite hset hdens measurable_const

omit [IsProbabilityMeasure P] in
private lemma nodeWeight_measurable_completion (hτ : Measurable τ) :
    @Measurable (NullMeasurableSpace Ω P × (WithTop ℝ≥0 × S)) ℝ≥0∞
      (@Prod.instMeasurableSpace (NullMeasurableSpace Ω P) (WithTop ℝ≥0 × S)
        (@NullMeasurableSpace.instMeasurableSpace Ω m P)
        (inferInstance : MeasurableSpace (WithTop ℝ≥0 × S)))
      inferInstance
      (Function.uncurry (nodeWeight (nodeLaw P τ χ) τ)) := by
  have hm : @Measurable (Ω × (WithTop ℝ≥0 × S)) ℝ≥0∞
      (@Prod.instMeasurableSpace Ω (WithTop ℝ≥0 × S) m
        (inferInstance : MeasurableSpace (WithTop ℝ≥0 × S)))
      inferInstance
      (Function.uncurry (nodeWeight (nodeLaw P τ χ) τ)) :=
    nodeWeight_measurable (nodeLaw P τ χ) hτ
  have hle : @Prod.instMeasurableSpace Ω (WithTop ℝ≥0 × S) m
        (inferInstance : MeasurableSpace (WithTop ℝ≥0 × S)) ≤
      @Prod.instMeasurableSpace (NullMeasurableSpace Ω P) (WithTop ℝ≥0 × S)
        (@NullMeasurableSpace.instMeasurableSpace Ω m P)
        (inferInstance : MeasurableSpace (WithTop ℝ≥0 × S)) := by
    change m.prod (inferInstance : MeasurableSpace (WithTop ℝ≥0 × S)) ≤
      (@NullMeasurableSpace.instMeasurableSpace Ω m P).prod
        (inferInstance : MeasurableSpace (WithTop ℝ≥0 × S))
    rw [MeasurableSpace.prod, MeasurableSpace.prod]
    exact sup_le_sup
      (MeasurableSpace.comap_mono (g := Prod.fst)
        (le_eventuallyMeasurableSpace (m := m) (l := ae P)))
      le_rfl
  exact hm.mono hle le_rfl

private lemma nodeEta_measurable (hτ : Measurable τ) (hχ : Measurable χ) :
    Measurable (fun ω : NullMeasurableSpace Ω P => nodeEta (nodeLaw P τ χ) τ ω) := by
  let G : Set Ω := nodeGood (nodeLaw P τ χ) τ
  have hGc : P Gᶜ = 0 := by
    have hae := ae_forall_le_measure_Ici_pos (P := P) hτ hχ
    rw [ae_iff] at hae
    have hset : {ω : Ω | ¬ ∀ r ≤ τ ω, 0 < nodeSurv (nodeLaw P τ χ) r} = Gᶜ := by
      ext ω
      simp [G, nodeGood]
    rw [← hset]
    simpa [nodeSurv] using hae
  have hG : @MeasurableSet (NullMeasurableSpace Ω P)
      (@NullMeasurableSpace.instMeasurableSpace Ω m P) G :=
    NullMeasurableSet.of_compl (NullMeasurableSet.of_null hGc)
  have hwd : @Measurable (NullMeasurableSpace Ω P) (Measure (WithTop ℝ≥0 × S))
      (@NullMeasurableSpace.instMeasurableSpace Ω m P) inferInstance
      (fun ω : NullMeasurableSpace Ω P =>
        (nodeLaw P τ χ).withDensity (nodeWeight (nodeLaw P τ χ) τ ω)) :=
    @measurable_withDensity (WithTop ℝ≥0 × S) inferInstance (nodeLaw P τ χ)
      (NullMeasurableSpace Ω P) (@NullMeasurableSpace.instMeasurableSpace Ω m P)
      (f := fun ω p => nodeWeight (nodeLaw P τ χ) τ ω p)
      (by infer_instance)
      (nodeWeight_measurable_completion (P := P) (τ := τ) (χ := χ) hτ)
  have hmap : Measurable fun ω : NullMeasurableSpace Ω P =>
      ((nodeLaw P τ χ).withDensity (nodeWeight (nodeLaw P τ χ) τ ω)).map nodeToFin :=
    (Measure.measurable_map nodeToFin nodeToFin_measurable).comp hwd
  have hite : @Measurable (NullMeasurableSpace Ω P) (Measure (ℝ≥0 × S))
      (@NullMeasurableSpace.instMeasurableSpace Ω m P) inferInstance
      (fun ω : NullMeasurableSpace Ω P =>
        if ω ∈ G then
          ((nodeLaw P τ χ).withDensity (nodeWeight (nodeLaw P τ χ) τ ω)).map nodeToFin else 0) :=
    Measurable.ite hG hmap measurable_const
  change @Measurable (NullMeasurableSpace Ω P) (Measure (ℝ≥0 × S))
      (@NullMeasurableSpace.instMeasurableSpace Ω m P) inferInstance
      (fun ω : NullMeasurableSpace Ω P => nodeEta (nodeLaw P τ χ) τ ω)
  exact hite

omit [MeasurableSpace S] in
private lemma nodeToFin_preimage_ioc (t : ℝ≥0) (B : Set S) :
    nodeToFin (S := S) ⁻¹' (Set.Ioc (0 : ℝ≥0) t ×ˢ B) =
      Set.Ioc (0 : WithTop ℝ≥0) (t : WithTop ℝ≥0) ×ˢ B := by
  ext p
  rcases p with ⟨r, s⟩
  cases r with
  | top =>
    constructor
    · intro h
      exact absurd h.1.1 (lt_irrefl 0)
    · intro h
      exact absurd h.1.2 (WithTop.not_top_le_coe t)
  | coe a =>
    simp only [nodeToFin, Set.mem_preimage, Set.mem_prod, Set.mem_Ioc]
    rw [WithTop.untopD_coe]
    rw [show (0 : WithTop ℝ≥0) = ((0 : ℝ≥0) : WithTop ℝ≥0) from rfl,
      WithTop.coe_lt_coe, WithTop.coe_le_coe]

omit [MeasurableSpace S] in
private lemma nodeToFin_preimage_zero :
    nodeToFin (S := S) ⁻¹' (({0} : Set ℝ≥0) ×ˢ Set.univ) =
      {p : WithTop ℝ≥0 × S | p.1 = 0 ∨ p.1 = ⊤} := by
  ext p
  rcases p with ⟨r, s⟩
  cases r with
  | top => simp [nodeToFin]
  | coe a =>
    simp only [nodeToFin, Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_univ, and_true, Set.mem_ofPred_eq]
    rw [WithTop.untopD_coe]
    rw [show (0 : WithTop ℝ≥0) = ((0 : ℝ≥0) : WithTop ℝ≥0) from rfl]
    simp only [WithTop.coe_eq_coe, WithTop.coe_ne_top, or_false]

private lemma nodeEta_apply_ioc (μ : Measure (WithTop ℝ≥0 × S)) (τ : Ω → WithTop ℝ≥0)
    (ω : Ω) {t : ℝ≥0} {B : Set S} (hB : MeasurableSet B) :
    nodeEta μ τ ω (Set.Ioc 0 t ×ˢ B) =
      if ω ∈ nodeGood μ τ then
        ∫⁻ p in Set.Ioc (0 : WithTop ℝ≥0) (min (t : WithTop ℝ≥0) (τ ω)) ×ˢ B,
          nodeDens μ p ∂μ
      else 0 := by
  by_cases hω : ω ∈ nodeGood μ τ
  · rw [ite_eq_left hω]
    simp only [nodeEta, ite_eq_left hω]
    let S0 : Set (WithTop ℝ≥0 × S) :=
      Set.Ioc (0 : WithTop ℝ≥0) (t : WithTop ℝ≥0) ×ˢ B
    let T : Set (WithTop ℝ≥0 × S) := {p | p.1 ≤ τ ω}
    have hS0meas : MeasurableSet S0 := measurableSet_Ioc.prod hB
    have hTmeas : MeasurableSet T := measurableSet_le measurable_fst measurable_const
    rw [Measure.map_apply nodeToFin_measurable (measurableSet_Ioc.prod hB)]
    rw [nodeToFin_preimage_ioc]
    change (μ.withDensity (nodeWeight μ τ ω)) S0 = _
    rw [withDensity_apply _ hS0meas]
    have hEqOn : ∀ p ∈ S0, nodeWeight μ τ ω p = T.indicator (nodeDens μ) p := by
      intro p hp
      have hp1 : 0 < p.1 ∧ p.1 < ⊤ := by
        refine ⟨hp.1.1, ?_⟩
        exact lt_of_le_of_lt hp.1.2 (WithTop.coe_lt_top t)
      by_cases hle : p.1 ≤ τ ω
      · simp [nodeWeight, Set.indicator, T, hp1.1, hp1.2, hle]
      · simp [nodeWeight, Set.indicator, T, hle]
    rw [setLIntegral_congr_fun hS0meas hEqOn]
    rw [setLIntegral_indicator hTmeas (nodeDens μ)]
    have hset : T ∩ S0 = Set.Ioc (0 : WithTop ℝ≥0) (min (t : WithTop ℝ≥0) (τ (show Ω from ω))) ×ˢ B := by
      ext p
      simp only [T, S0, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioc]
      constructor
      · rintro ⟨hpτ, hpS⟩
        exact ⟨⟨hpS.1.1, (le_min hpS.1.2 hpτ)⟩, hpS.2⟩
      · rintro ⟨hpI, hBp⟩
        exact ⟨(le_min_iff.mp hpI.2).2, ⟨⟨hpI.1, (le_min_iff.mp hpI.2).1⟩, hBp⟩⟩
    exact setLIntegral_congr (by simp [hset])
  · simp [nodeEta, ite_eq_right hω]

private lemma nodeEta_zero (μ : Measure (WithTop ℝ≥0 × S)) (τ : Ω → WithTop ℝ≥0) (ω : Ω) :
    nodeEta μ τ ω ({0} ×ˢ Set.univ) = 0 := by
  by_cases hω : ω ∈ nodeGood μ τ
  · simp only [nodeEta, ite_eq_left hω]
    rw [Measure.map_apply nodeToFin_measurable (measurableSet_singleton 0 |>.prod MeasurableSet.univ)]
    rw [nodeToFin_preimage_zero]
    have hz : (μ.withDensity (nodeWeight μ τ ω)) {p : WithTop ℝ≥0 × S | p.1 = 0 ∨ p.1 = ⊤} = 0 := by
      have hmeas : MeasurableSet {p : WithTop ℝ≥0 × S | p.1 = 0 ∨ p.1 = ⊤} :=
        (measurable_fst (measurableSet_singleton 0)).union
          (measurable_fst (measurableSet_singleton ⊤))
      rw [withDensity_apply _ hmeas]
      refine setLIntegral_eq_zero hmeas fun p hp => ?_
      rcases hp with hp | hp <;> simp [nodeWeight, hp]
    exact hz
  · simp [nodeEta, ite_eq_right hω]

private lemma nodeEta_finite_ioc (μ : Measure (WithTop ℝ≥0 × S)) [IsProbabilityMeasure μ]
    (τ : Ω → WithTop ℝ≥0) {ω : Ω} (hω : ω ∈ nodeGood μ τ) (t : ℝ≥0) :
    nodeEta μ τ ω (Set.Ioc 0 t ×ˢ Set.univ) < ∞ := by
  rw [nodeEta_apply_ioc μ τ ω MeasurableSet.univ, ite_eq_left hω]
  let u : WithTop ℝ≥0 := min (t : WithTop ℝ≥0) (τ ω)
  change ∫⁻ p in Set.Ioc (0 : WithTop ℝ≥0) u ×ˢ Set.univ, nodeDens μ p ∂μ < ∞
  by_cases hu0 : u = 0
  · have hempty : Set.Ioc (0 : WithTop ℝ≥0) u ×ˢ (Set.univ : Set S) = ∅ := by
      rw [hu0]
      ext p
      simp
    rw [hempty, Measure.restrict_empty]
    simp
  · have hupos : 0 < u := lt_of_le_of_ne (zero_le) (Ne.symm hu0)
    have hule : u ≤ τ ω := min_le_right _ _
    have hsurvpos : 0 < nodeSurv μ u := hω u hule
    have hsurvne : nodeSurv μ u ≠ 0 := ne_of_gt hsurvpos
    have hsurvfin : nodeSurv μ u ≠ ⊤ := by
      have hle1 : nodeSurv μ u ≤ 1 := by
        calc nodeSurv μ u ≤ μ Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := measure_univ
      exact ne_top_of_le_ne_top (by simp) hle1
    have hmeas : MeasurableSet (Set.Ioc (0 : WithTop ℝ≥0) u ×ˢ (Set.univ : Set S)) :=
      measurableSet_Ioc.prod MeasurableSet.univ
    have hbound : ∫⁻ p in Set.Ioc (0 : WithTop ℝ≥0) u ×ˢ (Set.univ : Set S),
        nodeDens μ p ∂μ ≤ (nodeSurv μ u)⁻¹ := by
      calc ∫⁻ p in Set.Ioc (0 : WithTop ℝ≥0) u ×ˢ (Set.univ : Set S), nodeDens μ p ∂μ
          ≤ ∫⁻ p in Set.Ioc (0 : WithTop ℝ≥0) u ×ˢ (Set.univ : Set S),
              (nodeSurv μ u)⁻¹ ∂μ := by
            refine setLIntegral_mono' hmeas fun p hp => ?_
            exact ENNReal.inv_le_inv.mpr (nodeSurv_antitone μ hp.1.2)
        _ = (nodeSurv μ u)⁻¹ * μ (Set.Ioc (0 : WithTop ℝ≥0) u ×ˢ (Set.univ : Set S)) := by
            rw [setLIntegral_const]
        _ ≤ (nodeSurv μ u)⁻¹ * μ Set.univ := by
            gcongr
            exact Set.subset_univ _
        _ = (nodeSurv μ u)⁻¹ := by
            rw [measure_univ, mul_one]
    refine lt_of_le_of_lt hbound ?_
    exact ENNReal.inv_lt_top.mpr hsurvpos

private lemma nodeEta_finite (μ : Measure (WithTop ℝ≥0 × S)) [IsProbabilityMeasure μ]
    (τ : Ω → WithTop ℝ≥0) (ω : Ω) (t : ℝ≥0) :
    nodeEta μ τ ω (Set.Icc 0 t ×ˢ Set.univ) < ∞ := by
  by_cases hω : ω ∈ nodeGood μ τ
  · have hdecomp : Set.Icc (0 : ℝ≥0) t ×ˢ (Set.univ : Set S) =
        ({0} ×ˢ Set.univ) ∪ (Set.Ioc 0 t ×ˢ Set.univ) := by
      ext p
      constructor
      · intro hp
        have hp1 : 0 ≤ p.1 ∧ p.1 ≤ t := by
          simpa using hp.1
        rcases eq_or_lt_of_le hp1.1 with h0 | hgt
        · left
          exact ⟨by simpa using h0.symm, hp.2⟩
        · right
          exact ⟨⟨hgt, hp1.2⟩, hp.2⟩
      · intro hp
        rcases hp with hp | hp
        · rcases hp with ⟨h0, hp2⟩
          simp only [Set.mem_singleton_iff] at h0
          rw [Set.mem_prod]
          refine ⟨?_, hp2⟩
          rw [h0]
          exact ⟨le_rfl, zero_le⟩
        · rcases hp with ⟨⟨hgt, hle⟩, hp2⟩
          rw [Set.mem_prod]
          exact ⟨⟨hgt.le, hle⟩, hp2⟩
    have hdisj : Disjoint ({0} ×ˢ (Set.univ : Set S))
        (Set.Ioc 0 t ×ˢ (Set.univ : Set S)) := by
      rw [Set.disjoint_left]
      intro p hp1 hp2
      rw [Set.mem_prod] at hp1 hp2
      rcases hp1 with ⟨h0, -⟩
      rw [Set.mem_singleton_iff] at h0
      rw [h0] at hp2
      exact absurd hp2.1.1 (lt_irrefl 0)
    rw [hdecomp, measure_union hdisj (measurableSet_Ioc.prod MeasurableSet.univ),
      nodeEta_zero]
    simp only [zero_add]
    exact nodeEta_finite_ioc μ τ hω t
  · simp only [nodeEta, ite_eq_right hω]
    exact ENNReal.zero_lt_top

omit [IsProbabilityMeasure P] in
private lemma nodeSurv_law (hτ : Measurable τ) (hχ : Measurable χ) (r : WithTop ℝ≥0) :
    nodeSurv (nodeLaw P τ χ) r = P {ω | r ≤ τ ω} := by
  rw [nodeSurv, nodeLaw, Measure.map_apply (hτ.prodMk hχ)
    (measurableSet_Ici.prod MeasurableSet.univ)]
  congr 1
  ext ω
  simp [Set.mem_prod]

private lemma nodeEta_lintegral_ioc (hτ : Measurable τ) (hχ : Measurable χ)
    {t : ℝ≥0} {B : Set S} (hB : MeasurableSet B) :
    ∫⁻ ω, nodeEta (nodeLaw P τ χ) τ ω (Set.Ioc 0 t ×ˢ B) ∂P =
      nodeLaw P τ χ (Set.Ioc (0 : WithTop ℝ≥0) (t : WithTop ℝ≥0) ×ˢ B) := by
  let μ : Measure (WithTop ℝ≥0 × S) := nodeLaw P τ χ
  let S0 : Set (WithTop ℝ≥0 × S) :=
    Set.Ioc (0 : WithTop ℝ≥0) (t : WithTop ℝ≥0) ×ˢ B
  let G : Set Ω := nodeGood μ τ
  have hS0meas : MeasurableSet S0 := measurableSet_Ioc.prod hB
  have hmeas : Measurable (fun ω => (τ ω, χ ω)) := hτ.prodMk hχ
  have hGc : P Gᶜ = 0 := by
    have hae := ae_forall_le_measure_Ici_pos (P := P) hτ hχ
    rw [ae_iff] at hae
    have hset : {ω : Ω | ¬ ∀ r ≤ τ ω, 0 < nodeSurv μ r} = Gᶜ := by
      ext ω
      simp [G, nodeGood]
    rw [← hset]
    simpa [μ, nodeSurv] using hae
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := by
    rw [ae_iff]
    exact hGc
  have hZ : μ {p : WithTop ℝ≥0 × S | nodeSurv μ p.1 = 0} = 0 := by
    have hZmeas : MeasurableSet {p : WithTop ℝ≥0 × S | nodeSurv μ p.1 = 0} :=
      ((nodeSurv_measurable μ).comp measurable_fst) (measurableSet_singleton 0)
    have hZeq : μ {p : WithTop ℝ≥0 × S | nodeSurv μ p.1 = 0} =
        P ((fun ω => (τ ω, χ ω)) ⁻¹' {p : WithTop ℝ≥0 × S | nodeSurv μ p.1 = 0}) := by
      rw [show μ = P.map (fun ω => (τ ω, χ ω)) from rfl, Measure.map_apply hmeas hZmeas]
    rw [hZeq]
    refine measure_mono_null ?_ hGc
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
    intro hgood
    exact (ne_of_gt (hgood (τ ω) le_rfl)) hω
  let f : Ω → (WithTop ℝ≥0 × S) → ℝ≥0∞ := fun ω p =>
    if p ∈ S0 ∧ p.1 ≤ τ ω then nodeDens μ p else 0
  have hfm : Measurable (Function.uncurry f) := by
    have hset : MeasurableSet {q : Ω × (WithTop ℝ≥0 × S) | q.2 ∈ S0 ∧ q.2.1 ≤ τ q.1} :=
      (measurable_snd hS0meas).inter
        (measurableSet_le (measurable_fst.comp measurable_snd) (hτ.comp measurable_fst))
    have hdens : Measurable fun q : Ω × (WithTop ℝ≥0 × S) => nodeDens μ q.2 :=
      (nodeDens_measurable μ).comp measurable_snd
    exact Measurable.ite hset hdens measurable_const
  have hfω : ∀ ω ∈ G, ∫⁻ p, f ω p ∂μ =
      ∫⁻ p in Set.Ioc (0 : WithTop ℝ≥0) (min (t : WithTop ℝ≥0) (τ ω)) ×ˢ B,
        nodeDens μ p ∂μ := by
    intro ω hω
    let T : Set (WithTop ℝ≥0 × S) := {p | p.1 ≤ τ ω}
    have hTmeas : MeasurableSet T := measurableSet_le measurable_fst measurable_const
    have hfun : f ω = S0.indicator (T.indicator (nodeDens μ)) := by
      funext p
      have hmemT : p ∈ T ↔ p.1 ≤ τ ω := Iff.rfl
      by_cases hp : p ∈ S0
      · by_cases hpT : p.1 ≤ τ ω
        · simp [f, Set.indicator, hmemT, hpT]
        · simp [f, Set.indicator, hmemT, hp, hpT]
      · simp [f, Set.indicator, hp]
    rw [hfun, lintegral_indicator hS0meas, setLIntegral_indicator hTmeas (nodeDens μ)]
    have hset : T ∩ S0 = Set.Ioc (0 : WithTop ℝ≥0) (min (t : WithTop ℝ≥0) (τ (show Ω from ω))) ×ˢ B := by
      ext p
      simp only [S0, T, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioc]
      constructor
      · rintro ⟨hpτ, hpS⟩
        exact ⟨⟨hpS.1.1, le_min hpS.1.2 hpτ⟩, hpS.2⟩
      · rintro ⟨hpI, hBp⟩
        exact ⟨(le_min_iff.mp hpI.2).2, ⟨⟨hpI.1, (le_min_iff.mp hpI.2).1⟩, hBp⟩⟩
    exact setLIntegral_congr (by simp [hset])
  have hpoint (ω : Ω) : nodeEta μ τ ω (Set.Ioc 0 t ×ˢ B) =
      if ω ∈ G then ∫⁻ p, f ω p ∂μ else 0 := by
    by_cases hω : ω ∈ G
    · rw [ite_eq_left hω, nodeEta_apply_ioc μ τ ω hB, ite_eq_left hω]
      exact (hfω ω hω).symm
    · rw [nodeEta_apply_ioc μ τ ω hB, ite_eq_right hω, ite_eq_right hω]
  have hLHS : ∫⁻ ω, nodeEta μ τ ω (Set.Ioc 0 t ×ˢ B) ∂P =
      ∫⁻ ω, ∫⁻ p, f ω p ∂μ ∂P := by
    calc ∫⁻ ω, nodeEta μ τ ω (Set.Ioc 0 t ×ˢ B) ∂P
        = ∫⁻ ω, (if ω ∈ G then ∫⁻ p, f ω p ∂μ else 0) ∂P :=
          lintegral_congr hpoint
      _ = ∫⁻ ω, ∫⁻ p, f ω p ∂μ ∂P := by
          refine lintegral_congr_ae ?_
          filter_upwards [hGae] with ω hω
          exact ite_eq_left hω
  have hswap : ∫⁻ ω, ∫⁻ p, f ω p ∂μ ∂P = ∫⁻ p, ∫⁻ ω, f ω p ∂P ∂μ :=
    lintegral_lintegral_swap (μ := P) (ν := μ) hfm.aemeasurable
  have hinner (p : WithTop ℝ≥0 × S) :
      ∫⁻ ω, f ω p ∂P = if p ∈ S0 then nodeDens μ p * nodeSurv μ p.1 else 0 := by
    by_cases hp : p ∈ S0
    · rw [ite_eq_left hp]
      have hsetτ : MeasurableSet {ω : Ω | p.1 ≤ τ ω} :=
        hτ (measurableSet_Ici (a := p.1))
      have hfunω : (fun ω => f ω p) = fun ω =>
          nodeDens μ p * (if p.1 ≤ τ ω then (1 : ℝ≥0∞) else 0) := by
        funext ω
        by_cases hle : p.1 ≤ τ ω <;> simp [f, hp, hle]
      have hindmeas : Measurable fun ω : Ω =>
          (if p.1 ≤ τ ω then (1 : ℝ≥0∞) else 0) :=
        Measurable.ite hsetτ measurable_const measurable_const
      rw [hfunω, lintegral_const_mul _ hindmeas]
      have h1 : ∫⁻ ω, (if p.1 ≤ τ ω then (1 : ℝ≥0∞) else 0) ∂P =
          P {ω | p.1 ≤ τ ω} := by
        have hfun1 : (fun ω : Ω => if p.1 ≤ τ ω then (1 : ℝ≥0∞) else 0) =
            {ω : Ω | p.1 ≤ τ ω}.indicator (fun _ => (1 : ℝ≥0∞)) := by
          funext ω
          by_cases hle : p.1 ≤ τ ω <;> simp [Set.indicator, hle]
        rw [hfun1]
        exact lintegral_indicator_one hsetτ
      rw [h1, nodeSurv_law (P := P) hτ hχ p.1]
    · rw [ite_eq_right hp]
      have hzero : (fun ω => f ω p) = fun _ => 0 := by
        funext ω
        simp [f, hp]
      rw [hzero, lintegral_zero]
  have hstep : ∫⁻ p, (∫⁻ ω, f ω p ∂P) ∂μ =
      ∫⁻ p, (if p ∈ S0 then nodeDens μ p * nodeSurv μ p.1 else 0) ∂μ :=
    lintegral_congr hinner
  have hprod : (fun p : WithTop ℝ≥0 × S =>
      if p ∈ S0 then nodeDens μ p * nodeSurv μ p.1 else 0)
      =ᵐ[μ] fun p : WithTop ℝ≥0 × S => if p ∈ S0 then (1 : ℝ≥0∞) else 0 := by
    have hZae : ∀ᵐ p ∂μ, nodeSurv μ p.1 ≠ 0 := by
      rw [ae_iff]
      simpa using hZ
    filter_upwards [hZae] with p hpZ
    by_cases hp : p ∈ S0
    · rw [ite_eq_left hp, ite_eq_left hp]
      have hne0 : nodeSurv μ p.1 ≠ 0 := hpZ
      have hnetop : nodeSurv μ p.1 ≠ ⊤ := by
        have hle1 : nodeSurv μ p.1 ≤ 1 := by
          calc nodeSurv μ p.1 ≤ μ Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        exact ne_top_of_le_ne_top (by simp) hle1
      exact ENNReal.inv_mul_cancel hne0 hnetop
    · rw [ite_eq_right hp, ite_eq_right hp]
  have hfinal : ∫⁻ p, (if p ∈ S0 then (1 : ℝ≥0∞) else 0) ∂μ = μ S0 := by
    have : (fun p : WithTop ℝ≥0 × S => if p ∈ S0 then (1 : ℝ≥0∞) else 0) =
        S0.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext p
      by_cases hp : p ∈ S0 <;> simp [Set.indicator, hp]
    rw [this]
    exact lintegral_indicator_one hS0meas
  calc ∫⁻ ω, nodeEta μ τ ω (Set.Ioc 0 t ×ˢ B) ∂P
      = ∫⁻ ω, ∫⁻ p, f ω p ∂μ ∂P := hLHS
    _ = ∫⁻ p, ∫⁻ ω, f ω p ∂P ∂μ := hswap
    _ = ∫⁻ p, (if p ∈ S0 then nodeDens μ p * nodeSurv μ p.1 else 0) ∂μ := hstep
    _ = ∫⁻ p, (if p ∈ S0 then (1 : ℝ≥0∞) else 0) ∂μ := lintegral_congr_ae hprod
    _ = μ S0 := hfinal

private lemma nodeLaw_univ (hτ : Measurable τ) (hχ : Measurable χ) :
    nodeLaw P τ χ Set.univ = 1 := by
  rw [nodeLaw, Measure.map_apply (hτ.prodMk hχ) MeasurableSet.univ]
  simp

private lemma nodeSurv_zero_set (hτ : Measurable τ) (hχ : Measurable χ) :
    nodeLaw P τ χ {p : WithTop ℝ≥0 × S | nodeSurv (nodeLaw P τ χ) p.1 = 0} = 0 := by
  let μ : Measure (WithTop ℝ≥0 × S) := nodeLaw P τ χ
  have hmeas : Measurable (fun ω => (τ ω, χ ω)) := hτ.prodMk hχ
  have hZmeas : MeasurableSet {p : WithTop ℝ≥0 × S | nodeSurv μ p.1 = 0} :=
    ((nodeSurv_measurable μ).comp measurable_fst) (measurableSet_singleton 0)
  have hGc : P (nodeGood μ τ)ᶜ = 0 := by
    have hae := ae_forall_le_measure_Ici_pos (P := P) hτ hχ
    rw [ae_iff] at hae
    have hset : {ω : Ω | ¬ ∀ r ≤ τ ω, 0 < nodeSurv μ r} = (nodeGood μ τ)ᶜ := by
      ext ω
      simp [nodeGood]
    rw [← hset]
    simpa [μ, nodeSurv] using hae
  have hZeq : μ {p : WithTop ℝ≥0 × S | nodeSurv μ p.1 = 0} =
      P ((fun ω => (τ ω, χ ω)) ⁻¹' {p : WithTop ℝ≥0 × S | nodeSurv μ p.1 = 0}) := by
    rw [show μ = P.map (fun ω => (τ ω, χ ω)) from rfl, Measure.map_apply hmeas hZmeas]
  rw [hZeq]
  refine measure_mono_null ?_ hGc
  intro ω hω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
  intro hgood
  exact (ne_of_gt (hgood (τ ω) le_rfl)) hω

private instance nodeCompletionIsProbability (P : Measure Ω) [IsProbabilityMeasure P] :
    IsProbabilityMeasure P.completion where
  measure_univ := by
    change P Set.univ = 1
    simp

private lemma nodeEta_lintegral_ioc_completion (hτ : Measurable τ) (hχ : Measurable χ)
    {t : ℝ≥0} {B : Set S} (hB : MeasurableSet B) :
    ∫⁻ ω : NullMeasurableSpace Ω P, nodeEta (nodeLaw P τ χ) τ ω (Set.Ioc 0 t ×ˢ B)
        ∂P.completion =
      nodeLaw P τ χ (Set.Ioc (0 : WithTop ℝ≥0) (t : WithTop ℝ≥0) ×ˢ B) := by
  let μ : Measure (WithTop ℝ≥0 × S) := nodeLaw P τ χ
  let S0 : Set (WithTop ℝ≥0 × S) :=
    Set.Ioc (0 : WithTop ℝ≥0) (t : WithTop ℝ≥0) ×ˢ B
  let G : Set (NullMeasurableSpace Ω P) := nodeGood μ τ
  have hS0meas : MeasurableSet S0 := measurableSet_Ioc.prod hB
  have hZ : μ {p : WithTop ℝ≥0 × S | nodeSurv μ p.1 = 0} = 0 :=
    nodeSurv_zero_set (P := P) hτ hχ
  have hGcP : P (nodeGood μ τ)ᶜ = 0 := by
    have hae := ae_forall_le_measure_Ici_pos (P := P) hτ hχ
    rw [ae_iff] at hae
    have hset : {ω : Ω | ¬ ∀ r ≤ τ ω, 0 < nodeSurv μ r} = (nodeGood μ τ)ᶜ := by
      ext ω
      simp [nodeGood]
    rw [← hset]
    simpa [μ, nodeSurv] using hae
  have hGc : P.completion Gᶜ = 0 := by
    change P (nodeGood μ τ)ᶜ = 0
    exact hGcP
  have hGae : ∀ᵐ ω ∂P.completion, ω ∈ G := by
    rw [ae_iff]
    exact hGc
  let f : NullMeasurableSpace Ω P → (WithTop ℝ≥0 × S) → ℝ≥0∞ := fun ω p =>
    if p ∈ S0 ∧ p.1 ≤ τ (show Ω from ω) then nodeDens μ p else 0
  have hτQ : @Measurable (NullMeasurableSpace Ω P) (WithTop ℝ≥0)
      (@NullMeasurableSpace.instMeasurableSpace Ω m P) inferInstance τ :=
    hτ.nullMeasurable.measurable'
  have hfm : Measurable (Function.uncurry f) := by
    have hset : MeasurableSet {q : NullMeasurableSpace Ω P × (WithTop ℝ≥0 × S) |
        q.2 ∈ S0 ∧ q.2.1 ≤ τ (show Ω from q.1)} :=
      (measurable_snd hS0meas).inter
        (measurableSet_le (measurable_fst.comp measurable_snd) (hτQ.comp measurable_fst))
    have hdens : Measurable fun q : NullMeasurableSpace Ω P × (WithTop ℝ≥0 × S) =>
        nodeDens μ q.2 :=
      (nodeDens_measurable μ).comp measurable_snd
    exact Measurable.ite hset hdens measurable_const
  have hfω : ∀ ω : NullMeasurableSpace Ω P, ω ∈ G →
      ∫⁻ p, f ω p ∂μ =
      ∫⁻ p in Set.Ioc (0 : WithTop ℝ≥0) (min (t : WithTop ℝ≥0) (τ (show Ω from ω))) ×ˢ B,
        nodeDens μ p ∂μ := by
    intro ω hω
    let T : Set (WithTop ℝ≥0 × S) := {p | p.1 ≤ τ (show Ω from ω)}
    have hTmeas : MeasurableSet T := measurableSet_le measurable_fst measurable_const
    have hfun : f ω =
        S0.indicator (T.indicator (nodeDens μ)) := by
      funext p
      have hmemT : p ∈ T ↔ p.1 ≤ τ (show Ω from ω) := Iff.rfl
      by_cases hp : p ∈ S0
      · by_cases hpT : p.1 ≤ τ (show Ω from ω)
        · simp [f, Set.indicator, hmemT, hpT]
        · simp [f, Set.indicator, hmemT, hp, hpT]
      · simp [f, Set.indicator, hp]
    rw [hfun, lintegral_indicator hS0meas, setLIntegral_indicator hTmeas (nodeDens μ)]
    have hset : T ∩ S0 = Set.Ioc (0 : WithTop ℝ≥0) (min (t : WithTop ℝ≥0) (τ (show Ω from ω))) ×ˢ B := by
      ext p
      simp only [S0, T, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Ioc]
      constructor
      · rintro ⟨hpτ, hpS⟩
        exact ⟨⟨hpS.1.1, le_min hpS.1.2 hpτ⟩, hpS.2⟩
      · rintro ⟨hpI, hBp⟩
        exact ⟨(le_min_iff.mp hpI.2).2, ⟨⟨hpI.1, (le_min_iff.mp hpI.2).1⟩, hBp⟩⟩
    exact setLIntegral_congr (by simp [hset])
  have hpoint (ω : NullMeasurableSpace Ω P) :
      nodeEta μ τ ω (Set.Ioc 0 t ×ˢ B) =
      if ω ∈ G then ∫⁻ p, f ω p ∂μ else 0 := by
    by_cases hω : ω ∈ G
    · rw [ite_eq_left hω, nodeEta_apply_ioc μ τ ω hB]
      have hωΩ : (show Ω from ω) ∈ nodeGood μ τ := hω
      rw [ite_eq_left hωΩ]
      exact (hfω ω hω).symm
    · have hωΩ : (show Ω from ω) ∉ nodeGood μ τ := hω
      rw [ite_eq_right hω, nodeEta_apply_ioc μ τ ω hB, ite_eq_right hωΩ]
  have hLHS : ∫⁻ ω : NullMeasurableSpace Ω P,
      nodeEta μ τ ω (Set.Ioc 0 t ×ˢ B) ∂P.completion =
      ∫⁻ ω : NullMeasurableSpace Ω P, ∫⁻ p, f ω p ∂μ ∂P.completion := by
    calc ∫⁻ ω : NullMeasurableSpace Ω P,
          nodeEta μ τ ω (Set.Ioc 0 t ×ˢ B) ∂P.completion
        = ∫⁻ ω : NullMeasurableSpace Ω P,
            (if ω ∈ G then ∫⁻ p, f ω p ∂μ else 0) ∂P.completion :=
          lintegral_congr hpoint
      _ = ∫⁻ ω : NullMeasurableSpace Ω P, ∫⁻ p, f ω p ∂μ ∂P.completion := by
          refine lintegral_congr_ae ?_
          filter_upwards [hGae] with ω hω
          exact ite_eq_left hω
  have hswap : ∫⁻ ω : NullMeasurableSpace Ω P, ∫⁻ p, f ω p ∂μ ∂P.completion =
      ∫⁻ p, ∫⁻ ω : NullMeasurableSpace Ω P, f ω p ∂P.completion ∂μ :=
    lintegral_lintegral_swap (μ := P.completion) (ν := μ) hfm.aemeasurable
  have hinner (p : WithTop ℝ≥0 × S) :
      ∫⁻ ω : NullMeasurableSpace Ω P, f ω p ∂P.completion =
        if p ∈ S0 then nodeDens μ p * nodeSurv μ p.1 else 0 := by
    by_cases hp : p ∈ S0
    · rw [ite_eq_left hp]
      have hsetτ : MeasurableSet {ω : NullMeasurableSpace Ω P |
          p.1 ≤ τ (show Ω from ω)} :=
        hτQ (measurableSet_Ici (a := p.1))
      have hfunω : (fun ω : NullMeasurableSpace Ω P => f ω p) =
          fun ω : NullMeasurableSpace Ω P =>
          nodeDens μ p * (if p.1 ≤ τ (show Ω from ω) then (1 : ℝ≥0∞) else 0) := by
        funext ω
        by_cases hle : p.1 ≤ τ (show Ω from ω) <;> simp [f, hp, hle]
      have hindmeas : Measurable fun ω : NullMeasurableSpace Ω P =>
          (if p.1 ≤ τ (show Ω from ω) then (1 : ℝ≥0∞) else 0) :=
        Measurable.ite hsetτ measurable_const measurable_const
      rw [hfunω, lintegral_const_mul _ hindmeas]
      have h1 : ∫⁻ ω : NullMeasurableSpace Ω P,
          (if p.1 ≤ τ (show Ω from ω) then (1 : ℝ≥0∞) else 0) ∂P.completion =
          P {ω : Ω | p.1 ≤ τ ω} := by
        have hfun1 : (fun ω : NullMeasurableSpace Ω P =>
            if p.1 ≤ τ (show Ω from ω) then (1 : ℝ≥0∞) else 0) =
            {ω : NullMeasurableSpace Ω P | p.1 ≤ τ (show Ω from ω)}.indicator
              (1 : NullMeasurableSpace Ω P → ℝ≥0∞) := by
          funext ω
          by_cases hle : p.1 ≤ τ (show Ω from ω) <;> simp [Set.indicator, hle]
        have h1' : ∫⁻ ω : NullMeasurableSpace Ω P,
            (if p.1 ≤ τ (show Ω from ω) then (1 : ℝ≥0∞) else 0) ∂P.completion =
            P.completion {ω : NullMeasurableSpace Ω P | p.1 ≤ τ (show Ω from ω)} := by
          rw [hfun1]
          exact lintegral_indicator_one (μ := P.completion) hsetτ
        rw [h1']
        rfl
      rw [h1, nodeSurv_law (P := P) hτ hχ p.1]
    · rw [ite_eq_right hp]
      have hzero : (fun ω : NullMeasurableSpace Ω P => f ω p) = fun _ => 0 := by
        funext ω
        simp [f, hp]
      rw [hzero, lintegral_zero]
  have hstep : ∫⁻ p, (∫⁻ ω : NullMeasurableSpace Ω P, f ω p ∂P.completion) ∂μ =
      ∫⁻ p, (if p ∈ S0 then nodeDens μ p * nodeSurv μ p.1 else 0) ∂μ :=
    lintegral_congr hinner
  have hprod : (fun p : WithTop ℝ≥0 × S =>
      if p ∈ S0 then nodeDens μ p * nodeSurv μ p.1 else 0)
      =ᵐ[μ] fun p : WithTop ℝ≥0 × S => if p ∈ S0 then (1 : ℝ≥0∞) else 0 := by
    have hZae : ∀ᵐ p ∂μ, nodeSurv μ p.1 ≠ 0 := by
      rw [ae_iff]
      simpa using hZ
    filter_upwards [hZae] with p hpZ
    by_cases hp : p ∈ S0
    · rw [ite_eq_left hp, ite_eq_left hp]
      have hne0 : nodeSurv μ p.1 ≠ 0 := hpZ
      have hnetop : nodeSurv μ p.1 ≠ ⊤ := by
        have hle1 : nodeSurv μ p.1 ≤ 1 := by
          calc nodeSurv μ p.1 ≤ μ Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        exact ne_top_of_le_ne_top (by simp) hle1
      exact ENNReal.inv_mul_cancel hne0 hnetop
    · rw [ite_eq_right hp, ite_eq_right hp]
  have hfinal : ∫⁻ p, (if p ∈ S0 then (1 : ℝ≥0∞) else 0) ∂μ = μ S0 := by
    have : (fun p : WithTop ℝ≥0 × S => if p ∈ S0 then (1 : ℝ≥0∞) else 0) =
        S0.indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext p
      by_cases hp : p ∈ S0 <;> simp [Set.indicator, hp]
    rw [this]
    exact lintegral_indicator_one hS0meas
  calc ∫⁻ ω : NullMeasurableSpace Ω P,
        nodeEta μ τ ω (Set.Ioc 0 t ×ˢ B) ∂P.completion
      = ∫⁻ ω : NullMeasurableSpace Ω P, ∫⁻ p, f ω p ∂μ ∂P.completion := hLHS
    _ = ∫⁻ p, ∫⁻ ω : NullMeasurableSpace Ω P, f ω p ∂P.completion ∂μ := hswap
    _ = ∫⁻ p, (if p ∈ S0 then nodeDens μ p * nodeSurv μ p.1 else 0) ∂μ := hstep
    _ = ∫⁻ p, (if p ∈ S0 then (1 : ℝ≥0∞) else 0) ∂μ := lintegral_congr_ae hprod
    _ = μ S0 := hfinal

private lemma terminalValue_markProcess_nodeEta (μ : Measure (WithTop ℝ≥0 × S))
    [IsProbabilityMeasure μ] (τ : Ω → WithTop ℝ≥0) (B : Set S) (ω : Ω) :
    terminalValue (markProcess (nodeEta μ τ) B) ω =
      nodeEta μ τ ω (Set.Ioi (0 : ℝ≥0) ×ˢ B) := by
  have hY : ∀ t : ℝ≥0, ENNReal.ofReal (markProcess (nodeEta μ τ) B t ω) =
      nodeEta μ τ ω (Set.Ioc 0 t ×ˢ B) := by
    intro t
    have hfin : nodeEta μ τ ω (Set.Ioc 0 t ×ˢ B) < ∞ := by
      refine lt_of_le_of_lt (measure_mono ?_) (nodeEta_finite μ τ ω t)
      intro p hp
      exact ⟨⟨hp.1.1.le, hp.1.2⟩, trivial⟩
    change ENNReal.ofReal ((nodeEta μ τ ω (Set.Ioc 0 t ×ˢ B)).toReal) = _
    exact ENNReal.ofReal_toReal (ne_of_lt hfin)
  change (⨆ t : ℝ≥0, ENNReal.ofReal (markProcess (nodeEta μ τ) B t ω)) = _
  simp only [hY]
  have hmono : Monotone fun t : ℝ≥0 => Set.Ioc (0 : ℝ≥0) t ×ˢ B := by
    intro s t hst
    exact Set.prod_mono (Set.Ioc_subset_Ioc_right hst) le_rfl
  have hunion : (⋃ t : ℝ≥0, Set.Ioc (0 : ℝ≥0) t ×ˢ B) =
      Set.Ioi (0 : ℝ≥0) ×ˢ B := by
    ext p
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Ioc, Set.mem_Ioi]
    constructor
    · rintro ⟨t, ht, hpB⟩
      exact ⟨ht.1, hpB⟩
    · rintro ⟨hp, hpB⟩
      exact ⟨p.1, ⟨hp, le_rfl⟩, hpB⟩
  rw [← hunion, hmono.measure_iUnion]

private lemma nodeEta_markProcess_hasIntegrableLimit (hτ : Measurable τ) (hχ : Measurable χ)
    {B : Set S} :
    HasIntegrableLimit P.completion (markProcess (nodeEta (nodeLaw P τ χ) τ) B) := by
  let μ : Measure (WithTop ℝ≥0 × S) := nodeLaw P τ χ
  have hηmeas : Measurable fun ω : NullMeasurableSpace Ω P => nodeEta μ τ ω :=
    nodeEta_measurable (P := P) (τ := τ) (χ := χ) hτ hχ
  have hmeas_n (n : ℕ) : Measurable fun ω : NullMeasurableSpace Ω P =>
      nodeEta μ τ ω (Set.Ioc 0 (n : ℝ≥0) ×ˢ Set.univ) :=
    (Measure.measurable_coe (measurableSet_Ioc.prod MeasurableSet.univ)).comp hηmeas
  have hle_term : ∫⁻ ω, terminalValue (markProcess (nodeEta μ τ) B) ω ∂P.completion ≤
      ∫⁻ ω : NullMeasurableSpace Ω P, nodeEta μ τ ω (Set.Ioi 0 ×ˢ Set.univ) ∂P.completion := by
    refine lintegral_mono fun ω => ?_
    have htv : terminalValue (markProcess (nodeEta μ τ) B) ω =
        nodeEta μ τ ω (Set.Ioi 0 ×ˢ B) := by
      simpa using terminalValue_markProcess_nodeEta (μ := μ) (τ := τ) (B := B)
        (ω := (show Ω from ω))
    rw [htv]
    exact measure_mono (Set.prod_mono le_rfl (Set.subset_univ B))
  have hmonoNat : Monotone fun n : ℕ =>
      Set.Ioc (0 : ℝ≥0) (n : ℝ≥0) ×ˢ (Set.univ : Set S) := by
    intro m n hmn
    exact Set.prod_mono (Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hmn)) le_rfl
  have hunion : (⋃ n : ℕ, Set.Ioc (0 : ℝ≥0) (n : ℝ≥0) ×ˢ (Set.univ : Set S)) =
      Set.Ioi (0 : ℝ≥0) ×ˢ (Set.univ : Set S) := by
    ext p
    constructor
    · intro hp
      rcases Set.mem_iUnion.mp hp with ⟨n, hn⟩
      rw [Set.mem_prod] at hn ⊢
      exact ⟨hn.1.1, trivial⟩
    · intro hp
      rw [Set.mem_prod] at hp
      obtain ⟨n, hn⟩ := exists_nat_ge p.1
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      rw [Set.mem_prod]
      exact ⟨⟨hp.1, hn⟩, trivial⟩
  have hpw (ω : NullMeasurableSpace Ω P) :
      nodeEta μ τ ω (Set.Ioi (0 : ℝ≥0) ×ˢ Set.univ) =
        ⨆ n : ℕ, nodeEta μ τ ω (Set.Ioc (0 : ℝ≥0) (n : ℝ≥0) ×ˢ Set.univ) := by
    rw [← hunion]
    exact hmonoNat.measure_iUnion (μ := nodeEta μ τ ω)
  have hIoi : ∫⁻ ω : NullMeasurableSpace Ω P,
      nodeEta μ τ ω (Set.Ioi 0 ×ˢ Set.univ) ∂P.completion =
      ∫⁻ ω : NullMeasurableSpace Ω P,
        (⨆ n : ℕ, nodeEta μ τ ω (Set.Ioc 0 (n : ℝ≥0) ×ˢ Set.univ)) ∂P.completion :=
    lintegral_congr hpw
  have hmono_n : Monotone (fun n : ℕ => fun ω : NullMeasurableSpace Ω P =>
      nodeEta μ τ ω (Set.Ioc 0 (n : ℝ≥0) ×ˢ Set.univ)) := by
    intro m n hmn ω
    exact measure_mono (Set.prod_mono (Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hmn)) le_rfl)
  have hsup : ∫⁻ ω : NullMeasurableSpace Ω P,
      (⨆ n : ℕ, nodeEta μ τ ω (Set.Ioc 0 (n : ℝ≥0) ×ˢ Set.univ)) ∂P.completion =
      ⨆ n : ℕ, ∫⁻ ω : NullMeasurableSpace Ω P,
        nodeEta μ τ ω (Set.Ioc 0 (n : ℝ≥0) ×ˢ Set.univ) ∂P.completion :=
    lintegral_iSup hmeas_n hmono_n
  have hterm (n : ℕ) : ∫⁻ ω : NullMeasurableSpace Ω P,
      nodeEta μ τ ω (Set.Ioc 0 (n : ℝ≥0) ×ˢ Set.univ) ∂P.completion =
      μ (Set.Ioc (0 : WithTop ℝ≥0) ((n : ℝ≥0) : WithTop ℝ≥0) ×ˢ Set.univ) := by
    exact nodeEta_lintegral_ioc_completion (P := P) hτ hχ MeasurableSet.univ
  have hbound : ∫⁻ ω : NullMeasurableSpace Ω P,
      nodeEta μ τ ω (Set.Ioi 0 ×ˢ Set.univ) ∂P.completion ≤ 1 := by
    rw [hIoi, hsup]
    refine iSup_le fun n => ?_
    rw [hterm n]
    calc μ (Set.Ioc (0 : WithTop ℝ≥0) ((n : ℝ≥0) : WithTop ℝ≥0) ×ˢ Set.univ)
        ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := by simp [μ]
  unfold HasIntegrableLimit
  refine lt_of_le_of_lt (hle_term.trans hbound) ?_
  exact ENNReal.one_lt_top

private lemma singlePointMeasure_Ioc_eq {t : ℝ≥0} {B : Set S} (hB : MeasurableSet B) (ω : Ω) :
    singlePointMeasure τ χ ω (Set.Ioc 0 t ×ˢ B) =
      if 0 < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B then (1 : ℝ≥0∞) else 0 := by
  cases hτeq : τ ω with
  | top =>
    unfold singlePointMeasure
    rw [hτeq]
    have hcond : ¬ (0 < (⊤ : WithTop ℝ≥0) ∧ (⊤ : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧
        χ ω ∈ B) := by
      intro hh
      exact WithTop.not_top_le_coe t hh.2.1
    rw [ite_eq_right hcond]
    simp
  | coe a =>
    unfold singlePointMeasure
    rw [hτeq, ite_eq_right WithTop.coe_ne_top, WithTop.untopD_coe]
    rw [Measure.dirac_apply' _ (measurableSet_Ioc.prod hB)]
    by_cases hcond : 0 < a ∧ a ≤ t ∧ χ ω ∈ B
    · have hmem : (a, χ ω) ∈ Set.Ioc (0 : ℝ≥0) t ×ˢ B :=
        ⟨⟨hcond.1, hcond.2.1⟩, hcond.2.2⟩
      have hcond' : 0 < (↑a : WithTop ℝ≥0) ∧ (↑a : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧
          χ ω ∈ B :=
        ⟨WithTop.coe_lt_coe.mpr hcond.1, WithTop.coe_le_coe.mpr hcond.2.1, hcond.2.2⟩
      rw [ite_eq_left hcond']
      simp [Set.indicator, hmem]
    · have hnotmem : (a, χ ω) ∉ Set.Ioc (0 : ℝ≥0) t ×ˢ B := by
        simp only [Set.mem_prod, Set.mem_Ioc]
        rintro ⟨⟨h1, h2⟩, h3⟩
        exact hcond ⟨h1, h2, h3⟩
      have hcond' : ¬ (0 < (↑a : WithTop ℝ≥0) ∧ (↑a : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧
          χ ω ∈ B) := by
        rintro ⟨h1, h2, h3⟩
        exact hcond ⟨WithTop.coe_lt_coe.mp h1, WithTop.coe_le_coe.mp h2, h3⟩
      rw [ite_eq_right hcond']
      simp [Set.indicator, hnotmem]

private lemma markProcess_singlePointMeasure_eq {B : Set S} (hB : MeasurableSet B)
    (t : ℝ≥0) (ω : Ω) :
    markProcess (singlePointMeasure τ χ) B t ω =
      if 0 < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B then (1 : ℝ) else 0 := by
  unfold markProcess
  rw [singlePointMeasure_Ioc_eq hB ω]
  by_cases hc : 0 < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B
  · rw [ite_eq_left hc, ite_eq_left hc]
    simp
  · rw [ite_eq_right hc, ite_eq_right hc]
    simp

private lemma raw_adapted_markProcess_ofRandomMeasure {ξ : Ω → Measure (ℝ≥0 × S)}
    (hξ : Measurable ξ) {B : Set S} (hB : MeasurableSet B) :
    Adapted (Filtration.ofRandomMeasure ξ hξ) (markProcess ξ B) := by
  intro t
  let X : ℝ≥0 → Ω → ({B : Set S // MeasurableSet B} → ℝ≥0∞) :=
    fun s ω B ↦ ξ ω (Set.Ioc 0 s ×ˢ B.1)
  have hle : MeasurableSpace.comap (X t) inferInstance ≤
      Filtration.ofRandomMeasure ξ hξ t := by
    change MeasurableSpace.comap (X t) inferInstance ≤
      ⨆ s ≤ t, MeasurableSpace.comap (X s) inferInstance
    exact le_iSup₂ (f := fun (s : ℝ≥0) (_ : s ≤ t) =>
      MeasurableSpace.comap (X s) inferInstance) t le_rfl
  have hXt : Measurable[Filtration.ofRandomMeasure ξ hξ t] (X t) :=
    (comap_measurable (X t)).mono hle le_rfl
  have hEval : Measurable[Filtration.ofRandomMeasure ξ hξ t]
      (fun ω ↦ ξ ω (Set.Ioc 0 t ×ˢ B)) :=
    (@measurable_pi_iff _ _ _ (Filtration.ofRandomMeasure ξ hξ t) _).1 hXt ⟨B, hB⟩
  exact Measurable.ennreal_toReal hEval

private lemma raw_measurableSet_tau_pos_le (hτ : Measurable τ) (hχ : Measurable χ) (t : ℝ≥0) :
    MeasurableSet[Filtration.ofRandomMeasure (singlePointMeasure τ χ)
      (measurable_singlePointMeasure hτ hχ) t]
      {ω | 0 < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0)} := by
  let ξ : Ω → Measure (ℝ≥0 × S) := singlePointMeasure τ χ
  let hξ : Measurable ξ := measurable_singlePointMeasure hτ hχ
  let ℱ0 := Filtration.ofRandomMeasure ξ hξ
  let X : ℝ≥0 → Ω → ({B : Set S // MeasurableSet B} → ℝ≥0∞) :=
    fun s ω B ↦ ξ ω (Set.Ioc 0 s ×ˢ B.1)
  have hle : MeasurableSpace.comap (X t) inferInstance ≤ ℱ0 t := by
    change MeasurableSpace.comap (X t) inferInstance ≤
      ⨆ s ≤ t, MeasurableSpace.comap (X s) inferInstance
    exact le_iSup₂ (f := fun (s : ℝ≥0) (_ : s ≤ t) =>
      MeasurableSpace.comap (X s) inferInstance) t le_rfl
  have hXt : Measurable[ℱ0 t] (X t) := (comap_measurable (X t)).mono hle le_rfl
  have hEval : Measurable[ℱ0 t] (fun ω => X t ω ⟨Set.univ, MeasurableSet.univ⟩) :=
    (@measurable_pi_iff _ _ _ (ℱ0 t) _).1 hXt ⟨Set.univ, MeasurableSet.univ⟩
  have hpre := hEval (measurableSet_singleton (1 : ℝ≥0∞))
  have hset : (fun ω => X t ω ⟨Set.univ, MeasurableSet.univ⟩) ⁻¹' {1} =
      {ω | 0 < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, X, ξ]
    rw [singlePointMeasure_Ioc_eq (B := Set.univ) MeasurableSet.univ ω]
    by_cases h : 0 < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0) <;> simp [h]
  rw [← hset]
  exact hpre

private lemma isRightContinuous_markProcess_singlePointMeasure {B : Set S} (hB : MeasurableSet B)
    (ω : Ω) :
    IsRightContinuous fun t : ℝ≥0 => markProcess (singlePointMeasure τ χ) B t ω := by
  by_cases h : 0 < τ ω ∧ τ ω ≠ ⊤ ∧ χ ω ∈ B
  · obtain ⟨hpos, hne, hmem⟩ := h
    let r : ℝ≥0 := (τ ω).untopD 0
    have hτeq : τ ω = (r : WithTop ℝ≥0) := by
      cases hτeq : τ ω with
      | top => exact absurd hτeq hne
      | coe a =>
        have hr : r = a := by
          change WithTop.untopD (0 : ℝ≥0) (τ ω) = a
          rw [hτeq]
          exact WithTop.untopD_coe 0 a
        rw [hr]
    have hrpos : 0 < r := by
      have hpos' : (0 : WithTop ℝ≥0) < (r : WithTop ℝ≥0) := by
        rwa [hτeq] at hpos
      exact WithTop.coe_lt_coe.mp hpos'
    have hfun : (fun t : ℝ≥0 => markProcess (singlePointMeasure τ χ) B t ω) =
        fun t : ℝ≥0 => (Set.Ici r).indicator (fun _ => (1 : ℝ)) t := by
      funext t
      rw [markProcess_singlePointMeasure_eq (τ := τ) (χ := χ) hB t ω, hτeq]
      by_cases hrt : r ≤ t
      · have hcond : 0 < (r : WithTop ℝ≥0) ∧ (r : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B :=
          ⟨WithTop.coe_lt_coe.mpr hrpos, WithTop.coe_le_coe.mpr hrt, hmem⟩
        rw [ite_eq_left hcond]
        have hmemI : t ∈ Set.Ici r := hrt
        simp [Set.indicator, hmemI]
      · have hcond : ¬ (0 < (r : WithTop ℝ≥0) ∧ (r : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B) := by
          rintro ⟨-, hle, -⟩
          exact hrt (WithTop.coe_le_coe.mp hle)
        rw [ite_eq_right hcond]
        have hnotmem : t ∉ Set.Ici r := hrt
        simp [Set.indicator, hnotmem]
    rw [hfun]
    exact isRightContinuous_indicator_Ici r
  · have hzero : ∀ t : ℝ≥0, markProcess (singlePointMeasure τ χ) B t ω = 0 := by
      intro t
      rw [markProcess_singlePointMeasure_eq (τ := τ) (χ := χ) hB t ω]
      have hcond : ¬ (0 < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B) := by
        rintro ⟨hp, hle, hm⟩
        have hne : τ ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hle
        exact h ⟨hp, hne, hm⟩
      rw [ite_eq_right hcond]
    have hfun : (fun t : ℝ≥0 => markProcess (singlePointMeasure τ χ) B t ω) = fun _ => (0 : ℝ) := by
      funext t; exact hzero t
    rw [hfun]
    exact continuous_const.isRightContinuous

private lemma isRightContinuous_measure_Ioc_toReal (ν : Measure (ℝ≥0 × S)) (B : Set S)
    (hB : MeasurableSet B) (hfin : ∀ t : ℝ≥0, ν (Set.Icc 0 t ×ˢ Set.univ) < ∞) :
    IsRightContinuous fun t : ℝ≥0 => (ν (Set.Ioc 0 t ×ˢ B)).toReal := by
  intro t₀
  let s : ℝ≥0 → Set (ℝ≥0 × S) := fun t => Set.Ioc 0 t ×ˢ B
  have hs : ∀ r > t₀, NullMeasurableSet (s r) ν := by
    intro r _
    exact (measurableSet_Ioc.prod hB).nullMeasurableSet
  have hm : ∀ i j : ℝ≥0, t₀ < i → i ≤ j → s i ⊆ s j := by
    intro i j _ hij p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans hij⟩, hp.2⟩
  have hf : ∃ r > t₀, ν (s r) ≠ ∞ := by
    have hsub : s (t₀ + 1) ⊆ Set.Icc 0 (t₀ + 1) ×ˢ (Set.univ : Set S) :=
      Set.prod_mono Set.Ioc_subset_Icc_self (Set.subset_univ B)
    have hlt : ν (s (t₀ + 1)) < ∞ :=
      lt_of_le_of_lt (measure_mono hsub) (hfin (t₀ + 1))
    exact ⟨t₀ + 1, lt_add_of_pos_right _ one_pos, ne_of_lt hlt⟩
  have hinter : (⋂ r, ⋂ (_ : r > t₀), s r) = s t₀ := by
    ext p
    simp only [Set.mem_iInter]
    constructor
    · intro hp
      have hp1 : p.1 ≤ t₀ := by
        by_contra hgt
        have hlt : t₀ < p.1 := lt_of_not_ge hgt
        obtain ⟨r, hr1, hr2⟩ := exists_between hlt
        exact (not_le.mpr hr2) (hp r hr1).1.2
      have hp0 : 0 < p.1 := by
        by_contra hle
        have hle' : p.1 = 0 := le_antisymm (le_of_not_gt hle) zero_le
        have hmem := (hp (t₀ + 1) (lt_add_of_pos_right _ one_pos)).1.1
        rw [hle'] at hmem
        exact lt_irrefl 0 hmem
      exact ⟨⟨hp0, hp1⟩, (hp (t₀ + 1) (lt_add_of_pos_right _ one_pos)).2⟩
    · intro hp r hr
      exact ⟨⟨hp.1.1, hp.1.2.trans hr.le⟩, hp.2⟩
  have hlim : Tendsto (ν ∘ s) (𝓝[>] t₀) (𝓝 (ν (s t₀))) := by
    rw [← hinter]
    exact tendsto_measure_biInter_gt hs hm hf
  have hne_top : ν (s t₀) ≠ ∞ := by
    have hsub : s t₀ ⊆ Set.Icc 0 t₀ ×ˢ (Set.univ : Set S) :=
      Set.prod_mono Set.Ioc_subset_Icc_self (Set.subset_univ B)
    exact ne_of_lt (lt_of_le_of_lt (measure_mono hsub) (hfin t₀))
  change Tendsto (fun t : ℝ≥0 => (ν (s t)).toReal) (𝓝[>] t₀) (𝓝 ((ν (s t₀)).toReal))
  exact (ENNReal.continuousAt_toReal hne_top).tendsto.comp hlim

private lemma nodeEta_Ioc_lt_top (μ : Measure (WithTop ℝ≥0 × S)) [IsProbabilityMeasure μ]
    (τ' : Ω → WithTop ℝ≥0) (ω : Ω) (B : Set S) (t : ℝ≥0) :
    nodeEta μ τ' ω (Set.Ioc 0 t ×ˢ B) < ∞ := by
  refine lt_of_le_of_lt (measure_mono ?_) (nodeEta_finite μ τ' ω t)
  intro p hp
  exact ⟨⟨hp.1.1.le, hp.1.2⟩, trivial⟩

private lemma integrable_markProcess_singlePointMeasure (hτ : Measurable τ) (hχ : Measurable χ)
    {B : Set S} (hB : MeasurableSet B) (t : ℝ≥0) :
    Integrable (fun ω : NullMeasurableSpace Ω P =>
      markProcess (singlePointMeasure τ χ) B t ω) P.completion := by
  have hτQ : @Measurable (NullMeasurableSpace Ω P) (WithTop ℝ≥0)
      (@NullMeasurableSpace.instMeasurableSpace Ω m P) inferInstance τ :=
    hτ.nullMeasurable.measurable'
  have hχQ : @Measurable (NullMeasurableSpace Ω P) S
      (@NullMeasurableSpace.instMeasurableSpace Ω m P) inferInstance χ :=
    hχ.nullMeasurable.measurable'
  let p : NullMeasurableSpace Ω P → Prop :=
    fun ω => 0 < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B
  let A : Set (NullMeasurableSpace Ω P) := {ω | p ω}
  have hAmeas : MeasurableSet A :=
    (measurableSet_lt measurable_const hτQ).inter
      ((measurableSet_le hτQ measurable_const).inter (hχQ hB))
  have hfun : (fun ω : NullMeasurableSpace Ω P =>
      markProcess (singlePointMeasure τ χ) B t ω) =
      fun ω : NullMeasurableSpace Ω P => if p ω then (1 : ℝ) else 0 := by
    funext ω
    rw [markProcess_singlePointMeasure_eq (τ := τ) (χ := χ) hB t ω]
  have hfun2 : (fun ω : NullMeasurableSpace Ω P => if p ω then (1 : ℝ) else 0) =
      A.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    rw [Set.indicator_apply A (fun _ => (1 : ℝ)) ω]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  have hmeas : Measurable (A.indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator hAmeas
  have hinteq : Integrable (A.indicator (fun _ => (1 : ℝ))) P.completion := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    by_cases hω : ω ∈ A
    · rw [Set.indicator_apply A (fun _ => (1 : ℝ)) ω]
      simp [hω]
    · rw [Set.indicator_apply A (fun _ => (1 : ℝ)) ω]
      simp [hω]
  exact hinteq.congr (Eventually.of_forall fun ω => congrFun (hfun.trans hfun2).symm ω)

private lemma markProcess_nodeEta_eq_nodeG_of_mem_nodeGood (μ : Measure (WithTop ℝ≥0 × S))
    [IsProbabilityMeasure μ] (τ' : Ω → WithTop ℝ≥0) {B : Set S} (hB : MeasurableSet B)
    {ω : Ω} (hω : ω ∈ nodeGood μ τ') (t : ℝ≥0) :
    markProcess (nodeEta μ τ') B t ω = nodeG μ B ((min (t : WithTop ℝ≥0) (τ' ω)).untopD 0) := by
  unfold markProcess nodeG
  rw [nodeEta_apply_ioc μ τ' ω hB, ite_eq_left hω]
  rw [coe_untopD_min t (τ' ω)]

omit [IsProbabilityMeasure P] in
private lemma integral_markProcess_singlePointMeasure (hτ : Measurable τ) (hχ : Measurable χ)
    {B : Set S} (hB : MeasurableSet B) (t : ℝ≥0) :
    ∫ ω : NullMeasurableSpace Ω P, markProcess (singlePointMeasure τ χ) B t ω ∂P.completion =
      (nodeLaw P τ χ (Set.Ioc (0 : WithTop ℝ≥0) (t : WithTop ℝ≥0) ×ˢ B)).toReal := by
  have hτQ : @Measurable (NullMeasurableSpace Ω P) (WithTop ℝ≥0)
      (@NullMeasurableSpace.instMeasurableSpace Ω m P) inferInstance τ :=
    hτ.nullMeasurable.measurable'
  have hχQ : @Measurable (NullMeasurableSpace Ω P) S
      (@NullMeasurableSpace.instMeasurableSpace Ω m P) inferInstance χ :=
    hχ.nullMeasurable.measurable'
  let p : NullMeasurableSpace Ω P → Prop :=
    fun ω => 0 < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B
  let A : Set (NullMeasurableSpace Ω P) := {ω | p ω}
  have hAmeas : MeasurableSet A :=
    (measurableSet_lt measurable_const hτQ).inter
      ((measurableSet_le hτQ measurable_const).inter (hχQ hB))
  have hfun : (fun ω : NullMeasurableSpace Ω P =>
      markProcess (singlePointMeasure τ χ) B t ω) =
      fun ω : NullMeasurableSpace Ω P => if p ω then (1 : ℝ) else 0 := by
    funext ω
    rw [markProcess_singlePointMeasure_eq (τ := τ) (χ := χ) hB t ω]
  have hfun2 : (fun ω : NullMeasurableSpace Ω P => if p ω then (1 : ℝ) else 0) =
      A.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    rw [Set.indicator_apply A (fun _ => (1 : ℝ)) ω]
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  rw [hfun, hfun2, integral_indicator_const (1 : ℝ) hAmeas]
  simp only [smul_eq_mul, mul_one, measureReal_def]
  congr 1
  change P A = (nodeLaw P τ χ) (Set.Ioc (0 : WithTop ℝ≥0) (t : WithTop ℝ≥0) ×ˢ B)
  unfold nodeLaw
  rw [Measure.map_apply (hτ.prodMk hχ) (measurableSet_Ioc.prod hB)]
  congr 1
  ext ω
  simp [A]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩

private lemma integral_markProcess_nodeEta (hτ : Measurable τ) (hχ : Measurable χ)
    {B : Set S} (hB : MeasurableSet B) (t : ℝ≥0) :
    ∫ ω : NullMeasurableSpace Ω P,
        markProcess (nodeEta (nodeLaw P τ χ) τ) B t ω ∂P.completion =
      (nodeLaw P τ χ (Set.Ioc (0 : WithTop ℝ≥0) (t : WithTop ℝ≥0) ×ˢ B)).toReal := by
  let μ : Measure (WithTop ℝ≥0 × S) := nodeLaw P τ χ
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hτ.prodMk hχ).aemeasurable).2 inferInstance
  let Y : NullMeasurableSpace Ω P → ℝ :=
    fun ω => markProcess (nodeEta μ τ) B t ω
  have hY_nn : 0 ≤ᵐ[P.completion] Y :=
    Eventually.of_forall fun ω => ENNReal.toReal_nonneg
  have hY_meas : AEStronglyMeasurable Y P.completion := by
    have hηmeas : Measurable fun ω : NullMeasurableSpace Ω P => nodeEta μ τ ω :=
      nodeEta_measurable (P := P) (τ := τ) (χ := χ) hτ hχ
    have hmeas : Measurable fun ω : NullMeasurableSpace Ω P =>
        nodeEta μ τ ω (Set.Ioc 0 t ×ˢ B) :=
      (Measure.measurable_coe (measurableSet_Ioc.prod hB)).comp hηmeas
    exact (ENNReal.measurable_toReal.comp hmeas).aestronglyMeasurable
  have hlin : ∫⁻ ω : NullMeasurableSpace Ω P, ENNReal.ofReal (Y ω) ∂P.completion =
      ∫⁻ ω : NullMeasurableSpace Ω P, nodeEta μ τ ω (Set.Ioc 0 t ×ˢ B) ∂P.completion := by
    refine lintegral_congr fun ω => ?_
    have hfin : nodeEta μ τ ω (Set.Ioc 0 t ×ˢ B) < ∞ := nodeEta_Ioc_lt_top μ τ ω B t
    have hYval : Y ω = (nodeEta μ τ ω (Set.Ioc 0 t ×ˢ B)).toReal := rfl
    rw [hYval, ENNReal.ofReal_toReal (ne_of_lt hfin)]
  calc ∫ ω : NullMeasurableSpace Ω P, Y ω ∂P.completion
      = (∫⁻ ω : NullMeasurableSpace Ω P, ENNReal.ofReal (Y ω) ∂P.completion).toReal :=
        integral_eq_lintegral_of_nonneg_ae hY_nn hY_meas
    _ = (∫⁻ ω : NullMeasurableSpace Ω P,
          nodeEta μ τ ω (Set.Ioc 0 t ×ˢ B) ∂P.completion).toReal := by
        rw [hlin]
    _ = (μ (Set.Ioc (0 : WithTop ℝ≥0) (t : WithTop ℝ≥0) ×ˢ B)).toReal := by
        rw [nodeEta_lintegral_ioc_completion (P := P) hτ hχ hB]

private lemma isStoppingTime_augmentation_tau (hτ : Measurable τ) (hχ : Measurable χ)
    (hpos : ∀ᵐ ω ∂P, 0 < τ ω) :
    IsStoppingTime ((Filtration.ofRandomMeasure (singlePointMeasure τ χ)
      (measurable_singlePointMeasure hτ hχ)).augmentation P) τ := by
  let ξ : Ω → Measure (ℝ≥0 × S) := singlePointMeasure τ χ
  let hξ : Measurable ξ := measurable_singlePointMeasure hτ hχ
  let 𝓕 : Filtration ℝ≥0 m := Filtration.ofRandomMeasure ξ hξ
  let 𝓖 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) :=
    𝓕.augmentation P
  have h𝓖_comp : 𝓖.IsCompleteFor P.completion := (augmentation_isLeast 𝓕 P).1.2.1
  intro t
  let A : Set Ω := {ω | 0 < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0)}
  let Z : Set Ω := {ω | τ ω = (0 : WithTop ℝ≥0)}
  have hA_raw : MeasurableSet[𝓕 t] A := raw_measurableSet_tau_pos_le hτ hχ t
  have hA_𝓖 : MeasurableSet[𝓖 t] A := (augmentation_isLeast 𝓕 P).1.2.2 t A hA_raw
  have hZ_Q : P.completion Z = 0 := by
    change P Z = 0
    have hpos_not : ∀ᵐ ω ∂P, ¬ τ ω = (0 : WithTop ℝ≥0) := by
      filter_upwards [hpos] with ω hω
      exact ne_of_gt hω
    rw [ae_iff] at hpos_not
    have hset : {a : Ω | ¬ ¬ τ a = (0 : WithTop ℝ≥0)} = Z := by
      ext x
      simp [Z]
    rw [hset] at hpos_not
    exact hpos_not
  have hZ_𝓖 : MeasurableSet[𝓖 t] Z := h𝓖_comp.measurableSet_of_null t Z hZ_Q
  have hunion : {ω : NullMeasurableSpace Ω P | τ ω ≤ (t : WithTop ℝ≥0)} = A ∪ Z := by
    ext ω
    simp only [Set.mem_ofPred_eq, A, Z]
    constructor
    · intro hle
      by_cases hpos' : 0 < τ ω
      · exact Or.inl ⟨hpos', hle⟩
      · right
        exact le_antisymm (le_of_not_gt hpos') zero_le
    · rintro (⟨_, hle⟩ | hzero)
      · exact hle
      · rw [hzero]
        exact zero_le
  rw [hunion]
  exact hA_𝓖.union hZ_𝓖

private lemma augmentation_event_decides_future_tau (hτ : Measurable τ) (hχ : Measurable χ)
    {s u : ℝ≥0} (hsu : s < u) {E : Set (NullMeasurableSpace Ω P)}
    (hE : MeasurableSet[((Filtration.ofRandomMeasure (singlePointMeasure τ χ)
      (measurable_singlePointMeasure hτ hχ)).augmentation P) s] E) :
    P.completion (E ∩ {ω | (u : WithTop ℝ≥0) < τ ω}) = 0 ∨
    P.completion ({ω | (u : WithTop ℝ≥0) < τ ω} \ E) = 0 := by
  let ξ : Ω → Measure (ℝ≥0 × S) := singlePointMeasure τ χ
  let hξ : Measurable ξ := measurable_singlePointMeasure hτ hχ
  let 𝓕 : Filtration ℝ≥0 m := Filtration.ofRandomMeasure ξ hξ
  obtain ⟨E', hE'meas, hE'ae⟩ := (augmentation_eq 𝓕 P s).1 E |>.1 hE
  have hE'u : MeasurableSet[𝓕 u] E' := hE'meas u hsu
  let δ := {r : ℝ≥0 // r ≤ u}
  let Xf : δ → Ω → ({B : Set S // MeasurableSet B} → ℝ≥0∞) :=
    fun r ω B => ξ ω (Set.Ioc 0 r.1 ×ˢ B.1)
  let Z : Ω → (δ → ({B : Set S // MeasurableSet B} → ℝ≥0∞)) := fun ω r B => Xf r ω B
  have hZeq : MeasurableSpace.comap Z inferInstance = 𝓕 u := by
    have h1 : MeasurableSpace.comap Z inferInstance =
        ⨆ r : δ, MeasurableSpace.comap (Xf r) inferInstance :=
      MeasurableSpace.comap_process_pi Xf
    rw [h1]
    unfold 𝓕 Filtration.ofRandomMeasure Filtration.induced
    rw [← iSup_subtype' (p := fun r : ℝ≥0 => r ≤ u)
      (f := fun r _ => MeasurableSpace.comap
        (fun ω (B : {B : Set S // MeasurableSet B}) => ξ ω (Set.Ioc 0 r ×ˢ B.1)) inferInstance)]
  have hE'comap : MeasurableSet[MeasurableSpace.comap Z inferInstance] E' := by
    rw [hZeq]
    exact hE'u
  obtain ⟨C, _, hEC⟩ := MeasurableSpace.measurableSet_comap.mp hE'comap
  have hZzero : ∀ ω : Ω, (u : WithTop ℝ≥0) < τ ω → Z ω = 0 := by
    intro ω hω
    funext r B
    change ξ ω (Set.Ioc 0 r.1 ×ˢ B.1) = 0
    cases hτeq : τ ω with
    | top =>
      have hξ0 : ξ ω = 0 := by
        unfold ξ singlePointMeasure
        rw [hτeq]
        exact ite_eq_left rfl
      rw [hξ0]
      simp
    | coe a =>
      have hω' := hω
      rw [hτeq] at hω'
      have ha : u < a := WithTop.coe_lt_coe.mp hω'
      have hnotmem : (a, χ ω) ∉ Set.Ioc (0 : ℝ≥0) r.1 ×ˢ B.1 := by
        intro hp
        have hle : a ≤ r.1 := hp.1.2
        exact (not_le.mpr (lt_of_le_of_lt r.2 ha)) hle
      have hξd : ξ ω = Measure.dirac (a, χ ω) := by
        unfold ξ singlePointMeasure
        rw [hτeq, ite_eq_right WithTop.coe_ne_top, WithTop.untopD_coe]
      rw [hξd, Measure.dirac_apply' _ (measurableSet_Ioc.prod B.2)]
      simp [Set.indicator, hnotmem]
  have hE'ae_Q : E =ᵐ[P.completion] E' := by
    rw [Measure.ae_completion]
    exact hE'ae
  by_cases h0 : (0 : δ → ({B : Set S // MeasurableSet B} → ℝ≥0∞)) ∈ C
  · right
    have hsub : {ω : Ω | (u : WithTop ℝ≥0) < τ ω} ⊆ E' := by
      intro ω hω
      rw [← hEC]
      show Z ω ∈ C
      rw [hZzero ω hω]
      exact h0
    have hE'E : P.completion (E' \ E) = 0 := (ae_eq_set.mp hE'ae_Q).2
    refine measure_mono_null ?_ hE'E
    intro ω hω
    exact ⟨hsub hω.1, hω.2⟩
  · left
    have hdisj : E' ∩ {ω : Ω | (u : WithTop ℝ≥0) < τ ω} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hωE', hωu⟩
      have hZC : Z ω ∈ C := by
        rw [← Set.mem_preimage, hEC]
        exact hωE'
      rw [hZzero ω hωu] at hZC
      exact h0 hZC
    have hE'E : P.completion (E \ E') = 0 := (ae_eq_set.mp hE'ae_Q).1
    refine measure_mono_null ?_ hE'E
    intro ω hω
    refine ⟨hω.1, ?_⟩
    intro hωE'
    have hmem : ω ∈ E' ∩ {ω : Ω | (u : WithTop ℝ≥0) < τ ω} := ⟨hωE', hω.2⟩
    rw [hdisj] at hmem
    exact hmem

private lemma markProcess_nodeEta_isCompensator (hτ : Measurable τ) (hχ : Measurable χ)
    (hpos : ∀ᵐ ω ∂P, 0 < τ ω) {B : Set S} (hB : MeasurableSet B) :
    IsCompensator (Ω := NullMeasurableSpace Ω P)
      ((Filtration.ofRandomMeasure (singlePointMeasure τ χ)
        (measurable_singlePointMeasure hτ hχ)).augmentation P)
      P.completion
      (markProcess (singlePointMeasure τ χ) B)
      (markProcess (fun ω : NullMeasurableSpace Ω P => nodeEta (nodeLaw P τ χ) τ ω) B) := by
  let μ : Measure (WithTop ℝ≥0 × S) := nodeLaw P τ χ
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hτ.prodMk hχ).aemeasurable).2 inferInstance
  let ξ : Ω → Measure (ℝ≥0 × S) := singlePointMeasure τ χ
  let hξ : Measurable ξ := measurable_singlePointMeasure hτ hχ
  let 𝓕 : Filtration ℝ≥0 m := Filtration.ofRandomMeasure ξ hξ
  let 𝓖 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) :=
    𝓕.augmentation P
  let X : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := markProcess ξ B
  let Y : ℝ≥0 → NullMeasurableSpace Ω P → ℝ :=
    markProcess (fun ω : NullMeasurableSpace Ω P => nodeEta μ τ ω) B
  have h𝓖_comp : 𝓖.IsCompleteFor P.completion := (augmentation_isLeast 𝓕 P).1.2.1
  have hX_rc : ∀ ω : NullMeasurableSpace Ω P, IsRightContinuous fun t : ℝ≥0 => X t ω :=
    fun ω => isRightContinuous_markProcess_singlePointMeasure (τ := τ) (χ := χ) hB ω
  have hY_rc : ∀ ω : NullMeasurableSpace Ω P, IsRightContinuous fun t : ℝ≥0 => Y t ω := by
    intro ω
    exact isRightContinuous_measure_Ioc_toReal (nodeEta μ τ ω) B hB (nodeEta_finite μ τ ω)
  have hX_adapt_raw : Adapted 𝓕 (markProcess ξ B) :=
    raw_adapted_markProcess_ofRandomMeasure hξ hB
  have hX_adapt : Adapted 𝓖 X := by
    intro t
    exact (hX_adapt_raw t).mono ((augmentation_isLeast 𝓕 P).1.2.2 t) le_rfl
  have hX_strong : StronglyAdapted 𝓖 X := Adapted.stronglyAdapted hX_adapt
  have hτ_stop : IsStoppingTime 𝓖 τ := isStoppingTime_augmentation_tau hτ hχ hpos
  let W : ℝ≥0 → NullMeasurableSpace Ω P → ℝ :=
    fun t ω => nodeG μ B ((min (t : WithTop ℝ≥0) (τ ω)).untopD 0)
  have hW_pred : IsStronglyPredictable 𝓖 W :=
    isStronglyPredictable_stoppedValue_untopD (𝓖 := 𝓖) hτ_stop (nodeG_measurable μ hB)
  have hGcP : P (nodeGood μ τ)ᶜ = 0 := by
    have hae := ae_forall_le_measure_Ici_pos (P := P) hτ hχ
    rw [ae_iff] at hae
    have hset : {ω : Ω | ¬ ∀ r ≤ τ ω, 0 < nodeSurv μ r} = (nodeGood μ τ)ᶜ := by
      ext ω
      simp [nodeGood]
    rw [← hset]
    simpa [μ, nodeSurv] using hae
  have hGcQ : P.completion (nodeGood μ τ)ᶜ = 0 := by
    change P (nodeGood μ τ)ᶜ = 0
    exact hGcP
  have hGaeQ : ∀ᵐ (ω : NullMeasurableSpace Ω P) ∂P.completion, ω ∈ nodeGood μ τ := by
    rw [ae_iff]
    change P.completion (nodeGood μ τ)ᶜ = 0
    exact hGcQ
  have hY_indist : Indistinguishable P.completion Y W := by
    filter_upwards [hGaeQ] with ω hω
    intro t
    have hωΩ : (show Ω from ω) ∈ nodeGood μ τ := hω
    change markProcess (nodeEta μ τ) B t (show Ω from ω) =
      nodeG μ B ((min (t : WithTop ℝ≥0) (τ ω)).untopD 0)
    exact markProcess_nodeEta_eq_nodeG_of_mem_nodeGood μ τ hB hωΩ t
  have hY_pred : IsStronglyPredictable 𝓖 Y :=
    isStronglyPredictable_of_indistinguishable h𝓖_comp hW_pred hY_indist hY_rc
  have hY_inc : IsIncreasingProcess 𝓖 Y := by
    refine ⟨hY_pred.stronglyAdapted.adapted, ?_, ?_, hY_rc⟩
    · intro ω
      change (nodeEta μ τ ω (Set.Ioc (0 : ℝ≥0) 0 ×ˢ B)).toReal = 0
      simp
    · intro ω s t hst
      change (nodeEta μ τ ω (Set.Ioc (0 : ℝ≥0) s ×ˢ B)).toReal ≤
        (nodeEta μ τ ω (Set.Ioc (0 : ℝ≥0) t ×ˢ B)).toReal
      have hsub : Set.Ioc (0 : ℝ≥0) s ×ˢ B ⊆ Set.Ioc (0 : ℝ≥0) t ×ˢ B :=
        Set.prod_mono (Set.Ioc_subset_Ioc_right hst) le_rfl
      have hne : nodeEta μ τ ω (Set.Ioc (0 : ℝ≥0) t ×ˢ B) ≠ ∞ :=
        ne_of_lt (nodeEta_Ioc_lt_top μ τ ω B t)
      exact ENNReal.toReal_mono hne (measure_mono hsub)
  have hY_intlim : HasIntegrableLimit P.completion Y :=
    nodeEta_markProcess_hasIntegrableLimit (P := P) (τ := τ) (χ := χ) (B := B) hτ hχ
  have hY_locint : HasLocallyIntegrableLimit 𝓖 P.completion Y := by
    refine ⟨fun _ _ => ⊤, isLocalizingSequence_const_top 𝓖 P.completion, fun n => ?_⟩
    simpa [stoppedProcess_const_top] using hY_intlim
  have hX_int : ∀ t : ℝ≥0, Integrable (X t) P.completion :=
    fun t => integrable_markProcess_singlePointMeasure (P := P) hτ hχ hB t
  have hY_int : ∀ t : ℝ≥0, Integrable (Y t) P.completion :=
    fun t => integrable_of_isIncreasingProcess_of_hasIntegrableLimit hY_inc hY_intlim t
  obtain ⟨D, hDint, hDbound⟩ :=
    exists_integrable_bound_of_isIncreasingProcess hY_inc hY_intlim
  have hDnonneg : ∀ᵐ ω ∂P.completion, 0 ≤ D ω := by
    filter_upwards [hDbound 0] with ω hω
    have hY0 : Y 0 ω = 0 := hY_inc.zero ω
    simpa [hY0] using hω
  have hN_bound : ∀ t : ℝ≥0, ∀ᵐ ω ∂P.completion, |X t ω - Y t ω| ≤ 1 + D ω := by
    intro t
    filter_upwards [hDbound t, hDnonneg] with ω hYb hD0
    have hXb : |X t ω| ≤ 1 := by
      change |markProcess (singlePointMeasure τ χ) B t ω| ≤ 1
      rw [markProcess_singlePointMeasure_eq (τ := τ) (χ := χ) hB t ω]
      split_ifs <;> norm_num
    have hYnn : 0 ≤ Y t ω := by
      have h0 : Y 0 ω = 0 := hY_inc.zero ω
      simpa [h0] using hY_inc.mono ω zero_le
    have hYle : Y t ω ≤ D ω := by
      rw [abs_of_nonneg hYnn] at hYb
      exact hYb
    calc |X t ω - Y t ω| ≤ |X t ω| + |Y t ω| := abs_sub _ _
      _ ≤ 1 + Y t ω := by
        rw [abs_of_nonneg hYnn]
        linarith
      _ ≤ 1 + D ω := by linarith
  have hN_adapt : StronglyAdapted 𝓖 (fun t ω => X t ω - Y t ω) :=
    hX_strong.sub hY_pred.stronglyAdapted
  have hN_rc : ∀ᵐ ω ∂P.completion, IsRightContinuous fun t : ℝ≥0 => X t ω - Y t ω := by
    refine Eventually.of_forall fun ω => ?_
    intro a
    exact (hX_rc ω a).sub (hY_rc ω a)
  have hN_const : ∀ ω : NullMeasurableSpace Ω P, ∀ s t : ℝ≥0,
      τ ω ≤ (s : WithTop ℝ≥0) → s ≤ t → X t ω - Y t ω = X s ω - Y s ω := by
    intro ω s t hτs hst
    have hXconst : X t ω = X s ω := by
      change markProcess (singlePointMeasure τ χ) B t ω =
        markProcess (singlePointMeasure τ χ) B s ω
      rw [markProcess_singlePointMeasure_eq (τ := τ) (χ := χ) hB t ω,
        markProcess_singlePointMeasure_eq (τ := τ) (χ := χ) hB s ω]
      have hτt : τ ω ≤ (t : WithTop ℝ≥0) := hτs.trans (WithTop.coe_le_coe.mpr hst)
      by_cases h0 : 0 < τ ω
      · by_cases hm : χ ω ∈ B
        · have hct : 0 < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B := ⟨h0, hτt, hm⟩
          have hcs : 0 < τ ω ∧ τ ω ≤ (s : WithTop ℝ≥0) ∧ χ ω ∈ B := ⟨h0, hτs, hm⟩
          rw [ite_eq_left hct, ite_eq_left hcs]
        · have hct : ¬ (0 < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B) := by tauto
          have hcs : ¬ (0 < τ ω ∧ τ ω ≤ (s : WithTop ℝ≥0) ∧ χ ω ∈ B) := by tauto
          rw [ite_eq_right hct, ite_eq_right hcs]
      · have hct : ¬ (0 < τ ω ∧ τ ω ≤ (t : WithTop ℝ≥0) ∧ χ ω ∈ B) := by tauto
        have hcs : ¬ (0 < τ ω ∧ τ ω ≤ (s : WithTop ℝ≥0) ∧ χ ω ∈ B) := by tauto
        rw [ite_eq_right hct, ite_eq_right hcs]
    have hYconst : Y t ω = Y s ω := by
      by_cases hω : ω ∈ nodeGood μ τ
      · have hτt : τ ω ≤ (t : WithTop ℝ≥0) := hτs.trans (WithTop.coe_le_coe.mpr hst)
        have hmin : min (t : WithTop ℝ≥0) (τ ω) = min (s : WithTop ℝ≥0) (τ ω) :=
          (min_eq_right hτt).trans (min_eq_right hτs).symm
        change markProcess (nodeEta μ τ) B t ω = markProcess (nodeEta μ τ) B s ω
        rw [markProcess_nodeEta_eq_nodeG_of_mem_nodeGood μ τ hB hω t,
          markProcess_nodeEta_eq_nodeG_of_mem_nodeGood μ τ hB hω s, hmin]
      · have hω' : (show Ω from ω) ∉ nodeGood μ τ := hω
        change (nodeEta μ τ ω (Set.Ioc (0 : ℝ≥0) t ×ˢ B)).toReal =
          (nodeEta μ τ ω (Set.Ioc (0 : ℝ≥0) s ×ˢ B)).toReal
        rw [nodeEta_apply_ioc μ τ ω hB, nodeEta_apply_ioc μ τ ω hB,
          ite_eq_right hω', ite_eq_right hω']
    rw [hXconst, hYconst]
  have hN_mean : ∀ t : ℝ≥0, ∫ ω : NullMeasurableSpace Ω P, (X t ω - Y t ω) ∂P.completion = 0 := by
    intro t
    rw [integral_sub (hX_int t) (hY_int t)]
    change (∫ ω : NullMeasurableSpace Ω P, markProcess (singlePointMeasure τ χ) B t ω ∂P.completion) -
      (∫ ω : NullMeasurableSpace Ω P, markProcess (nodeEta μ τ) B t ω ∂P.completion) = 0
    rw [integral_markProcess_singlePointMeasure (P := P) (τ := τ) (χ := χ) hτ hχ hB t,
      integral_markProcess_nodeEta (P := P) (τ := τ) (χ := χ) hτ hχ hB t,
      sub_self]
  have hH : ∀ s u : ℝ≥0, s < u → ∀ E : Set (NullMeasurableSpace Ω P),
      MeasurableSet[𝓖 s] E →
      P.completion (E ∩ {ω | (u : WithTop ℝ≥0) < τ ω}) = 0 ∨
      P.completion ({ω | (u : WithTop ℝ≥0) < τ ω} \ E) = 0 := by
    intro s u hsu E hE
    exact augmentation_event_decides_future_tau (P := P) (τ := τ) (χ := χ) hτ hχ hsu hE
  have hN_mart : Martingale (fun t ω => X t ω - Y t ω) 𝓖 P.completion :=
    martingale_of_ae_constant_after_stopped hτ_stop (N := fun t ω => X t ω - Y t ω)
      (fun t => (hX_int t).sub (hY_int t))
      ⟨fun ω => 1 + D ω, (integrable_const 1).add hDint, hN_bound⟩
      hN_adapt hN_rc hN_const hN_mean hH
  have hN_local : IsLocalMartingale 𝓖 P.completion (fun t ω => X t ω - Y t ω) := by
    refine ⟨hN_mart.1, ⟨fun _ _ => ⊤, isLocalizingSequence_const_top 𝓖 P.completion, fun n => ?_⟩⟩
    have hstopped : (fun t ω => stoppedProcess (fun t ω => X t ω - Y t ω) (fun _ => ⊤) t ω -
        (X 0 ω - Y 0 ω)) = fun t ω => X t ω - Y t ω := by
      funext t ω
      rw [stoppedProcess_const_top]
      have hX0 : X 0 ω = 0 := by
        change markProcess (singlePointMeasure τ χ) B 0 ω = 0
        rw [markProcess_singlePointMeasure_eq (τ := τ) (χ := χ) hB 0 ω]
        have hcond : ¬ (0 < τ ω ∧ τ ω ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) ∧ χ ω ∈ B) := by
          rintro ⟨h0, hle, -⟩
          exact (lt_irrefl (0 : WithTop ℝ≥0)) (lt_of_lt_of_le h0 hle)
        rw [ite_eq_right hcond]
      have hY0 : Y 0 ω = 0 := hY_inc.zero ω
      simp [hX0, hY0]
    rw [hstopped]
    exact hN_mart
  exact {
    isIncreasingProcess := hY_inc
    hasLocallyIntegrableLimit := hY_locint
    isPredictable := hY_pred
    isLocalMartingale := hN_local
    isRightContinuous := Eventually.of_forall hX_rc
  }

/-- [kallenberg2021], Proposition 10.23: the compensator of the single point measure `δ_{τ, χ}` for
the induced filtration is given by formula (5). -/
theorem exists_induced_compensator_singlePointMeasure [StandardBorelSpace S] (hτ : Measurable τ)
    (hχ : Measurable χ) (hpos : ∀ᵐ ω ∂P, 0 < τ ω) :
    ∃ η : NullMeasurableSpace Ω P → Measure (ℝ≥0 × S), Measurable η ∧ (∀ ω, η ω ({0} ×ˢ Set.univ) = 0) ∧
      (∀ ω (t : ℝ≥0), η ω (Set.Icc 0 t ×ˢ Set.univ) < ∞) ∧
        (∀ B, MeasurableSet B → IsCompensator (Ω := NullMeasurableSpace Ω P)
          ((Filtration.ofRandomMeasure (singlePointMeasure τ χ) (measurable_singlePointMeasure hτ hχ)).augmentation P)
            P.completion (markProcess (singlePointMeasure τ χ) B) (markProcess η B)) ∧
          ∀ᵐ ω ∂P, ∀ (t : ℝ≥0) (B : Set S), MeasurableSet B → η ω (Set.Ioc 0 t ×ˢ B) =
            ∫⁻ p in Set.Ioc 0 (min (t : WithTop ℝ≥0) (τ ω)) ×ˢ B,
              (P.map (fun ω ↦ (τ ω, χ ω)) (Set.Ici p.1 ×ˢ Set.univ))⁻¹ ∂P.map (fun ω ↦ (τ ω, χ ω)) := by
  let μ : Measure (WithTop ℝ≥0 × S) := nodeLaw P τ χ
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hτ.prodMk hχ).aemeasurable).2 inferInstance
  let η : NullMeasurableSpace Ω P → Measure (ℝ≥0 × S) := fun ω => nodeEta μ τ ω
  refine ⟨η, ?_, ?_, ?_, ?_, ?_⟩
  · change Measurable fun ω : NullMeasurableSpace Ω P => nodeEta (nodeLaw P τ χ) τ ω
    exact nodeEta_measurable (P := P) (τ := τ) (χ := χ) hτ hχ
  · intro ω
    change nodeEta (nodeLaw P τ χ) τ (show Ω from ω) ({0} ×ˢ Set.univ) = 0
    exact nodeEta_zero (nodeLaw P τ χ) τ (show Ω from ω)
  · intro ω t
    change nodeEta (nodeLaw P τ χ) τ (show Ω from ω) (Set.Icc 0 t ×ˢ Set.univ) < ∞
    exact nodeEta_finite (nodeLaw P τ χ) τ (show Ω from ω) t
  · intro B hB
    exact markProcess_nodeEta_isCompensator (P := P) hτ hχ hpos hB
  · have hGcP : P (nodeGood μ τ)ᶜ = 0 := by
      have hae := ae_forall_le_measure_Ici_pos (P := P) hτ hχ
      rw [ae_iff] at hae
      have hset : {ω : Ω | ¬ ∀ r ≤ τ ω, 0 < nodeSurv μ r} = (nodeGood μ τ)ᶜ := by
        ext ω
        simp [nodeGood]
      rw [← hset]
      simpa [μ, nodeSurv] using hae
    have hGae : ∀ᵐ ω : Ω ∂P, ω ∈ nodeGood μ τ := by
      rw [ae_iff]
      exact hGcP
    change ∀ᵐ (ω : Ω) ∂P, ∀ (t : ℝ≥0) (B : Set S), MeasurableSet B →
      nodeEta (nodeLaw P τ χ) τ ω (Set.Ioc 0 t ×ˢ B) =
        ∫⁻ p in Set.Ioc 0 (min (t : WithTop ℝ≥0) (τ ω)) ×ˢ B,
          (P.map (fun ω ↦ (τ ω, χ ω)) (Set.Ici p.1 ×ˢ Set.univ))⁻¹ ∂P.map (fun ω ↦ (τ ω, χ ω))
    filter_upwards [hGae] with ω hω t B hB
    rw [nodeEta_apply_ioc μ τ ω hB, ite_eq_left hω]
    rfl

end InducedCompensator

end Kallenberg.Internal.Compensator
