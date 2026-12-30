/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Kallenberg.Internal.VagueConvergence.FiniteMeasureCompactness
public import Kallenberg.Internal.VagueConvergence.WeakVagueTopology
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.Analysis.SpecificLimits.Basic
public import Kallenberg.Internal.VagueConvergence.MeasureVersion

/-! # Auxiliary results: tightness of random measures for the weak topology

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.VagueCompactness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ENNReal NNReal Topology unitInterval

universe u

namespace Kallenberg.Internal.VagueConvergence

private lemma tsum_half_pow_add_one :
    (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1)) = 1 := by
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]

private lemma iInf_half_pow_add_one :
    (⨅ n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1)) = 0 :=
  iInf_eq_of_forall_le_of_tendsto (fun _ => zero_le)
    ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)).comp (tendsto_add_atTop_nat 1))

private lemma lintegral_min_compl_le_of_isCompact
    {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {A : Type*} {Ω : A → Type*} {m : ∀ a, MeasurableSpace (Ω a)} {P : ∀ a, Measure (Ω a)}
    [∀ a, IsProbabilityMeasure (P a)] {ξ : ∀ a, Ω a → Measure S}
    (hξ : ∀ a, IsRandomMeasure (ξ a) (P a))
    (hξb : ∀ a, ∀ᵐ ω ∂P a, IsFiniteMeasure (ξ a ω))
    {Kstar : Set (FiniteMeasure S)} (hKstar : IsCompact Kstar)
    {K : Set S} (a : A) :
    ∫⁻ ω, min (ξ a ω Kᶜ) 1 ∂P a ≤
      (⨆ μ ∈ Kstar, (μ : Measure S) Kᶜ) + P a {ω | (ξ a ω).finiteVersion ∉ Kstar} := by
  classical
  have : BorelSpace (FiniteMeasure S) := borelSpace_finiteMeasure
  have hKstar_meas : MeasurableSet Kstar := hKstar.isClosed.measurableSet
  let E : Set (Ω a) := {ω | (ξ a ω).finiteVersion ∈ Kstar}
  have hE_meas : MeasurableSet E :=
    (measurable_finiteVersion (S := S)).comp (hξ a).measurable hKstar_meas
  let M : ℝ≥0∞ := ⨆ μ ∈ Kstar, (μ : Measure S) Kᶜ
  have hbound_ae : ∀ᵐ ω ∂P a,
      min (ξ a ω Kᶜ) 1 ≤ M + Eᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    filter_upwards [hξb a] with ω hfin
    by_cases hE : ω ∈ E
    · have hmem : (ξ a ω).finiteVersion ∈ Kstar := hE
      have heq : ((ξ a ω).finiteVersion : Measure S) = ξ a ω := coe_finiteVersion_of_isFiniteMeasure hfin
      have hle : (ξ a ω) Kᶜ ≤ M := by
        have h := le_iSup₂ (f := fun μ (_ : μ ∈ Kstar) => (μ : Measure S) Kᶜ)
          (ξ a ω).finiteVersion hmem
        rwa [heq] at h
      have hle' : min (ξ a ω Kᶜ) 1 ≤ M := (min_le_left _ _).trans hle
      simpa [Set.indicator_apply, hE] using hle'
    · have hE' : ω ∈ Eᶜ := hE
      simp only [Set.indicator_of_mem hE']
      calc
        min (ξ a ω Kᶜ) 1 ≤ 1 := min_le_right _ _
        _ ≤ M + 1 := by
              simp [add_comm]
  calc
    ∫⁻ ω, min (ξ a ω Kᶜ) 1 ∂P a
      ≤ ∫⁻ ω, (M + Eᶜ.indicator (fun _ => (1 : ℝ≥0∞)) ω) ∂P a :=
        lintegral_mono_ae hbound_ae
    _ = M + P a Eᶜ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        congr 1
        simpa [Pi.one_def] using lintegral_indicator_one (μ := P a) hE_meas.compl
    _ = M + P a {ω | (ξ a ω).finiteVersion ∉ Kstar} := rfl

private lemma measure_lt_univ_le_measure_finiteVersion_notMem
    {S : Type*} [MeasurableSpace S]
    {A : Type*} {Ω : A → Type*} {m : ∀ a, MeasurableSpace (Ω a)} {P : ∀ a, Measure (Ω a)}
    {ξ : ∀ a, Ω a → Measure S}
    (hξb : ∀ a, ∀ᵐ ω ∂P a, IsFiniteMeasure (ξ a ω))
    {Kstar : Set (FiniteMeasure S)}
    {r : ℝ≥0} (hr : ∀ μ ∈ Kstar, (μ : Measure S) Set.univ ≤ (r : ℝ≥0∞)) (a : A) :
    P a {ω | (r : ℝ≥0∞) < ξ a ω Set.univ} ≤
      P a {ω | (ξ a ω).finiteVersion ∉ Kstar} := by
  have hsub : {ω | (r : ℝ≥0∞) < ξ a ω Set.univ} ⊆
      {ω | ¬ IsFiniteMeasure (ξ a ω)} ∪ {ω | (ξ a ω).finiteVersion ∉ Kstar} := by
    intro ω hω
    by_cases hfin : IsFiniteMeasure (ξ a ω)
    · refine Or.inr ?_
      intro hmem
      have heq : ((ξ a ω).finiteVersion : Measure S) = ξ a ω := coe_finiteVersion_of_isFiniteMeasure hfin
      have hle : ((ξ a ω).finiteVersion : Measure S) Set.univ ≤ (r : ℝ≥0∞) := hr _ hmem
      rw [heq] at hle
      exact (not_lt.mpr hle) hω
    · exact Or.inl hfin
  have hae : P a {ω | ¬ IsFiniteMeasure (ξ a ω)} = 0 := ae_iff.mp (hξb a)
  calc
    P a {ω | (r : ℝ≥0∞) < ξ a ω Set.univ}
      ≤ P a ({ω | ¬ IsFiniteMeasure (ξ a ω)} ∪ {ω | (ξ a ω).finiteVersion ∉ Kstar}) :=
        measure_mono hsub
    _ ≤ P a {ω | ¬ IsFiniteMeasure (ξ a ω)} + P a {ω | (ξ a ω).finiteVersion ∉ Kstar} :=
        measure_union_le _ _
    _ = P a {ω | (ξ a ω).finiteVersion ∉ Kstar} := by rw [hae, zero_add]

/-- [kallenberg2021], Theorem 23.15, second part: for a family of almost surely finite random
measures, weak tightness is equivalent to the uniform mass bound and the uniform compact-tail
integral condition for the whole space. -/
theorem isWeaklyTight_iff_tendsto_measure_univ_and_iInf_lintegral
    {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {A : Type*} {Ω : A → Type*} {m : ∀ a, MeasurableSpace (Ω a)} {P : ∀ a, Measure (Ω a)}
    [∀ a, IsProbabilityMeasure (P a)] {ξ : ∀ a, Ω a → Measure S}
    (hξ : ∀ a, IsRandomMeasure (ξ a) (P a))
    (hξb : ∀ a, ∀ᵐ ω ∂P a, IsFiniteMeasure (ξ a ω)) :
    IsWeaklyTight ξ P ↔
      Tendsto (fun r : ℝ≥0 ↦ ⨆ a, P a {ω | (r : ℝ≥0∞) < ξ a ω Set.univ}) atTop (𝓝 0) ∧
        ⨅ (K : Set S) (_ : IsCompact K), ⨆ a, ∫⁻ ω, min (ξ a ω Kᶜ) 1 ∂P a = 0 := by
  classical
  have : BorelSpace (FiniteMeasure S) := borelSpace_finiteMeasure
  have hν_meas : ∀ a, Measurable (fun ω : Ω a => (ξ a ω).finiteVersion) := fun a =>
    (measurable_finiteVersion (S := S)).comp (hξ a).measurable
  have hν_apply : ∀ (K : Set (FiniteMeasure S)), MeasurableSet K → ∀ a,
      (P a).map (fun ω : Ω a => (ξ a ω).finiteVersion) K =
        P a {ω | (ξ a ω).finiteVersion ∈ K} := by
    intro K hK a
    exact Measure.map_apply (hν_meas a) hK
  constructor
  · intro htight
    have htight' := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le (S := Set.range (fun a : A =>
        (P a).map fun ω => (ξ a ω).finiteVersion))).1 htight
    have hrange : ∀ a, (P a).map (fun ω : Ω a => (ξ a ω).finiteVersion) ∈
        Set.range (fun a : A => (P a).map fun ω => (ξ a ω).finiteVersion) :=
      fun a => Set.mem_range_self a
    constructor
    · rw [ENNReal.tendsto_nhds_zero]
      intro ε hε
      obtain ⟨Kstar, hKstar_cpt, hKstar_comp⟩ := htight' ε hε
      have hcomp_a : ∀ a, P a {ω | (ξ a ω).finiteVersion ∉ Kstar} ≤ ε := by
        intro a
        have h := hKstar_comp _ (hrange a)
        rw [hν_apply Kstarᶜ hKstar_cpt.isClosed.measurableSet.compl a] at h
        simpa using h
      have hcl : IsCompact (closure Kstar) := by
        rwa [hKstar_cpt.isClosed.closure_eq]
      obtain ⟨hMass, -⟩ := (isCompact_closure_finiteMeasure_iff (A := Kstar)).1 hcl
      let r₀ : ℝ≥0 := (⨆ μ ∈ Kstar, (μ : Measure S) Set.univ).toNNReal
      have hr₀ : (⨆ μ ∈ Kstar, (μ : Measure S) Set.univ) = (r₀ : ℝ≥0∞) :=
        (ENNReal.coe_toNNReal hMass.ne).symm
      have hrbound : ∀ μ ∈ Kstar, (μ : Measure S) Set.univ ≤ (r₀ : ℝ≥0∞) := by
        intro μ hμ
        rw [← hr₀]
        exact le_iSup₂ (f := fun μ (_ : μ ∈ Kstar) => (μ : Measure S) Set.univ) μ hμ
      refine eventually_atTop.2 ⟨r₀, fun r hr => ?_⟩
      have hle : ∀ a, P a {ω | (r : ℝ≥0∞) < ξ a ω Set.univ} ≤ ε := by
        intro a
        have hr' : ∀ μ ∈ Kstar, (μ : Measure S) Set.univ ≤ (r : ℝ≥0∞) := fun μ hμ =>
          (hrbound μ hμ).trans (ENNReal.coe_le_coe.mpr hr)
        exact (measure_lt_univ_le_measure_finiteVersion_notMem hξb hr' a).trans (hcomp_a a)
      exact iSup_le hle
    · refine le_antisymm ?_ zero_le
      refine ENNReal.le_of_forall_pos_le_add ?_
      intro δ hδ _
      have hδpos : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) := by exact_mod_cast hδ
      have hδhalf : (0 : ℝ≥0∞) < (δ : ℝ≥0∞) / 2 := ENNReal.half_pos hδpos.ne'
      obtain ⟨Kstar, hKstar_cpt, hKstar_comp⟩ := htight' ((δ : ℝ≥0∞) / 2) hδhalf
      have hcomp_a : ∀ a, P a {ω | (ξ a ω).finiteVersion ∉ Kstar} ≤ (δ : ℝ≥0∞) / 2 := by
        intro a
        have h := hKstar_comp _ (hrange a)
        rw [hν_apply Kstarᶜ hKstar_cpt.isClosed.measurableSet.compl a] at h
        simpa using h
      have hcl : IsCompact (closure Kstar) := by
        rwa [hKstar_cpt.isClosed.closure_eq]
      obtain ⟨-, hTail⟩ := (isCompact_closure_finiteMeasure_iff (A := Kstar)).1 hcl
      have hlt : (⨅ (K : Set S) (_ : IsCompact K), ⨆ μ ∈ Kstar, (μ : Measure S) Kᶜ) <
          (δ : ℝ≥0∞) / 2 := by
        rw [hTail]
        exact hδhalf
      rcases iInf_lt_iff.1 hlt with ⟨K, hK⟩
      rcases iInf_lt_iff.1 hK with ⟨hKcpt, hKlt⟩
      calc
        (⨅ (K : Set S) (_ : IsCompact K), ⨆ a, ∫⁻ ω, min (ξ a ω Kᶜ) 1 ∂P a)
          ≤ ⨆ a, ∫⁻ ω, min (ξ a ω Kᶜ) 1 ∂P a := iInf₂_le K hKcpt
        _ ≤ (⨆ μ ∈ Kstar, (μ : Measure S) Kᶜ) + (δ : ℝ≥0∞) / 2 := by
            refine iSup_le fun a => ?_
            exact (lintegral_min_compl_le_of_isCompact hξ hξb hKstar_cpt a).trans
              (add_le_add le_rfl (hcomp_a a))
        _ ≤ (δ : ℝ≥0∞) / 2 + (δ : ℝ≥0∞) / 2 := add_le_add hKlt.le le_rfl
        _ = (δ : ℝ≥0∞) := ENNReal.add_halves _
        _ = 0 + (δ : ℝ≥0∞) := by rw [zero_add]
  · rintro ⟨hT, hI⟩
    rw [IsWeaklyTight]
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    let η : ℝ≥0∞ := ε / 2
    have hηpos : 0 < η := ENNReal.half_pos hε.ne'
    have hT' : ∀ᶠ r : ℝ≥0 in atTop,
        (⨆ a, P a {ω | (r : ℝ≥0∞) < ξ a ω Set.univ}) ≤ η :=
      ENNReal.tendsto_nhds_zero.1 hT η hηpos
    obtain ⟨r₀, hr₀⟩ := eventually_atTop.1 hT'
    let t : ℕ → ℝ≥0∞ := fun n => (2⁻¹ : ℝ≥0∞) ^ (n + 1)
    have htpos : ∀ n : ℕ, 0 < t n := fun n =>
      ENNReal.pow_pos (by norm_num : (0 : ℝ≥0∞) < 2⁻¹) (n + 1)
    have htne0 : ∀ n : ℕ, t n ≠ 0 := fun n => (htpos n).ne'
    have htlt1 : ∀ n : ℕ, t n < 1 := by
      intro n
      exact pow_lt_one₀ (zero_le : (0 : ℝ≥0∞) ≤ 2⁻¹)
        (by norm_num : (2⁻¹ : ℝ≥0∞) < 1) (Nat.succ_ne_zero n)
    have htfin : ∀ n : ℕ, t n ≠ ∞ := fun n =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (htlt1 n).le
    have hKexists : ∀ n : ℕ, ∃ K : Set S, IsCompact K ∧
        ⨆ a, ∫⁻ ω, min (ξ a ω Kᶜ) 1 ∂P a ≤ t n * (η * t n) := by
      intro n
      have hpos : (0 : ℝ≥0∞) < t n * (η * t n) :=
        ENNReal.mul_pos (htne0 n) (mul_ne_zero hηpos.ne' (htne0 n))
      have hlt : (⨅ (K : Set S) (_ : IsCompact K),
          ⨆ a, ∫⁻ ω, min (ξ a ω Kᶜ) 1 ∂P a) < t n * (η * t n) := by
        rw [hI]
        exact hpos
      rcases iInf_lt_iff.1 hlt with ⟨K, hK⟩
      rcases iInf_lt_iff.1 hK with ⟨hKcpt, hKlt⟩
      exact ⟨K, hKcpt, hKlt.le⟩
    choose K hKcpt hKbound using hKexists
    let Aset : Set (FiniteMeasure S) :=
      {μ | (μ : Measure S) Set.univ ≤ (r₀ : ℝ≥0∞) ∧ ∀ n : ℕ, (μ : Measure S) (K n)ᶜ ≤ t n}
    have hAcpt : IsCompact (closure Aset) := by
      rw [isCompact_closure_finiteMeasure_iff]
      constructor
      · have hle : (⨆ μ ∈ Aset, (μ : Measure S) Set.univ) ≤ (r₀ : ℝ≥0∞) :=
          iSup₂_le fun μ hμ => hμ.1
        exact lt_of_le_of_lt hle ENNReal.coe_lt_top
      · have hKn : ∀ n : ℕ, (⨆ μ ∈ Aset, (μ : Measure S) (K n)ᶜ) ≤ t n :=
          fun n => iSup₂_le fun μ hμ => hμ.2 n
        refine le_antisymm ?_ zero_le
        calc
          (⨅ (K' : Set S) (_ : IsCompact K'), ⨆ μ ∈ Aset, (μ : Measure S) K'ᶜ)
            ≤ ⨅ n : ℕ, (⨆ μ ∈ Aset, (μ : Measure S) (K n)ᶜ) := by
              refine le_iInf fun n => ?_
              exact iInf₂_le (K n) (hKcpt n)
          _ ≤ ⨅ n : ℕ, t n := iInf_mono hKn
          _ = 0 := by simpa [t] using iInf_half_pow_add_one
    refine ⟨closure Aset, hAcpt, ?_⟩
    intro μ hμ
    rcases hμ with ⟨a, rfl⟩
    have hKstar_meas : MeasurableSet (closure Aset)ᶜ := hAcpt.isClosed.measurableSet.compl
    rw [hν_apply (closure Aset)ᶜ hKstar_meas a]
    let B0 : Set (Ω a) := {ω | ¬ IsFiniteMeasure (ξ a ω)}
    let B1 : Set (Ω a) := {ω | (r₀ : ℝ≥0∞) < ξ a ω Set.univ}
    let B2 : ℕ → Set (Ω a) := fun n => {ω | t n < ξ a ω (K n)ᶜ}
    have hsub : {ω : Ω a | (ξ a ω).finiteVersion ∉ closure Aset} ⊆
        B0 ∪ (B1 ∪ ⋃ n : ℕ, B2 n) := by
      intro ω hω
      by_cases hfin : IsFiniteMeasure (ξ a ω)
      · by_cases hmass : (r₀ : ℝ≥0∞) < ξ a ω Set.univ
        · exact Or.inr (Or.inl hmass)
        · by_cases hK : ∃ n : ℕ, t n < ξ a ω (K n)ᶜ
          · obtain ⟨n, hn⟩ := hK
            exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨n, hn⟩))
          · exfalso
            have heq : ((ξ a ω).finiteVersion : Measure S) = ξ a ω := coe_finiteVersion_of_isFiniteMeasure hfin
            have hnotmass : ξ a ω Set.univ ≤ (r₀ : ℝ≥0∞) := not_lt.mp hmass
            have hnotK : ∀ n, ξ a ω (K n)ᶜ ≤ t n := fun n =>
              not_lt.mp (fun h : t n < ξ a ω (K n)ᶜ => hK ⟨n, h⟩)
            have hmemA : (ξ a ω).finiteVersion ∈ Aset := by
              refine ⟨?_, ?_⟩
              · rw [heq]; exact hnotmass
              · intro n; rw [heq]; exact hnotK n
            exact hω (subset_closure hmemA)
      · exact Or.inl hfin
    have hB0 : P a B0 = 0 := ae_iff.mp (hξb a)
    have hB1 : P a B1 ≤ η := by
      have h := le_iSup (f := fun a' : A => P a' {ω | (r₀ : ℝ≥0∞) < ξ a' ω Set.univ}) a
      exact h.trans (hr₀ r₀ le_rfl)
    have hB2 : ∀ n : ℕ, P a (B2 n) ≤ η * t n := by
      intro n
      have hKcpt_meas : MeasurableSet (K n)ᶜ := (hKcpt n).isClosed.measurableSet.compl
      have hbar_meas : Measurable (fun ω : Ω a => min (ξ a ω (K n)ᶜ) 1) := by
        have hcoe : Measurable (fun ω : Ω a => ξ a ω (K n)ᶜ) :=
          (Measure.measurable_coe hKcpt_meas).comp (hξ a).measurable
        exact hcoe.min measurable_const
      have hmarkov : t n * P a (B2 n) ≤ ∫⁻ ω, min (ξ a ω (K n)ᶜ) 1 ∂P a := by
        have hmeasure : P a (B2 n) ≤ P a {ω | t n ≤ min (ξ a ω (K n)ᶜ) 1} := by
          refine measure_mono ?_
          intro ω hω
          exact (lt_min hω (htlt1 n)).le
        calc
          t n * P a (B2 n) ≤ t n * P a {ω | t n ≤ min (ξ a ω (K n)ᶜ) 1} :=
            mul_le_mul_right hmeasure (t n)
          _ ≤ ∫⁻ ω, min (ξ a ω (K n)ᶜ) 1 ∂P a :=
            mul_meas_ge_le_lintegral hbar_meas (t n)
      have hbound : t n * P a (B2 n) ≤ t n * (η * t n) :=
        hmarkov.trans ((le_iSup (fun a' : A => ∫⁻ ω, min (ξ a' ω (K n)ᶜ) 1 ∂P a') a).trans (hKbound n))
      exact (ENNReal.mul_le_mul_iff_right (htne0 n) (htfin n)).1 hbound
    have hSum : (∑' n : ℕ, P a (B2 n)) ≤ η := by
      calc
        (∑' n : ℕ, P a (B2 n)) ≤ ∑' n : ℕ, η * t n := ENNReal.tsum_le_tsum hB2
        _ = η * ∑' n : ℕ, t n := ENNReal.tsum_mul_left
        _ = η * 1 := by rw [show (∑' n : ℕ, t n) = 1 by simpa [t] using tsum_half_pow_add_one]
        _ = η := mul_one _
    calc
      P a {ω : Ω a | (ξ a ω).finiteVersion ∈ (closure Aset)ᶜ}
        = P a {ω : Ω a | (ξ a ω).finiteVersion ∉ closure Aset} := rfl
      _ ≤ P a (B0 ∪ (B1 ∪ ⋃ n : ℕ, B2 n)) := measure_mono hsub
      _ ≤ P a B0 + P a (B1 ∪ ⋃ n : ℕ, B2 n) := measure_union_le _ _
      _ ≤ P a B0 + (P a B1 + P a (⋃ n : ℕ, B2 n)) :=
          add_le_add_right (measure_union_le _ _) (P a B0)
      _ ≤ P a B0 + (P a B1 + ∑' n : ℕ, P a (B2 n)) :=
          add_le_add_right (add_le_add_right (measure_iUnion_le _) (P a B1)) (P a B0)
      _ ≤ 0 + (η + η) := by
          rw [hB0]
          exact add_le_add le_rfl (add_le_add hB1 hSum)
      _ = ε := by rw [zero_add, ENNReal.add_halves]

end Kallenberg.Internal.VagueConvergence
