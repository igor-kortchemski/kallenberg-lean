/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping

/-! # Auxiliary results: the inverse clock: optional times, values, and its filtration

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.DefinitionChecks`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

/-- A complete filtration contains every time almost surely equal to an optional time. -/
private lemma isStoppingTime_of_ae_eq {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
    (h𝓕 : 𝓕.IsCompleteFor P) {τ σ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (h : τ =ᵐ[P] σ) : IsStoppingTime 𝓕 σ := by
  intro t
  let N : Set Ω := {ω | τ ω ≠ σ ω}
  have hN0 : P N = 0 := by
    have h' : ∀ᵐ ω ∂P, τ ω = σ ω := h
    rw [ae_iff] at h'
    simpa [N] using h'
  have hNt : MeasurableSet[𝓕 t] N := h𝓕.measurableSet_of_null t N hN0
  have hS : MeasurableSet[𝓕 t] {ω | τ ω ≤ t} := hτ t
  have hset : {ω | σ ω ≤ t} = ({ω | σ ω ≤ t} ∩ N) ∪ ({ω | τ ω ≤ t} ∩ Nᶜ) := by
    ext ω
    by_cases hω : ω ∈ N
    · simp [hω]
    · have hEq : τ ω = σ ω := by
        by_contra hne
        exact hω hne
      simp [hω, hEq]
  rw [hset]
  refine MeasurableSet.union ?_ ?_
  · exact h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_right hN0)
  · exact hS.inter hNt.compl

/-- The inverse clock of a nonnegative continuous nondecreasing path is finite exactly below its
terminal value. -/
private lemma inverseRate_lt_top_iff_lt_terminalValue {f : ℝ≥0 → ℝ} (hmono : Monotone f)
    (h0 : f 0 = 0) (s : ℝ≥0) :
    sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | (s : ℝ) < f t}) < ⊤ ↔
      (s : ℝ≥0∞) < ⨆ t : ℝ≥0, ENNReal.ofReal (f t) := by
  have hft_nonneg : ∀ t : ℝ≥0, 0 ≤ f t := fun t ↦ by
    simpa [h0] using hmono zero_le
  constructor
  · intro h
    rw [sInf_lt_iff] at h
    obtain ⟨a, ⟨t, ht, rfl⟩, -⟩ := h
    have hpos : 0 < f t := lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ (s : ℝ)) ht
    have h1 : ENNReal.ofReal (s : ℝ) < ENNReal.ofReal (f t) :=
      (ENNReal.ofReal_lt_ofReal_iff hpos).2 ht
    rw [← ENNReal.ofReal_coe_nnreal (p := s)]
    exact h1.trans_le (le_iSup (fun t : ℝ≥0 ↦ ENNReal.ofReal (f t)) t)
  · intro h
    rw [lt_iSup_iff] at h
    obtain ⟨t, ht⟩ := h
    rw [← ENNReal.ofReal_coe_nnreal (p := s)] at ht
    have hst : (s : ℝ) < f t := (ENNReal.ofReal_lt_ofReal_iff'.1 ht).1
    rw [sInf_lt_iff]
    exact ⟨(t : WithTop ℝ≥0), ⟨t, hst, rfl⟩, WithTop.coe_lt_top t⟩

/-- A continuous path with `f 0 = 0` has value `s` at the inverse clock of the level `s`, when
finite. -/
private lemma value_at_sInf {f : ℝ≥0 → ℝ} (hcont : Continuous f)
    (h0 : f 0 = 0) {s t : ℝ≥0}
    (hτ : sInf ((fun u : ℝ≥0 ↦ (u : WithTop ℝ≥0)) '' {u | (s : ℝ) < f u}) = (t : WithTop ℝ≥0)) :
    f t = s := by
  let S : Set (WithTop ℝ≥0) := (fun u : ℝ≥0 ↦ (u : WithTop ℝ≥0)) '' {u | (s : ℝ) < f u}
  have hchoose (n : ℕ) : ∃ u : ℝ≥0, (s : ℝ) < f u ∧ u < t + ((n : ℝ≥0) + 1)⁻¹ := by
    have hlt : sInf S < ((t + ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : WithTop ℝ≥0) := by
      rw [show sInf S = (t : WithTop ℝ≥0) from hτ]
      exact WithTop.coe_lt_coe.2 (lt_add_of_pos_right t (by positivity))
    obtain ⟨a, haS, ha⟩ := sInf_lt_iff.1 hlt
    obtain ⟨u, hu, rfl⟩ := haS
    exact ⟨u, hu, WithTop.coe_lt_coe.1 ha⟩
  let u : ℕ → ℝ≥0 := fun n ↦ Classical.choose (hchoose n)
  have hu_spec (n : ℕ) : (s : ℝ) < f (u n) ∧ u n < t + ((n : ℝ≥0) + 1)⁻¹ :=
    Classical.choose_spec (hchoose n)
  have ht_le_u (n : ℕ) : t ≤ u n := by
    have hmem : ((u n : ℝ≥0) : WithTop ℝ≥0) ∈ S := ⟨u n, (hu_spec n).1, rfl⟩
    have hlower := sInf_le hmem
    rw [show sInf S = (t : WithTop ℝ≥0) from hτ] at hlower
    exact WithTop.coe_le_coe.1 hlower
  have hu_tendsto : Tendsto u atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ ht_le_u (fun n ↦ (hu_spec n).2.le)
    simpa [one_div] using
      (tendsto_const_nhds (x := t)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  have hft_tendsto : Tendsto (fun n : ℕ ↦ f (u n)) atTop (𝓝 (f t)) :=
    hcont.tendsto t |>.comp hu_tendsto
  have hlower : s ≤ f t :=
    ge_of_tendsto hft_tendsto (Filter.Eventually.of_forall fun n ↦ le_of_lt (hu_spec n).1)
  refine le_antisymm ?_ hlower
  by_contra hle
  have hle : (s : ℝ) < f t := lt_of_not_ge hle
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ t) with h | h
    · subst t
      rw [h0] at hle
      exact absurd hle (not_lt.2 (by positivity : (0 : ℝ) ≤ (s : ℝ)))
    · exact h
  have : NeBot (𝓝[<] t) := nhdsLT_neBot_of_exists_lt ⟨0, ht_pos⟩
  have hev : ∀ᶠ u : ℝ≥0 in 𝓝 t, (s : ℝ) < f u :=
    (hcont.continuousAt (x := t)).eventually (isOpen_Ioi.mem_nhds hle)
  obtain ⟨u₀, hu₀t, hsu₀⟩ := hev.exists_lt
  have hmem : ((u₀ : ℝ≥0) : WithTop ℝ≥0) ∈ S := ⟨u₀, hsu₀, rfl⟩
  have hlow := sInf_le hmem
  rw [show sInf S = (t : WithTop ℝ≥0) from hτ] at hlow
  exact absurd (WithTop.coe_le_coe.1 hlow) (not_le.2 hu₀t)

section InverseRate

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], Theorem 19.4: the inverse clock of an adapted, almost surely continuous and
nondecreasing process is made of optional times; almost surely, its finite values are exactly the
levels below the terminal value of the process, and at a finite inverse time the process takes the
level. -/
theorem isStoppingTime_inverseRate (h𝓕 : 𝓕.IsCompleteFor P) {C : ℝ≥0 → Ω → ℝ} (hC : Adapted 𝓕 C)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω) (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ C t ω)
    (h0 : ∀ᵐ ω ∂P, C 0 ω = 0) :
    (∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate C s)) ∧
      ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (inverseRate C s ω < ⊤ ↔ (s : ℝ≥0∞) < terminalValue C ω) ∧
        ∀ t : ℝ≥0, inverseRate C s ω = t → C t ω = s := by
  have hCstrong : StronglyAdapted 𝓕 C := fun t ↦ (hC t).stronglyMeasurable
  obtain ⟨C', hC'strong, hC'cont, hC'ind⟩ :=
    Kallenberg.Internal.StochasticCalculus.exists_continuous_indistinguishable h𝓕 hCstrong hcont
  have hC'prog : IsStronglyProgressive 𝓕 C' :=
    Kallenberg.Internal.StochasticCalculus.isStronglyProgressive_of_isRightContinuous hC'strong
      (fun ω ↦ (hC'cont ω).isRightContinuous)
  have hstopC' (s : ℝ≥0) : IsStoppingTime 𝓕 (inverseRate C' s) := by
    have hprog : IsProgressive 𝓕 fun t ω ↦
        {p : ℝ≥0 × Ω | (s : ℝ) < C' p.1 p.2}.indicator (fun _ ↦ (1 : ℝ)) (t, ω) := by
      intro t
      let g : Set.Iic t × Ω → ℝ := fun p ↦ C' p.1 p.2
      have hg : StronglyMeasurable[Subtype.instMeasurableSpace.prod (𝓕 t)] g := hC'prog t
      have hB : MeasurableSet[Subtype.instMeasurableSpace.prod (𝓕 t)]
          {p : Set.Iic t × Ω | (s : ℝ) < g p} :=
        measurableSet_Ioi.preimage hg.measurable
      have hEq : (fun p : Set.Iic t × Ω ↦
          {p : ℝ≥0 × Ω | (s : ℝ) < C' p.1 p.2}.indicator (fun _ ↦ (1 : ℝ)) (p.1, p.2)) =
          {p : Set.Iic t × Ω | (s : ℝ) < g p}.indicator (fun _ ↦ (1 : ℝ)) := by
        funext p
        simp [Set.indicator, g]
      rw [hEq]
      exact Measurable.indicator measurable_const hB
    simpa [inverseRate] using Kallenberg.Internal.Martingale.isStoppingTime_debut h𝓕 hprog
  have hτ_ae (s : ℝ≥0) : inverseRate C s =ᵐ[P] inverseRate C' s := by
    filter_upwards [hC'ind] with ω hω
    have hset : {t : ℝ≥0 | (s : ℝ) < C t ω} = {t : ℝ≥0 | (s : ℝ) < C' t ω} := by
      ext t
      simp only [Set.mem_ofPred_eq]
      rw [hω t]
    simp only [inverseRate, debut, Set.mem_ofPred_eq, hset]
  have hstopC (s : ℝ≥0) : IsStoppingTime 𝓕 (inverseRate C s) :=
    isStoppingTime_of_ae_eq h𝓕 (hstopC' s) (hτ_ae s).symm
  refine ⟨hstopC, ?_⟩
  filter_upwards [hcont, hmono, h0] with ω hcontω hmonoω h0ω
  intro s
  constructor
  · simpa only [inverseRate, debut, Set.mem_ofPred_eq, terminalValue] using
      inverseRate_lt_top_iff_lt_terminalValue hmonoω h0ω s
  · intro t ht
    have ht' : sInf ((fun u : ℝ≥0 ↦ (u : WithTop ℝ≥0)) '' {u | (s : ℝ) < C u ω}) =
        (t : WithTop ℝ≥0) := by
      simpa only [inverseRate, debut, Set.mem_ofPred_eq] using ht
    simpa only using value_at_sInf hcontω h0ω ht'

end InverseRate

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- For any path, the inverse clock at `s` is the infimum of the inverse clocks at
`s + 1 / (n + 1)`, a strictly decreasing sequence tending to `s`. -/
theorem inverseRate_eq_iInf_add_inv {C : ℝ≥0 → Ω → ℝ} (s : ℝ≥0) (ω : Ω) :
    inverseRate C s ω = ⨅ n : ℕ, inverseRate C (s + ((n : ℝ≥0) + 1)⁻¹) ω := by
  refine le_antisymm ?_ ?_
  · refine le_iInf fun n => ?_
    simp only [inverseRate, debut]
    refine sInf_le_sInf ?_
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨t, ?_, rfl⟩
    have hsn : (s : ℝ) < ((s + ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) := by
      have hpos : (0 : ℝ≥0) < ((n : ℝ≥0) + 1)⁻¹ := by positivity
      exact_mod_cast lt_add_of_pos_right s hpos
    exact hsn.trans ht
  · simp only [inverseRate, debut]
    refine le_sInf ?_
    rintro _ ⟨t, ht, rfl⟩
    have hpos : 0 < C t ω - (s : ℝ) := sub_pos.2 ht
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
    have hsn : ((s + ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) < C t ω := by
      have hcast : ((s + ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) =
          (s : ℝ) + (((n : ℝ) + 1)⁻¹) := by
        simp
      rw [hcast]
      have hn' : ((n : ℝ) + 1)⁻¹ < C t ω - (s : ℝ) := by simpa [one_div] using hn
      linarith
    have hmem : ((t : ℝ≥0) : WithTop ℝ≥0) ∈
        (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
          {t | ((s + ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) < C t ω} :=
      ⟨t, hsn, rfl⟩
    calc (⨅ n : ℕ, sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
          {t | ((s + ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) < C t ω}))
        ≤ sInf ((fun t : ℝ≥0 => (t : WithTop ℝ≥0)) ''
          {t | ((s + ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ) < C t ω}) := iInf_le _ n
      _ ≤ ((t : ℝ≥0) : WithTop ℝ≥0) := sInf_le hmem

/-- The σ-field at an optional time depends only on the time, not on the proof of optionality. -/
private lemma ambientSpace_congr_time {τ σ : Ω → WithTop ℝ≥0} (h : τ = σ)
    (hτ : IsStoppingTime 𝓕 τ) (hσ : IsStoppingTime 𝓕 σ) :
    hτ.ambientSpace = hσ.ambientSpace := by
  subst h
  rw [Subsingleton.elim hτ hσ]

/-- The σ-field at an optional time depends only on the filtration, not on the proof of optionality.
-/
private lemma ambientSpace_congr_filtration {𝓕₁ 𝓕₂ : Filtration ℝ≥0 m} (h𝓕 : 𝓕₁ = 𝓕₂)
    {τ : Ω → WithTop ℝ≥0} (h₁ : IsStoppingTime 𝓕₁ τ) (h₂ : IsStoppingTime 𝓕₂ τ) :
    h₁.ambientSpace = h₂.ambientSpace := by
  subst h𝓕
  rw [Subsingleton.elim h₁ h₂]

/-- The time-changed filtration of the inverse clock is the intersection of its values along
`s + 1 / (n + 1)`. -/
theorem filtration_eq_iInf_inverseRate [𝓕.IsRightContinuous] {C : ℝ≥0 → Ω → ℝ}
    (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate C s)) (s : ℝ≥0) :
    inverseRateFiltration 𝓕 C hτ s =
      ⨅ n : ℕ, inverseRateFiltration 𝓕 C hτ (s + ((n : ℝ≥0) + 1)⁻¹) := by
  let seq : ℕ → ℝ≥0 := fun n => s + ((n : ℝ≥0) + 1)⁻¹
  have hweak : ∀ n, IsWeaklyOptional 𝓕 (inverseRate C (seq n)) :=
    fun n t _ => (hτ (seq n)).measurableSet_lt t
  obtain ⟨hσ, hσspace⟩ :=
    Kallenberg.isWeaklyOptional_iInf (𝓕 := 𝓕) (τ := fun n => inverseRate C (seq n)) hweak
  let σ : Ω → WithTop ℝ≥0 := fun ω => ⨅ n, inverseRate C (seq n) ω
  have hσ_stop_raw : IsStoppingTime 𝓕.rightCont σ :=
    (Kallenberg.isWeaklyOptional_iff (𝓕 := 𝓕) (τ := σ)).1 hσ
  have hσ_stop : IsStoppingTime 𝓕 σ := by
    rwa [Filtration.IsRightContinuous.eq (𝓕 := 𝓕)] at hσ_stop_raw
  have hpoint : inverseRate C s = σ := by
    funext ω
    exact inverseRate_eq_iInf_add_inv s ω
  have hspace : (hτ s).ambientSpace = (hσ_stop).ambientSpace :=
    ambientSpace_congr_time hpoint (hτ s) hσ_stop
  have hraw : (hσ_stop_raw).ambientSpace = (hσ_stop).ambientSpace :=
    ambientSpace_congr_filtration (Filtration.IsRightContinuous.eq (𝓕 := 𝓕)) hσ_stop_raw hσ_stop
  change (hτ s).ambientSpace = ⨅ n : ℕ, (hτ (seq n)).ambientSpace
  rw [hspace, ← hraw, hσspace]
  apply iInf_congr
  intro n
  let hweak_stop_raw : IsStoppingTime 𝓕.rightCont (inverseRate C (seq n)) :=
    (Kallenberg.isWeaklyOptional_iff (𝓕 := 𝓕) (τ := inverseRate C (seq n))).1 (hweak n)
  exact ambientSpace_congr_filtration (Filtration.IsRightContinuous.eq (𝓕 := 𝓕))
    hweak_stop_raw (hτ (seq n))

/-- [kallenberg2021], Theorem 19.4: the filtration of the inverse clock is right-continuous. -/
theorem isRightContinuous_inverseRateFiltration [𝓕.IsRightContinuous] {C : ℝ≥0 → Ω → ℝ}
    (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate C s)) :
    (inverseRateFiltration 𝓕 C hτ).IsRightContinuous := by
  refine ⟨fun s A hA => ?_⟩
  rw [Filtration.rightCont_eq] at hA
  simp only [MeasurableSpace.measurableSet_iInf] at hA
  rw [filtration_eq_iInf_inverseRate hτ s]
  simp only [MeasurableSpace.measurableSet_iInf]
  intro n
  exact hA (s + ((n : ℝ≥0) + 1)⁻¹) (lt_add_of_pos_right s (by positivity))

/-- [kallenberg2021], Theorem 19.4: the filtration of the inverse clock is complete for `P`. -/
theorem isCompleteFor_inverseRateFiltration {C : ℝ≥0 → Ω → ℝ}
    (h𝓕 : 𝓕.IsCompleteFor P)
    (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate C s)) :
    (inverseRateFiltration 𝓕 C hτ).IsCompleteFor P := by
  refine ⟨h𝓕.isComplete, fun s A hA0 => ?_⟩
  change MeasurableSet[(hτ s).ambientSpace] A
  exact ⟨h𝓕.isComplete.out A hA0, fun t =>
    h𝓕.measurableSet_of_null t _ (measure_mono_null Set.inter_subset_left hA0)⟩

/-- In a complete filtration, an event almost surely equal to a measurable event is measurable. -/
private lemma measurableSet_of_ae_eq_of_complete (h𝓕 : 𝓕.IsCompleteFor P) {k : ℝ≥0}
    {s t : Set Ω} (hs : MeasurableSet[𝓕 k] s) (h : s =ᵐ[P] t) :
    MeasurableSet[𝓕 k] t := by
  rcases ae_eq_set.1 h with ⟨hst, hts⟩
  have h1 : MeasurableSet[𝓕 k] (s \ t) := h𝓕.measurableSet_of_null k _ hst
  have h2 : MeasurableSet[𝓕 k] (t \ s) := h𝓕.measurableSet_of_null k _ hts
  have hset : t = (s \ (s \ t)) ∪ (t \ s) := by
    ext ω
    simp only [Set.mem_union, Set.mem_sdiff]
    tauto
  rw [hset]
  exact (hs.diff h1).union h2

/-- Almost surely, the terminal value is at most `s` exactly when the inverse clock at `s` is
infinite. -/
theorem ae_terminalValue_le_iff_inverseRate_eq_top [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {C : ℝ≥0 → Ω → ℝ} (hC : Adapted 𝓕 C)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω)
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ C t ω) (h0 : ∀ᵐ ω ∂P, C 0 ω = 0)
    (s : ℝ≥0) :
    {ω | terminalValue C ω ≤ (s : ℝ≥0∞)} =ᵐ[P] {ω | inverseRate C s ω = ⊤} := by
  filter_upwards [(isStoppingTime_inverseRate h𝓕 hC hcont hmono h0).2] with ω hω
  have h := (hω s).1
  rw [← not_lt, ← h, lt_top_iff_ne_top, not_not]

/-- The event that the inverse clock at `s` is infinite belongs to the time-changed filtration at
`s`. -/
theorem measurableSet_inverseRate_eq_top_inverseRateFiltration {C : ℝ≥0 → Ω → ℝ}
    (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate C s)) (s : ℝ≥0) :
    MeasurableSet[(inverseRateFiltration 𝓕 C hτ) s] {ω | inverseRate C s ω = ⊤} := by
  change MeasurableSet[(hτ s).ambientSpace] _
  refine ⟨(hτ s).measurable' (measurableSet_singleton ⊤), fun t => ?_⟩
  have hset : {ω | inverseRate C s ω = ⊤} ∩ {ω | inverseRate C s ω ≤ (t : WithTop ℝ≥0)} = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro htop hle
    rw [htop] at hle
    exact WithTop.not_top_le_coe _ hle
  rw [hset]
  exact @MeasurableSet.empty Ω (𝓕 t)

/-- The event that the terminal value is at most `s` belongs to the time-changed filtration at `s`.
-/
theorem measurableSet_terminalValue_le_inverseRateFiltration [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {C : ℝ≥0 → Ω → ℝ} (hC : Adapted 𝓕 C)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω)
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ C t ω) (h0 : ∀ᵐ ω ∂P, C 0 ω = 0)
    (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate C s)) (s : ℝ≥0) :
    MeasurableSet[(inverseRateFiltration 𝓕 C hτ) s] {ω | terminalValue C ω ≤ (s : ℝ≥0∞)} := by
  have hG : (inverseRateFiltration 𝓕 C hτ).IsCompleteFor P :=
    isCompleteFor_inverseRateFiltration h𝓕 hτ
  have hmeas : MeasurableSet[(inverseRateFiltration 𝓕 C hτ) s] {ω | inverseRate C s ω = ⊤} :=
    measurableSet_inverseRate_eq_top_inverseRateFiltration hτ s
  have hae : {ω | terminalValue C ω ≤ (s : ℝ≥0∞)} =ᵐ[P] {ω | inverseRate C s ω = ⊤} :=
    ae_terminalValue_le_iff_inverseRate_eq_top h𝓕 hC hcont hmono h0 s
  exact measurableSet_of_ae_eq_of_complete hG hmeas hae.symm

/-- For an optional time, the event `{t ≤ τ}` belongs to the σ-field at `τ`. -/
private lemma measurableSet_inverseRate_ge_ambientSpace {Ω : Type*} {m : MeasurableSpace Ω}
    {𝓕 : Filtration ℝ≥0 m} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) (t : ℝ≥0) :
    MeasurableSet[hτ.ambientSpace] {ω | (t : WithTop ℝ≥0) ≤ τ ω} := by
  have hcomp : {ω | (t : WithTop ℝ≥0) ≤ τ ω} = {ω | τ ω < (t : WithTop ℝ≥0)}ᶜ := by
    ext ω
    exact (not_lt (a := τ ω) (b := (t : WithTop ℝ≥0))).symm
  refine ⟨?_, fun u => ?_⟩
  · rw [hcomp]
    exact hτ.measurableSpace_le _ (hτ.measurableSet_lt' t).compl
  · by_cases hut : u < t
    · have hset : {ω | (t : WithTop ℝ≥0) ≤ τ ω} ∩ {ω | τ ω ≤ (u : WithTop ℝ≥0)} = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hge hle
        exact absurd (hge.trans hle) (not_le.2 (WithTop.coe_lt_coe.2 hut))
      rw [hset]
      exact @MeasurableSet.empty Ω (𝓕 u)
    · have hu_t : t ≤ u := le_of_not_gt hut
      have hA : MeasurableSet[𝓕 u] {ω | (t : WithTop ℝ≥0) ≤ τ ω} := by
        rw [hcomp]
        exact (𝓕.mono hu_t _ (hτ.measurableSet_lt t)).compl
      exact hA.inter (hτ u)

/-- The event `{C_t ≤ s}` belongs to the time-changed filtration at `s`. -/
theorem measurableSet_C_le_inverseRateFiltration [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {C : ℝ≥0 → Ω → ℝ} (hC : Adapted 𝓕 C)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω)
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ C t ω) (h0 : ∀ᵐ ω ∂P, C 0 ω = 0)
    (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate C s)) (t s : ℝ≥0) :
    MeasurableSet[(inverseRateFiltration 𝓕 C hτ) s] {ω | C t ω ≤ (s : ℝ)} := by
  have hae : {ω | C t ω ≤ (s : ℝ)} =ᵐ[P]
      {ω | (t : WithTop ℝ≥0) ≤ inverseRate C s ω} := by
    filter_upwards [(isStoppingTime_inverseRate h𝓕 hC hcont hmono h0).2, hmono] with ω hω hmonoω
    apply propext
    constructor
    · intro hCt
      by_contra hnot
      have hτlt : inverseRate C s ω < (t : WithTop ℝ≥0) := lt_of_not_ge hnot
      have hlow : (t : WithTop ℝ≥0) ≤ inverseRate C s ω := by
        simp only [inverseRate, debut]
        refine le_sInf ?_
        rintro _ ⟨u, hu, rfl⟩
        have hu' : (s : ℝ) < C u ω := by simpa only [Set.mem_ofPred_eq] using hu
        have hut : t ≤ u := by
          by_contra htu
          have hule : u ≤ t := le_of_not_ge htu
          have hle : C u ω ≤ C t ω := hmonoω hule
          linarith
        exact WithTop.coe_le_coe.2 hut
      exact hnot hlow
    · intro hle
      by_contra hnot
      have hst : (s : ℝ) < C t ω := lt_of_not_ge hnot
      have hτle : inverseRate C s ω ≤ (t : WithTop ℝ≥0) := by
        simp only [inverseRate, debut]
        exact sInf_le ⟨t, by simpa only [Set.mem_ofPred_eq] using hst, rfl⟩
      have hτeq : inverseRate C s ω = (t : WithTop ℝ≥0) := le_antisymm hτle hle
      have hval : C t ω = (s : ℝ) := (hω s).2 t hτeq
      linarith
  have hG : (inverseRateFiltration 𝓕 C hτ).IsCompleteFor P :=
    isCompleteFor_inverseRateFiltration h𝓕 hτ
  have hmeas : MeasurableSet[(inverseRateFiltration 𝓕 C hτ) s]
      {ω | (t : WithTop ℝ≥0) ≤ inverseRate C s ω} := by
    change MeasurableSet[(hτ s).ambientSpace] _
    exact measurableSet_inverseRate_ge_ambientSpace (hτ s) t
  exact measurableSet_of_ae_eq_of_complete hG hmeas hae.symm

/-- For fixed `t`, the value `C_t` is an optional time for the time-changed filtration of the
inverse clock. -/
theorem isStoppingTime_C_inverseRateFiltration [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {C : ℝ≥0 → Ω → ℝ} (hC : Adapted 𝓕 C)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω)
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ C t ω) (h0 : ∀ᵐ ω ∂P, C 0 ω = 0)
    (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate C s)) (t : ℝ≥0) :
    IsStoppingTime (inverseRateFiltration 𝓕 C hτ) (fun ω ↦ ENNReal.ofReal (C t ω)) := by
  intro s
  change MeasurableSet[(inverseRateFiltration 𝓕 C hτ) s]
    {ω | ENNReal.ofReal (C t ω) ≤ (s : WithTop ℝ≥0)}
  have hset : {ω | ENNReal.ofReal (C t ω) ≤ (s : ℝ≥0∞)} = {ω | C t ω ≤ (s : ℝ)} := by
    ext ω
    simp [ENNReal.ofReal_le_coe]
  rw [show (s : WithTop ℝ≥0) = (s : ℝ≥0∞) from rfl]
  rw [hset]
  exact measurableSet_C_le_inverseRateFiltration h𝓕 hC hcont hmono h0 hτ t s

/-- The variable `min (s, C_∞)` is measurable for the time-changed filtration at `s`. -/
theorem measurable_min_terminalValue_inverseRateFiltration [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {C : ℝ≥0 → Ω → ℝ} (hC : Adapted 𝓕 C)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω)
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ C t ω) (h0 : ∀ᵐ ω ∂P, C 0 ω = 0)
    (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate C s)) (s : ℝ≥0) :
    Measurable[(inverseRateFiltration 𝓕 C hτ) s]
      fun ω ↦ min (s : ℝ≥0∞) (terminalValue C ω) := by
  apply measurable_of_Iic
  intro q
  by_cases hq : q < (s : ℝ≥0∞)
  · have hqne : q ≠ ⊤ := by
      intro htop
      rw [htop] at hq
      exact not_lt.2 le_top hq
    obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.1 hqne
    have hrs : r < s := WithTop.coe_lt_coe.1 hq
    have hset : {ω | min (s : ℝ≥0∞) (terminalValue C ω) ≤ (r : ℝ≥0∞)} =
        {ω | terminalValue C ω ≤ (r : ℝ≥0∞)} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro hmin
        by_contra hgt
        have hlt : (r : ℝ≥0∞) < min (s : ℝ≥0∞) (terminalValue C ω) :=
          lt_min hq (lt_of_not_ge hgt)
        exact not_lt.2 hmin hlt
      · intro hle
        exact le_trans (min_le_right _ _) hle
    change MeasurableSet[(inverseRateFiltration 𝓕 C hτ) s]
      {ω | min (s : ℝ≥0∞) (terminalValue C ω) ≤ (r : ℝ≥0∞)}
    rw [hset]
    exact (inverseRateFiltration 𝓕 C hτ).mono (le_of_lt hrs) _
      (measurableSet_terminalValue_le_inverseRateFiltration h𝓕 hC hcont hmono h0 hτ r)
  · have hset : {ω | min (s : ℝ≥0∞) (terminalValue C ω) ≤ q} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact min_le_of_left_le (le_of_not_gt hq)
    change MeasurableSet[(inverseRateFiltration 𝓕 C hτ) s]
      {ω | min (s : ℝ≥0∞) (terminalValue C ω) ≤ q}
    rw [hset]
    exact @MeasurableSet.univ Ω ((inverseRateFiltration 𝓕 C hτ) s)

/-- The real-valued variable `min (s, C_∞)`, with the convention `∞` truncated at `s`, is measurable
for the time-changed filtration at `s`. -/
theorem measurable_min_terminalValue_toReal_inverseRateFiltration [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {C : ℝ≥0 → Ω → ℝ} (hC : Adapted 𝓕 C)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω)
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ C t ω) (h0 : ∀ᵐ ω ∂P, C 0 ω = 0)
    (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate C s)) (s : ℝ≥0) :
    Measurable[(inverseRateFiltration 𝓕 C hτ) s]
      fun ω ↦ (min (s : ℝ≥0∞) (terminalValue C ω)).toReal :=
  (measurable_min_terminalValue_inverseRateFiltration h𝓕 hC hcont hmono h0 hτ s).ennreal_toReal

/-- Almost surely, the process `C` is constant on `[t, τ_{C_t}]`. -/
theorem ae_const_on_inverseRate_Icc [IsProbabilityMeasure P] [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {C : ℝ≥0 → Ω → ℝ} (hC : Adapted 𝓕 C)
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω)
    (hmono : ∀ᵐ ω ∂P, Monotone fun t ↦ C t ω) (h0 : ∀ᵐ ω ∂P, C 0 ω = 0) :
    ∀ᵐ ω ∂P, ∀ t u : ℝ≥0, t ≤ u →
      (u : WithTop ℝ≥0) ≤ inverseRate C (C t ω) ω → C u ω = C t ω := by
  filter_upwards [(isStoppingTime_inverseRate h𝓕 hC hcont hmono h0).2, hmono, h0] with ω hω hmonoω h0ω
  intro t u htu hle
  have hnonneg : 0 ≤ C t ω := by
    simpa [h0ω] using hmonoω (show (0 : ℝ≥0) ≤ t from zero_le)
  let s : ℝ≥0 := ⟨C t ω, hnonneg⟩
  have hs : (s : ℝ) = C t ω := rfl
  rcases lt_or_ge (u : WithTop ℝ≥0) (inverseRate C s ω) with hlt | hge
  · have hle_C : C u ω ≤ C t ω := by
      by_contra hnot
      have hgt : C t ω < C u ω := lt_of_not_ge hnot
      have hmem : ((u : ℝ≥0) : WithTop ℝ≥0) ∈
          (fun v : ℝ≥0 => (v : WithTop ℝ≥0)) '' {v | (s : ℝ) < C v ω} :=
        ⟨u, by simpa [hs] using hgt, rfl⟩
      have hlow : inverseRate C s ω ≤ (u : WithTop ℝ≥0) := by
        simp only [inverseRate, debut]
        exact sInf_le hmem
      exact absurd hlow (not_le.2 hlt)
    exact le_antisymm (by simpa [hs] using hle_C) (hmonoω htu)
  · have hτeq : inverseRate C s ω = (u : WithTop ℝ≥0) := le_antisymm hge hle
    have hval : C u ω = (s : ℝ) := (hω s).2 u hτeq
    simpa [hs] using hval

end Kallenberg.Internal.BrownianCalculus
