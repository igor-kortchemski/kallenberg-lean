/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional

/-! # Auxiliary results: Entry times, one exponential interval, strong Markov processes

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.RegenerativeSets`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.LocalTime

section Regenerative

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}

private lemma mem_of_entryTime_eq_coe {C : Set ℝ≥0} (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C)
    {r t : ℝ≥0} (h : entryTime C r = (t : WithTop ℝ≥0)) : t ∈ C := by
  by_cases ht : t ∈ C
  · exact ht
  · apply hC t
    rw [(nhdsGT_basis t).frequently_iff]
    intro u hu
    have hlt : entryTime C r < (u : WithTop ℝ≥0) := by
      rw [h]; exact WithTop.coe_lt_coe.mpr hu
    unfold entryTime at hlt
    obtain ⟨x, hxS, hxu⟩ := sInf_lt_iff.mp hlt
    obtain ⟨v, ⟨hrv, hvC⟩, rfl⟩ := hxS
    have htv : t ≤ v := by
      rw [← WithTop.coe_le_coe, ← h]
      exact sInf_le ⟨v, ⟨hrv, hvC⟩, rfl⟩
    have hne : t ≠ v := fun htv' ↦ ht (htv' ▸ hvC)
    exact ⟨v, ⟨lt_of_le_of_ne htv hne, WithTop.coe_lt_coe.mp hxu⟩, hvC⟩

/-- The entry time after `r` is nondecreasing in `r`. -/
theorem entryTime_mono {C : Set ℝ≥0} {r s : ℝ≥0} (hrs : r ≤ s) :
    entryTime C r ≤ entryTime C s := by
  apply le_sInf
  rintro _ ⟨t, ⟨hst, htC⟩, rfl⟩
  exact sInf_le ⟨t, ⟨hrs.trans hst, htC⟩, rfl⟩

/-- If `C` contains its limits from the right, then the entry time after `r` is at most `t` iff `C`
meets `[r, t]`. -/
theorem entryTime_le_iff {C : Set ℝ≥0} (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C)
    (r t : ℝ≥0) : entryTime C r ≤ (t : WithTop ℝ≥0) ↔ ∃ s ∈ Set.Icc r t, s ∈ C := by
  constructor
  · intro hle
    have hne : entryTime C r ≠ ⊤ := by
      intro htop
      rw [htop] at hle
      exact (not_le.mpr (WithTop.coe_lt_top t)) hle
    obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hne
    have hst : s ≤ t := by
      rw [← WithTop.coe_le_coe, hs]
      exact hle
    have hsC : s ∈ C := mem_of_entryTime_eq_coe hC hs.symm
    have hrs : r ≤ s := by
      rw [← WithTop.coe_le_coe, hs]
      apply le_sInf
      rintro _ ⟨v, ⟨hrv, -⟩, rfl⟩
      exact WithTop.coe_le_coe.mpr hrv
    exact ⟨s, ⟨hrs, hst⟩, hsC⟩
  · rintro ⟨s, ⟨hrs, hst⟩, hsC⟩
    calc
      entryTime C r = sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | r ≤ t ∧ t ∈ C}) := rfl
      _ ≤ (s : WithTop ℝ≥0) := sInf_le ⟨s, ⟨hrs, hsC⟩, rfl⟩
      _ ≤ (t : WithTop ℝ≥0) := WithTop.coe_le_coe.mpr hst

/-- [kallenberg2021], before Theorem 29.7: if `C` contains its limits from the right, then the entry
times that are finite are in `C`. In particular `r ∈ C` iff the entry time after `r` is `r`, so that
the entry times determine `C`. -/
theorem entryTime_mem_and_eq_self_iff {C : Set ℝ≥0} (hC : ∀ t, (∃ᶠ s in 𝓝[>] t, s ∈ C) → t ∈ C) (r : ℝ≥0) :
    (∀ t : ℝ≥0, entryTime C r = t → t ∈ C) ∧ (entryTime C r = r ↔ r ∈ C) := by
  constructor
  · intro t ht
    exact mem_of_entryTime_eq_coe hC ht
  · constructor
    · intro h
      exact mem_of_entryTime_eq_coe hC h
    · intro hr
      apply le_antisymm
      · exact sInf_le ⟨r, ⟨le_rfl, hr⟩, rfl⟩
      · apply le_sInf
        rintro _ ⟨v, ⟨hrv, -⟩, rfl⟩
        exact WithTop.coe_le_coe.mpr hrv

omit [IsProbabilityMeasure P] in
/-- Check of `HasExponentialIntervals`, with one interval: `Ξ = [0, γ)` for an exponential variable
`γ`. This is the set of times spent at the initial state by a process that jumps at the time `γ` to
an absorbing state. -/
theorem hasExponentialIntervals_Iio {c : ℝ≥0} (hc : 0 < c) {γ : Ω → ℝ≥0} (hγ : Measurable γ)
    (hlaw : HasLaw (fun ω ↦ (γ ω : ℝ)) (expMeasure c) P) : HasExponentialIntervals (fun ω ↦ Set.Iio (γ ω)) P := by
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n _ ↦ if n = 0 then 0 else ⊤
  let γ' : ℕ → Ω → ℝ≥0 := fun n ω ↦ if n = 0 then γ ω else 0
  refine ⟨c, σ, γ', hc, ?_, ?_, ?_, ?_⟩
  · intro n
    exact measurable_const
  · intro n
    by_cases hn : n = 0
    · subst hn
      simpa [γ'] using hγ
    · simp [γ', hn]
  · filter_upwards with ω
    refine ⟨by simp [σ], ?_, ?_, ?_⟩
    · intro n
      left
      simp [σ]
    · have hlim : Tendsto (fun n ↦ σ n ω) atTop (𝓝 ⊤) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ne_atTop (0 : ℕ)] with n hn
        simp [σ, hn]
      exact hlim
    · ext t
      simp only [Set.mem_Iio, Set.mem_ofPred_eq]
      constructor
      · intro ht
        refine ⟨0, ?_, ?_⟩
        · simp [σ]
          exact zero_le
        · have h0 : σ 0 ω = 0 := by simp [σ]
          have hγ0 : γ' 0 ω = γ ω := by simp [γ']
          rw [h0, hγ0, ← WithTop.coe_zero, ← WithTop.coe_add, zero_add]
          exact WithTop.coe_lt_coe.mpr ht
      · rintro ⟨n, hn1, hn2⟩
        by_cases hn : n = 0
        · subst hn
          rw [← WithTop.coe_lt_coe]
          have h0 : σ 0 ω = 0 := by simp [σ]
          have hγ0 : γ' 0 ω = γ ω := by simp [γ']
          rw [h0, hγ0, ← WithTop.coe_zero, ← WithTop.coe_add, zero_add] at hn2
          exact hn2
        · simp [σ, hn] at hn1
          exact absurd hn1 (not_le.mpr (WithTop.coe_lt_top t))
  · have hcℝ : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr hc
    have hprobExp : IsProbabilityMeasure (expMeasure (c : ℝ)) := isProbabilityMeasure_expMeasure hcℝ
    have hprobP : IsProbabilityMeasure P := isProbabilityMeasure_iff.mpr (by
      have h := hlaw.measure_eq (p := fun _ ↦ True) MeasurableSet.univ
      simpa using h)
    intro n
    rcases n with _ | n'
    · intro u
      simp
    · rcases n' with _ | k
      · intro u
        have hA : {ω | ∀ i : Fin 1, σ i ω ≠ ⊤ ∧ u i < γ' i ω} = {ω | (u 0 : ℝ) < (γ ω : ℝ)} := by
          ext ω
          rw [Set.mem_ofPred_eq, Fin.forall_fin_one]
          simp only [σ, γ']
          constructor
          · rintro ⟨-, hlt⟩
            exact_mod_cast hlt
          · intro hlt
            exact ⟨WithTop.coe_ne_top, by exact_mod_cast hlt⟩
        have hB : {ω | ∀ i : Fin 1, σ i ω ≠ ⊤} = Set.univ := by
          ext ω
          rw [Set.mem_ofPred_eq, Fin.forall_fin_one]
          simp [σ]
        have htail : P {ω | (u 0 : ℝ) < (γ ω : ℝ)} =
            ENNReal.ofReal (Real.exp (-(c * u 0))) := by
          rw [hlaw.measure_eq (p := fun x : ℝ ↦ (u 0 : ℝ) < x) measurableSet_Ioi]
          have hreal : (expMeasure (c : ℝ)).real (Set.Ioi (u 0 : ℝ)) =
              Real.exp (-((c : ℝ) * (u 0 : ℝ))) := by
            rw [← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
              ← cdf_eq_real, cdf_expMeasure_eq hcℝ]
            simp
          calc
            expMeasure (c : ℝ) (Set.Ioi (u 0 : ℝ))
                = ENNReal.ofReal ((expMeasure (c : ℝ)).real (Set.Ioi (u 0 : ℝ))) := by
                    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
            _ = ENNReal.ofReal (Real.exp (-((c : ℝ) * (u 0 : ℝ)))) := by rw [hreal]
            _ = ENNReal.ofReal (Real.exp (-(c * u 0))) := rfl
        rw [hA, hB, measure_univ, Fin.prod_univ_one, one_mul]
        exact htail
      · intro u
        have hEmptyA : {ω | ∀ i : Fin (k + 2), σ i ω ≠ ⊤ ∧ u i < γ' i ω} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
          refine ⟨⟨1, by omega⟩, ?_⟩
          simp [σ]
        have hEmptyB : {ω | ∀ i : Fin (k + 2), σ i ω ≠ ⊤} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
          refine ⟨⟨1, by omega⟩, ?_⟩
          simp [σ]
        rw [hEmptyA, hEmptyB, measure_empty, zero_mul]

section Process

variable {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {X : ℝ≥0 → Ω → S}

omit [IsProbabilityMeasure P] [PolishSpace S] [BorelSpace S] in
/-- [kallenberg2021], before Theorem 29.7: a process with the strong Markov property at all optional
times is regenerative at every state `a`, with law `P_a`. -/
theorem isRegenerativeAt_of_hasStrongMarkovAt {Q : Kernel S (ℝ≥0 → S)} [IsMarkovKernel Q] (hX : Adapted 𝓕 X)
    (hc : ∀ ω, IsCadlag fun t ↦ X t ω)
    (hM : ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ), HasStrongMarkovAt X Q τ hτ.ambientSpace P) (a : S) :
    IsRegenerativeAt X 𝓕 a (Q a) P := by
  refine ⟨hX, hc, inferInstance, ?_⟩
  intro τ hτ σ B hB hτσ
  filter_upwards [hM τ hτ σ hB hτσ] with ω hω hτne hXa
  rw [hω hτne, hXa]

end Process

end Regenerative

end Kallenberg.Internal.LocalTime
