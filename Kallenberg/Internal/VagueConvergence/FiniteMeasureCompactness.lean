/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.VagueConvergence.Definitions
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Auxiliary results: relatively compact sets of finite measures

Lemmas for the proofs of the statements of `Kallenberg.VagueConvergence.VagueCompactness`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

namespace Kallenberg.Internal.VagueConvergence

/-- [kallenberg2021], Theorem A5.6 (Prohorov), second part: a set `A` of finite measures is weakly
relatively compact iff the two conditions of the first part hold with `B = S`. Mathlib has this for
sets of probability measures, where the first condition is void
(`isCompact_closure_of_isTightMeasureSet` and `isTightMeasureSet_of_isCompact_closure`). -/
theorem isCompact_closure_finiteMeasure_iff {S : Type*} [MetricSpace S] [CompleteSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S] {A : Set (FiniteMeasure S)} :
    IsCompact (closure A) ↔
      (⨆ μ ∈ A, (μ : Measure S) Set.univ) < ∞ ∧
        ⨅ (K : Set S) (_ : IsCompact K), ⨆ μ ∈ A, (μ : Measure S) Kᶜ = 0 := by
  classical
  rcases isEmpty_or_nonempty S with hEmpty | hNonempty
  · have : IsEmpty S := hEmpty
    have : Subsingleton (FiniteMeasure S) :=
      ⟨fun x y => Subtype.ext (Subsingleton.elim (x : Measure S) (y : Measure S))⟩
    have hLeft : IsCompact (closure A) := by
      exact isCompact_univ.of_isClosed_subset isClosed_closure (Set.subset_univ _)
    have hRight : (⨆ μ ∈ A, (μ : Measure S) Set.univ) < ∞ ∧
        ⨅ (K : Set S) (_ : IsCompact K), ⨆ μ ∈ A, (μ : Measure S) Kᶜ = 0 := by
      constructor
      · have hmass : (⨆ μ ∈ A, (μ : Measure S) Set.univ) = 0 := by
          simp [Measure.apply_eq_zero_of_isEmpty]
        rw [hmass]
        exact ENNReal.zero_lt_top
      · have hsupZero : (⨆ μ ∈ A, (μ : Measure S) (∅ : Set S)ᶜ) = 0 := by
          simp [Measure.apply_eq_zero_of_isEmpty]
        have hinnerZero : (⨅ (_ : IsCompact (∅ : Set S)),
            ⨆ μ ∈ A, (μ : Measure S) (∅ : Set S)ᶜ) = 0 := by
          rw [hsupZero]
          exact le_antisymm
            (iInf_le (fun (_ : IsCompact (∅ : Set S)) => (0 : ℝ≥0∞)) isCompact_empty)
            zero_le
        apply le_antisymm
        · calc
            (⨅ (K : Set S) (_ : IsCompact K), ⨆ μ ∈ A, (μ : Measure S) Kᶜ) ≤
                ⨅ (_ : IsCompact (∅ : Set S)),
                  ⨆ μ ∈ A, (μ : Measure S) (∅ : Set S)ᶜ :=
              iInf_le (fun (K : Set S) =>
                ⨅ (_ : IsCompact K), ⨆ μ ∈ A, (μ : Measure S) Kᶜ) (∅ : Set S)
            _ = 0 := hinnerZero
        · exact zero_le
    exact iff_of_true hLeft hRight
  · have : Nonempty S := hNonempty
    constructor
    · intro hcompact
      have hbddMass : BddAbove (FiniteMeasure.mass '' closure A) :=
        hcompact.bddAbove_image FiniteMeasure.continuous_mass.continuousOn
      rcases hbddMass with ⟨C, hC⟩
      have hCmass : ∀ μ ∈ A, μ.mass ≤ C := by
        intro μ hμ
        exact hC (Set.mem_image_of_mem FiniteMeasure.mass (subset_closure hμ))
      have hBound : (⨆ μ ∈ A, (μ : Measure S) Set.univ) < ∞ := by
        have hle : (⨆ μ ∈ A, (μ : Measure S) Set.univ) ≤ (C : ℝ≥0∞) := by
          rw [iSup₂_le_iff]
          intro μ hμ
          rw [← FiniteMeasure.ennreal_mass]
          exact ENNReal.coe_le_coe.mpr (hCmass μ hμ)
        exact lt_of_le_of_lt hle ENNReal.coe_lt_top
      let x₀ : S := Classical.arbitrary S
      let δ : FiniteMeasure S := ⟨Measure.dirac x₀, inferInstance⟩
      have hδmass : δ.mass = 1 := by
        change ((Measure.dirac x₀ : Measure S) Set.univ).toNNReal = 1
        simp
      have hmass_add (ν : FiniteMeasure S) : (ν + δ).mass = ν.mass + δ.mass := by
        change (ν + δ) Set.univ = ν Set.univ + δ Set.univ
        exact congrFun (FiniteMeasure.coeFn_add ν δ) Set.univ
      have hsum_ne_zero : ∀ ν : FiniteMeasure S, ν + δ ≠ 0 := by
        intro ν hν
        have hmass_zero : (ν + δ).mass = 0 := by rw [hν]; rfl
        rw [hmass_add ν, hδmass] at hmass_zero
        have hpos : (0 : ℝ≥0) < ν.mass + 1 := by positivity
        exact (ne_of_gt hpos) hmass_zero
      let p : FiniteMeasure S → ProbabilityMeasure S := fun ν => (ν + δ).normalize
      have hp : Continuous p := by
        apply continuous_iff_continuousAt.mpr
        intro ν
        exact FiniteMeasure.tendsto_normalize_of_tendsto
          ((continuous_id.add continuous_const).tendsto ν) (hsum_ne_zero ν)
      have hpc : IsCompact (p '' closure A) := hcompact.image hp
      have hcomp : IsCompact (closure (p '' closure A)) := by
        rwa [hpc.isClosed.closure_eq]
      have htightP := isTightMeasureSet_of_isCompact_closure (S := p '' closure A) hcomp
      have htight_exists := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htightP)
      have hInfLe : ∀ ε : ℝ≥0∞, 0 < ε →
          (⨅ (K : Set S) (_ : IsCompact K), ⨆ μ ∈ A, (μ : Measure S) Kᶜ) ≤
            ((C : ℝ≥0∞) + 1) * ε := by
        intro ε hε
        rcases htight_exists ε hε with ⟨K, hKcompact, hKbound⟩
        have hsup : (⨆ μ ∈ A, (μ : Measure S) Kᶜ) ≤ ((C : ℝ≥0∞) + 1) * ε := by
          rw [iSup₂_le_iff]
          intro μ hμ
          have hμnorm : ((p μ : ProbabilityMeasure S) : Measure S) Kᶜ ≤ ε := by
            exact hKbound ((p μ : ProbabilityMeasure S) : Measure S)
              ⟨p μ, Set.mem_image_of_mem p (subset_closure hμ), rfl⟩
          have hmass_add_enn : ((μ + δ).mass : ℝ≥0∞) = (μ.mass : ℝ≥0∞) + (δ.mass : ℝ≥0∞) := by
            rw [FiniteMeasure.ennreal_mass, FiniteMeasure.toMeasure_add, Measure.add_apply,
              ← FiniteMeasure.ennreal_mass, ← FiniteMeasure.ennreal_mass]
          have hsumMassLe : ((μ + δ).mass : ℝ≥0∞) ≤ (C : ℝ≥0∞) + 1 := by
            rw [hmass_add_enn, hδmass]
            exact add_le_add_left (ENNReal.coe_le_coe.mpr (hCmass μ hμ)) 1
          have hsumCompl : ((μ + δ : FiniteMeasure S) : Measure S) Kᶜ =
              ((μ + δ).mass : ℝ≥0∞) * ((p μ : ProbabilityMeasure S) : Measure S) Kᶜ := by
            have hself := FiniteMeasure.self_eq_mass_mul_normalize (μ := μ + δ) (s := (K : Set S)ᶜ)
            calc
              ((μ + δ : FiniteMeasure S) : Measure S) Kᶜ =
                  (((μ + δ) ((K : Set S)ᶜ) : ℝ≥0) : ℝ≥0∞) := by
                    rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
              _ = (((μ + δ).mass * (p μ) (Kᶜ) : ℝ≥0) : ℝ≥0∞) :=
                    congrArg (fun r : ℝ≥0 => (r : ℝ≥0∞)) hself
              _ = ((μ + δ).mass : ℝ≥0∞) * ((p μ) (Kᶜ) : ℝ≥0∞) := by
                    rw [ENNReal.coe_mul]
              _ = ((μ + δ).mass : ℝ≥0∞) * ((p μ : ProbabilityMeasure S) : Measure S) Kᶜ := by
                    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
          have hμCompl : (μ : Measure S) Kᶜ ≤ ((μ + δ : FiniteMeasure S) : Measure S) Kᶜ := by
            rw [FiniteMeasure.toMeasure_add, Measure.add_apply]
            exact le_add_right le_rfl
          calc
            (μ : Measure S) Kᶜ ≤ ((μ + δ : FiniteMeasure S) : Measure S) Kᶜ := hμCompl
            _ = ((μ + δ).mass : ℝ≥0∞) * ((p μ : ProbabilityMeasure S) : Measure S) Kᶜ := hsumCompl
            _ ≤ ((C : ℝ≥0∞) + 1) * ε := by
                  exact mul_le_mul' hsumMassLe hμnorm
        calc
          (⨅ (K : Set S) (_ : IsCompact K), ⨆ μ ∈ A, (μ : Measure S) Kᶜ) ≤
              ⨆ μ ∈ A, (μ : Measure S) Kᶜ := by
                exact (iInf_le (fun (K : Set S) =>
                  ⨅ (_ : IsCompact K), ⨆ μ ∈ A, (μ : Measure S) Kᶜ) K).trans
                  (iInf_le (fun (_ : IsCompact K) => ⨆ μ ∈ A, (μ : Measure S) Kᶜ) hKcompact)
          _ ≤ ((C : ℝ≥0∞) + 1) * ε := hsup
      have hTight : (⨅ (K : Set S) (_ : IsCompact K), ⨆ μ ∈ A, (μ : Measure S) Kᶜ) = 0 := by
        apply le_antisymm ?_ zero_le
        refine ENNReal.le_of_forall_pos_le_add ?_
        intro η hη _
        have hηpos : (0 : ℝ≥0∞) < (η : ℝ≥0∞) := ENNReal.coe_pos.mpr hη
        have hdenomNeZero : ((C : ℝ≥0∞) + 1) ≠ 0 := by positivity
        have hdenomNeTop : ((C : ℝ≥0∞) + 1) ≠ ∞ := by
          exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.one_ne_top⟩
        have hquotPos : (0 : ℝ≥0∞) < (η : ℝ≥0∞) / ((C : ℝ≥0∞) + 1) :=
          ENNReal.div_pos hηpos.ne' hdenomNeTop
        have hmulCancel : ((C : ℝ≥0∞) + 1) * ((η : ℝ≥0∞) / ((C : ℝ≥0∞) + 1)) = (η : ℝ≥0∞) :=
          ENNReal.mul_div_cancel hdenomNeZero hdenomNeTop
        calc
          (⨅ (K : Set S) (_ : IsCompact K), ⨆ μ ∈ A, (μ : Measure S) Kᶜ) ≤
              ((C : ℝ≥0∞) + 1) * ((η : ℝ≥0∞) / ((C : ℝ≥0∞) + 1)) := hInfLe _ hquotPos
          _ = (η : ℝ≥0∞) := hmulCancel
          _ = 0 + (η : ℝ≥0∞) := by simp
      exact ⟨hBound, hTight⟩
    · rintro ⟨hBound, hTight⟩
      let C : ℝ≥0 := (⨆ μ ∈ A, (μ : Measure S) Set.univ).toNNReal
      have hCmass : ∀ μ ∈ A, μ.mass ≤ C := by
        intro μ hμ
        have hle : (μ : Measure S) Set.univ ≤ ⨆ μ ∈ A, (μ : Measure S) Set.univ :=
          le_iSup₂ (f := fun μ (_ : μ ∈ A) => (μ : Measure S) Set.univ) μ hμ
        calc
          μ.mass = ((μ : Measure S) Set.univ).toNNReal := by
            rw [← FiniteMeasure.ennreal_mass, ENNReal.toNNReal_coe]
          _ ≤ (⨆ μ ∈ A, (μ : Measure S) Set.univ).toNNReal :=
            ENNReal.toNNReal_mono hBound.ne hle
      let u : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
      have hu : Tendsto u atTop (𝓝 0) := by
        simpa [u] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
      have huPos : ∀ n : ℕ, (0 : ℝ≥0∞) < (u n : ℝ≥0∞) := by
        intro n
        have : (0 : ℝ≥0) < u n := by
          simp [u]
        exact ENNReal.coe_pos.mpr this
      have hKexists : ∀ n : ℕ, ∃ K : Set S, IsCompact K ∧
          ⨆ μ ∈ A, (μ : Measure S) Kᶜ ≤ (u n : ℝ≥0∞) := by
        intro n
        have hlt : (⨅ (K : Set S) (_ : IsCompact K), ⨆ μ ∈ A, (μ : Measure S) Kᶜ) <
            (u n : ℝ≥0∞) := by
          rw [hTight]
          exact huPos n
        rcases iInf_lt_iff.mp hlt with ⟨K, hK⟩
        rcases iInf_lt_iff.mp hK with ⟨hKcompact, hKle⟩
        exact ⟨K, hKcompact, hKle.le⟩
      choose K hKcompact hKbound using hKexists
      have hCompactSet : IsCompact {ν : FiniteMeasure S | ν.mass ≤ C ∧ ∀ n, ν (K n)ᶜ ≤ u n} := by
        exact isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le C hu hKcompact
          (Or.inl inferInstance)
      have hSubset : A ⊆ {ν : FiniteMeasure S | ν.mass ≤ C ∧ ∀ n, ν (K n)ᶜ ≤ u n} := by
        intro μ hμ
        refine ⟨hCmass μ hμ, ?_⟩
        intro n
        have hle : (μ : Measure S) (K n)ᶜ ≤ (u n : ℝ≥0∞) := by
          exact (le_iSup₂ (f := fun μ (_ : μ ∈ A) => (μ : Measure S) (K n)ᶜ) μ hμ).trans
            (hKbound n)
        have hle' : (μ (K n)ᶜ : ℝ≥0∞) ≤ (u n : ℝ≥0∞) := by
          rwa [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
        exact ENNReal.coe_le_coe.mp hle'
      exact hCompactSet.closure_of_subset hSubset

end Kallenberg.Internal.VagueConvergence
