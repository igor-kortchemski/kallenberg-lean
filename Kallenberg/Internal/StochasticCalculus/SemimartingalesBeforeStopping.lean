/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.IntegralStopping
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition

/-! # Auxiliary results

Semi-martingales before a predictable time: independence of the sequence, uniqueness.

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Ito`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

attribute [local simp] stoppedProcess_zero_time

section AnnouncedBy

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 m}

/-- Given two announcing sequences of the same random time, restricting the second sequence to the
event that it is below a fixed term of the first sequence gives a localizing sequence. -/
theorem localizing_of_isAnnouncedBy {ζ : Ω → WithTop ℝ≥0} {σ σ' : ℕ → Ω → WithTop ℝ≥0}
    (hσ : IsAnnouncedBy 𝓕 P ζ σ) (hσ' : IsAnnouncedBy 𝓕 P ζ σ') (n : ℕ) :
    IsLocalizingSequence 𝓕 (fun k ω ↦ restrictTime (σ' k) {ω | σ' k ω < σ n ω} ω) P where
  isStoppingTime k := by
    have hle : MeasurableSet[(hσ'.isStoppingTime k).ambientSpace] {ω | σ n ω ≤ σ' k ω} :=
      (measurableSet_ambientSpace_inter_le (hσ.isStoppingTime n) (hσ'.isStoppingTime k)).2.1
    have hlt : MeasurableSet[(hσ'.isStoppingTime k).ambientSpace] {ω | σ' k ω < σ n ω} := by
      have hEq : {ω | σ' k ω < σ n ω} = {ω | σ n ω ≤ σ' k ω}ᶜ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
        exact not_le.symm
      rw [hEq]
      exact hle.compl
    exact isStoppingTime_restrictTime (hσ'.isStoppingTime k) hlt
  mono := by
    filter_upwards [hσ'.mono] with ω hmono i j hij
    by_cases hj : σ' j ω < σ n ω
    · have hi : σ' i ω < σ n ω := (hmono hij).trans_lt hj
      simp only [restrictTime, Set.mem_ofPred_eq, ite_eq_left hi, ite_eq_left hj]
      exact hmono hij
    · simp only [restrictTime, Set.mem_ofPred_eq, ite_eq_right hj]
      exact le_top
  tendsto_top := by
    filter_upwards [hσ.mono, hσ.tendsto, hσ.lt, hσ'.tendsto] with ω hmono hσtend hσlt hσ'tend
    by_cases hpos : (0 : WithTop ℝ≥0) < ζ ω
    · have hlt : σ n ω < ζ ω := hσlt hpos n
      have hev : ∀ᶠ k in atTop, ¬ σ' k ω < σ n ω := by
        filter_upwards [hσ'tend.eventually (Ioi_mem_nhds hlt)] with k hk
        exact not_lt_of_ge hk.le
      exact tendsto_nhds_of_eventually_eq (hev.mono fun k hk ↦ by
        simp only [restrictTime, Set.mem_ofPred_eq, ite_eq_right hk])
    · have hζ0 : ζ ω = 0 := le_antisymm (le_of_not_gt hpos) bot_le
      have hσn0 : σ n ω = 0 := le_antisymm (by simpa [hζ0] using hmono.ge_of_tendsto hσtend n) bot_le
      have hconst : ∀ k, restrictTime (σ' k) {ω | σ' k ω < σ n ω} ω = ⊤ := by
        intro k
        have hnot : ¬ σ' k ω < σ n ω := by
          rw [hσn0]
          exact not_lt_of_ge bot_le
        simp [restrictTime, hnot]
      rw [show (fun k ↦ restrictTime (σ' k) {ω | σ' k ω < σ n ω} ω) = fun _ ↦ ⊤ from funext hconst]
      exact tendsto_const_nhds

end AnnouncedBy

section Gluing

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Stopping a continuous semi-martingale at an optional time gives a continuous semi-martingale. -/
private lemma isContinuousSemimartingale_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsContinuousSemimartingale 𝓕 P X)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    IsContinuousSemimartingale 𝓕 P (stoppedProcess X τ) := by
  obtain ⟨M, A, hdec⟩ := hX
  exact ⟨stoppedProcess M τ, stoppedProcess A τ,
    IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 hdec hτ⟩

/-- If `ρ` is a localizing sequence and every stopped process `Z^{ρ k}` is a continuous
semi-martingale, then so is `Z`. -/
theorem isContinuousSemimartingale_of_forall_stoppedProcess (h𝓕 : 𝓕.IsCompleteFor P)
    {Z : ℝ≥0 → Ω → ℝ} {ρ : ℕ → Ω → WithTop ℝ≥0} (hρ : IsLocalizingSequence 𝓕 ρ P)
    (hZ : ∀ k, IsContinuousSemimartingale 𝓕 P (stoppedProcess Z (ρ k))) :
    IsContinuousSemimartingale 𝓕 P Z := by
  choose M A hdec using hZ
  have hstopped_dec (k : ℕ) :
      IsContinuousSemimartingaleDecomposition 𝓕 P (stoppedProcess Z (ρ k))
        (stoppedProcess (M (k + 1)) (ρ k)) (stoppedProcess (A (k + 1)) (ρ k)) := by
    have hnext := IsContinuousSemimartingaleDecomposition.stoppedProcess h𝓕 (hdec (k + 1))
      (hρ.isStoppingTime k)
    have hXeq : Indistinguishable P (stoppedProcess (stoppedProcess Z (ρ (k + 1))) (ρ k))
        (stoppedProcess Z (ρ k)) := by
      filter_upwards [hρ.mono] with ω hω t
      have hle : ρ k ω ≤ ρ (k + 1) ω := hω (Nat.le_succ k)
      have hinf : (ρ k ⊓ ρ (k + 1)) ω = ρ k ω := inf_eq_left.2 hle
      rw [stoppedProcess_stoppedProcess]
      simp only [stoppedProcess, hinf]
    exact IsContinuousSemimartingaleDecomposition.congr h𝓕 hnext hXeq
      (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ _ ↦ rfl)
  have hMcons (k : ℕ) : Indistinguishable P (stoppedProcess (M k) (ρ k))
      (stoppedProcess (M (k + 1)) (ρ k)) := by
    obtain ⟨hMuniq, -⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 (hdec k) (hstopped_dec k)
    have hst := indistinguishable_stoppedProcess hMuniq (ρ k)
    filter_upwards [hst] with ω hω
    intro t
    have hred : stoppedProcess (stoppedProcess (M (k + 1)) (ρ k)) (ρ k) t ω =
        stoppedProcess (M (k + 1)) (ρ k) t ω := by
      rw [stoppedProcess_stoppedProcess]
      simp only [inf_idem]
    have h := hω t
    rw [hred] at h
    exact h
  have hAcons (k : ℕ) : Indistinguishable P (stoppedProcess (A k) (ρ k))
      (stoppedProcess (A (k + 1)) (ρ k)) := by
    obtain ⟨-, hAuniq⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 (hdec k) (hstopped_dec k)
    have hst := indistinguishable_stoppedProcess hAuniq (ρ k)
    filter_upwards [hst] with ω hω
    intro t
    have hred : stoppedProcess (stoppedProcess (A (k + 1)) (ρ k)) (ρ k) t ω =
        stoppedProcess (A (k + 1)) (ρ k) t ω := by
      rw [stoppedProcess_stoppedProcess]
      simp only [inf_idem]
    have h := hω t
    rw [hred] at h
    exact h
  obtain ⟨Mnew, hMglue, hMval, hMadapt, hMcont, -⟩ := exists_glue h𝓕 hρ hMcons
  obtain ⟨Anew, hAglue, hAval, hAadapt, hAcont, -⟩ := exists_glue h𝓕 hρ hAcons
  have hMstrong : StronglyAdapted 𝓕 Mnew :=
    hMadapt fun n ↦ (hdec n).isContinuousLocalMartingale.stronglyAdapted
  have hAstrong : StronglyAdapted 𝓕 Anew :=
    hAadapt fun n ↦ (hdec n).adapted_variation.stronglyAdapted
  have hMcont_ae : ∀ᵐ ω ∂P, Continuous fun t ↦ Mnew t ω :=
    hMcont fun n ↦ (hdec n).isContinuousLocalMartingale.continuous
  have hAcont_ae : ∀ᵐ ω ∂P, Continuous fun t ↦ Anew t ω :=
    hAcont fun n ↦ (hdec n).continuous_variation
  have hZind : Indistinguishable P Z fun t ω ↦ Mnew t ω + Anew t ω := by
    filter_upwards [hMval, hAval, ae_all_iff.2 fun n ↦ (hdec n).indistinguishable,
      hρ.tendsto_top] with ω hMω hAω hZω htop t
    obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
    have hle : (t : WithTop ℝ≥0) ≤ ρ n ω := le_of_lt hn
    have hZstop : stoppedProcess Z (ρ n) t ω = Z t ω := stoppedProcess_eq_of_le hle
    have hMstop : stoppedProcess (M n) (ρ n) t ω = M n t ω := stoppedProcess_eq_of_le hle
    have hAstop : stoppedProcess (A n) (ρ n) t ω = A n t ω := stoppedProcess_eq_of_le hle
    rw [hMω n t hle, hAω n t hle]
    rw [← hZω n t, hZstop]
  have hZadapt : Adapted 𝓕 Z :=
    (stronglyAdapted_of_indistinguishable h𝓕 (hMstrong.add hAstrong) hZind.symm).adapted
  have hMloc : IsLocalMartingale 𝓕 P Mnew := by
    refine (isLocalMartingale_iff_forall_stoppedProcess h𝓕
      (hMcont_ae.mono fun ω hω ↦ hω.isRightContinuous) hρ).2 ?_
    intro n
    have hstopM : IsLocalMartingale 𝓕 P (stoppedProcess (M n) (ρ n)) :=
      isLocalMartingale_stoppedProcess h𝓕 (hdec n).isContinuousLocalMartingale.toIsLocalMartingale
        ((hdec n).isContinuousLocalMartingale.continuous.mono fun ω hω ↦ hω.isRightContinuous)
        (hρ.isStoppingTime n)
    exact IsLocalMartingale.congr_indistinguishable h𝓕 hstopM (hMglue n).symm
  have hMcontLM : IsContinuousLocalMartingale 𝓕 P Mnew := ⟨hMloc, hMcont_ae⟩
  have hAzero : ∀ᵐ ω ∂P, Anew 0 ω = 0 := by
    filter_upwards [hAglue 0, (hdec 0).zero_variation] with ω hglue hzero
    have h0 := hglue 0
    rw [stoppedProcess_zero_time, stoppedProcess_zero_time] at h0
    exact h0.trans hzero
  have hAvar : HasLocallyFiniteVariation P Anew := by
    have hall : ∀ᵐ ω ∂P, ∀ n, LocallyBoundedVariationOn (fun t ↦ A n t ω) Set.univ :=
      ae_all_iff.2 fun n ↦ (hdec n).hasLocallyFiniteVariation
    filter_upwards [hAval, hall, hρ.tendsto_top] with ω hAω hvarω htop
    intro a b _ _
    obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top b))).exists
    have hEqOn : ∀ x ∈ Set.univ ∩ Set.Icc a b, Anew x ω = A n x ω := by
      intro x hx
      have hxτ : (x : WithTop ℝ≥0) ≤ ρ n ω := (WithTop.coe_le_coe.2 hx.2.2).trans hn.le
      exact hAω n x hxτ
    rw [BoundedVariationOn, eVariationOn.eq_of_edist_zero_on]
    · exact hvarω n a b (Set.mem_univ a) (Set.mem_univ b)
    · intro x hx
      rw [hEqOn x hx]
      exact edist_self _
  exact ⟨Mnew, Anew, {
    adapted := hZadapt
    isContinuousLocalMartingale := hMcontLM
    adapted_variation := hAstrong.adapted
    continuous_variation := hAcont_ae
    zero_variation := hAzero
    hasLocallyFiniteVariation := hAvar
    indistinguishable := hZind }⟩

end Gluing

section ContinuousBefore

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- Stopping a process first at `σ` and then at the restriction of `τ` to `{τ < σ}` agrees with
stopping first at `τ` and then at `σ`. -/
private lemma stoppedProcess_stoppedProcess_restrictTime (X : ℝ≥0 → Ω → ℝ) (τ σ : Ω → WithTop ℝ≥0) :
    stoppedProcess (stoppedProcess X σ) (restrictTime τ {ω | τ ω < σ ω}) =
      stoppedProcess (stoppedProcess X τ) σ := by
  ext t ω
  rw [stoppedProcess_stoppedProcess, stoppedProcess_stoppedProcess]
  apply stoppedProcess_congr_time
  by_cases h : τ ω < σ ω
  · have hle : τ ω ≤ σ ω := h.le
    have hρ : restrictTime τ {ω | τ ω < σ ω} ω = τ ω := by
      simp only [restrictTime, Set.mem_ofPred_eq, ite_eq_left h]
    simp only [Pi.inf_apply, hρ, inf_eq_left.2 hle, inf_eq_right.2 hle]
  · have hge : σ ω ≤ τ ω := le_of_not_gt h
    have hρ : restrictTime τ {ω | τ ω < σ ω} ω = ⊤ := by
      simp only [restrictTime, Set.mem_ofPred_eq, ite_eq_right h]
    simp only [Pi.inf_apply, hρ, top_inf_eq, inf_eq_left.2 hge]

/-- The relation `IsContinuousSemimartingaleBefore` does not depend on the announcing sequence. -/
theorem isContinuousSemimartingaleBefore_iff (h𝓕 : 𝓕.IsCompleteFor P) {ζ : Ω → WithTop ℝ≥0}
    {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsAnnouncedBy 𝓕 P ζ σ) (X : ℝ≥0 → Ω → ℝ) :
    IsContinuousSemimartingaleBefore 𝓕 P ζ X ↔
      ∀ n, IsContinuousSemimartingale 𝓕 P (stoppedProcess X (σ n)) := by
  constructor
  · rintro ⟨σ', hσ', hX'⟩ n
    let ρ : ℕ → Ω → WithTop ℝ≥0 := fun k ω ↦
      restrictTime (σ' k) {ω | σ' k ω < σ n ω} ω
    have hρ : IsLocalizingSequence 𝓕 ρ P := by
      simpa only [ρ] using localizing_of_isAnnouncedBy hσ hσ' n
    refine isContinuousSemimartingale_of_forall_stoppedProcess h𝓕 hρ ?_
    intro k
    have hstop : IsContinuousSemimartingale 𝓕 P
        (stoppedProcess (stoppedProcess X (σ' k)) (σ n)) :=
      isContinuousSemimartingale_stoppedProcess h𝓕 (hX' k) (hσ.isStoppingTime n)
    have heq : stoppedProcess (stoppedProcess X (σ n)) (ρ k) =
        stoppedProcess (stoppedProcess X (σ' k)) (σ n) := by
      simpa only [ρ] using stoppedProcess_stoppedProcess_restrictTime X (σ' k) (σ n)
    rwa [heq]
  · intro h
    exact ⟨σ, hσ, h⟩

end ContinuousBefore

section UniquenessBefore

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- The covariation of continuous semi-martingales is almost surely unique. -/
private lemma isSemimartingaleCovariation_unique (h𝓕 : 𝓕.IsCompleteFor P)
    {X Y C C' : ℝ≥0 → Ω → ℝ} (hC : IsSemimartingaleCovariation 𝓕 P X Y C)
    (hC' : IsSemimartingaleCovariation 𝓕 P X Y C') :
    Indistinguishable P C C' := by
  have hC0 := hC
  have hC'0 := hC'
  obtain ⟨M, A, N, B, hX, hY, -⟩ := hC
  exact (exists_isSemimartingaleCovariation_and_unique h𝓕 ⟨M, A, hX⟩ ⟨N, B, hY⟩).2 C C' hC0 hC'0

/-- Covariations and integrals on `[0, ζ)` are almost surely unique before `ζ`. -/
theorem before_unique (h𝓕 : 𝓕.IsCompleteFor P) {ζ : Ω → WithTop ℝ≥0}
    {X Y V C C' I I' : ℝ≥0 → Ω → ℝ} :
    (IsSemimartingaleCovariationBefore 𝓕 P ζ X Y C →
        IsSemimartingaleCovariationBefore 𝓕 P ζ X Y C' →
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t < ζ ω → C t ω = C' t ω) ∧
      (IsSemimartingaleIntegralBefore 𝓕 P ζ X V I →
        IsSemimartingaleIntegralBefore 𝓕 P ζ X V I' →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t < ζ ω → I t ω = I' t ω) := by
  constructor
  · intro hC hC'
    obtain ⟨σ, hσ, hCall⟩ := hC
    obtain ⟨σ', hσ', hC'All⟩ := hC'
    have hInd (n k : ℕ) : Indistinguishable P
        (stoppedProcess C (σ n ⊓ σ' k)) (stoppedProcess C' (σ n ⊓ σ' k)) := by
      have h1 := IsSemimartingaleCovariation.stoppedProcess h𝓕 (hCall n) (hσ'.isStoppingTime k)
      have h2 := IsSemimartingaleCovariation.stoppedProcess h𝓕 (hC'All k) (hσ.isStoppingTime n)
      have h1' : IsSemimartingaleCovariation 𝓕 P
          (stoppedProcess X (σ n ⊓ σ' k)) (stoppedProcess Y (σ n ⊓ σ' k))
          (stoppedProcess C (σ n ⊓ σ' k)) := by
        simp only [stoppedProcess_stoppedProcess] at h1
        have hinf : σ' k ⊓ σ n = σ n ⊓ σ' k := inf_comm _ _
        rw [hinf] at h1
        exact h1
      have h2' : IsSemimartingaleCovariation 𝓕 P
          (stoppedProcess X (σ n ⊓ σ' k)) (stoppedProcess Y (σ n ⊓ σ' k))
          (stoppedProcess C' (σ n ⊓ σ' k)) := by
        simpa only [stoppedProcess_stoppedProcess] using h2
      exact isSemimartingaleCovariation_unique h𝓕 h1' h2'
    filter_upwards [ae_all_iff.2 fun n ↦ ae_all_iff.2 fun k ↦ hInd n k,
      hσ.tendsto, hσ'.tendsto] with ω hω hσtend hσ'tend
    intro t ht
    obtain ⟨n, hn⟩ := (hσtend.eventually (Ioi_mem_nhds ht)).exists
    obtain ⟨k, hk⟩ := (hσ'tend.eventually (Ioi_mem_nhds ht)).exists
    have hle : (t : WithTop ℝ≥0) ≤ (σ n ⊓ σ' k) ω := le_inf hn.le hk.le
    have h1 : stoppedProcess C (σ n ⊓ σ' k) t ω = C t ω := stoppedProcess_eq_of_le hle
    have h2 : stoppedProcess C' (σ n ⊓ σ' k) t ω = C' t ω := stoppedProcess_eq_of_le hle
    have hEq := hω n k t
    rwa [h1, h2] at hEq
  · intro hI hI'
    obtain ⟨σ, hσ, hIall⟩ := hI
    obtain ⟨σ', hσ', hI'all⟩ := hI'
    have hInd (n k : ℕ) : Indistinguishable P
        (stoppedProcess I (σ n ⊓ σ' k)) (stoppedProcess I' (σ n ⊓ σ' k)) := by
      have h1 := IsSemimartingaleIntegral.stoppedProcess h𝓕 (hIall n) (hσ'.isStoppingTime k)
      have h2 := IsSemimartingaleIntegral.stoppedProcess h𝓕 (hI'all k) (hσ.isStoppingTime n)
      have h1' : IsSemimartingaleIntegral 𝓕 P
          (stoppedProcess X (σ n ⊓ σ' k)) V (stoppedProcess I (σ n ⊓ σ' k)) := by
        simp only [stoppedProcess_stoppedProcess] at h1
        have hinf : σ' k ⊓ σ n = σ n ⊓ σ' k := inf_comm _ _
        rw [hinf] at h1
        exact h1
      have h2' : IsSemimartingaleIntegral 𝓕 P
          (stoppedProcess X (σ n ⊓ σ' k)) V (stoppedProcess I' (σ n ⊓ σ' k)) := by
        simpa only [stoppedProcess_stoppedProcess] using h2
      exact isSemimartingaleIntegral_unique h𝓕 h1' h2'
    filter_upwards [ae_all_iff.2 fun n ↦ ae_all_iff.2 fun k ↦ hInd n k,
      hσ.tendsto, hσ'.tendsto] with ω hω hσtend hσ'tend
    intro t ht
    obtain ⟨n, hn⟩ := (hσtend.eventually (Ioi_mem_nhds ht)).exists
    obtain ⟨k, hk⟩ := (hσ'tend.eventually (Ioi_mem_nhds ht)).exists
    have hle : (t : WithTop ℝ≥0) ≤ (σ n ⊓ σ' k) ω := le_inf hn.le hk.le
    have h1 : stoppedProcess I (σ n ⊓ σ' k) t ω = I t ω := stoppedProcess_eq_of_le hle
    have h2 : stoppedProcess I' (σ n ⊓ σ' k) t ω = I' t ω := stoppedProcess_eq_of_le hle
    have hEq := hω n k t
    rwa [h1, h2] at hEq

end UniquenessBefore

end Kallenberg.Internal.StochasticCalculus
