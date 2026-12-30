/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.MarkovProcesses.HomogeneityKernelIntegrals
public import Kallenberg.Internal.MarkovProcesses.HomogeneityShiftedPaths
public import Kallenberg.Internal.MarkovProcesses.ConstantPathsAndExitTimes
public import Kallenberg.Internal.MarkovProcesses.PathSpaceHomogeneityChecks

/-! # Absorption: the shifted path is constant iff the process is in an absorbing state

Proof of `Kallenberg.ae_apply_constantPaths_eq_indicator`, in `Kallenberg.Markov.Absorption`.

* `setIntegral_real_eq_of_isStronglyHomogeneousAt`: strong homogeneity integrated over an event
  `{X_σ ∈ B}`.
* `ae_apply_constantPaths_eq_indicator`: almost surely `P_{X_τ} I = 1_I(θ_τ X) = 1_A(X_τ)`, where
  `I` is the set of constant paths and `A` the set of absorbing states. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.MarkovProcesses

/-- Strong homogeneity at `σ` integrated over an event `{X_σ ∈ B}`: for a measurable set `J` of
càdlàg paths, the integral of `Q(X_σ, J)` over `{X_σ ∈ B}` is the probability of
`{θ_σ X ∈ J} ∩ {X_σ ∈ B}`. -/
theorem setIntegral_real_eq_of_isStronglyHomogeneousAt
    {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {Q : Kernel S (CadlagPath S)} {X : ℝ≥0 → Ω → S} {σ : Ω → ℝ≥0}
    (hX : ∀ ω, IsCadlag fun t ↦ X t ω)
    (hXmeas : ∀ t, Measurable (X t)) (hσmeas : Measurable σ)
    (hhom : IsStronglyHomogeneousAt X (Q.map Subtype.val) σ P)
    {B : Set S} (hB : MeasurableSet B) {J : Set (CadlagPath S)} (hJ : MeasurableSet J) :
    ∫ ω in {ω | X (σ ω) ω ∈ B}, (Q (X (σ ω) ω)).real J ∂P =
      P.real ({ω | CadlagPath.shift (σ ω) ⟨fun t ↦ X t ω, hX ω⟩ ∈ J} ∩ {ω | X (σ ω) ω ∈ B}) := by
  have hXσ : Measurable fun ω ↦ X (σ ω) ω :=
    Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous hXmeas (fun ω ↦ (hX ω).isRightContinuous) hσmeas
  have hθ : MeasurableSet {ω | CadlagPath.shift (σ ω) ⟨fun t ↦ X t ω, hX ω⟩ ∈ J} :=
    measurable_shift_of_isCadlag hX hXmeas hσmeas hJ
  have hcond := (isStronglyHomogeneousAt_map_val_iff (P := P) (Q := Q) (τ := σ) hX).1 hhom J hJ
  calc
    ∫ ω in {ω | X (σ ω) ω ∈ B}, (Q (X (σ ω) ω)).real J ∂P
        = ∫ ω in {ω | X (σ ω) ω ∈ B},
            (P⟦{ω | CadlagPath.shift (σ ω) ⟨fun t ↦ X t ω, hX ω⟩ ∈ J} |
              MeasurableSpace.comap (fun ω ↦ X (σ ω) ω) inferInstance⟧) ω ∂P :=
          setIntegral_congr_ae (hXσ hB) (hcond.mono fun ω hω _ ↦ hω.symm)
    _ = ∫ ω in {ω | X (σ ω) ω ∈ B},
          Set.indicator {ω | CadlagPath.shift (σ ω) ⟨fun t ↦ X t ω, hX ω⟩ ∈ J}
            (fun _ ↦ (1 : ℝ)) ω ∂P :=
          setIntegral_condExp hXσ.comap_le (Kallenberg.Internal.Conditioning.integrable_indicator_one hθ) ⟨B, hB, rfl⟩
    _ = P.real ({ω | CadlagPath.shift (σ ω) ⟨fun t ↦ X t ω, hX ω⟩ ∈ J} ∩
          {ω | X (σ ω) ω ∈ B}) := by
          rw [setIntegral_indicator hθ, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]

/-- The identity of `setIntegral_real_eq_of_isStronglyHomogeneousAt` between integrals and
probabilities with values in `ℝ≥0∞`. -/
private lemma lintegral_apply_eq_measure_of_isStronglyHomogeneousAt
    {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [MetricSpace S] [MeasurableSpace S] [BorelSpace S]
    {Q : Kernel S (CadlagPath S)} [IsMarkovKernel Q] {X : ℝ≥0 → Ω → S} {σ : Ω → ℝ≥0}
    (hX : ∀ ω, IsCadlag fun t ↦ X t ω)
    (hXmeas : ∀ t, Measurable (X t)) (hσmeas : Measurable σ)
    (hhom : IsStronglyHomogeneousAt X (Q.map Subtype.val) σ P)
    {B : Set S} (hB : MeasurableSet B) {J : Set (CadlagPath S)} (hJ : MeasurableSet J) :
    ∫⁻ ω in {ω | X (σ ω) ω ∈ B}, Q (X (σ ω) ω) J ∂P =
      P ({ω | CadlagPath.shift (σ ω) ⟨fun t ↦ X t ω, hX ω⟩ ∈ J} ∩
        {ω | X (σ ω) ω ∈ B}) :=
  setLIntegral_kernel_eq_of_setIntegral_real_eq
    (Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous hXmeas (fun ω ↦ (hX ω).isRightContinuous) hσmeas) hJ
    (setIntegral_real_eq_of_isStronglyHomogeneousAt hX hXmeas hσmeas hhom hB hJ)

/-- Step for the absorption identities at an optional time `τ ≤ n₀`: the integral of `1 - Q(X_τ, I)`
over the event that `θ_τ X` is in the set `I` of constant paths is at most the probability that
`θ_τ X` is not in `I` and that `X (τ + q)` stays at distance at most `1 / (j + 1)` from `X τ` for
the `q ∈ D` with `τ + q ≤ n₀ + j`. -/
private lemma lintegral_one_sub_apply_le_measure_oscillation
    {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {Q : Kernel S (CadlagPath S)} [IsMarkovKernel Q]
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → S}
    (hX : Adapted 𝓕 X) (hcadlag : ∀ ω, IsCadlag fun t ↦ X t ω)
    (hhom : ∀ σ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω ↦ (σ ω : WithTop ℝ≥0)) →
      IsAEBoundedTime P (fun ω ↦ (σ ω : WithTop ℝ≥0)) →
      IsStronglyHomogeneousAt X (Q.map Subtype.val) σ P)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0))
    {n₀ : ℝ≥0} (hτn₀ : ∀ ω, τ ω ≤ n₀) (j : ℕ)
    {D : Set ℝ≥0} :
    ∫⁻ ω in {ω | CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈
        CadlagPath.constantPaths S},
      (1 - Q (X (τ ω) ω) (CadlagPath.constantPaths S)) ∂P ≤
      P (({ω | CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈
          CadlagPath.constantPaths S})ᶜ ∩
        {ω | ∀ q ∈ D, τ ω + q ≤ n₀ + (j : ℝ≥0) →
          dist (X (τ ω) ω) (X (τ ω + q) ω) ≤ 1 / ((j : ℝ) + 1)}) := by
  classical
  let I : Set (CadlagPath S) := CadlagPath.constantPaths S
  let Y : Set Ω := {ω | CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈ I}
  let E : Set Ω := {ω | ∀ q ∈ D, τ ω + q ≤ n₀ + (j : ℝ≥0) →
    dist (X (τ ω) ω) (X (τ ω + q) ω) ≤ 1 / ((j : ℝ) + 1)}
  have hImeas : MeasurableSet I := measurableSet_constantPaths S
  have hIcompl : MeasurableSet Iᶜ := hImeas.compl
  have hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω := fun ω ↦ (hcadlag ω).isRightContinuous
  have hXmeas : ∀ t, Measurable (X t) := fun t ↦ (hX t).mono (𝓕.le t) le_rfl
  have hτmeas : Measurable τ := measurable_of_isStoppingTime_nnreal hτ
  have hYmeas : MeasurableSet Y := measurable_shift_of_isCadlag hcadlag hXmeas hτmeas hImeas
  have hXτ_amb : Measurable[hτ.ambientSpace] fun ω ↦ X (τ ω) ω :=
    measurable_eval_ambientSpace hX hrc hτ
  have hXτ_meas : Measurable fun ω ↦ X (τ ω) ω := hXτ_amb.mono (fun s hs ↦ hs.1) le_rfl
  let h : ℝ := 1 / ((j : ℝ) + 1)
  have hh : 0 < h := by
    dsimp [h]
    positivity
  let n : ℝ≥0 := n₀ + (j : ℝ≥0)
  have hτn : ∀ ω, τ ω ≤ n := fun ω ↦ (hτn₀ ω).trans (le_add_right (le_refl n₀))
  obtain ⟨B, hBmeas, hBdisj, hBunion, hBdiam⟩ := exists_partition_dist_lt (S := S) hh
  let G : ℕ → Set Ω := fun k ↦ {ω | X (τ ω) ω ∈ B k}
  let σ : ℕ → Ω → ℝ≥0 := fun k ↦ delayedTime X τ (G k) h n
  let Dset : ℕ → Set Ω := fun k ↦ {ω | X (σ k ω) ω ∈ B k}
  let H : ℕ → Set Ω := fun k ↦
    {ω | CadlagPath.shift (σ k ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈ Iᶜ} ∩ Dset k
  have hG_amb (k : ℕ) : MeasurableSet[hτ.ambientSpace] (G k) :=
    hBmeas k |>.preimage hXτ_amb
  have hG_meas (k : ℕ) : MeasurableSet (G k) :=
    hBmeas k |>.preimage hXτ_meas
  have hσ_stop (k : ℕ) : IsStoppingTime 𝓕 fun ω ↦ (σ k ω : WithTop ℝ≥0) :=
    isStoppingTime_delayedTime hX hrc hτ (hG_amb k) hτn
  have hσ_bdd (k : ℕ) : IsAEBoundedTime P fun ω ↦ (σ k ω : WithTop ℝ≥0) :=
    ⟨n, Eventually.of_forall fun ω ↦ WithTop.coe_le_coe.2 (delayedTime_le hτn ω)⟩
  have hhom_k (k : ℕ) : IsStronglyHomogeneousAt X (Q.map Subtype.val) (σ k) P :=
    hhom (σ k) (hσ_stop k) (hσ_bdd k)
  have hσ_meas (k : ℕ) : Measurable (σ k) := measurable_of_isStoppingTime_nnreal (hσ_stop k)
  have hD_meas (k : ℕ) : MeasurableSet (Dset k) :=
    hBmeas k |>.preimage (Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous
      hXmeas hrc (hσ_meas k))
  have hH_meas (k : ℕ) : MeasurableSet (H k) := by
    exact (measurable_shift_of_isCadlag hcadlag hXmeas (hσ_meas k) hIcompl).inter (hD_meas k)
  have hYunion : Y = ⋃ k, Y ∩ G k := by
    apply Set.Subset.antisymm
    · intro ω hω
      have hmem : X (τ ω) ω ∈ ⋃ k, B k := by
        rw [hBunion]
        exact Set.mem_univ _
      obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hmem
      exact Set.mem_iUnion.2 ⟨k, hω, hk⟩
    · intro ω hω
      obtain ⟨k, hYk, _⟩ := Set.mem_iUnion.1 hω
      exact hYk
  have hG_disj : Pairwise (Function.onFun Disjoint G) := by
    intro k l hkl
    rw [Function.onFun, Set.disjoint_left]
    intro ω hωk hωl
    exact Set.disjoint_left.1 (hBdisj hkl) hωk hωl
  have hYG_disj : Pairwise (Function.onFun Disjoint fun k ↦ Y ∩ G k) := by
    intro k l hkl
    exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right (hG_disj hkl)
  have hsplit :
      ∫⁻ ω in Y, (1 - Q (X (τ ω) ω) I) ∂P =
        ∑' k, ∫⁻ ω in Y ∩ G k, (1 - Q (X (τ ω) ω) I) ∂P := by
    calc
      ∫⁻ ω in Y, (1 - Q (X (τ ω) ω) I) ∂P
          = ∫⁻ ω in ⋃ k, Y ∩ G k, (1 - Q (X (τ ω) ω) I) ∂P := by
            conv_lhs => rw [hYunion]
      _ = ∑' k, ∫⁻ ω in Y ∩ G k, (1 - Q (X (τ ω) ω) I) ∂P :=
            lintegral_iUnion (fun k ↦ hYmeas.inter (hG_meas k)) hYG_disj _
  have hconst_after (k : ℕ) {ω : Ω} (hω : ω ∈ Y ∩ G k) :
      ∀ t, τ ω ≤ t → X t ω = X (τ ω) ω :=
    shift_mem_constantPaths_iff_forall_ge.1 hω.1
  have hσ_eq_n (k : ℕ) {ω : Ω} (hω : ω ∈ Y ∩ G k) : σ k ω = n :=
    delayedTime_eq_of_forall_eq hh hω.2 (hconst_after k hω)
  have hXσ_eq_Xτ (k : ℕ) {ω : Ω} (hω : ω ∈ Y ∩ G k) :
      X (σ k ω) ω = X (τ ω) ω := by
    rw [hσ_eq_n k hω]
    exact hconst_after k hω n (hτn ω)
  have hY_G_sub_D (k : ℕ) : Y ∩ G k ⊆ Dset k := by
    intro ω hω
    change X (σ k ω) ω ∈ B k
    rw [hXσ_eq_Xτ k hω]
    exact hω.2
  have hterm_le (k : ℕ) :
      ∫⁻ ω in Y ∩ G k, (1 - Q (X (τ ω) ω) I) ∂P ≤
        ∫⁻ ω in Dset k, (1 - Q (X (σ k ω) ω) I) ∂P := by
    calc
      ∫⁻ ω in Y ∩ G k, (1 - Q (X (τ ω) ω) I) ∂P
          = ∫⁻ ω in Y ∩ G k, (1 - Q (X (σ k ω) ω) I) ∂P := by
            refine setLIntegral_congr_fun_ae (hYmeas.inter (hG_meas k)) ?_
            filter_upwards with ω hω
            rw [hXσ_eq_Xτ k hω]
      _ ≤ ∫⁻ ω in Dset k, (1 - Q (X (σ k ω) ω) I) ∂P :=
            lintegral_mono_set (hY_G_sub_D k)
  have hterm_eq (k : ℕ) :
      ∫⁻ ω in Dset k, (1 - Q (X (σ k ω) ω) I) ∂P = P (H k) :=
    (lintegral_congr fun _ ↦ (prob_compl_eq_one_sub hImeas).symm).trans
      (lintegral_apply_eq_measure_of_isStronglyHomogeneousAt hcadlag hXmeas
        (hσ_meas k) (hhom_k k) (hBmeas k) hIcompl)
  have hH_mem_G (k : ℕ) {ω : Ω} (hω : ω ∈ H k) : ω ∈ G k := by
    by_contra hnot
    have hσ : σ k ω = τ ω := delayedTime_of_notMem hnot
    have hmem : X (τ ω) ω ∈ B k := by
      have hD : X (σ k ω) ω ∈ B k := hω.2
      simpa only [hσ] using hD
    exact hnot hmem
  have hH_sub_Yc (k : ℕ) : H k ⊆ Yᶜ := by
    intro ω hω hY
    have hc : ∀ t, τ ω ≤ t → X t ω = X (τ ω) ω := shift_mem_constantPaths_iff_forall_ge.1 hY
    have hσge : τ ω ≤ σ k ω := le_delayedTime hτn ω
    exact hω.1 (shift_mem_constantPaths_iff_forall_ge.2 fun t ht ↦ (hc t (hσge.trans ht)).trans (hc _ hσge).symm)
  have hH_sub_E (k : ℕ) : H k ⊆ E := by
    intro ω hω q hq hcap
    have hωG : ω ∈ G k := hH_mem_G k hω
    have hdist : dist (X (τ ω) ω) (X (σ k ω) ω) < h :=
      hBdiam k (X (τ ω) ω) hωG (X (σ k ω) ω) hω.2
    have hcap' : τ ω + q ≤ n := by
      simpa only [n, Nat.cast_nonneg] using hcap
    have hdistq := dist_le_of_dist_delayedTime_lt hrc hτn hh hωG hdist
      (t := τ ω + q) (le_add_right (le_refl (τ ω))) hcap'
    simpa only [h] using hdistq
  have hH_sub_G (k : ℕ) : H k ⊆ G k := fun _ hω ↦ hH_mem_G k hω
  have hH_disj : Pairwise (Function.onFun Disjoint H) := by
    intro k l hkl
    exact Disjoint.mono (hH_sub_G k) (hH_sub_G l) (hG_disj hkl)
  have hH_union_sub : (⋃ k, H k) ⊆ Yᶜ ∩ E := by
    rintro ω hω
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hω
    exact ⟨hH_sub_Yc k hk, hH_sub_E k hk⟩
  calc
    ∫⁻ ω in Y, (1 - Q (X (τ ω) ω) I) ∂P
        = ∑' k, ∫⁻ ω in Y ∩ G k, (1 - Q (X (τ ω) ω) I) ∂P := hsplit
    _ ≤ ∑' k, ∫⁻ ω in Dset k, (1 - Q (X (σ k ω) ω) I) ∂P :=
          ENNReal.tsum_le_tsum fun k ↦ hterm_le k
    _ = ∑' k, P (H k) := tsum_congr hterm_eq
    _ = P (⋃ k, H k) := by
          rw [measure_iUnion hH_disj hH_meas]
    _ ≤ P (Yᶜ ∩ E) := measure_mono hH_union_sub

/-- Step for `ae_apply_constantPaths_eq_indicator`: the same identities at an optional time bounded
by a constant `n₀`. -/
private theorem ae_apply_constantPaths_eq_indicator_of_bounded
    {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {Q : Kernel S (CadlagPath S)} [IsMarkovKernel Q]
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → S}
    (hX : Adapted 𝓕 X) (hcadlag : ∀ ω, IsCadlag fun t ↦ X t ω)
    (hhom : ∀ σ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω ↦ (σ ω : WithTop ℝ≥0)) →
      IsAEBoundedTime P (fun ω ↦ (σ ω : WithTop ℝ≥0)) →
      IsStronglyHomogeneousAt X (Q.map Subtype.val) σ P)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0))
    {n₀ : ℝ≥0} (hτn₀ : ∀ ω, τ ω ≤ n₀) :
    ∀ᵐ ω ∂P,
      Q (X (τ ω) ω) (CadlagPath.constantPaths S) =
          (CadlagPath.constantPaths S).indicator (fun _ ↦ (1 : ℝ≥0∞))
            (CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩) ∧
        (CadlagPath.constantPaths S).indicator (fun _ ↦ (1 : ℝ≥0∞))
            (CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩) =
          Q.constantPathStates.indicator (fun _ ↦ (1 : ℝ≥0∞)) (X (τ ω) ω) := by
  let I : Set (CadlagPath S) := CadlagPath.constantPaths S
  let Y : Set Ω := {ω | CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈ I}
  have hImeas : MeasurableSet I := measurableSet_constantPaths S
  have hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω := fun ω ↦ (hcadlag ω).isRightContinuous
  have hXmeas : ∀ t, Measurable (X t) := fun t ↦ (hX t).mono (𝓕.le t) le_rfl
  have hτmeas : Measurable τ := measurable_of_isStoppingTime_nnreal hτ
  have hYmeas : MeasurableSet Y := measurable_shift_of_isCadlag hcadlag hXmeas hτmeas hImeas
  have hXτ_meas : Measurable fun ω ↦ X (τ ω) ω :=
    Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous hXmeas hrc hτmeas
  have hq_meas : Measurable fun ω ↦ Q (X (τ ω) ω) I :=
    (Kernel.measurable_coe Q hImeas).comp hXτ_meas
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let E : ℕ → Set Ω := fun j ↦ {ω | ∀ q ∈ D, τ ω + q ≤ n₀ + (j : ℝ≥0) →
    dist (X (τ ω) ω) (X (τ ω + q) ω) ≤ 1 / ((j : ℝ) + 1)}
  have hbound (j : ℕ) :
      ∫⁻ ω in Y, (1 - Q (X (τ ω) ω) I) ∂P ≤ P (Yᶜ ∩ E j) :=
    lintegral_one_sub_apply_le_measure_oscillation hX hcadlag hhom hτ hτn₀ j (D := D)
  have hconstSet : {ω : Ω | ∀ t, X (τ ω + t) ω = X (τ ω) ω} = Y := by
    ext ω
    exact (shift_mem_constantPaths_iff (x := ⟨fun t ↦ X t ω, hcadlag ω⟩)).symm
  have hlim : Tendsto (fun j : ℕ ↦ P (Yᶜ ∩ E j)) atTop (𝓝 0) := by
    have h := tendsto_measure_inter_oscillation (P := P) hXmeas hrc hτmeas n₀ hYmeas.compl hDcount hDdense
    have h' : Tendsto (fun j : ℕ ↦ P (Yᶜ ∩ E j)) atTop
        (𝓝 (P (Yᶜ ∩ {ω | ∀ t, X (τ ω + t) ω = X (τ ω) ω}))) := by
      simpa only [E] using h
    rw [hconstSet] at h'
    have hzero : P (Yᶜ ∩ Y) = 0 := by simp
    simpa [hzero] using h'
  have hlin_zero : ∫⁻ ω in Y, (1 - Q (X (τ ω) ω) I) ∂P = 0 := by
    refine le_antisymm ?_ bot_le
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hbound)
  have hstep1 : ∀ᵐ ω ∂P, ω ∈ Y → Q (X (τ ω) ω) I = 1 := by
    have hsub_meas : Measurable fun ω ↦ (1 : ℝ≥0∞) - Q (X (τ ω) ω) I :=
      measurable_const.sub hq_meas
    have hae : ∀ᵐ ω ∂P.restrict Y, (1 : ℝ≥0∞) - Q (X (τ ω) ω) I = 0 :=
      (lintegral_eq_zero_iff (μ := P.restrict Y) hsub_meas).1 hlin_zero
    filter_upwards [ae_imp_of_ae_restrict hae] with ω hω hY
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.1 (hω hY))
  have hhomτ : IsStronglyHomogeneousAt X (Q.map Subtype.val) τ P :=
    hhom τ hτ ⟨n₀, Eventually.of_forall fun ω ↦ WithTop.coe_le_coe.2 (hτn₀ ω)⟩
  have htotal : ∫⁻ ω, Q (X (τ ω) ω) I ∂P = P Y := by
    have h := lintegral_apply_eq_measure_of_isStronglyHomogeneousAt hcadlag hXmeas hτmeas hhomτ
      (B := Set.univ) MeasurableSet.univ (J := I) hImeas
    simpa only [Y, I, Set.mem_univ, Set.ofPred_true, setLIntegral_univ, Set.inter_univ] using h
  have hlin_Y : ∫⁻ ω in Y, Q (X (τ ω) ω) I ∂P = P Y := by
    calc
      ∫⁻ ω in Y, Q (X (τ ω) ω) I ∂P
          = ∫⁻ ω in Y, (1 : ℝ≥0∞) ∂P :=
            setLIntegral_congr_fun_ae hYmeas hstep1
      _ = P Y := by simp
  have hlin_Yc : ∫⁻ ω in Yᶜ, Q (X (τ ω) ω) I ∂P = 0 := by
    rw [setLIntegral_compl hYmeas (by rw [hlin_Y]; exact measure_ne_top P Y),
      htotal, hlin_Y]
    simp
  have hstep2 : ∀ᵐ ω ∂P, ω ∈ Yᶜ → Q (X (τ ω) ω) I = 0 := by
    have hae : ∀ᵐ ω ∂P.restrict Yᶜ, Q (X (τ ω) ω) I = 0 :=
      (lintegral_eq_zero_iff (μ := P.restrict Yᶜ) hq_meas).1 hlin_Yc
    exact ae_imp_of_ae_restrict hae
  filter_upwards [hstep1, hstep2] with ω hωY hωYc
  have hqeq : Q (X (τ ω) ω) I =
      I.indicator (fun _ ↦ (1 : ℝ≥0∞))
        (CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩) := by
    by_cases hmem : ω ∈ Y
    · have hq1 := hωY hmem
      have hmem' : CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈ I := hmem
      simp only [Set.indicator_of_mem hmem', hq1]
    · have hq0 := hωYc hmem
      have hmem' : CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∉ I := hmem
      simp only [Set.indicator_of_notMem hmem', hq0]
  refine ⟨hqeq, ?_⟩
  have hiff : CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈ I ↔ X (τ ω) ω ∈ Q.constantPathStates := by
    change _ ↔ Q (X (τ ω) ω) I = 1
    rw [hqeq]
    by_cases hmem : CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈ I <;> simp [hmem]
  exact Set.indicator_const_eq_indicator_const hiff

/-- [kallenberg2021], Lemma 11.15, absorption: let `X` be an adapted process in a separable metric
space, with right-continuous paths with left limits, which is strongly homogeneous at every bounded
optional time. Then for every finite optional time `τ`, bounded or not, almost surely
`P_{X_τ} I = 1_I(θ_τ X) = 1_A(X_τ)`, where `I` is the set of constant paths and `A` the set of
absorbing states. -/
theorem ae_apply_constantPaths_eq_indicator
    {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    {Q : Kernel S (CadlagPath S)} [hQ : IsMarkovKernel Q]
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → S}
    (hX : Adapted 𝓕 X) (hcadlag : ∀ ω, IsCadlag fun t ↦ X t ω)
    (hhom : ∀ σ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω ↦ (σ ω : WithTop ℝ≥0)) →
      IsAEBoundedTime P (fun ω ↦ (σ ω : WithTop ℝ≥0)) →
      IsStronglyHomogeneousAt X (Q.map Subtype.val) σ P)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)) :
    ∀ᵐ ω ∂P,
      Q (X (τ ω) ω) (CadlagPath.constantPaths S) =
          (CadlagPath.constantPaths S).indicator (fun _ ↦ (1 : ℝ≥0∞))
            (CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩) ∧
        (CadlagPath.constantPaths S).indicator (fun _ ↦ (1 : ℝ≥0∞))
            (CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩) =
          Q.constantPathStates.indicator (fun _ ↦ (1 : ℝ≥0∞)) (X (τ ω) ω) := by
  let τn : ℕ → Ω → ℝ≥0 := fun n ω ↦ min (τ ω) (n : ℝ≥0)
  have hτn_stop (n : ℕ) :
      IsStoppingTime 𝓕 fun ω ↦ (τn n ω : WithTop ℝ≥0) := by
    have h := hτ.min_const (n : ℝ≥0)
    simpa only [τn, WithTop.coe_min] using h
  have hbound_n (n : ℕ) :=
    ae_apply_constantPaths_eq_indicator_of_bounded hX hcadlag hhom
      (hτn_stop n) (n₀ := (n : ℝ≥0)) (fun ω ↦ min_le_right _ _)
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ,
      Q (X (τn n ω) ω) (CadlagPath.constantPaths S) =
          (CadlagPath.constantPaths S).indicator (fun _ ↦ (1 : ℝ≥0∞))
            (CadlagPath.shift (τn n ω) ⟨fun t ↦ X t ω, hcadlag ω⟩) ∧
        (CadlagPath.constantPaths S).indicator (fun _ ↦ (1 : ℝ≥0∞))
            (CadlagPath.shift (τn n ω) ⟨fun t ↦ X t ω, hcadlag ω⟩) =
          Q.constantPathStates.indicator (fun _ ↦ (1 : ℝ≥0∞)) (X (τn n ω) ω) :=
    ae_all_iff.2 hbound_n
  filter_upwards [hall] with ω hω
  obtain ⟨n, hn⟩ := exists_nat_ge (τ ω)
  have hmin : min (τ ω) (n : ℝ≥0) = τ ω := min_eq_left hn
  simpa only [τn, hmin] using hω n

end Kallenberg.Internal.MarkovProcesses
