/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Conditioning.ConditionalExpectation
public import Kallenberg.Internal.MarkovProcesses.AbsorbingPathIdentity

/-! # From strong homogeneity at bounded times to the strong Markov property

Proof of `Kallenberg.hasStrongMarkovAt_of_forall_isStronglyHomogeneousAt`, in
`Kallenberg.Markov.StrongHomogeneity`.

* `measure_shift_inter_eq_lintegral`: for an optional time `τ` bounded by a constant and `F ∈ 𝓕_τ`,
  the probability of `{θ_τ X ∈ J} ∩ F` is the integral of `Q(X_τ, J)` over `F`. The proof separates
  the absorbing states from the others.
* `hasStrongMarkovAt_of_forall_isStronglyHomogeneousAt`: the strong Markov property at every
  optional time, finite or not. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.MarkovProcesses

section HomogeneityToMarkov

variable {S : Type*} [MetricSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
  {Q : Kernel S (CadlagPath S)} [IsMarkovKernel Q]
  {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] {X : ℝ≥0 → Ω → S}

/-- Step for `measure_shift_inter_eq_lintegral`, on the absorbing states: for `F ∈ 𝓕_τ` contained in
the event that `X_τ` is an absorbing state, the integral of `Q(X_τ, J)` over `F` is the probability
of `{θ_τ X ∈ J} ∩ F`. -/
private theorem setIntegral_real_eq_measure_inter_of_subset_constantPathStates
    (hX : Adapted 𝓕 X) (hcadlag : ∀ ω, IsCadlag fun t ↦ X t ω)
    (hhom : ∀ σ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω ↦ (σ ω : WithTop ℝ≥0)) →
      IsAEBoundedTime P (fun ω ↦ (σ ω : WithTop ℝ≥0)) →
      IsStronglyHomogeneousAt X (Q.map Subtype.val) σ P)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0))
    {n₀ : ℝ≥0} (hτn₀ : ∀ ω, τ ω ≤ n₀)
    {F : Set Ω} (hF : MeasurableSet[hτ.ambientSpace] F)
    (hFsub : ∀ ω ∈ F, X (τ ω) ω ∈ Q.constantPathStates)
    {J : Set (CadlagPath S)} (hJ : MeasurableSet J) :
    ∫ ω in F, (Q (X (τ ω) ω)).real J ∂P =
      P.real ({ω | CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈ J} ∩ F) := by
  have hXmeas : ∀ t, Measurable (X t) := fun t ↦ (hX t).mono (𝓕.le t) le_rfl
  have hτmeas : Measurable τ := measurable_of_isStoppingTime_nnreal hτ
  have hImeas : MeasurableSet (CadlagPath.constantPaths S) := measurableSet_constantPaths S
  have hθmeas : MeasurableSet
      {ω | CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈ J} :=
    measurable_shift_of_isCadlag hcadlag hXmeas hτmeas hJ
  have hhomτ : IsStronglyHomogeneousAt X (Q.map Subtype.val) τ P :=
    hhom τ hτ ⟨n₀, Eventually.of_forall fun ω ↦ WithTop.coe_le_coe.2 (hτn₀ ω)⟩
  have hAbs := ae_apply_constantPaths_eq_indicator hX hcadlag hhom hτ
  have : IsMarkovKernel (Q.map Subtype.val) := Kernel.IsMarkovKernel.map Q measurable_subtype_coe
  have hmeval0_map := IsStronglyHomogeneousAt_ae_ae_apply_zero_eq
    (X := X) (Q := Q.map Subtype.val) (τ := τ) (P := P) hhomτ
  have hmeval0 : ∀ᵐ ω ∂P, ∀ᵐ x ∂Q (X (τ ω) ω), x.1 0 = X (τ ω) ω := by
    filter_upwards [hmeval0_map] with ω hω
    rw [Kernel.map_apply Q measurable_subtype_coe] at hω
    exact ae_of_ae_map measurable_subtype_coe.aemeasurable hω
  have hpoint : ∀ᵐ ω ∂P, X (τ ω) ω ∈ Q.constantPathStates →
      (Q (X (τ ω) ω)).real J =
        ({ω | CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈ J}).indicator
          (fun _ ↦ (1 : ℝ)) ω := by
    filter_upwards [hAbs, hmeval0] with ω hAbsω h0ω hA
    have hQI : Q (X (τ ω) ω) (CadlagPath.constantPaths S) = 1 := hA
    have hshI : CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈ CadlagPath.constantPaths S := by
      by_contra hmem
      have h1 := hAbsω.1
      rw [hQI, Set.indicator_of_notMem hmem] at h1
      exact one_ne_zero h1
    let c : CadlagPath S := ⟨fun _ ↦ X (τ ω) ω, IsCadlag.const⟩
    have hsh_eq_c : CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ = c :=
      Subtype.ext (funext fun t ↦ (hshI t).trans (congrArg (X · ω) (zero_add (τ ω))))
    have hae_c : ∀ᵐ x ∂Q (X (τ ω) ω), x = c := by
      filter_upwards [(mem_ae_iff_prob_eq_one hImeas).2 hQI, h0ω] with x hxI hx0
      exact Subtype.ext (funext fun t ↦ (hxI t).trans hx0)
    have hE : ω ∈ {ω | CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈ J} ↔ c ∈ J := by
      rw [← hsh_eq_c]
      rfl
    by_cases hmem : c ∈ J
    · have hQJ : Q (X (τ ω) ω) J = 1 :=
        (mem_ae_iff_prob_eq_one hJ).1 (hae_c.mono fun x hx ↦ by rwa [hx])
      rw [Set.indicator_of_mem (hE.2 hmem), measureReal_def, hQJ, ENNReal.toReal_one]
    · have hQJ : Q (X (τ ω) ω) J = 0 :=
        measure_eq_zero_iff_ae_notMem.2 (hae_c.mono fun x hx ↦ by rwa [hx])
      rw [Set.indicator_of_notMem fun h ↦ hmem (hE.1 h), measureReal_def, hQJ, ENNReal.toReal_zero]
  calc
    ∫ ω in F, (Q (X (τ ω) ω)).real J ∂P
        = ∫ ω in F,
            ({ω | CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈ J}).indicator
              (fun _ ↦ (1 : ℝ)) ω ∂P :=
          setIntegral_congr_ae hF.1 (hpoint.mono fun ω hω hFmem ↦ hω (hFsub ω hFmem))
    _ = P.real ({ω | CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈ J} ∩ F) := by
          rw [setIntegral_indicator hθmeas, setIntegral_const, smul_eq_mul, mul_one, Set.inter_comm]

/-- Step for `measure_shift_inter_eq_lintegral`, on the other states: for `F ∈ 𝓕_τ` contained in the
event that `X_τ` is not an absorbing state, the integral of `Q(X_τ, J)` over `F` is the probability
of `{θ_τ X ∈ J} ∩ F`. -/
private theorem setIntegral_real_eq_measure_inter_of_subset_compl_constantPathStates
    (hX : Adapted 𝓕 X) (hcadlag : ∀ ω, IsCadlag fun t ↦ X t ω)
    (hhom : ∀ σ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω ↦ (σ ω : WithTop ℝ≥0)) →
      IsAEBoundedTime P (fun ω ↦ (σ ω : WithTop ℝ≥0)) →
      IsStronglyHomogeneousAt X (Q.map Subtype.val) σ P)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0))
    {n₀ : ℝ≥0} (hτn₀ : ∀ ω, τ ω ≤ n₀)
    {F : Set Ω} (hF : MeasurableSet[hτ.ambientSpace] F)
    (hFsub : ∀ ω ∈ F, X (τ ω) ω ∉ Q.constantPathStates)
    {J : Set (CadlagPath S)} (hJ : MeasurableSet J) :
    ∫ ω in F, (Q (X (τ ω) ω)).real J ∂P =
      P.real ({ω | CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈ J} ∩ F) := by
  classical
  have hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω := fun ω ↦ (hcadlag ω).isRightContinuous
  have hXmeas : ∀ t, Measurable (X t) := fun t ↦ (hX t).mono (𝓕.le t) le_rfl
  have hτmeas : Measurable τ := measurable_of_isStoppingTime_nnreal hτ
  have hAmeas : MeasurableSet Q.constantPathStates := measurableSet_constantPathStates
  have hXτ_amb : Measurable[hτ.ambientSpace] fun ω ↦ X (τ ω) ω :=
    measurable_eval_ambientSpace hX hrc hτ
  have hXτ_meas : Measurable fun ω ↦ X (τ ω) ω :=
    hXτ_amb.mono (fun s hs ↦ hs.1) le_rfl
  let EτJ : Set Ω :=
    {ω | CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈ J}
  have hEτJ_meas : MeasurableSet EτJ :=
    measurable_shift_of_isCadlag hcadlag hXmeas hτmeas hJ
  let C : Set Ω := {ω | X (τ ω) ω ∉ Q.constantPathStates}
  have hCmeas : MeasurableSet C := hAmeas.compl.preimage hXτ_meas
  have hIntτ : Integrable (fun ω ↦ (Q (X (τ ω) ω)).real J) P :=
    integrable_kernel_real_comp hXτ_meas hJ
  let err : ℝ := P.real (EτJ ∩ F) - ∫ ω in F, (Q (X (τ ω) ω)).real J ∂P
  obtain ⟨D, hDcount, hDdense⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  let E : ℕ → Set Ω := fun j ↦
    {ω | ∀ q ∈ D, τ ω + q ≤ n₀ + (j : ℝ≥0) →
      dist (X (τ ω) ω) (X (τ ω + q) ω) ≤ 1 / ((j : ℝ) + 1)}
  have hbound_all : ∀ j : ℕ, |err| ≤ P.real (C ∩ E j) := by
    intro j
    let n : ℝ≥0 := n₀ + (j : ℝ≥0)
    have hτn : ∀ ω, τ ω ≤ n := fun ω ↦
      (hτn₀ ω).trans (le_add_right (le_refl n₀))
    let r : ℝ := 1 / ((j : ℝ) + 1)
    have hr : 0 < r := by
      dsimp [r]
      positivity
    obtain ⟨B, hBmeas, hBdisj, hBunion, hBdiam⟩ :=
      exists_partition_dist_lt (S := S) hr
    let A : Set S := Q.constantPathStates
    let B' : ℕ → Set S := fun k ↦ B k \ A
    have hB'meas : ∀ k, MeasurableSet (B' k) := fun k ↦ (hBmeas k).diff hAmeas
    let G : ℕ → Set Ω := fun k ↦ Fᶜ ∩ {ω | X (τ ω) ω ∈ B' k}
    have hG_amb : ∀ k, MeasurableSet[hτ.ambientSpace] (G k) := fun k ↦
      hF.compl.inter ((hB'meas k).preimage hXτ_amb)
    have hG_meas : ∀ k, MeasurableSet (G k) := fun k ↦ (hG_amb k).1
    let σ : ℕ → Ω → ℝ≥0 := fun k ↦ delayedTime X τ (G k) r n
    have hσ_stop : ∀ k, IsStoppingTime 𝓕 fun ω ↦ (σ k ω : WithTop ℝ≥0) := fun k ↦
      isStoppingTime_delayedTime hX hrc hτ (hG_amb k) hτn
    have hσ_meas : ∀ k, Measurable (σ k) := fun k ↦
      measurable_of_isStoppingTime_nnreal (hσ_stop k)
    let Dset : ℕ → Set Ω := fun k ↦ {ω | X (σ k ω) ω ∈ B' k}
    have hXσ_meas : ∀ k, Measurable fun ω ↦ X (σ k ω) ω := fun k ↦
      Kallenberg.Internal.Markov.measurable_eval_of_isRightContinuous hXmeas hrc (hσ_meas k)
    have hD_meas : ∀ k, MeasurableSet (Dset k) := fun k ↦ (hB'meas k).preimage (hXσ_meas k)
    let H : ℕ → Set Ω := fun k ↦ Dset k ∩ G k
    have hH_meas : ∀ k, MeasurableSet (H k) := fun k ↦
      (hD_meas k).inter (hG_meas k)
    have hG_disj : Pairwise (Function.onFun Disjoint G) := by
      intro k l hkl
      rw [Function.onFun, Set.disjoint_left]
      intro ω hωk hωl
      exact Set.disjoint_left.1 (hBdisj hkl) hωk.2.1 hωl.2.1
    have hH_disj : Pairwise (Function.onFun Disjoint H) := by
      intro k l hkl
      exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right (hG_disj hkl)
    let Fk : ℕ → Set Ω := fun k ↦ F ∩ {ω | X (τ ω) ω ∈ B' k}
    have hFk_meas : ∀ k, MeasurableSet (Fk k) := fun k ↦
      hF.1.inter ((hB'meas k).preimage hXτ_meas)
    have hFk_disj : Pairwise (Function.onFun Disjoint Fk) := by
      intro k l hkl
      rw [Function.onFun, Set.disjoint_left]
      intro ω hωk hωl
      exact Set.disjoint_left.1 (hBdisj hkl) hωk.2.1 hωl.2.1
    let Eσ : ℕ → Set Ω := fun k ↦
      {ω | CadlagPath.shift (σ k ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈ J}
    have hEσ_meas : ∀ k, MeasurableSet (Eσ k) := fun k ↦
      measurable_shift_of_isCadlag hcadlag hXmeas (hσ_meas k) hJ
    have hDG_eq_Fk : ∀ k, Dset k \ G k = Fk k := by
      intro k
      ext ω
      constructor
      · intro hω
        have hσeq : σ k ω = τ ω := delayedTime_of_notMem hω.2
        have hB' : X (τ ω) ω ∈ B' k := by
          simpa only [Dset, Set.mem_ofPred_eq, hσeq] using hω.1
        refine ⟨?_, hB'⟩
        by_contra hnotF
        exact hω.2 ⟨hnotF, hB'⟩
      · intro hω
        have hnotG : ω ∉ G k := fun hG ↦ hG.1 hω.1
        refine ⟨?_, hnotG⟩
        have hσeq : σ k ω = τ ω := delayedTime_of_notMem hnotG
        change X (σ k ω) ω ∈ B' k
        rw [hσeq]
        exact hω.2
    have hperk : ∀ k,
        (∫ ω in Fk k, (Q (X (τ ω) ω)).real J ∂P) +
          (∫ ω in H k, (Q (X (σ k ω) ω)).real J ∂P) =
        P.real (EτJ ∩ Fk k) + P.real (Eσ k ∩ H k) := by
      intro k
      have hhomk : IsStronglyHomogeneousAt X (Q.map Subtype.val) (σ k) P :=
        hhom (σ k) (hσ_stop k)
          ⟨n, Eventually.of_forall fun ω ↦ WithTop.coe_le_coe.2 (delayedTime_le hτn ω)⟩
      have hIntσ : Integrable (fun ω ↦ (Q (X (σ k ω) ω)).real J) P :=
        integrable_kernel_real_comp (hXσ_meas k) hJ
      have hint_eq := setIntegral_real_eq_of_isStronglyHomogeneousAt
        hcadlag hXmeas (hσ_meas k) hhomk (hB'meas k) hJ
      have hint_split := integral_inter_add_sdiff (μ := P)
        (f := fun ω ↦ (Q (X (σ k ω) ω)).real J) (s := Dset k) (t := G k)
        (hG_meas k) hIntσ.integrableOn
      have hcongr_DG : (∫ ω in Dset k \ G k, (Q (X (σ k ω) ω)).real J ∂P) =
          ∫ ω in Fk k, (Q (X (τ ω) ω)).real J ∂P := by
        rw [hDG_eq_Fk k]
        refine setIntegral_congr_fun (hFk_meas k) ?_
        intro ω hω
        have hnotG : ω ∉ G k := fun hG ↦ hG.1 hω.1
        have hσeq : σ k ω = τ ω := delayedTime_of_notMem hnotG
        change (Q (X (σ k ω) ω)).real J = (Q (X (τ ω) ω)).real J
        rw [hσeq]
      have hD_split : (∫ ω in H k, (Q (X (σ k ω) ω)).real J ∂P) +
            (∫ ω in Fk k, (Q (X (τ ω) ω)).real J ∂P) =
          ∫ ω in Dset k, (Q (X (σ k ω) ω)).real J ∂P := by
        have h := hint_split
        rw [hcongr_DG] at h
        simpa only [H] using h
      have hmeas_split := measureReal_inter_add_sdiff (μ := P)
        (s := Eσ k ∩ Dset k) (t := G k) (hG_meas k)
      have hfirst_H : (Eσ k ∩ Dset k) ∩ G k = Eσ k ∩ H k := by
        ext ω
        simp only [H, Set.mem_inter_iff]
        tauto
      have hsecond_F : (Eσ k ∩ Dset k) \ G k = EτJ ∩ Fk k := by
        ext ω
        constructor
        · rintro ⟨⟨hEσ, hD⟩, hnotG⟩
          have hFk : ω ∈ Fk k := by
            have h := hDG_eq_Fk k
            have hmem : ω ∈ Dset k \ G k := ⟨hD, hnotG⟩
            rw [h] at hmem
            exact hmem
          refine ⟨?_, hFk⟩
          have hσeq : σ k ω = τ ω := delayedTime_of_notMem hnotG
          simpa only [Eσ, EτJ, Set.mem_ofPred_eq, hσeq] using hEσ
        · rintro ⟨hEτ, hFk⟩
          have hDG : ω ∈ Dset k \ G k := by
            rw [hDG_eq_Fk k]
            exact hFk
          have hnotG : ω ∉ G k := hDG.2
          refine ⟨⟨?_, hDG.1⟩, hnotG⟩
          have hσeq : σ k ω = τ ω := delayedTime_of_notMem hnotG
          simpa only [Eσ, EτJ, Set.mem_ofPred_eq, hσeq] using hEτ
      have hRHS_split : P.real (Eσ k ∩ H k) + P.real (EτJ ∩ Fk k) =
          P.real (Eσ k ∩ Dset k) := by
        have h := hmeas_split
        rw [hfirst_H, hsecond_F] at h
        exact h
      have hconcl := hD_split
      rw [hint_eq] at hconcl
      linarith
    let a : ℕ → ℝ := fun k ↦ ∫ ω in Fk k, (Q (X (τ ω) ω)).real J ∂P
    let b : ℕ → ℝ := fun k ↦ P.real (EτJ ∩ Fk k)
    let u : ℕ → ℝ := fun k ↦ ∫ ω in H k, (Q (X (σ k ω) ω)).real J ∂P
    let v : ℕ → ℝ := fun k ↦ P.real (Eσ k ∩ H k)
    have hab_eq : ∀ k, a k - b k = v k - u k := by
      intro k
      have h := hperk k
      dsimp [a, b, u, v]
      linarith
    have hFk_bounds : ∀ k, 0 ≤ a k ∧ a k ≤ P.real (Fk k) := by
      intro k
      constructor
      · refine setIntegral_nonneg (hFk_meas k) fun ω _ ↦ measureReal_nonneg
      · have hIntF : IntegrableOn (fun ω ↦ (Q (X (τ ω) ω)).real J) (Fk k) P :=
          hIntτ.integrableOn
        have hOne : IntegrableOn (fun _ : Ω ↦ (1 : ℝ)) (Fk k) P :=
          (integrable_const (1 : ℝ)).integrableOn
        calc a k ≤ ∫ ω in Fk k, (1 : ℝ) ∂P :=
              setIntegral_mono_on hIntF hOne (hFk_meas k) (fun ω _ ↦ measureReal_le_one)
          _ = P.real (Fk k) := by
              rw [setIntegral_const]
              simp
    have hH_bounds : ∀ k, 0 ≤ u k ∧ u k ≤ P.real (H k) := by
      intro k
      constructor
      · refine setIntegral_nonneg (hH_meas k) fun ω _ ↦ measureReal_nonneg
      · have hIntσ : IntegrableOn (fun ω ↦ (Q (X (σ k ω) ω)).real J) (H k) P :=
          (integrable_kernel_real_comp (hXσ_meas k) hJ).integrableOn
        have hOne : IntegrableOn (fun _ : Ω ↦ (1 : ℝ)) (H k) P :=
          (integrable_const (1 : ℝ)).integrableOn
        calc u k ≤ ∫ ω in H k, (1 : ℝ) ∂P :=
              setIntegral_mono_on hIntσ hOne (hH_meas k) (fun ω _ ↦ measureReal_le_one)
          _ = P.real (H k) := by
              rw [setIntegral_const]
              simp
    have hdiff_bound : ∀ k, |a k - b k| ≤ P.real (H k) := by
      intro k
      have hu := hH_bounds k
      have hv_nonneg : 0 ≤ v k := measureReal_nonneg
      have hv_le : v k ≤ P.real (H k) := measureReal_mono Set.inter_subset_right
      rw [hab_eq k]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hFunion : F = ⋃ k, Fk k := by
      ext ω
      constructor
      · intro hω
        have hnotA : X (τ ω) ω ∉ A := hFsub ω hω
        have hmem : X (τ ω) ω ∈ ⋃ k, B k := by
          rw [hBunion]
          exact Set.mem_univ _
        obtain ⟨k, hkB⟩ := Set.mem_iUnion.1 hmem
        exact Set.mem_iUnion.2 ⟨k, hω, hkB, hnotA⟩
      · intro hω
        obtain ⟨k, hωk, _⟩ := Set.mem_iUnion.1 hω
        exact hωk
    have hFk_sum : (∑' k, a k) = ∫ ω in F, (Q (X (τ ω) ω)).real J ∂P := by
      have h := integral_iUnion (μ := P)
        (f := fun ω ↦ (Q (X (τ ω) ω)).real J) (s := Fk)
        hFk_meas hFk_disj hIntτ.integrableOn
      rw [← hFunion] at h
      exact h.symm
    have hb_sum : (∑' k, b k) = P.real (EτJ ∩ F) := by
      have hEunion : EτJ ∩ F = ⋃ k, EτJ ∩ Fk k := by
        rw [← Set.inter_iUnion, hFunion]
      have hdisjE : Pairwise (Function.onFun Disjoint fun k ↦ EτJ ∩ Fk k) := by
        intro k l hkl
        exact Disjoint.mono Set.inter_subset_right Set.inter_subset_right (hFk_disj hkl)
      have hmeasE : ∀ k, MeasurableSet (EτJ ∩ Fk k) := fun k ↦
        hEτJ_meas.inter (hFk_meas k)
      have hP_eq : P (EτJ ∩ F) = ∑' k, P (EτJ ∩ Fk k) := by
        rw [hEunion, measure_iUnion hdisjE hmeasE]
      calc
        ∑' k, b k = ∑' k, (P (EτJ ∩ Fk k)).toReal := rfl
        _ = (∑' k, P (EτJ ∩ Fk k)).toReal :=
              (ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top P _)).symm
        _ = (P (EτJ ∩ F)).toReal := by rw [hP_eq]
        _ = P.real (EτJ ∩ F) := rfl
    have hsumm_a : Summable a := by
      have hPFk : Summable fun k ↦ P.real (Fk k) :=
        summable_measure_toReal hFk_meas hFk_disj
      exact Summable.of_nonneg_of_le (fun k ↦ (hFk_bounds k).1)
        (fun k ↦ (hFk_bounds k).2) hPFk
    have hsumm_b : Summable b := by
      have hPFk : Summable fun k ↦ P.real (Fk k) :=
        summable_measure_toReal hFk_meas hFk_disj
      refine Summable.of_nonneg_of_le (fun k ↦ measureReal_nonneg)
        (fun k ↦ ?_) hPFk
      exact measureReal_mono Set.inter_subset_right
    have hH_summ : Summable fun k ↦ P.real (H k) :=
      summable_measure_toReal hH_meas hH_disj
    have hnorm_summ : Summable fun k ↦ ‖a k - b k‖ := by
      refine Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hH_summ
      simpa only [Real.norm_eq_abs] using hdiff_bound k
    have hsum_bound : |∑' k, a k - ∑' k, b k| ≤ ∑' k, P.real (H k) := by
      have hsub : (∑' k, a k) - (∑' k, b k) = ∑' k, (a k - b k) :=
        (hsumm_a.tsum_sub hsumm_b).symm
      rw [hsub]
      calc
        |∑' k, (a k - b k)| = ‖∑' k, (a k - b k)‖ := by rw [Real.norm_eq_abs]
        _ ≤ ∑' k, ‖a k - b k‖ := norm_tsum_le_tsum_norm hnorm_summ
        _ ≤ ∑' k, P.real (H k) :=
              hnorm_summ.tsum_le_tsum (fun k ↦ by
                simpa only [Real.norm_eq_abs] using hdiff_bound k) hH_summ
    have hH_tsum_eq : (∑' k, P.real (H k)) = P.real (⋃ k, H k) := by
      calc
        ∑' k, P.real (H k) = ∑' k, (P (H k)).toReal := rfl
        _ = (∑' k, P (H k)).toReal :=
              (ENNReal.tsum_toReal_eq (fun k ↦ measure_ne_top P _)).symm
        _ = (P (⋃ k, H k)).toReal := by rw [measure_iUnion hH_disj hH_meas]
        _ = P.real (⋃ k, H k) := rfl
    have hH_union_sub : (⋃ k, H k) ⊆ C ∩ E j := by
      intro ω hω
      obtain ⟨k, hωH⟩ := Set.mem_iUnion.1 hω
      have hωG : ω ∈ G k := hωH.2
      have hωD : X (σ k ω) ω ∈ B' k := hωH.1
      have hnotA : X (τ ω) ω ∉ Q.constantPathStates := hωG.2.2
      refine ⟨hnotA, ?_⟩
      intro q hqD hcap
      have hdist : dist (X (τ ω) ω) (X (σ k ω) ω) < r := by
        have hτB : X (τ ω) ω ∈ B k := hωG.2.1
        have hσB : X (σ k ω) ω ∈ B k := hωD.1
        exact hBdiam k _ hτB _ hσB
      have hle := dist_le_of_dist_delayedTime_lt hrc hτn hr hωG hdist
        (le_add_right (le_refl (τ ω))) hcap
      simpa only [add_comm] using hle
    have hle_union : P.real (⋃ k, H k) ≤ P.real (C ∩ E j) :=
      measureReal_mono hH_union_sub
    have herr_eq : |err| = |∑' k, a k - ∑' k, b k| := by
      dsimp [err]
      rw [hb_sum, hFk_sum]
      exact abs_sub_comm _ _
    rw [herr_eq]
    exact hsum_bound.trans (hH_tsum_eq.le.trans hle_union)
  let Fconst : Set Ω := {ω | ∀ t, X (τ ω + t) ω = X (τ ω) ω}
  have hAbs := ae_apply_constantPaths_eq_indicator hX hcadlag hhom hτ
  have hae_notI : ∀ᵐ ω ∂P, ω ∈ C → ω ∉ Fconst := by
    filter_upwards [hAbs] with ω hAbsω hCmem hFmem
    have hshI : CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈
        CadlagPath.constantPaths S :=
      shift_mem_constantPaths_iff.2 hFmem
    have h2 := hAbsω.2
    rw [Set.indicator_of_mem hshI, Set.indicator_of_notMem hCmem] at h2
    exact one_ne_zero h2
  have hzero : P (C ∩ Fconst) = 0 := by
    refine (measure_eq_zero_iff_ae_notMem).2 ?_
    filter_upwards [hae_notI] with ω hω
    rintro ⟨hωC, hωF⟩
    exact hω hωC hωF
  have hlimP : Tendsto (fun j : ℕ ↦ P (C ∩ E j)) atTop (𝓝 0) := by
    have h := tendsto_measure_inter_oscillation (P := P) hXmeas hrc hτmeas n₀
      hCmeas hDcount hDdense
    rw [hzero] at h
    simpa only [E, Fconst] using h
  have hlimReal : Tendsto (fun j : ℕ ↦ P.real (C ∩ E j)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) ≠ ∞ := by simp
    have h := (ENNReal.tendsto_toReal h0).comp hlimP
    simpa only [Function.comp_def, ENNReal.toReal_zero, Measure.real] using h
  have habs_le : |err| ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hlimReal (Eventually.of_forall hbound_all)
  have herr_zero : err = 0 :=
    abs_eq_zero.mp (le_antisymm habs_le (abs_nonneg err))
  dsimp [err] at herr_zero
  linarith

/-- Let `X` be strongly homogeneous at every bounded optional time, and let the optional time `τ` be
bounded by a constant. For a measurable set `J` of càdlàg paths and `F ∈ 𝓕_τ`, the probability of
`{θ_τ X ∈ J} ∩ F` is the integral of `Q(X_τ, J)` over `F`. -/
theorem measure_shift_inter_eq_lintegral
    (hX : Adapted 𝓕 X) (hcadlag : ∀ ω, IsCadlag fun t ↦ X t ω)
    (hhom : ∀ σ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω ↦ (σ ω : WithTop ℝ≥0)) →
      IsAEBoundedTime P (fun ω ↦ (σ ω : WithTop ℝ≥0)) →
      IsStronglyHomogeneousAt X (Q.map Subtype.val) σ P)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0))
    {n₀ : ℝ≥0} (hτn₀ : ∀ ω, τ ω ≤ n₀)
    {F : Set Ω} (hF : MeasurableSet[hτ.ambientSpace] F)
    {J : Set (CadlagPath S)} (hJ : MeasurableSet J) :
    P ({ω | CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈ J} ∩ F) =
      ∫⁻ ω in F, Q (X (τ ω) ω) J ∂P := by
  have hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω := fun ω ↦ (hcadlag ω).isRightContinuous
  have hXmeas : ∀ t, Measurable (X t) := fun t ↦ (hX t).mono (𝓕.le t) le_rfl
  have hτmeas : Measurable τ := measurable_of_isStoppingTime_nnreal hτ
  have hAmeas : MeasurableSet Q.constantPathStates := measurableSet_constantPathStates
  have hXτ_amb : Measurable[hτ.ambientSpace] fun ω ↦ X (τ ω) ω :=
    measurable_eval_ambientSpace hX hrc hτ
  have hXτ_meas : Measurable fun ω ↦ X (τ ω) ω :=
    hXτ_amb.mono (fun s hs ↦ hs.1) le_rfl
  let EτJ : Set Ω :=
    {ω | CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈ J}
  have hEτJ_meas : MeasurableSet EτJ :=
    measurable_shift_of_isCadlag hcadlag hXmeas hτmeas hJ
  let F₁ : Set Ω := F ∩ {ω | X (τ ω) ω ∈ Q.constantPathStates}
  let F₂ : Set Ω := F ∩ {ω | X (τ ω) ω ∉ Q.constantPathStates}
  have hF₁_amb : MeasurableSet[hτ.ambientSpace] F₁ :=
    hF.inter (hAmeas.preimage hXτ_amb)
  have hF₂_amb : MeasurableSet[hτ.ambientSpace] F₂ :=
    hF.inter (hAmeas.compl.preimage hXτ_amb)
  have hF₂_meas : MeasurableSet F₂ := hF₂_amb.1
  have hFsplit : F = F₁ ∪ F₂ := by
    ext ω
    simp only [F₁, F₂, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  have hdisj : Disjoint F₁ F₂ := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact h2.2 h1.2
  have hpart1 := setIntegral_real_eq_measure_inter_of_subset_constantPathStates
    hX hcadlag hhom hτ hτn₀ hF₁_amb (fun ω hω ↦ hω.2) hJ
  have hpart2 := setIntegral_real_eq_measure_inter_of_subset_compl_constantPathStates
    hX hcadlag hhom hτ hτn₀ hF₂_amb (fun ω hω ↦ hω.2) hJ
  have hInt : Integrable (fun ω ↦ (Q (X (τ ω) ω)).real J) P :=
    integrable_kernel_real_comp hXτ_meas hJ
  have hUnionInt : (∫ ω in F, (Q (X (τ ω) ω)).real J ∂P) =
      (∫ ω in F₁, (Q (X (τ ω) ω)).real J ∂P) +
        (∫ ω in F₂, (Q (X (τ ω) ω)).real J ∂P) := by
    rw [hFsplit]
    exact setIntegral_union hdisj hF₂_meas hInt.integrableOn hInt.integrableOn
  have hEsplit : EτJ ∩ F = (EτJ ∩ F₁) ∪ (EτJ ∩ F₂) := by
    rw [hFsplit, Set.inter_union_distrib_left]
  have hdisjE : Disjoint (EτJ ∩ F₁) (EτJ ∩ F₂) := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact Set.disjoint_left.1 hdisj h1.2 h2.2
  have hUnionMeas : P.real (EτJ ∩ F) = P.real (EτJ ∩ F₁) + P.real (EτJ ∩ F₂) := by
    rw [hEsplit]
    exact measureReal_union hdisjE (hEτJ_meas.inter hF₂_meas)
  have hReal : P.real (EτJ ∩ F) = ∫ ω in F, (Q (X (τ ω) ω)).real J ∂P := by
    dsimp only [EτJ] at hpart1 hpart2 hUnionMeas hUnionInt ⊢
    linarith
  exact (setLIntegral_kernel_eq_of_setIntegral_real_eq hXτ_meas hJ hReal.symm).symm

/-- Step for `hasStrongMarkovAt_of_forall_isStronglyHomogeneousAt`: at an optional time `τ` bounded
by a constant, the conditional probability of `{θ_τ X ∈ J}` given `𝓕_τ` is `Q(X_τ, J)` a.s., for a
measurable set `J` of càdlàg paths. -/
private theorem condProb_shift_ae_eq_of_le
    (hX : Adapted 𝓕 X) (hcadlag : ∀ ω, IsCadlag fun t ↦ X t ω)
    (hhom : ∀ σ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω ↦ (σ ω : WithTop ℝ≥0)) →
      IsAEBoundedTime P (fun ω ↦ (σ ω : WithTop ℝ≥0)) →
      IsStronglyHomogeneousAt X (Q.map Subtype.val) σ P)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0))
    {n₀ : ℝ≥0} (hτn₀ : ∀ ω, τ ω ≤ n₀)
    {J : Set (CadlagPath S)} (hJ : MeasurableSet J) :
    P⟦{ω | CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈ J} | hτ.ambientSpace⟧ =ᵐ[P]
      fun ω ↦ (Q (X (τ ω) ω)).real J := by
  have hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω := fun ω ↦ (hcadlag ω).isRightContinuous
  have hXmeas : ∀ t, Measurable (X t) := fun t ↦ (hX t).mono (𝓕.le t) le_rfl
  have hτmeas : Measurable τ := measurable_of_isStoppingTime_nnreal hτ
  have hXτ_amb : Measurable[hτ.ambientSpace] fun ω ↦ X (τ ω) ω :=
    measurable_eval_ambientSpace hX hrc hτ
  have hXτ_meas : Measurable fun ω ↦ X (τ ω) ω :=
    hXτ_amb.mono (fun s hs ↦ hs.1) le_rfl
  have hη : Measurable fun ω ↦ CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ :=
    measurable_shift_of_isCadlag hcadlag hXmeas hτmeas
  have h𝓖 : hτ.ambientSpace ≤ m := fun A hA ↦ hA.1
  have hmap : ∀ F, MeasurableSet[hτ.ambientSpace] F →
      (P.restrict F).map (fun ω ↦
        CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩) =
      Q ∘ₘ (P.restrict F).map (fun ω ↦ X (τ ω) ω) := by
    intro F hF
    refine Measure.ext fun J hJ ↦ ?_
    have hmapη : ((P.restrict F).map fun ω ↦
        CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩) J =
        P ({ω | CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩ ∈ J} ∩ F) := by
      rw [Measure.map_apply hη hJ, Measure.restrict_apply (hη hJ)]
      rfl
    have hbind : (Q ∘ₘ (P.restrict F).map fun ω ↦ X (τ ω) ω) J =
        ∫⁻ ω in F, Q (X (τ ω) ω) J ∂P := by
      rw [Measure.bind_apply hJ Q.aemeasurable,
        lintegral_map (Kernel.measurable_coe Q hJ) hXτ_meas]
    rw [hmapη, hbind]
    exact measure_shift_inter_eq_lintegral hX hcadlag hhom hτ hτn₀ hF hJ
  exact (Kallenberg.Internal.Markov.condProb_ae_eq_iff_map_restrict (P := P) (h𝓖 := h𝓖)
    (ξ := fun ω ↦ X (τ ω) ω) (η := fun ω ↦
      CadlagPath.shift (τ ω) ⟨fun t ↦ X t ω, hcadlag ω⟩)
    (hξ := hXτ_amb) (hη := hη) (κ := Q)).2 hmap hJ

/-- [kallenberg2021], Theorem 11.14, the implication from (i) to (ii) for optional times which may
be infinite: if `X` is strongly homogeneous at every bounded optional time, then
`P(θ_τ X ∈ B | 𝓕_τ) = P_{X_τ}(B)` a.s. on `{τ < ∞}`, for every optional time `τ`. The book states it
for `τ < ∞`. -/
theorem hasStrongMarkovAt_of_forall_isStronglyHomogeneousAt
    (hX : Adapted 𝓕 X) (hcadlag : ∀ ω, IsCadlag fun t ↦ X t ω)
    (hhom : ∀ σ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω ↦ (σ ω : WithTop ℝ≥0)) →
      IsAEBoundedTime P (fun ω ↦ (σ ω : WithTop ℝ≥0)) →
      IsStronglyHomogeneousAt X (Q.map Subtype.val) σ P)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime 𝓕 τ) :
    HasStrongMarkovAt X (Q.map Subtype.val) τ hτ.ambientSpace P := by
  classical
  have hXmeas : ∀ t, Measurable (X t) := fun t ↦ (hX t).mono (𝓕.le t) le_rfl
  have hτ_amb_meas : Measurable[hτ.ambientSpace] τ := Kallenberg.Internal.Martingale.measurable_ambientSpace hτ
  intro σ A hA hσ
  let C : Set Ω := {ω | shiftPath (σ ω) (fun t ↦ X t ω) ∈ A ∧ τ ω ≠ ⊤}
  let ν : ℕ → Ω → WithTop ℝ≥0 := fun n ω ↦ min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0)
  let τn : ℕ → Ω → ℝ≥0 := fun n ω ↦ (ν n ω).untopD 0
  have hν_stop : ∀ n, IsStoppingTime 𝓕 (ν n) := fun n ↦ hτ.min_const (n : ℝ≥0)
  have hτn_coe : ∀ n, (fun ω ↦ (τn n ω : WithTop ℝ≥0)) = ν n := by
    intro n
    funext ω
    have h : ν n ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right _ _)
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 h
    change (((ν n ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) = ν n ω
    rw [← hr, WithTop.untopD_coe]
  have hτn_stop : ∀ n, IsStoppingTime 𝓕 fun ω ↦ (τn n ω : WithTop ℝ≥0) := by
    intro n
    rw [hτn_coe n]
    exact hν_stop n
  have hτn_meas : ∀ n, Measurable (τn n) := fun n ↦
    measurable_of_isStoppingTime_nnreal (hτn_stop n)
  have hτn_le : ∀ n ω, τn n ω ≤ (n : ℝ≥0) := by
    intro n ω
    have hle : ν n ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0) := min_le_right _ _
    have hcoe : (τn n ω : WithTop ℝ≥0) = ν n ω := congrFun (hτn_coe n) ω
    rw [← hcoe] at hle
    exact WithTop.coe_le_coe.1 hle
  have hτn_le_τ : ∀ n ω, (τn n ω : WithTop ℝ≥0) ≤ τ ω := by
    intro n ω
    have hcoe : (τn n ω : WithTop ℝ≥0) = ν n ω := congrFun (hτn_coe n) ω
    rw [hcoe]
    exact min_le_left _ _
  let E : ℕ → Set Ω := fun n ↦ {ω | τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}
  have hE_le_τn : ∀ n, E n = {ω | τ ω ≤ (τn n ω : WithTop ℝ≥0)} := by
    intro n
    ext ω
    simp only [E, Set.mem_ofPred_eq]
    constructor
    · intro h
      have hmin : min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) = τ ω := min_eq_left h
      have hcoe : (τn n ω : WithTop ℝ≥0) = min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) :=
        congrFun (hτn_coe n) ω
      rw [hcoe, hmin]
    · intro h
      exact h.trans (WithTop.coe_le_coe.2 (hτn_le n ω))
  have hE_amb : ∀ n, MeasurableSet[hτ.ambientSpace] (E n) := by
    intro n
    exact (measurableSet_Iic (a := ((n : ℝ≥0) : WithTop ℝ≥0))).preimage hτ_amb_meas
  have hE_amb_n : ∀ n, MeasurableSet[(hτn_stop n).ambientSpace] (E n) := by
    intro n
    have h := (Kallenberg.Internal.Martingale.measurableSet_ambientSpace_inter_le hτ (hτn_stop n)).2.1
    rwa [← hE_le_τn n] at h
  have htrace : ∀ n, ∀ B, MeasurableSet[hτ.ambientSpace] (E n ∩ B) ↔
      MeasurableSet[(hτn_stop n).ambientSpace] (E n ∩ B) := by
    intro n B
    constructor
    · intro hB
      have h := (Kallenberg.Internal.Martingale.measurableSet_ambientSpace_inter_le hτ (hτn_stop n)).2.2
        (E n ∩ B) hB
      have hEq : (E n ∩ B) ∩ {ω | τ ω ≤ (τn n ω : WithTop ℝ≥0)} = E n ∩ B := by
        rw [hE_le_τn n]
        ext ω
        simp only [Set.mem_inter_iff]
        tauto
      rwa [hEq] at h
    · intro hB
      exact Kallenberg.Internal.Martingale.ambientSpace_mono (hτn_stop n) hτ (hτn_le_τ n) (E n ∩ B) hB
  have hτ_ne_top_on_E : ∀ n, ∀ ω ∈ E n, τ ω ≠ ⊤ := by
    intro n ω hω
    exact ne_top_of_le_ne_top (WithTop.coe_ne_top) hω
  have hτn_eq_on_E : ∀ n, ∀ ω ∈ E n, τ ω = (τn n ω : WithTop ℝ≥0) := by
    intro n ω hω
    have hmin : min (τ ω) ((n : ℝ≥0) : WithTop ℝ≥0) = τ ω := min_eq_left hω
    have hcoe : (τn n ω : WithTop ℝ≥0) = ν n ω := congrFun (hτn_coe n) ω
    dsimp only [ν] at hcoe
    rw [hcoe, hmin]
  let η : ℕ → Ω → CadlagPath S := fun n ω ↦
    CadlagPath.shift (τn n ω) ⟨fun t ↦ X t ω, hcadlag ω⟩
  let Cn : ℕ → Set Ω := fun n ↦ {ω | η n ω ∈ Subtype.val ⁻¹' A}
  have hη_meas : ∀ n, Measurable (η n) := fun n ↦
    measurable_shift_of_isCadlag hcadlag hXmeas (hτn_meas n)
  have hCn_meas : ∀ n, MeasurableSet (Cn n) := fun n ↦
    (measurable_subtype_coe hA).preimage (hη_meas n)
  have hσ_eq : ∀ n, ∀ ω ∈ E n, σ ω = τn n ω := fun n ω hω ↦
    WithTop.coe_injective ((hσ ω (hτ_ne_top_on_E n ω hω)).symm.trans (hτn_eq_on_E n ω hω))
  have hC_iff : ∀ n, ∀ ω ∈ E n, (ω ∈ C ↔ ω ∈ Cn n) := by
    intro n ω hω
    change (shiftPath (σ ω) (fun t ↦ X t ω) ∈ A ∧ τ ω ≠ ⊤) ↔ shiftPath (τn n ω) (fun t ↦ X t ω) ∈ A
    rw [hσ_eq n ω hω]
    exact and_iff_left (hτ_ne_top_on_E n ω hω)
  have hE_exists : ∀ ω, τ ω ≠ ⊤ → ∃ n, ω ∈ E n := by
    intro ω hω
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hω
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine ⟨n, ?_⟩
    change τ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)
    rw [← hr]
    exact WithTop.coe_le_coe.2 hn
  have hC_eq_union : C = ⋃ n, E n ∩ Cn n := by
    ext ω
    constructor
    · intro hω
      obtain ⟨n, hn⟩ := hE_exists ω hω.2
      exact Set.mem_iUnion.2 ⟨n, hn, (hC_iff n ω hn).1 hω⟩
    · intro hω
      obtain ⟨n, hn, hCn⟩ := Set.mem_iUnion.1 hω
      exact (hC_iff n ω hn).2 hCn
  have hCmeas : MeasurableSet C := by
    rw [hC_eq_union]
    exact MeasurableSet.iUnion fun n ↦ (hE_amb n).1.inter (hCn_meas n)
  have hfinal : ∀ n, ∀ᵐ ω ∂P, ω ∈ E n →
      (P⟦C | hτ.ambientSpace⟧) ω = (Q.map Subtype.val (X (σ ω) ω)).real A := by
    intro n
    have hfin_n : P⟦Cn n | (hτn_stop n).ambientSpace⟧ =ᵐ[P]
        fun ω ↦ (Q (X (τn n ω) ω)).real (Subtype.val ⁻¹' A) := by
      have h := condProb_shift_ae_eq_of_le (P := P) (Q := Q)
        hX hcadlag hhom (hτn_stop n) (hτn_le n) (measurable_subtype_coe hA)
      simpa only [Cn, η] using h
    have hvars_n : C.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P.restrict (E n)]
        (Cn n).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [ae_restrict_mem (hE_amb n).1] with ω hωE
      exact Set.indicator_const_eq_indicator_const (hC_iff n ω hωE)
    have hcond_n := Kallenberg.Internal.Conditioning.condExp_ae_eq_restrict_of_eq_on (P := P)
      (𝓕 := hτ.ambientSpace) (𝓖 := (hτn_stop n).ambientSpace)
      (fun B hB ↦ hB.1)
      (fun B hB ↦ (Kallenberg.Internal.Martingale.ambientSpace_mono (hτn_stop n) hτ (hτn_le_τ n) B hB).1)
      (Kallenberg.Internal.Conditioning.integrable_indicator_one hCmeas)
      (Kallenberg.Internal.Conditioning.integrable_indicator_one (hCn_meas n))
      (hE_amb n) (hE_amb_n n) (htrace n) hvars_n
    have hfin_n_restrict : P⟦Cn n | (hτn_stop n).ambientSpace⟧ =ᵐ[P.restrict (E n)]
        fun ω ↦ (Q (X (τn n ω) ω)).real (Subtype.val ⁻¹' A) :=
      hfin_n.restrict
    have hcondRestr : P⟦C | hτ.ambientSpace⟧ =ᵐ[P.restrict (E n)]
        fun ω ↦ (Q (X (τn n ω) ω)).real (Subtype.val ⁻¹' A) :=
      hcond_n.trans hfin_n_restrict
    have hRHS_ae_n : (fun ω ↦ (Q (X (τn n ω) ω)).real (Subtype.val ⁻¹' A)) =ᵐ[P.restrict (E n)]
        fun ω ↦ (Q.map Subtype.val (X (σ ω) ω)).real A := by
      filter_upwards [ae_restrict_mem (hE_amb n).1] with ω hωE
      rw [map_val_real_apply Q (X (σ ω) ω) hA, hσ_eq n ω hωE]
    exact ae_imp_of_ae_restrict (hcondRestr.trans hRHS_ae_n)
  have hall : ∀ᵐ ω ∂P, ∀ n, ω ∈ E n →
      (P⟦C | hτ.ambientSpace⟧) ω = (Q.map Subtype.val (X (σ ω) ω)).real A :=
    ae_all_iff.2 hfinal
  filter_upwards [hall] with ω hω hτne
  obtain ⟨n, hn⟩ := hE_exists ω hτne
  exact hω n hn

end HomogeneityToMarkov

end Kallenberg.Internal.MarkovProcesses
