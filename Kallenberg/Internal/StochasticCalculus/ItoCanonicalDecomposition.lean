/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.Internal.StochasticCalculus.Zero
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Internal.StochasticCalculus.DerivativeExitChecks
public import Kallenberg.Internal.StochasticCalculus.BasicCovariationChecks
public import Kallenberg.Internal.StochasticCalculus.QuadraticVariationLinearity
public import Kallenberg.Internal.StochasticCalculus.CovariationVersionChecks
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralDefinition
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleIntegralChecks
public import Kallenberg.Internal.StochasticCalculus.SemimartingaleCovariation
public import Kallenberg.Internal.StochasticCalculus.CovariationIntegrability
public import Kallenberg.Internal.StochasticCalculus.StieltjesMeasureChecks
public import Kallenberg.Internal.StochasticCalculus.ItoFormulaChecks
public import Kallenberg.Internal.StochasticCalculus.StratonovichIntegral

/-! # Auxiliary results: canonical decomposition of f(X)

Lemmas for the proofs of the statements of `Kallenberg.StochasticCalculus.Ito`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.StochasticCalculus

/-! ### Auxiliary lemmas -/

section Helpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- Every progressive process with almost surely continuous paths and an integrator of locally
finite variation with almost surely continuous paths belongs to `L(A)`. -/
private lemma isVariationIntegrand_of_continuous {A V : ℝ≥0 → Ω → ℝ}
    (hAcont : ∀ᵐ ω ∂P, Continuous fun t ↦ A t ω)
    (hAvar : HasLocallyFiniteVariation P A)
    (hVprog : IsStronglyProgressive 𝓕 V)
    (hVcont : ∀ᵐ ω ∂P, Continuous fun t ↦ V t ω) :
    IsVariationIntegrand 𝓕 P A V := by
  refine ⟨hVprog, ?_⟩
  filter_upwards [hAcont, hAvar, hVcont] with ω hAc hAv hVc
  intro t
  obtain ⟨C, hC⟩ := exists_abs_le_of_continuous hVc t
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right C 0
  let K : ℝ≥0∞ := ENNReal.ofReal C'
  have hK : K < ∞ := ENNReal.ofReal_lt_top
  have hrc : IsRightContinuous fun s ↦ A s ω := hAc.isRightContinuous
  have hmeasure : pathVariationMeasure (fun s ↦ A s ω) (Set.Ioc 0 t) < ∞ := by
    rw [(pathIntegral_spec hAv hrc).1 0 t]
    have hv := hAv 0 t (Set.mem_univ 0) (Set.mem_univ t)
    simp only [Set.univ_inter] at hv
    exact lt_top_iff_ne_top.mpr hv
  have hbound : ∀ s ∈ Set.Ioc 0 t, ‖V s ω‖ₑ ≤ K := by
    intro s hs
    have hsle : s ≤ t := hs.2
    have hVs : |V s ω| ≤ C' := (hC s hsle).trans (le_max_left C 0)
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hVs
  calc ∫⁻ s in Set.Ioc 0 t, ‖V s ω‖ₑ ∂pathVariationMeasure (fun s ↦ A s ω)
      ≤ ∫⁻ s in Set.Ioc 0 t, K ∂pathVariationMeasure (fun s ↦ A s ω) :=
        setLIntegral_mono measurable_const hbound
    _ = K * pathVariationMeasure (fun s ↦ A s ω) (Set.Ioc 0 t) := setLIntegral_const _ _
    _ < ∞ := ENNReal.mul_lt_top hK hmeasure

/-- A version of a stochastic integral with respect to a continuous local martingale, seen as a
semimartingale integral, is a continuous local martingale and starts at `0` almost surely. -/
private lemma isContinuousLocalMartingale_of_isSemimartingaleIntegral
    (h𝓕 : 𝓕.IsCompleteFor P) {M V J : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M)
    (hJ : IsSemimartingaleIntegral 𝓕 P M V J) :
    IsContinuousLocalMartingale 𝓕 P J ∧ ∀ᵐ ω ∂P, J 0 ω = 0 := by
  obtain ⟨M', A', V', I', hdec', hI', hVA', hVV', hJind⟩ := hJ
  let hMdec : IsContinuousSemimartingaleDecomposition 𝓕 P M M (fun _ _ ↦ (0 : ℝ)) :=
    { adapted := hM.toIsLocalMartingale.stronglyAdapted.adapted
      isContinuousLocalMartingale := hM
      adapted_variation := adapted_const 𝓕 (0 : ℝ)
      continuous_variation := .of_forall fun _ ↦ continuous_const
      zero_variation := .of_forall fun _ ↦ rfl
      hasLocallyFiniteVariation :=
        (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω ↦ (0 : ℝ)) measurable_const).2.1.hasLocallyFiniteVariation
      indistinguishable := .of_forall fun _ _ ↦ by simp }
  obtain ⟨hMM', h0A'⟩ := isContinuousSemimartingaleDecomposition_unique h𝓕 hMdec hdec'
  have hFVzero : Indistinguishable P (fun t ω ↦ finiteVariationIntegral V' A' t ω) (fun _ _ ↦ (0 : ℝ)) := by
    have h1 := (pathMeasure_congr_of_indistinguishable h0A').2.2 V'
    filter_upwards [h1] with ω hω t
    rw [← hω t]
    exact finiteVariationIntegral_zero_right V' t ω
  have hJI : Indistinguishable P J I' := by
    filter_upwards [hJind, hFVzero] with ω h1 h2 t
    rw [h1 t, h2 t]
    simp
  refine ⟨IsContinuousLocalMartingale.congr h𝓕 hI'.isContinuousLocalMartingale hJI.symm, ?_⟩
  filter_upwards [hI'.zero, hJI] with ω hz h
  rw [h 0, hz]

omit [𝓕.IsRightContinuous] in
/-- The sum of processes that are adapted is adapted. -/
private lemma adapted_finset_sum {ι : Type*} (S : Finset ι) {F : ι → ℝ≥0 → Ω → ℝ}
    (hF : ∀ i ∈ S, Adapted 𝓕 (F i)) :
    Adapted 𝓕 (fun t ω ↦ ∑ i ∈ S, F i t ω) := by
  intro t
  exact Finset.measurable_sum S fun i hi => hF i hi t

omit [IsProbabilityMeasure P] in
/-- The sum of almost surely continuous processes is almost surely continuous. -/
private lemma continuous_finset_sum_ae {ι : Type*} (S : Finset ι) {F : ι → ℝ≥0 → Ω → ℝ}
    (hF : ∀ i ∈ S, ∀ᵐ ω ∂P, Continuous fun t ↦ F i t ω) :
    ∀ᵐ ω ∂P, Continuous fun t ↦ ∑ i ∈ S, F i t ω := by
  filter_upwards [(eventually_all_finset S).2 hF] with ω hω
  exact continuous_finsetSum S fun i hi => hω i hi

omit [IsProbabilityMeasure P] in
/-- The sum of processes vanishing at time `0` almost surely vanishes at time `0` almost surely. -/
private lemma zero_finset_sum_ae {ι : Type*} (S : Finset ι) {F : ι → ℝ≥0 → Ω → ℝ}
    (hF : ∀ i ∈ S, ∀ᵐ ω ∂P, F i 0 ω = 0) :
    ∀ᵐ ω ∂P, (fun t ω ↦ ∑ i ∈ S, F i t ω) 0 ω = 0 := by
  filter_upwards [(eventually_all_finset S).2 hF] with ω hω
  exact Finset.sum_eq_zero fun i hi => hω i hi

omit [IsProbabilityMeasure P] in
/-- The sum of processes of locally finite variation has locally finite variation. -/
private lemma hasLocallyFiniteVariation_finset_sum {ι : Type*} (S : Finset ι)
    {F : ι → ℝ≥0 → Ω → ℝ} (hF : ∀ i ∈ S, HasLocallyFiniteVariation P (F i)) :
    HasLocallyFiniteVariation P (fun t ω ↦ ∑ i ∈ S, F i t ω) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have h : (fun t ω ↦ ∑ i ∈ (∅ : Finset ι), F i t ω) = fun _ _ ↦ (0 : ℝ) := by
        funext t ω
        simp
      rw [h]
      exact hasLocallyFiniteVariation_zero
  | @insert a s ha ih =>
      have hsum := ih fun i hi => hF i (Finset.mem_insert_of_mem hi)
      have ha' := hF a (Finset.mem_insert_self a s)
      have hcomb := hasLocallyFiniteVariation_add ha' hsum
      simpa [Finset.sum_insert ha] using hcomb

/-- The sum of continuous local martingales is a continuous local martingale. -/
private lemma isContinuousLocalMartingale_finset_sum (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*} (S : Finset ι)
    {J : ι → ℝ≥0 → Ω → ℝ} (hJ : ∀ i ∈ S, IsContinuousLocalMartingale 𝓕 P (J i)) :
    IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ ∑ i ∈ S, J i t ω) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have h : (fun t ω ↦ ∑ i ∈ (∅ : Finset ι), J i t ω) = fun _ _ ↦ (0 : ℝ) := by
        funext t ω
        simp
      rw [h]
      exact (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω ↦ (0 : ℝ)) measurable_const).1
  | @insert a s ha ih =>
      have hsum := ih fun i hi => hJ i (Finset.mem_insert_of_mem hi)
      have ha' := hJ a (Finset.mem_insert_self a s)
      have hcomb := IsContinuousLocalMartingale.add h𝓕 ha' hsum
      simpa [Finset.sum_insert ha] using hcomb

omit [IsProbabilityMeasure P] [𝓕.IsRightContinuous] in
/-- A continuous local martingale has canonical decomposition `M + 0`. -/
private lemma isContinuousSemimartingaleDecomposition_martingale
    {M : ℝ≥0 → Ω → ℝ} (hM : IsContinuousLocalMartingale 𝓕 P M) :
    IsContinuousSemimartingaleDecomposition 𝓕 P M M (fun _ _ ↦ (0 : ℝ)) :=
  { adapted := hM.toIsLocalMartingale.stronglyAdapted.adapted
    isContinuousLocalMartingale := hM
    adapted_variation := adapted_const 𝓕 (0 : ℝ)
    continuous_variation := .of_forall fun _ ↦ continuous_const
    zero_variation := .of_forall fun _ ↦ rfl
    hasLocallyFiniteVariation := hasLocallyFiniteVariation_zero
    indistinguishable := .of_forall fun _ _ ↦ by simp }

/-- For continuous semi-martingales, a finite sum of covariations with a fixed first process is
the covariation with the sum of the second processes. -/
private lemma isSemimartingaleCovariation_finset_sum_right (h𝓕 : 𝓕.IsCompleteFor P) {ι : Type*}
    (S : Finset ι) {X : ℝ≥0 → Ω → ℝ} {Y : ι → ℝ≥0 → Ω → ℝ} {C : ι → ℝ≥0 → Ω → ℝ}
    (hX : IsContinuousSemimartingale 𝓕 P X)
    (hC : ∀ i ∈ S, IsSemimartingaleCovariation 𝓕 P X (Y i) (C i)) :
    IsSemimartingaleCovariation 𝓕 P X (fun t ω ↦ ∑ i ∈ S, Y i t ω)
      (fun t ω ↦ ∑ i ∈ S, C i t ω) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have hzero_dec : IsContinuousSemimartingaleDecomposition 𝓕 P
          (fun (_ : ℝ≥0) (_ : Ω) ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) (fun _ _ ↦ (0 : ℝ)) :=
        isContinuousSemimartingaleDecomposition_martingale
          (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω ↦ (0 : ℝ)) measurable_const).1
      have hcov := isSemimartingaleCovariation_of_finiteVariation h𝓕 hX hzero_dec (.of_forall fun _ _ ↦ rfl)
      have h0 : (fun t ω ↦ ∑ i ∈ (∅ : Finset ι), Y i t ω) = fun _ _ ↦ (0 : ℝ) := by
        funext t ω
        simp
      have h0C : (fun t ω ↦ ∑ i ∈ (∅ : Finset ι), C i t ω) = fun _ _ ↦ (0 : ℝ) := by
        funext t ω
        simp
      rw [h0, h0C]
      exact hcov
  | @insert a s ha ih =>
      have hCa := hC a (Finset.mem_insert_self a s)
      have hCs := ih fun i hi => hC i (Finset.mem_insert_of_mem hi)
      have hCa' := isSemimartingaleCovariation_comm.mp hCa
      have hCs' := isSemimartingaleCovariation_comm.mp hCs
      have hlin := isSemimartingaleCovariation_linear h𝓕 hCa' hCs' 1 1
      have hback := isSemimartingaleCovariation_comm.mp hlin
      simpa [Finset.sum_insert ha] using hback

end Helpers

/-! ### Canonical decomposition of `f (X)` -/

section Composition

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]

/-- [kallenberg2021], before and after Theorem 18.18: `f (X)` is again a continuous semi-martingale,
with canonical decomposition obtained by substituting `M^i + A^i` for `X^i` in formula (9): the
martingale part is `f (X_0) + ∑_i ∂_i f (X) · M^i`, and the part of locally finite variation is
`∑_i ∂_i f (X) · A^i + (1/2) ∑_{i, j} ∂²_{ij} f (X) · [M^i, M^j]`. -/
theorem isContinuousSemimartingaleDecomposition_comp (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    {M A : Fin d → ℝ≥0 → Ω → ℝ}
    (hX : ∀ i, IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ X t ω i) (M i) (A i)) {f : (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) {J : Fin d → ℝ≥0 → Ω → ℝ} {C : Fin d → Fin d → ℝ≥0 → Ω → ℝ}
    (hJ : ∀ i, IsSemimartingaleIntegral 𝓕 P (M i) (fun t ω ↦ partialDeriv i f (X t ω)) (J i))
    (hC : ∀ i j, IsCovariation 𝓕 P (M i) (M j) (C i j)) :
    IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ f (X t ω)) (fun t ω ↦ f (X 0 ω) + ∑ i, J i t ω) fun t ω ↦
      ∑ i, finiteVariationIntegral (fun s ω ↦ partialDeriv i f (X s ω)) (A i) t ω +
        1 / 2 * ∑ i, ∑ j,
          finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω := by
  classical
  let H : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω ↦ partialDeriv i f (X t ω)
  let H2 : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i j t ω ↦ partialDeriv i (partialDeriv j f) (X t ω)
  let B : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω ↦ finiteVariationIntegral (H i) (A i) t ω
  let D : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i j t ω ↦ finiteVariationIntegral (H2 i j) (C i j) t ω
  let Mnew : ℝ≥0 → Ω → ℝ := fun t ω ↦ f (X 0 ω) + ∑ i, J i t ω
  let Anew : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ i, B i t ω + 1 / 2 * ∑ i, ∑ j, D i j t ω
  change IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ f (X t ω)) Mnew Anew

  have hpart_cont : ∀ i : Fin d, Continuous (partialDeriv i f) := by
    intro i
    have h1 : ContDiff ℝ 1 (partialDeriv i f) := contDiff_partialDeriv i hf (by norm_num)
    exact h1.continuous
  have hpart2_cont : ∀ i j : Fin d, Continuous (partialDeriv i (partialDeriv j f)) := by
    intro i j
    have h1 : ContDiff ℝ 1 (partialDeriv j f) := contDiff_partialDeriv j hf (by norm_num)
    have h2 : ContDiff ℝ 0 (partialDeriv i (partialDeriv j f)) := contDiff_partialDeriv i h1 (by norm_num)
    exact h2.continuous

  have hXmeas_filt : ∀ t : ℝ≥0, Measurable[𝓕 t] (X t) := by
    intro t
    let _ : MeasurableSpace Ω := 𝓕 t
    rw [measurable_pi_iff]
    intro i
    exact (hX i).adapted t
  have hX_adapted : Adapted 𝓕 X := fun t => hXmeas_filt t
  have hX_strong : StronglyAdapted 𝓕 X := hX_adapted.stronglyAdapted
  have hX_cont_coord : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω i := by
    intro i
    filter_upwards [(hX i).isContinuousLocalMartingale.continuous, (hX i).continuous_variation,
      (hX i).indistinguishable] with ω hM hA hMA
    have hfun : (fun t ↦ X t ω i) = fun t ↦ M i t ω + A i t ω := funext hMA
    rw [hfun]
    exact hM.add hA
  have hX_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
    filter_upwards [eventually_all.mpr hX_cont_coord] with ω h
    exact continuous_pi_iff.mpr h

  obtain ⟨Xc, hXc_strong, hXc_cont, hXc_ind⟩ :=
    exists_continuous_indistinguishable h𝓕 hX_strong hX_cont

  have hH_adapted : ∀ i, Adapted 𝓕 (H i) := fun i t =>
    (hpart_cont i).measurable.comp (hXmeas_filt t)
  have hH_cont : ∀ i, ∀ᵐ ω ∂P, Continuous fun t ↦ H i t ω := fun i => by
    filter_upwards [hX_cont] with ω hω
    exact (hpart_cont i).comp hω

  let Hc : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω ↦ partialDeriv i f (Xc t ω)
  let H2c : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i j t ω ↦ partialDeriv i (partialDeriv j f) (Xc t ω)
  have hXc_adapted : Adapted 𝓕 Xc := hXc_strong.adapted
  have hHc_adapted : ∀ i, Adapted 𝓕 (Hc i) := fun i t =>
    (hpart_cont i).measurable.comp (hXc_adapted t)
  have hH2c_adapted : ∀ i j, Adapted 𝓕 (H2c i j) := fun i j t =>
    (hpart2_cont i j).measurable.comp (hXc_adapted t)

  have hVarA : ∀ i, IsVariationIntegrand 𝓕 P (A i) (Hc i) := by
    intro i
    exact isVariationIntegrand_of_continuous (hX i).continuous_variation (hX i).hasLocallyFiniteVariation
      ((hHc_adapted i).stronglyAdapted.isStronglyProgressive_of_continuous
        fun ω => (hpart_cont i).comp (hXc_cont ω))
      (.of_forall fun ω => (hpart_cont i).comp (hXc_cont ω))

  have hC_adapted : ∀ i j, Adapted 𝓕 (C i j) := fun i j =>
    (stronglyAdapted_of_isCovariation
      (hX i).isContinuousLocalMartingale.toIsLocalMartingale.stronglyAdapted
      (hX j).isContinuousLocalMartingale.toIsLocalMartingale.stronglyAdapted
      (hC i j)).adapted

  have hVarC : ∀ i j, IsVariationIntegrand 𝓕 P (C i j) (H2c i j) := by
    intro i j
    exact isVariationIntegrand_of_continuous (hC i j).continuous (hC i j).hasLocallyFiniteVariation
      ((hH2c_adapted i j).stronglyAdapted.isStronglyProgressive_of_continuous
        fun ω => (hpart2_cont i j).comp (hXc_cont ω))
      (.of_forall fun ω => (hpart2_cont i j).comp (hXc_cont ω))

  let Bc : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω ↦ finiteVariationIntegral (Hc i) (A i) t ω
  let Dc : Fin d → Fin d → ℝ≥0 → Ω → ℝ := fun i j t ω ↦ finiteVariationIntegral (H2c i j) (C i j) t ω

  have hBc_fields : ∀ i, Adapted 𝓕 (Bc i) ∧
      (∀ᵐ ω ∂P, Continuous fun t ↦ Bc i t ω) ∧
      (∀ᵐ ω ∂P, Bc i 0 ω = 0) ∧ HasLocallyFiniteVariation P (Bc i) := by
    intro i
    simpa only [Bc] using finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation h𝓕 (hX i).adapted_variation
      (hX i).continuous_variation (hX i).hasLocallyFiniteVariation (hVarA i)

  have hDc_fields : ∀ i j, Adapted 𝓕 (Dc i j) ∧
      (∀ᵐ ω ∂P, Continuous fun t ↦ Dc i j t ω) ∧
      (∀ᵐ ω ∂P, Dc i j 0 ω = 0) ∧ HasLocallyFiniteVariation P (Dc i j) := by
    intro i j
    simpa only [Dc] using finiteVariationIntegral_adapted_continuous_zero_and_hasLocallyFiniteVariation h𝓕 (hC_adapted i j)
      (hC i j).continuous (hC i j).hasLocallyFiniteVariation (hVarC i j)

  have hH_ind : ∀ i, Indistinguishable P (H i) (Hc i) := fun i =>
    hXc_ind.fun_comp (partialDeriv i f)
  have hH2_ind : ∀ i j, Indistinguishable P (H2 i j) (H2c i j) := fun i j =>
    hXc_ind.fun_comp (partialDeriv i (partialDeriv j f))

  have hB_ind : ∀ i, Indistinguishable P (B i) (Bc i) := by
    intro i
    filter_upwards [hH_ind i] with ω hH
    intro t
    change pathIntegral (fun s ↦ H i s ω) (fun s ↦ A i s ω) t =
      pathIntegral (fun s ↦ Hc i s ω) (fun s ↦ A i s ω) t
    exact pathIntegral_congr (x := fun s ↦ A i s ω) fun s _ _ => by rw [hH s]

  have hD_ind : ∀ i j, Indistinguishable P (D i j) (Dc i j) := by
    intro i j
    filter_upwards [hH2_ind i j] with ω hH
    intro t
    change pathIntegral (fun s ↦ H2 i j s ω) (fun s ↦ C i j s ω) t =
      pathIntegral (fun s ↦ H2c i j s ω) (fun s ↦ C i j s ω) t
    exact pathIntegral_congr (x := fun s ↦ C i j s ω) fun s _ _ => by rw [hH s]

  let Ac : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∑ i, Bc i t ω + 1 / 2 * ∑ i, ∑ j, Dc i j t ω

  have hAc_adapted : Adapted 𝓕 Ac := by
    intro t
    have h1 : Measurable[𝓕 t] (fun ω ↦ ∑ i, Bc i t ω) :=
      Finset.measurable_sum Finset.univ fun i _ => (hBc_fields i).1 t
    have h2 : Measurable[𝓕 t] (fun ω ↦ ∑ i, ∑ j, Dc i j t ω) :=
      Finset.measurable_sum Finset.univ fun i _ =>
        Finset.measurable_sum Finset.univ fun j _ => (hDc_fields i j).1 t
    exact h1.add (measurable_const.mul h2)

  have hAc_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ Ac t ω := by
    have hBcont : ∀ᵐ ω ∂P, ∀ i, Continuous fun t ↦ Bc i t ω :=
      eventually_all.mpr fun i => (hBc_fields i).2.1
    have hDcont : ∀ᵐ ω ∂P, ∀ i j, Continuous fun t ↦ Dc i j t ω := by
      rw [eventually_all]
      intro i
      rw [eventually_all]
      exact fun j => (hDc_fields i j).2.1
    filter_upwards [hBcont, hDcont] with ω hB hD
    have h1 : Continuous fun t ↦ ∑ i, Bc i t ω :=
      continuous_finsetSum Finset.univ fun i _ => hB i
    have h2 : Continuous fun t ↦ ∑ i, ∑ j, Dc i j t ω :=
      continuous_finsetSum Finset.univ fun i _ =>
        continuous_finsetSum Finset.univ fun j _ => hD i j
    exact h1.add (continuous_const.mul h2)

  have hAc_zero : ∀ᵐ ω ∂P, Ac 0 ω = 0 := by
    have hB0 : ∀ᵐ ω ∂P, ∀ i, Bc i 0 ω = 0 :=
      eventually_all.mpr fun i => (hBc_fields i).2.2.1
    have hD0 : ∀ᵐ ω ∂P, ∀ i j, Dc i j 0 ω = 0 := by
      rw [eventually_all]
      intro i
      rw [eventually_all]
      exact fun j => (hDc_fields i j).2.2.1
    filter_upwards [hB0, hD0] with ω hB hD
    change (∑ i, Bc i 0 ω) + 1 / 2 * (∑ i, ∑ j, Dc i j 0 ω) = 0
    rw [Finset.sum_eq_zero (fun i _ => hB i),
      Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun j _ => hD i j))]
    ring

  have hAc_var : HasLocallyFiniteVariation P Ac := by
    have hBvar : HasLocallyFiniteVariation P (fun t ω ↦ ∑ i, Bc i t ω) :=
      hasLocallyFiniteVariation_finset_sum Finset.univ fun i _ => (hBc_fields i).2.2.2
    have hDvar : HasLocallyFiniteVariation P (fun t ω ↦ ∑ i, ∑ j, Dc i j t ω) := by
      have hinner : ∀ i, HasLocallyFiniteVariation P (fun t ω ↦ ∑ j, Dc i j t ω) := fun i =>
        hasLocallyFiniteVariation_finset_sum Finset.univ fun j _ => (hDc_fields i j).2.2.2
      exact hasLocallyFiniteVariation_finset_sum Finset.univ fun i _ => hinner i
    have hmul := hasLocallyFiniteVariation_const_mul hDvar (1 / 2 : ℝ)
    have hsum := hasLocallyFiniteVariation_add hBvar hmul
    simpa only [Ac] using hsum

  have hA_ind : Indistinguishable P Anew Ac := by
    have hBall : ∀ᵐ ω ∂P, ∀ i, ∀ t, B i t ω = Bc i t ω :=
      eventually_all.mpr fun i => hB_ind i
    have hDall : ∀ᵐ ω ∂P, ∀ i j, ∀ t, D i j t ω = Dc i j t ω := by
      rw [eventually_all]
      intro i
      rw [eventually_all]
      exact fun j => hD_ind i j
    filter_upwards [hBall, hDall] with ω hB hD
    intro t
    change (∑ i, B i t ω) + 1 / 2 * (∑ i, ∑ j, D i j t ω) =
      (∑ i, Bc i t ω) + 1 / 2 * (∑ i, ∑ j, Dc i j t ω)
    have hBsum : (∑ i, B i t ω) = ∑ i, Bc i t ω :=
      Finset.sum_congr rfl fun i _ => hB i t
    have hDsum : (∑ i, ∑ j, D i j t ω) = ∑ i, ∑ j, Dc i j t ω :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hD i j t
    rw [hBsum, hDsum]

  have hA_adapted : Adapted 𝓕 Anew :=
    (stronglyAdapted_of_indistinguishable h𝓕 hAc_adapted.stronglyAdapted hA_ind.symm).adapted

  have hA_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ Anew t ω := by
    filter_upwards [hAc_cont, hA_ind] with ω hc hω
    rw [show (fun t ↦ Anew t ω) = fun t ↦ Ac t ω from funext fun t => hω t]
    exact hc

  have hA_zero : ∀ᵐ ω ∂P, Anew 0 ω = 0 := by
    filter_upwards [hAc_zero, hA_ind] with ω hz hω
    rw [hω 0, hz]

  have hA_var : HasLocallyFiniteVariation P Anew := by
    filter_upwards [hAc_var, hA_ind] with ω hv hω
    rw [show (fun t ↦ Anew t ω) = fun t ↦ Ac t ω from funext fun t => hω t]
    exact hv

  have hJ_cm : ∀ i, IsContinuousLocalMartingale 𝓕 P (J i) := fun i =>
    (isContinuousLocalMartingale_of_isSemimartingaleIntegral h𝓕 (hX i).isContinuousLocalMartingale (hJ i)).1

  have hmeasX0 : Measurable[𝓕 0] (fun ω ↦ f (X 0 ω)) :=
    hf.continuous.measurable.comp (hXmeas_filt 0)
  have hconst_cm : IsContinuousLocalMartingale 𝓕 P (fun t ω ↦ f (X 0 ω)) :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun ω ↦ f (X 0 ω)) hmeasX0).1

  have hMnew_cm : IsContinuousLocalMartingale 𝓕 P Mnew := by
    have hsum := isContinuousLocalMartingale_finset_sum h𝓕 Finset.univ fun i _ => hJ_cm i
    have hadd := IsContinuousLocalMartingale.add h𝓕 hconst_cm hsum
    simpa only [Mnew] using hadd

  have hAdec : ∀ i, IsContinuousSemimartingaleDecomposition 𝓕 P (A i) (fun _ _ ↦ (0 : ℝ)) (A i) := fun i =>
    { adapted := (hX i).adapted_variation
      isContinuousLocalMartingale :=
        (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun _ : Ω ↦ (0 : ℝ)) measurable_const).1
      adapted_variation := (hX i).adapted_variation
      continuous_variation := (hX i).continuous_variation
      zero_variation := (hX i).zero_variation
      hasLocallyFiniteVariation := (hX i).hasLocallyFiniteVariation
      indistinguishable := .of_forall fun _ _ ↦ by simp }

  have hA_int_Hc : ∀ i, IsSemimartingaleIntegral 𝓕 P (A i) (Hc i) (Bc i) := fun i =>
    ((isSemimartingaleIntegral_special_cases h𝓕 (V := Hc i) (Y := Bc i)).2 (A i) (hAdec i) (hVarA i)).mpr
      (Indistinguishable.refl P (Bc i))

  have hA_int : ∀ i, IsSemimartingaleIntegral 𝓕 P (A i) (H i) (B i) := by
    intro i
    have hH_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂integratorMeasure 𝓕 P (fun _ _ ↦ (0 : ℝ)) (A i) ω,
        Hc i s ω = H i s ω := by
      filter_upwards [hH_ind i] with ω hω
      exact ae_of_all _ fun s => (hω s).symm
    have h1 : IsSemimartingaleIntegral 𝓕 P (A i) (H i) (Bc i) :=
      IsSemimartingaleIntegral.congr_ae h𝓕 (hAdec i) (hA_int_Hc i) hH_ae
    exact IsSemimartingaleIntegral.congr h𝓕 h1 (Indistinguishable.refl P (A i)) (hB_ind i).symm

  let I : Fin d → ℝ≥0 → Ω → ℝ := fun i t ω ↦ J i t ω + B i t ω
  have hI_int : ∀ i, IsSemimartingaleIntegral 𝓕 P (fun t ω ↦ X t ω i) (H i) (I i) := by
    intro i
    have hlin := IsSemimartingaleIntegral.linear_integrator h𝓕 (hH_adapted i) (hH_cont i) (hJ i) (hA_int i) 1 1
    have hMA : Indistinguishable P (fun t ω ↦ (1 : ℝ) * M i t ω + 1 * A i t ω) (fun t ω ↦ X t ω i) := by
      filter_upwards [(hX i).indistinguishable] with ω hω t
      have h := hω t
      simp only [one_mul]
      linarith
    have hval : Indistinguishable P (fun t ω ↦ (1 : ℝ) * J i t ω + 1 * B i t ω) (I i) := by
      filter_upwards with ω t
      change (1 : ℝ) * J i t ω + 1 * B i t ω = J i t ω + B i t ω
      ring
    exact IsSemimartingaleIntegral.congr h𝓕 hlin hMA hval

  have hC_comp : ∀ i j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω i) (fun t ω ↦ X t ω j) (C i j) :=
    fun i j => (isSemimartingaleCovariation_iff h𝓕 (hX i) (hX j) (C i j)).mpr (hC i j)

  have hX_vec : IsVectorContinuousSemimartingale 𝓕 P X := fun i => ⟨M i, A i, hX i⟩

  have hito := ito_formula h𝓕 hX_vec hf hI_int hC_comp

  have hito_rhs : Indistinguishable P
      (fun t ω ↦ f (X 0 ω) + ∑ i, I i t ω +
        1 / 2 * ∑ i, ∑ j,
          finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (X s ω)) (C i j) t ω)
      (fun t ω ↦ Mnew t ω + Anew t ω) := by
    filter_upwards with ω t
    change f (X 0 ω) + (∑ i, (J i t ω + B i t ω)) + 1 / 2 * (∑ i, ∑ j, D i j t ω) =
      (f (X 0 ω) + ∑ i, J i t ω) + ((∑ i, B i t ω) + 1 / 2 * (∑ i, ∑ j, D i j t ω))
    rw [Finset.sum_add_distrib]
    ring

  have hInd : Indistinguishable P (fun t ω ↦ f (X t ω)) (fun t ω ↦ Mnew t ω + Anew t ω) :=
    hito.trans hito_rhs

  exact
    { adapted := fun t => hf.continuous.measurable.comp (hXmeas_filt t)
      isContinuousLocalMartingale := hMnew_cm
      adapted_variation := hA_adapted
      continuous_variation := hA_cont
      zero_variation := hA_zero
      hasLocallyFiniteVariation := hA_var
      indistinguishable := hInd }

/-- [kallenberg2021], before and after Theorem 18.18: the composition of a continuous
semi-martingale in `ℝ^d` with a function of class `C²` is a continuous semi-martingale. -/
theorem isContinuousSemimartingale_comp (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : IsVectorContinuousSemimartingale 𝓕 P X) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) :
    IsContinuousSemimartingale 𝓕 P (fun t ω ↦ f (X t ω)) := by
  classical
  choose M A hMA using hX
  have hpart_cont : ∀ i : Fin d, Continuous (partialDeriv i f) := by
    intro i
    have h1 : ContDiff ℝ 1 (partialDeriv i f) := contDiff_partialDeriv i hf (by norm_num)
    exact h1.continuous
  have hXmeas_filt : ∀ t : ℝ≥0, Measurable[𝓕 t] (X t) := by
    intro t
    let _ : MeasurableSpace Ω := 𝓕 t
    rw [measurable_pi_iff]
    intro i
    exact (hMA i).adapted t
  have hX_cont_coord : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω i := by
    intro i
    filter_upwards [(hMA i).isContinuousLocalMartingale.continuous, (hMA i).continuous_variation,
      (hMA i).indistinguishable] with ω hM hA hMAω
    have hfun : (fun t ↦ X t ω i) = fun t ↦ M i t ω + A i t ω := funext hMAω
    rw [hfun]
    exact hM.add hA
  have hX_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
    filter_upwards [eventually_all.mpr hX_cont_coord] with ω h
    exact continuous_pi_iff.mpr h
  have hH_adapted : ∀ i, Adapted 𝓕 (fun t ω ↦ partialDeriv i f (X t ω)) := fun i t =>
    (hpart_cont i).measurable.comp (hXmeas_filt t)
  have hH_cont : ∀ i, ∀ᵐ ω ∂P, Continuous fun t ↦ partialDeriv i f (X t ω) := fun i => by
    filter_upwards [hX_cont] with ω hω
    exact (hpart_cont i).comp hω
  have hMsm : ∀ i, IsContinuousSemimartingale 𝓕 P (M i) := fun i =>
    (isContinuousSemimartingale_examples (P := P) (𝓕 := 𝓕)).1 (M i) (hMA i).isContinuousLocalMartingale
  have hJ_ex : ∀ i, ∃ J : ℝ≥0 → Ω → ℝ,
      IsSemimartingaleIntegral 𝓕 P (M i) (fun t ω ↦ partialDeriv i f (X t ω)) J :=
    fun i => (exists_isSemimartingaleIntegral_of_continuous h𝓕 (hMsm i) (hH_adapted i)).2 (hH_cont i)
  choose J hJ using hJ_ex
  have hCov_ex : ∀ i j, ∃ Q : ℝ≥0 → Ω → ℝ, IsCovariation 𝓕 P (M i) (M j) Q := fun i j =>
    let h := exists_isCovariation h𝓕 (hMA i).isContinuousLocalMartingale (hMA j).isContinuousLocalMartingale
    ⟨h.choose, h.choose_spec.1⟩
  choose Cov hCov using hCov_ex
  exact ⟨_, _, isContinuousSemimartingaleDecomposition_comp h𝓕 hMA hf hJ hCov⟩

/-- [kallenberg2021], before Theorem 18.21: for a continuous semi-martingale `X` in `ℝ^d`, `f` of
class `C²` and a continuous semi-martingale `Y`, `∑_j ∂_j f (X) · [X^j, Y]` is a version of
`[f (X), Y]`. -/
theorem isSemimartingaleCovariation_comp (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {X : ℝ≥0 → Ω → Fin d → ℝ}
    (hX : IsVectorContinuousSemimartingale 𝓕 P X) {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    {Y : ℝ≥0 → Ω → ℝ} (hY : IsContinuousSemimartingale 𝓕 P Y)
    {C : Fin d → ℝ≥0 → Ω → ℝ}
    (hC : ∀ j, IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ X t ω j) Y (C j)) :
    IsSemimartingaleCovariation 𝓕 P (fun t ω ↦ f (X t ω)) Y
      (fun t ω ↦ ∑ j, finiteVariationIntegral (fun s ω ↦ partialDeriv j f (X s ω)) (C j) t ω) := by
  classical
  choose M A hMA using hX
  have hpart_cont : ∀ i : Fin d, Continuous (partialDeriv i f) := by
    intro i
    have h1 : ContDiff ℝ 1 (partialDeriv i f) := contDiff_partialDeriv i hf (by norm_num)
    exact h1.continuous
  have hXmeas_filt : ∀ t : ℝ≥0, Measurable[𝓕 t] (X t) := by
    intro t
    let _ : MeasurableSpace Ω := 𝓕 t
    rw [measurable_pi_iff]
    intro i
    exact (hMA i).adapted t
  have hX_cont_coord : ∀ i : Fin d, ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω i := by
    intro i
    filter_upwards [(hMA i).isContinuousLocalMartingale.continuous, (hMA i).continuous_variation,
      (hMA i).indistinguishable] with ω hM hA hMAω
    have hfun : (fun t ↦ X t ω i) = fun t ↦ M i t ω + A i t ω := funext hMAω
    rw [hfun]
    exact hM.add hA
  have hX_cont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω := by
    filter_upwards [eventually_all.mpr hX_cont_coord] with ω h
    exact continuous_pi_iff.mpr h
  have hH_adapted : ∀ i, Adapted 𝓕 (fun t ω ↦ partialDeriv i f (X t ω)) := fun i t =>
    (hpart_cont i).measurable.comp (hXmeas_filt t)
  have hH_cont : ∀ i, ∀ᵐ ω ∂P, Continuous fun t ↦ partialDeriv i f (X t ω) := fun i => by
    filter_upwards [hX_cont] with ω hω
    exact (hpart_cont i).comp hω
  have hMsm : ∀ i, IsContinuousSemimartingale 𝓕 P (M i) := fun i =>
    (isContinuousSemimartingale_examples (P := P) (𝓕 := 𝓕)).1 (M i) (hMA i).isContinuousLocalMartingale
  have hJ_ex : ∀ i, ∃ J : ℝ≥0 → Ω → ℝ,
      IsSemimartingaleIntegral 𝓕 P (M i) (fun t ω ↦ partialDeriv i f (X t ω)) J :=
    fun i => (exists_isSemimartingaleIntegral_of_continuous h𝓕 (hMsm i) (hH_adapted i)).2 (hH_cont i)
  choose J hJ using hJ_ex
  have hCov_ex : ∀ i j, ∃ Q : ℝ≥0 → Ω → ℝ, IsCovariation 𝓕 P (M i) (M j) Q := fun i j =>
    let h := exists_isCovariation h𝓕 (hMA i).isContinuousLocalMartingale (hMA j).isContinuousLocalMartingale
    ⟨h.choose, h.choose_spec.1⟩
  choose Cov hCov using hCov_ex
  let Mf : ℝ≥0 → Ω → ℝ := fun t ω ↦ f (X 0 ω) + ∑ j, J j t ω
  let Dsum : ℝ≥0 → Ω → ℝ := fun t ω ↦
    ∑ j, finiteVariationIntegral (fun s ω ↦ partialDeriv j f (X s ω)) (C j) t ω
  have hdecomp : IsContinuousSemimartingaleDecomposition 𝓕 P (fun t ω ↦ f (X t ω)) Mf
      (fun t ω ↦ ∑ j, finiteVariationIntegral (fun s ω ↦ partialDeriv j f (X s ω)) (A j) t ω +
        1 / 2 * ∑ i, ∑ j,
          finiteVariationIntegral (fun s ω ↦ partialDeriv i (partialDeriv j f) (X s ω)) (Cov i j) t ω) :=
    isContinuousSemimartingaleDecomposition_comp h𝓕 hMA hf hJ hCov
  obtain ⟨N, B, hYdec⟩ := hY
  have hN_sm : IsContinuousSemimartingale 𝓕 P N :=
    (isContinuousSemimartingale_examples (P := P) (𝓕 := 𝓕)).1 N hYdec.isContinuousLocalMartingale
  have hCovMN : ∀ j, IsCovariation 𝓕 P (M j) N (C j) := fun j =>
    (isSemimartingaleCovariation_iff h𝓕 (hMA j) hYdec (C j)).mp (hC j)
  have hNJ : ∀ j, IsSemimartingaleCovariation 𝓕 P N (J j)
      (fun t ω ↦ finiteVariationIntegral (fun s ω ↦ partialDeriv j f (X s ω)) (C j) t ω) := by
    intro j
    have hNdec := isContinuousSemimartingaleDecomposition_martingale hYdec.isContinuousLocalMartingale
    have hMdec := isContinuousSemimartingaleDecomposition_martingale (hMA j).isContinuousLocalMartingale
    have hCNM : IsSemimartingaleCovariation 𝓕 P N (M j) (C j) :=
      (isSemimartingaleCovariation_iff h𝓕 hNdec hMdec (C j)).mpr (isCovariation_comm.mp (hCovMN j))
    exact isSemimartingaleCovariation_integral h𝓕 hN_sm (hMsm j) (hH_adapted j) (hH_cont j) (hJ j) hCNM
  have hJsum : IsSemimartingaleCovariation 𝓕 P N (fun t ω ↦ ∑ j, J j t ω) Dsum := by
    have h := isSemimartingaleCovariation_finset_sum_right h𝓕 (Y := J)
      (C := fun j t ω ↦ finiteVariationIntegral (fun s ω ↦ partialDeriv j f (X s ω)) (C j) t ω)
      Finset.univ hN_sm (fun j _ => hNJ j)
    simpa only [Dsum] using h
  let ξ : ℝ≥0 → Ω → ℝ := fun _ ω ↦ f (X 0 ω)
  have hmeasX0 : Measurable[𝓕 0] (fun ω ↦ f (X 0 ω)) :=
    hf.continuous.measurable.comp (hXmeas_filt 0)
  have hconst_lc : IsContinuousLocalMartingale 𝓕 P ξ :=
    (isCovariation_const (P := P) (𝓕 := 𝓕) (ξ := fun ω ↦ f (X 0 ω)) hmeasX0).1
  have hconst_dec : IsContinuousSemimartingaleDecomposition 𝓕 P ξ ξ (fun _ _ ↦ (0 : ℝ)) :=
    isContinuousSemimartingaleDecomposition_martingale hconst_lc
  have hconst_cov : IsSemimartingaleCovariation 𝓕 P N ξ (fun _ _ ↦ (0 : ℝ)) :=
    isSemimartingaleCovariation_of_finiteVariation h𝓕 hN_sm hconst_dec (.of_forall fun _ _ ↦ rfl)
  have hconst_cov' := isSemimartingaleCovariation_comm.mp hconst_cov
  have hJsum' := isSemimartingaleCovariation_comm.mp hJsum
  have hlin := isSemimartingaleCovariation_linear h𝓕 hconst_cov' hJsum' 1 1
  have hlin' := isSemimartingaleCovariation_comm.mp hlin
  have hMf_cov : IsSemimartingaleCovariation 𝓕 P N Mf Dsum := by
    refine isSemimartingaleCovariation_congr h𝓕 hlin' (Indistinguishable.refl P N) ?_ ?_
    · filter_upwards with ω t
      change (1 : ℝ) * f (X 0 ω) + 1 * (∑ j, J j t ω) = f (X 0 ω) + ∑ j, J j t ω
      ring
    · filter_upwards with ω t
      change (1 : ℝ) * 0 + 1 * (∑ j, finiteVariationIntegral (fun s ω ↦ partialDeriv j f (X s ω)) (C j) t ω) =
        ∑ j, finiteVariationIntegral (fun s ω ↦ partialDeriv j f (X s ω)) (C j) t ω
      ring
  have hMf_cov_N : IsSemimartingaleCovariation 𝓕 P Mf N Dsum :=
    isSemimartingaleCovariation_comm.mp hMf_cov
  have hMfdec := isContinuousSemimartingaleDecomposition_martingale hdecomp.isContinuousLocalMartingale
  have hNdec := isContinuousSemimartingaleDecomposition_martingale hYdec.isContinuousLocalMartingale
  have hCovMfN : IsCovariation 𝓕 P Mf N Dsum :=
    (isSemimartingaleCovariation_iff h𝓕 hMfdec hNdec Dsum).mp hMf_cov_N
  exact (isSemimartingaleCovariation_iff h𝓕 hdecomp hYdec Dsum).mpr hCovMfN

end Composition

end Kallenberg.Internal.StochasticCalculus
