/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Kallenberg.Internal.LimitTheorems.LindebergFeller
public import Kallenberg.Internal.LimitTheorems.PoissonConvergence
public import Kallenberg.Internal.Conditioning.ConditionalIndependence
public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.BinomialLaw
public import Kallenberg.Internal.PointProcesses.DissectingSemiring
public import Kallenberg.Internal.PointProcesses.ExpNeg
public import Kallenberg.Internal.PointProcesses.Laplace
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.Internal.PointProcesses.BinomialProcesses
public import Kallenberg.Internal.PointProcesses.CoxCountCharacterization
public import Kallenberg.Internal.PointProcesses.RandomMeasureDefinitions
public import Kallenberg.Internal.PointProcesses.ConditionalLaplaceTransforms
public import Kallenberg.Internal.PointProcesses.PoissonMeasureChecks
public import Kallenberg.Internal.PointProcesses.LaplaceFunctionalUniqueness

/-! Uniqueness and scaling properties of mixed Poisson and binomial processes, and elementary
real-variable estimates. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.PointProcesses

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S]

/-- [kallenberg2021], Theorem 15.4: the zero process is a mixed binomial process based on every
probability measure, and a mixed Poisson process based on every measure that is finite on bounded
sets. Its base measure is not unique. -/
theorem isMixed_of_ae_eq_zero [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} (hξ : Measurable ξ)
    (h0 : ∀ᵐ ω ∂P, ξ ω = 0) :
    (∀ μ : Measure S, IsProbabilityMeasure μ → IsMixedBinomialProcess ξ μ (fun _ ↦ 0) P) ∧
      ∀ μ : Measure S, μ.IsBoundedlyFinite → IsMixedPoissonProcess ξ μ (fun _ ↦ 0) P := by
  constructor
  · intro μ hμ
    have hμprob : IsProbabilityMeasure μ := hμ
    rw [isMixedBinomialProcess_const_iff]
    refine ⟨hξ, hμ, ?_⟩
    have hlaw : HasLaw ξ (Measure.dirac 0) P := hasLaw_dirac_of_ae_eq h0
    simpa [binomialProcessLaw] using hlaw
  · intro μ hμ
    have hμbounded : μ.IsBoundedlyFinite := hμ
    refine ⟨hμ, measurable_const, ?_⟩
    have hzero : (fun _ : Ω ↦ ((0 : ℝ≥0) : ℝ≥0∞) • μ) = fun _ ↦ (0 : Measure S) := by
      funext ω
      simp
    rw [hzero, isCoxProcess_const_iff]
    rw [isPoissonProcess_iff_isBounded]
    refine ⟨hξ, ?_, ?_⟩
    · intro B hB hBb
      have hcount : (fun ω ↦ ξ ω B) =ᵐ[P] fun _ ↦ 0 := h0.mono fun ω h => by
        change ξ ω B = 0
        rw [h]
        rfl
      have hlaw : HasLaw (fun ω ↦ ξ ω B) (Measure.dirac (0 : ℝ≥0∞)) P :=
        hasLaw_dirac_of_ae_eq hcount
      simpa [Measure.coe_zero, Pi.zero_apply, poissonMeasure_zero] using hlaw
    · intro n B hB hBb hdisj
      apply (iIndepFun_congr (μ := P) (f := fun (_ : Fin n) (_ : Ω) ↦ (0 : ℝ≥0∞))
        (g := fun i ω ↦ ξ ω (B i)) ?_).mp
      · rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
        intro T sets hsets
        classical
        by_cases hT : ∀ i ∈ T, (0 : ℝ≥0∞) ∈ sets i
        · have hinter : (⋂ i ∈ T, (fun _ : Ω ↦ (0 : ℝ≥0∞)) ⁻¹' sets i) = Set.univ := by
            ext ω
            simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ, iff_true]
            exact hT
          rw [hinter, measure_univ]
          symm
          apply Finset.prod_eq_one
          intro i hi
          have hpre : (fun _ : Ω ↦ (0 : ℝ≥0∞)) ⁻¹' sets i = Set.univ := by
            ext ω
            simp [hT i hi]
          rw [hpre, measure_univ]
        · push Not at hT
          obtain ⟨i, hiT, hi⟩ := hT
          have hpre : (fun _ : Ω ↦ (0 : ℝ≥0∞)) ⁻¹' sets i = ∅ := by
            ext ω
            simp [hi]
          have hinter : (⋂ j ∈ T, (fun _ : Ω ↦ (0 : ℝ≥0∞)) ⁻¹' sets j) = ∅ := by
            apply Set.eq_empty_of_forall_notMem
            intro ω hω
            have hmem := Set.mem_iInter₂.mp hω i hiT
            rw [hpre] at hmem
            exact hmem
          rw [hinter, measure_empty]
          symm
          exact Finset.prod_eq_zero hiT (by rw [hpre, measure_empty])
      · intro i
        exact h0.mono fun ω h => by simp [h]

attribute [local instance] isProbabilityMeasure_binomialProcessLaw isMarkovKernel_binomialProcessLaw

private lemma binomialProcessLaw_apply_zero {μ : Measure S} [IsProbabilityMeasure μ]
    (n : ℕ) {B : Set S} (hB : MeasurableSet B) {p : I} (hp : μ B = ENNReal.ofReal p) :
    binomialProcessLaw μ n {ν | ν B = 0} = ENNReal.ofReal ((1 - p) ^ n) := by
  have hproc : IsBinomialProcess (fun ν : Measure S ↦ ν) μ n (binomialProcessLaw μ n) :=
    ⟨measurable_id, inferInstance, ⟨measurable_id.aemeasurable, by simp⟩⟩
  have hlaw := hasLaw_apply_of_isBinomialProcess hproc hB hp
  have heq := hlaw.measure_eq (measurableSet_singleton (0 : ℝ≥0∞))
  change binomialProcessLaw μ n {ν | ν B = 0} =
    ((binomial n p).map fun k : ℕ ↦ (k : ℝ≥0∞)) {0} at heq
  calc
    binomialProcessLaw μ n {ν | ν B = 0} =
        ((binomial n p).map fun k : ℕ ↦ (k : ℝ≥0∞)) {0} := by simpa using heq
    _ = ENNReal.ofReal ((1 - p) ^ n) := by
      rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton 0)]
      have hpre : (fun k : ℕ ↦ (k : ℝ≥0∞)) ⁻¹' {0} = {0} := by
        ext k
        simp
      rw [hpre, binomial_singleton]
      simp

private lemma measure_mixing_eq_and_apply_zero {ξ : Ω → Measure S} {μ : Measure S} {κ : Ω → ℕ}
    (hξ : IsMixedBinomialProcess ξ μ κ P) (n : ℕ) {B : Set S} (hB : MeasurableSet B)
    {p : I} (hp : μ B = ENNReal.ofReal p) :
    P {ω | κ ω = n ∧ ξ ω B = 0} = P {ω | κ ω = n} * ENNReal.ofReal ((1 - p) ^ n) := by
  have hμ : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  let E : Set (ℕ × Measure S) := {q | q.1 = n ∧ q.2 B = 0}
  have hE : MeasurableSet E :=
    ((measurableSet_singleton n).preimage measurable_fst).inter
      (measurableSet_eq_fun ((Measure.measurable_coe hB).comp measurable_snd) measurable_const)
  have hmeasure := hξ.hasCondDistrib.measure_eq hE
  rw [Measure.compProd_apply hE, lintegral_countable'] at hmeasure
  have hsec (a : ℕ) : Prod.mk a ⁻¹' E = if a = n then {ν : Measure S | ν B = 0} else ∅ := by
    ext ν
    simp [E]
  simp_rw [hsec] at hmeasure
  rw [tsum_eq_single n] at hmeasure
  · simp only at hmeasure
    change P {ω | κ ω = n ∧ ξ ω B = 0} =
      binomialProcessLaw μ n {ν | ν B = 0} * (P.map κ) {n} at hmeasure
    rw [binomialProcessLaw_apply_zero n hB hp] at hmeasure
    rw [Measure.map_apply hξ.measurable_mixing (measurableSet_singleton n)] at hmeasure
    change P {ω | κ ω = n ∧ ξ ω B = 0} =
      ENNReal.ofReal ((1 - p) ^ n) * P {ω | κ ω = n} at hmeasure
    simpa [mul_comm] using hmeasure
  · intro b hb
    simp [hb]

private lemma exists_positive_mixing_eq_pos {ξ : Ω → Measure S} {μ : Measure S} {κ : Ω → ℕ}
    (hξ : IsMixedBinomialProcess ξ μ κ P) (h0 : ¬ ∀ᵐ ω ∂P, ξ ω = 0) :
    ∃ n : ℕ, n ≠ 0 ∧ P {ω | κ ω = n} ≠ 0 := by
  by_contra h
  have hzero : ∀ n : ℕ, n ≠ 0 → P {ω | κ ω = n} = 0 := by
    intro n hn
    by_contra hp
    exact h ⟨n, hn, hp⟩
  let A : ℕ → Set Ω := fun n ↦ if n = 0 then ∅ else {ω | κ ω = n}
  have hA : ∀ n, P (A n) = 0 := by
    intro n
    by_cases hn : n = 0
    · simp [A, hn]
    · simpa [A, hn] using hzero n hn
  have hunion : {ω | ¬ κ ω = 0} = ⋃ n, A n := by
    ext ω
    by_cases hω : κ ω = 0
    · simp [A, hω]
    · simp [A, hω]
  have hκ0 : ∀ᵐ ω ∂P, κ ω = 0 := by
    rw [ae_iff, hunion]
    exact measure_iUnion_null hA
  apply h0
  filter_upwards [hκ0, (ae_apply_univ_of_isMixedBinomialProcess hξ).1] with ω hκ htot
  rw [← Measure.measure_univ_eq_zero, htot, hκ]
  simp

/-- [kallenberg2021], proof of Theorem 15.4: the base measure of a mixed binomial process is unique,
unless the process is almost surely zero. The mixing variable is always unique up to a null set, see
`ae_apply_univ_of_isMixedBinomialProcess`. -/
theorem eq_of_isMixedBinomialProcess {ξ : Ω → Measure S} {μ μ' : Measure S} {κ κ' : Ω → ℕ}
    (hξ : IsMixedBinomialProcess ξ μ κ P) (hξ' : IsMixedBinomialProcess ξ μ' κ' P)
    (h0 : ¬ ∀ᵐ ω ∂P, ξ ω = 0) : μ = μ' := by
  obtain ⟨n, hn, hnP⟩ := exists_positive_mixing_eq_pos hξ h0
  have hκκ' : κ =ᵐ[P] κ' := by
    filter_upwards [(ae_apply_univ_of_isMixedBinomialProcess hξ).1,
      (ae_apply_univ_of_isMixedBinomialProcess hξ').1] with ω hκ hκ'
    have heq : (κ ω : ℝ≥0∞) = (κ' ω : ℝ≥0∞) := by rw [← hκ, ← hκ']
    exact_mod_cast heq
  have hmasses : P {ω | κ ω = n} = P {ω | κ' ω = n} := by
    apply measure_congr
    exact hκκ'.mono fun ω h => by simp [h]
  have hμ : IsProbabilityMeasure μ := hξ.isProbabilityMeasure
  have hμ' : IsProbabilityMeasure μ' := hξ'.isProbabilityMeasure
  ext B hB
  have hle : μ B ≤ 1 := by simpa using measure_mono (μ := μ) (Set.subset_univ B)
  have hle' : μ' B ≤ 1 := by simpa using measure_mono (μ := μ') (Set.subset_univ B)
  let p : I := ⟨(μ B).toReal, ENNReal.toReal_nonneg,
    by simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hle⟩
  let p' : I := ⟨(μ' B).toReal, ENNReal.toReal_nonneg,
    by simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hle'⟩
  have hp : μ B = ENNReal.ofReal p := (ENNReal.ofReal_toReal (measure_ne_top μ B)).symm
  have hp' : μ' B = ENNReal.ofReal p' := (ENNReal.ofReal_toReal (measure_ne_top μ' B)).symm
  have hevents : P {ω | κ ω = n ∧ ξ ω B = 0} = P {ω | κ' ω = n ∧ ξ ω B = 0} := by
    apply measure_congr
    exact hκκ'.mono fun ω h => by simp [h]
  have hleft := measure_mixing_eq_and_apply_zero hξ n hB hp
  have hright := measure_mixing_eq_and_apply_zero hξ' n hB hp'
  have hpows : ENNReal.ofReal ((1 - p) ^ n) = ENNReal.ofReal ((1 - p') ^ n) := by
    apply (ENNReal.mul_right_inj hnP (measure_ne_top P _)).mp
    calc
      P {ω | κ ω = n} * ENNReal.ofReal ((1 - p) ^ n) =
          P {ω | κ ω = n ∧ ξ ω B = 0} := hleft.symm
      _ = P {ω | κ' ω = n ∧ ξ ω B = 0} := hevents
      _ = P {ω | κ' ω = n} * ENNReal.ofReal ((1 - p') ^ n) := hright
      _ = P {ω | κ ω = n} * ENNReal.ofReal ((1 - p') ^ n) := by rw [← hmasses]
  have hp0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
  have hp0' : 0 ≤ 1 - (p' : ℝ) := sub_nonneg.mpr p'.2.2
  have hreal : (1 - (p : ℝ)) ^ n = (1 - (p' : ℝ)) ^ n :=
    (ENNReal.ofReal_eq_ofReal_iff (pow_nonneg hp0 n) (pow_nonneg hp0' n)).mp hpows
  have hbases : 1 - (p : ℝ) = 1 - (p' : ℝ) := (pow_left_inj₀ hp0 hp0' hn).mp hreal
  have hpp' : (p : ℝ) = (p' : ℝ) := by linarith
  calc
    μ B = ENNReal.ofReal p := hp
    _ = ENNReal.ofReal p' := congrArg ENNReal.ofReal hpp'
    _ = μ' B := hp'.symm

/-- The Laplace functional of a Cox process `ξ` directed by `η` is the integral of
`expNeg (∫ ofReal (1 - expNeg f) dη)`. -/
lemma integral_expNeg_of_cox [Bornology S] [LocalizedSpace S]
    {ξ η : Ω → Measure S} (hξ : IsCoxProcess ξ η P) {f : S → ℝ≥0∞} (hf : Measurable f) :
    ∫ ω, ENNReal.expNeg (∫⁻ s, f s ∂ξ ω) ∂P =
      ∫ ω, ENNReal.expNeg (∫⁻ s, ENNReal.ofReal (1 - ENNReal.expNeg (f s)) ∂η ω) ∂P :=
  integral_expNeg_eq_of_condExp hξ.directing.measurable (condExp_expNeg_of_isCoxProcess hξ hf)

private lemma identDistrib_directing [Bornology S] [LocalizedSpace S]
    {ξ η η' : Ω → Measure S} (hξ : IsCoxProcess ξ η P) (hξ' : IsCoxProcess ξ η' P) :
    IdentDistrib η η' P P := by
  let C : Set (Set S) := {B | MeasurableSet B ∧ Bornology.IsBounded B}
  have hC : IsDissectingSemiring C := isDissectingSemiring_boundedMeasurable
  apply identDistrib_of_integral_expNeg_eq_simple_le_one hξ.directing hξ'.directing hC
  intro g hg hg1
  have hgm : Measurable g := ((isSimpleOver_spec hC).1 g hg).1
  let f : S → ℝ≥0∞ := fun s ↦ ENNReal.negLog (1 - (g s : ℝ))
  have hf : Measurable f := measurable_negLog.comp
    (measurable_const.sub (measurable_coe_nnreal_real.comp hgm))
  have hfg (s : S) : ENNReal.ofReal (1 - ENNReal.expNeg (f s)) = (g s : ℝ≥0∞) := by
    have hy : 1 - (g s : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact sub_nonneg.mpr (by exact_mod_cast hg1 s)
      · linarith [show (0 : ℝ) ≤ (g s : ℝ) by positivity]
    rw [show ENNReal.expNeg (f s) = 1 - (g s : ℝ) from
      (negLog_expNeg_and_expNeg_negLog.2 (1 - (g s : ℝ)) hy)]
    rw [show 1 - (1 - (g s : ℝ)) = (g s : ℝ) by ring]
    exact ENNReal.ofReal_coe_nnreal
  have h1 := integral_expNeg_of_cox hξ hf
  have h2 := integral_expNeg_of_cox hξ' hf
  simp_rw [hfg] at h1 h2
  exact h1.symm.trans h2

private lemma ae_eq_zero_of_cox_of_directing_ae_zero [Bornology S] [LocalizedSpace S]
    {ξ η : Ω → Measure S} (hξ : IsCoxProcess ξ η P) (hη : ∀ᵐ ω ∂P, η ω = 0) :
    ∀ᵐ ω ∂P, ξ ω = 0 := by
  have hcond := condLExp_apply_of_isCoxProcess hξ (MeasurableSet.univ : MeasurableSet (Set.univ : Set S))
  have hzero : P⁻[fun ω ↦ ξ ω Set.univ | MeasurableSpace.comap η inferInstance] =ᵐ[P] 0 :=
    hcond.trans (hη.mono fun ω h => by change η ω Set.univ = 0; rw [h]; rfl)
  have hint : ∫⁻ ω, ξ ω Set.univ ∂P = 0 := by
    calc
      ∫⁻ ω, ξ ω Set.univ ∂P =
          ∫⁻ ω, P⁻[fun ω ↦ ξ ω Set.univ | MeasurableSpace.comap η inferInstance] ω ∂P :=
        (lintegral_condLExp hξ.directing.measurable.comap_le P _).symm
      _ = 0 := by rw [lintegral_congr_ae hzero]; simp
  have hcount : ∀ᵐ ω ∂P, ξ ω Set.univ = 0 :=
    (lintegral_eq_zero_iff ((Measure.measurable_coe MeasurableSet.univ).comp hξ.measurable)).mp hint
  filter_upwards [hcount] with ω h
  exact Measure.measure_univ_eq_zero.mp h

omit [IsProbabilityMeasure P] in
private lemma apply_eq_zero_iff_of_identDistrib_smul {μ μ' : Measure S} {α α' : Ω → ℝ≥0}
    (hdir : IdentDistrib (fun ω ↦ (α ω : ℝ≥0∞) • μ) (fun ω ↦ (α' ω : ℝ≥0∞) • μ') P P)
    (hα : ¬ ∀ᵐ ω ∂P, α ω = 0) (hα' : ¬ ∀ᵐ ω ∂P, α' ω = 0)
    {B : Set S} (hB : MeasurableSet B) : μ B = 0 ↔ μ' B = 0 := by
  have hscalar : IdentDistrib (fun ω ↦ (α ω : ℝ≥0∞) * μ B)
      (fun ω ↦ (α' ω : ℝ≥0∞) * μ' B) P P := by
    have h := hdir.comp (Measure.measurable_coe hB)
    simpa [Function.comp_def, Measure.smul_apply, smul_eq_mul] using h
  constructor
  · intro hμ
    by_contra hμ'
    apply hα'
    have hz : ∀ᵐ ω ∂P, (α' ω : ℝ≥0∞) * μ' B = 0 := by
      apply hscalar.ae_snd (p := fun x ↦ x = 0) (by simp)
      exact Eventually.of_forall fun ω => by simp [hμ]
    filter_upwards [hz] with ω h
    have ha : (α' ω : ℝ≥0∞) = 0 := (mul_eq_zero.mp h).resolve_right hμ'
    exact_mod_cast ha
  · intro hμ'
    by_contra hμ
    apply hα
    have hz : ∀ᵐ ω ∂P, (α ω : ℝ≥0∞) * μ B = 0 := by
      apply hscalar.symm.ae_snd (p := fun x ↦ x = 0) (by simp)
      exact Eventually.of_forall fun ω => by simp [hμ']
    filter_upwards [hz] with ω h
    have ha : (α ω : ℝ≥0∞) = 0 := (mul_eq_zero.mp h).resolve_right hμ
    exact_mod_cast ha

omit [IsProbabilityMeasure P] in
private lemma div_apply_eq_div_apply_of_identDistrib_smul {μ μ' : Measure S} {α α' : Ω → ℝ≥0}
    (hdir : IdentDistrib (fun ω ↦ (α ω : ℝ≥0∞) • μ) (fun ω ↦ (α' ω : ℝ≥0∞) • μ') P P)
    (hα : ¬ ∀ᵐ ω ∂P, α ω = 0) (hα' : ¬ ∀ᵐ ω ∂P, α' ω = 0)
    {B C : Set S} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hμB : μ B ≠ 0) (hμBtop : μ B ≠ ∞) (hμ'B : μ' B ≠ 0) (hμ'Btop : μ' B ≠ ∞)
    (hμC : μ C ≠ 0) : μ C / μ B = μ' C / μ' B := by
  have hμ'C : μ' C ≠ 0 := (apply_eq_zero_iff_of_identDistrib_smul hdir hα hα' hC).not.mp hμC
  let F : Measure S → ℝ≥0∞ := fun ν ↦ if 0 < ν B ∧ ν B ≠ ∞ then ν C / ν B else 0
  have hνB : Measurable fun ν : Measure S ↦ ν B := Measure.measurable_coe hB
  have hνC : Measurable fun ν : Measure S ↦ ν C := Measure.measurable_coe hC
  have hF : Measurable F := Measurable.ite
    ((measurableSet_lt measurable_const hνB).inter (measurableSet_eq_fun hνB measurable_const).compl)
    (hνC.div hνB) measurable_const
  have hr : 0 < μ C / μ B := ENNReal.div_pos hμC hμBtop
  have hpre : (fun ω ↦ F ((α ω : ℝ≥0∞) • μ)) ⁻¹' {μ C / μ B} = {ω | α ω ≠ 0} := by
    ext ω
    by_cases hω : α ω = 0
    · have hzero : ((α ω : ℝ≥0∞) • μ) B = 0 := by simp [hω]
      simp only [F, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      split_ifs with hcond
      · rw [hzero] at hcond
        simp at hcond
      · simp [hr.ne, hω]
    · have hα0 : (α ω : ℝ≥0∞) ≠ 0 := by exact_mod_cast hω
      have hαtop : (α ω : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
      have hdiv : (α ω : ℝ≥0∞) * μ C / ((α ω : ℝ≥0∞) * μ B) = μ C / μ B :=
        ENNReal.mul_div_mul_left _ _ hα0 hαtop
      have hcond : 0 < ((α ω : ℝ≥0∞) • μ) B ∧ ((α ω : ℝ≥0∞) • μ) B ≠ ∞ := by
        rw [Measure.smul_apply, smul_eq_mul]
        exact ⟨ENNReal.mul_pos hα0 hμB, ENNReal.mul_ne_top hαtop hμBtop⟩
      simp only [F, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      rw [ite_eq_left hcond]
      simp only [Measure.smul_apply, smul_eq_mul, hdiv]
      simp [hω]
  have hPE : P {ω | α ω ≠ 0} ≠ 0 := by
    rw [ae_iff] at hα
    exact hα
  by_contra hratio
  have hpre' : (fun ω ↦ F ((α' ω : ℝ≥0∞) • μ')) ⁻¹' {μ C / μ B} = ∅ := by
    ext ω
    by_cases hω : α' ω = 0
    · have hzero : ((α' ω : ℝ≥0∞) • μ') B = 0 := by simp [hω]
      simp only [F, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      split_ifs with hcond
      · rw [hzero] at hcond
        simp at hcond
      · exact hr.ne
    · have hα0 : (α' ω : ℝ≥0∞) ≠ 0 := by exact_mod_cast hω
      have hαtop : (α' ω : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
      have hdiv : (α' ω : ℝ≥0∞) * μ' C / ((α' ω : ℝ≥0∞) * μ' B) = μ' C / μ' B :=
        ENNReal.mul_div_mul_left _ _ hα0 hαtop
      have hcond : 0 < ((α' ω : ℝ≥0∞) • μ') B ∧ ((α' ω : ℝ≥0∞) • μ') B ≠ ∞ := by
        rw [Measure.smul_apply, smul_eq_mul]
        exact ⟨ENNReal.mul_pos hα0 hμ'B, ENNReal.mul_ne_top hαtop hμ'Btop⟩
      simp only [F, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      rw [ite_eq_left hcond]
      simp only [Measure.smul_apply, smul_eq_mul, hdiv]
      exact Ne.symm hratio
  have hm := (hdir.comp hF).measure_mem_eq (measurableSet_singleton (μ C / μ B))
  change P ((fun ω ↦ F ((α ω : ℝ≥0∞) • μ)) ⁻¹' {μ C / μ B}) =
    P ((fun ω ↦ F ((α' ω : ℝ≥0∞) • μ')) ⁻¹' {μ C / μ B}) at hm
  rw [hpre, hpre'] at hm
  exact hPE (by simpa using hm)

omit [IsProbabilityMeasure P] in
private lemma mul_apply_eq_mul_apply_of_identDistrib_smul {μ μ' : Measure S} {α α' : Ω → ℝ≥0}
    (hdir : IdentDistrib (fun ω ↦ (α ω : ℝ≥0∞) • μ) (fun ω ↦ (α' ω : ℝ≥0∞) • μ') P P)
    (hα : ¬ ∀ᵐ ω ∂P, α ω = 0) (hα' : ¬ ∀ᵐ ω ∂P, α' ω = 0)
    {B C : Set S} (hB : MeasurableSet B) (hC : MeasurableSet C)
    (hμB : μ B ≠ 0) (hμBtop : μ B ≠ ∞) (hμ'B : μ' B ≠ 0) (hμ'Btop : μ' B ≠ ∞) :
    μ' B * μ C = μ B * μ' C := by
  by_cases hμC : μ C = 0
  · have hμ'C : μ' C = 0 := (apply_eq_zero_iff_of_identDistrib_smul hdir hα hα' hC).mp hμC
    simp [hμC, hμ'C]
  · have hdiv := div_apply_eq_div_apply_of_identDistrib_smul hdir hα hα' hB hC
      hμB hμBtop hμ'B hμ'Btop hμC
    exact (ENNReal.div_eq_div_iff hμ'B hμ'Btop hμB hμBtop).mp hdiv

/-- Two mixed Poisson processes with the same law and nonzero base differ by a positive scalar
multiple of the base measure, and their mixing variables are identically distributed up to scaling.
-/
lemma exists_eq_smul_and_identDistrib_of_mixed [Bornology S] [LocalizedSpace S]
    {ξ : Ω → Measure S} {μ μ' : Measure S} {α α' : Ω → ℝ≥0}
    (hξ : IsMixedPoissonProcess ξ μ α P) (hξ' : IsMixedPoissonProcess ξ μ' α' P)
    (h0 : ¬ ∀ᵐ ω ∂P, ξ ω = 0) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ μ' = (c : ℝ≥0∞) • μ ∧ IdentDistrib α (fun ω ↦ c * α' ω) P P := by
  have hα : ¬ ∀ᵐ ω ∂P, α ω = 0 := by
    intro h
    apply h0
    apply ae_eq_zero_of_cox_of_directing_ae_zero hξ.isCoxProcess
    filter_upwards [h] with ω hω
    simp [hω]
  have hα' : ¬ ∀ᵐ ω ∂P, α' ω = 0 := by
    intro h
    apply h0
    apply ae_eq_zero_of_cox_of_directing_ae_zero hξ'.isCoxProcess
    filter_upwards [h] with ω hω
    simp [hω]
  have hμ : μ ≠ 0 := by
    intro h
    subst μ
    apply h0
    apply ae_eq_zero_of_cox_of_directing_ae_zero hξ.isCoxProcess
    exact Eventually.of_forall fun ω => by simp
  have hμ' : μ' ≠ 0 := by
    intro h
    subst μ'
    apply h0
    apply ae_eq_zero_of_cox_of_directing_ae_zero hξ'.isCoxProcess
    exact Eventually.of_forall fun ω => by simp
  have hdir := identDistrib_directing hξ.isCoxProcess hξ'.isCoxProcess
  obtain ⟨n, hn⟩ : ∃ n, μ (LocalizedSpace.seq S n) ≠ 0 := by
    by_contra h
    apply hμ
    rw [← Measure.measure_univ_eq_zero, ← LocalizedSpace.iUnion_seq (S := S)]
    apply measure_iUnion_null
    intro n
    by_contra hn
    exact h ⟨n, hn⟩
  let B : Set S := LocalizedSpace.seq S n
  have hBm : MeasurableSet B := LocalizedSpace.measurableSet_seq n
  have hBb : Bornology.IsBounded B := LocalizedSpace.isBounded_seq n
  have hμB : μ B ≠ 0 := hn
  have hμ'B : μ' B ≠ 0 := fun h => hμB ((apply_eq_zero_iff_of_identDistrib_smul hdir hα hα' hBm).mpr h)
  have hμBtop : μ B ≠ ∞ := ne_of_lt (hξ.isBoundedlyFinite.measure_lt_top_of_isBounded hBb)
  have hμ'Btop : μ' B ≠ ∞ := ne_of_lt (hξ'.isBoundedlyFinite.measure_lt_top_of_isBounded hBb)
  let c : ℝ≥0 := (μ' B / μ B).toNNReal
  have hr0 : μ' B / μ B ≠ 0 := ENNReal.div_ne_zero.mpr ⟨hμ'B, hμBtop⟩
  have hrtop : μ' B / μ B ≠ ∞ := ENNReal.div_ne_top hμ'Btop hμB
  have hc : c ≠ 0 := ENNReal.toNNReal_ne_zero.mpr ⟨hr0, hrtop⟩
  have hce : (c : ℝ≥0∞) = μ' B / μ B := ENNReal.coe_toNNReal hrtop
  have hμmeas : μ' = (c : ℝ≥0∞) • μ := by
    apply Measure.ext_of_iUnion_eq_univ LocalizedSpace.iUnion_seq
    intro k
    ext A hA
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    let C := A ∩ LocalizedSpace.seq S k
    have hCm : MeasurableSet C := hA.inter (LocalizedSpace.measurableSet_seq k)
    have hCb : Bornology.IsBounded C := (LocalizedSpace.isBounded_seq k).subset Set.inter_subset_right
    change μ' C = (c : ℝ≥0∞) * μ C
    rw [hce]
    have hcross := mul_apply_eq_mul_apply_of_identDistrib_smul hdir hα hα' hBm hCm
      hμB hμBtop hμ'B hμ'Btop
    calc
      μ' C = (μ' B * μ C) / μ B := (ENNReal.eq_div_iff hμB hμBtop).mpr hcross.symm
      _ = (μ' B / μ B) * μ C := by simp only [div_eq_mul_inv]; ac_rfl
  have hscalar : IdentDistrib (fun ω ↦ (α ω : ℝ≥0∞) * μ B)
      (fun ω ↦ (α' ω : ℝ≥0∞) * μ' B) P P := by
    have h := hdir.comp (Measure.measurable_coe hBm)
    simpa [Function.comp_def, Measure.smul_apply, smul_eq_mul] using h
  have hscaled := hscalar.comp (MeasurableDiv.measurable_div_const (μ B))
  have hidE : IdentDistrib (fun ω ↦ (α ω : ℝ≥0∞))
      (fun ω ↦ ((c * α' ω : ℝ≥0) : ℝ≥0∞)) P P := by
    convert hscaled using 1
    · symm
      funext ω
      change (α ω : ℝ≥0∞) * μ B / μ B = (α ω : ℝ≥0∞)
      exact ENNReal.mul_div_cancel_right hμB hμBtop
    · symm
      funext ω
      change (α' ω : ℝ≥0∞) * μ' B / μ B = ((c * α' ω : ℝ≥0) : ℝ≥0∞)
      have hB' : μ' B = (c : ℝ≥0∞) * μ B := by rw [hμmeas]; rfl
      rw [hB', ENNReal.coe_mul]
      calc
        (α' ω : ℝ≥0∞) * ((c : ℝ≥0∞) * μ B) / μ B =
            ((c : ℝ≥0∞) * (α' ω : ℝ≥0∞)) * μ B / μ B := by ac_rfl
        _ = (c : ℝ≥0∞) * (α' ω : ℝ≥0∞) := ENNReal.mul_div_cancel_right hμB hμBtop
  refine ⟨c, hc, hμmeas, ?_⟩
  have hid := hidE.comp ENNReal.measurable_toNNReal
  simpa [Function.comp_def] using hid

private lemma one_sub_exp_neg_bounds {x : ℝ} (hx : 0 ≤ x) :
    x * (1 - x) ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ x := by
  have hpos : 0 ≤ Real.exp x := (Real.exp_pos x).le
  have h1 : (1 + x) * Real.exp (-x) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
    have h' : (1 + x) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) := by
      simpa [add_comm] using h
    calc (1 + x) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) := h'
      _ = 1 := by rw [← Real.exp_add]; simp
  have h2 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  constructor
  · have h3 : x * (1 - x) ≤ x * Real.exp (-x) := mul_le_mul_of_nonneg_left h2 hx
    nlinarith
  · linarith

/-- For `t ≥ 0`, `m * (1 - exp (-(t / m)))` tends to `t` as `m → ∞`. -/
lemma tendsto_mul_one_sub_exp_neg_div {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun m : ℝ => m * (1 - Real.exp (-(t / m)))) atTop (𝓝 t) := by
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  · have hlow : Tendsto (fun m : ℝ => t - t ^ 2 / m) atTop (𝓝 t) := by
      have hdiv : Tendsto (fun m : ℝ => t ^ 2 / m) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using tendsto_const_nhds.sub hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop (max 1 t)] with m hm
      have hm1 : (1 : ℝ) ≤ m := le_trans (le_max_left 1 t) hm
      have hmt : t ≤ m := le_trans (le_max_right 1 t) hm
      have hmpos : 0 < m := lt_of_lt_of_le zero_lt_one hm1
      have hx0 : 0 ≤ t / m := div_nonneg htpos.le hmpos.le
      have hx1 : t / m ≤ 1 := (div_le_one hmpos).2 hmt
      have hb := (one_sub_exp_neg_bounds hx0).1
      have hmul := mul_le_mul_of_nonneg_left hb hmpos.le
      have hsimp : m * (t / m * (1 - t / m)) = t - t ^ 2 / m := by
        field_simp
      calc t - t ^ 2 / m = m * (t / m * (1 - t / m)) := hsimp.symm
        _ ≤ m * (1 - Real.exp (-(t / m))) := hmul
    · filter_upwards [eventually_ge_atTop (max 1 t)] with m hm
      have hmpos : 0 < m := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left 1 t) hm)
      have hx0 : 0 ≤ t / m := div_nonneg htpos.le hmpos.le
      have hb := (one_sub_exp_neg_bounds hx0).2
      have hmul := mul_le_mul_of_nonneg_left hb hmpos.le
      have hsimp : m * (t / m) = t := by field_simp
      simpa [hsimp] using hmul

end Kallenberg.Internal.PointProcesses
