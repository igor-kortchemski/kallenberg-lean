/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Internal.PointProcesses.Atomless
public import Kallenberg.Internal.PointProcesses.CellPermutation
public import Kallenberg.Internal.PointProcesses.MixedProcessSymmetry
public import Kallenberg.Internal.PointProcesses.MixedPoissonCharacterization
public import Kallenberg.Internal.PointProcesses.PointMeasure
public import Kallenberg.Internal.PointProcesses.SimplePointProcess
public import Kallenberg.Internal.PointProcesses.SubsetVoid
public import Kallenberg.Internal.PointProcesses.ZeroMeasureSymmetry

/-! # Auxiliary results

Lemmas for the proofs of the statements of `Kallenberg.PointProcesses.PoissonCriteria`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval Asymptotics

namespace Kallenberg.Internal.PointProcesses

attribute [local instance] isMarkovKernel_binomialProcessLaw

private lemma isMixedBinomialProcess_restrict_of_isSymmetricUnder {Ω S : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [StandardBorelSpace S]
    [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {μ : Measure S} [μ.IsBoundedlyFinite]
    [NullSingletonClass μ] (hμ : μ ≠ 0) (hξ : IsPointProcess ξ P)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) (hsym : IsSymmetricUnder ξ μ P)
    {K : Set S} (hKm : MeasurableSet K) (hKb : Bornology.IsBounded K)
    (hKpos : 0 < μ K) (hKfin : μ K < ∞)
    (a : S) {g : S → I} {N : Set S} (hg : Measurable g)
    (hgmp : MeasurePreserving g ((μ K)⁻¹ • μ.restrict K) volume)
    (hNm : MeasurableSet N) (hN0 : ((μ K)⁻¹ • μ.restrict K) N = 0)
    (hgInj : Set.InjOn g Nᶜ) :
    IsMixedBinomialProcess (fun ω => (ξ ω).restrict K) ((μ K)⁻¹ • μ.restrict K)
      (fun ω => ⌊(ξ ω K).toNNReal⌋₊) P := by
  classical
  let ρ : Ω → Measure S := fun ω => (ξ ω).restrict K
  let ν : Measure S := (μ K)⁻¹ • μ.restrict K
  let κ : Ω → ℕ := fun ω => ⌊(ξ ω K).toNNReal⌋₊
  have hρmeas : Measurable ρ := (Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hKm).comp hξ.measurable
  have hκmeas : Measurable κ :=
    Nat.measurable_floor.comp (ENNReal.measurable_toNNReal.comp
      ((Measure.measurable_coe hKm).comp hξ.measurable))
  have hνprob : IsProbabilityMeasure ν := isProbabilityMeasure_normalized_restrict hKpos hKfin
  have : NullSingletonClass ν := nullSingletonClass_normalized_restrict (μ := μ) K
  have hκeq : ∀ᵐ ω ∂P, (κ ω : ℝ≥0∞) = ξ ω K := by
    filter_upwards [hξ.ae_isPointMeasure] with ω hpt
    obtain ⟨n, hn⟩ := hpt K hKm hKb
    have hκn : κ ω = n := by
      dsimp [κ]
      rw [hn, ENNReal.toNNReal_natCast, Nat.floor_natCast]
    rw [hκn, hn]
  have hρ_good_ae : ∀ᵐ ω ∂P, (ρ ω).IsBoundedlyFinite ∧ (ρ ω).IsSimplePointMeasure := by
    filter_upwards [hξ.ae_isBoundedlyFinite, hs] with ω hbf hsimple
    refine ⟨?_, isSimplePointMeasure_restrict hKm hsimple⟩
    have := hbf; infer_instance
  have hbin_univ : ∀ n, binomialProcessLaw ν n Set.univ = 1 := by
    intro n
    unfold binomialProcessLaw
    rw [Measure.map_apply (Kallenberg.Internal.Measure.measurable_sum_dirac n) MeasurableSet.univ]
    simp
  let p : ℕ → ℝ≥0∞ := fun n => P {ω | κ ω = n}
  let Q : ℕ → Measure (Measure S) := fun n => (P.restrict {ω | κ ω = n}).map ρ
  let B : ℕ → Measure (Measure S) := fun n => p n • binomialProcessLaw ν n
  have hκ_set_m : ∀ n, MeasurableSet {ω | κ ω = n} := fun n =>
    measurableSet_eq_fun hκmeas measurable_const
  have hQ_val : ∀ (n : ℕ) {E : Set (Measure S)}, MeasurableSet E →
      Q n E = P {ω | κ ω = n ∧ ρ ω ∈ E} := by
    intro n E hE
    dsimp [Q]
    rw [Measure.map_apply hρmeas hE, Measure.restrict_apply (hρmeas hE)]
    congr 1
    ext ω
    simp [Set.mem_preimage, Set.mem_inter_iff, and_comm]
  have hQ_pt : ∀ n, ∀ᵐ m ∂Q n, m.IsBoundedlyFinite ∧ m.IsSimplePointMeasure := by
    intro n
    have hGood : MeasurableSet {m : Measure S | m.IsBoundedlyFinite ∧ m.IsSimplePointMeasure} :=
      MeasureTheory.BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite.inter
        measurableSet_isSimplePointMeasure
    dsimp [Q]
    rw [MeasureTheory.ae_map_iff hρmeas.aemeasurable hGood]
    rw [ae_iff]
    have hbadm : MeasurableSet
        {ω : Ω | ¬ ((ρ ω).IsBoundedlyFinite ∧ (ρ ω).IsSimplePointMeasure)} :=
      hρmeas hGood.compl
    rw [Measure.restrict_apply hbadm]
    have hsub : {ω : Ω | ¬ ((ρ ω).IsBoundedlyFinite ∧ (ρ ω).IsSimplePointMeasure)} ∩
        {ω : Ω | κ ω = n} ⊆
        {ω : Ω | ¬ ((ρ ω).IsBoundedlyFinite ∧ (ρ ω).IsSimplePointMeasure)} :=
      Set.inter_subset_left
    exact measure_mono_null hsub (ae_iff.mp hρ_good_ae)
  have hB_pt : ∀ n, ∀ᵐ m ∂B n, m.IsBoundedlyFinite ∧ m.IsSimplePointMeasure := by
    intro n
    have hbin_ae := ae_isSimplePointMeasure_binomialProcessLaw (ν := ν) n
    have hbin_bad := ae_iff.mp hbin_ae
    have hbad_sub : {m : Measure S | ¬ (m.IsBoundedlyFinite ∧ m.IsSimplePointMeasure)} ⊆
        {m : Measure S | ¬ m.IsSimplePointMeasure} := by
      intro m hm hsimple
      exact hm ⟨isBoundedlyFinite_of_isPointMeasure hsimple.1, hsimple⟩
    have hbin_bad' : binomialProcessLaw ν n
        {m : Measure S | ¬ (m.IsBoundedlyFinite ∧ m.IsSimplePointMeasure)} = 0 :=
      measure_mono_null hbad_sub hbin_bad
    rw [ae_iff]
    dsimp [B]
    rw [hbin_bad', mul_zero]
  have hQ_univ : ∀ n, Q n Set.univ = p n := by
    intro n
    rw [hQ_val n MeasurableSet.univ]
    congr 1
    ext ω
    simp
  have hB_univ : ∀ n, B n Set.univ = p n := by
    intro n
    dsimp [B]
    rw [hbin_univ n, mul_one]
  have hQ_void : ∀ (n : ℕ) (U : Set S), MeasurableSet U → Bornology.IsBounded U →
      Q n {m : Measure S | m U = 0} = B n {m : Measure S | m U = 0} := by
    intro n U hUm _
    have hAset : MeasurableSet {m : Measure S | m U = 0} :=
      (Measure.measurable_coe hUm) (measurableSet_singleton (0 : ℝ≥0∞))
    have hρU : ∀ ω, ρ ω U = ξ ω (U ∩ K) := fun ω => Measure.restrict_apply hUm
    have hev : {ω | κ ω = n ∧ ρ ω U = 0} =ᵐ[P]
        {ω | ξ ω (U ∩ K) = 0 ∧ ξ ω K = (n : ℝ≥0∞)} := by
      filter_upwards [hκeq] with ω hκω
      apply propext
      constructor
      · rintro ⟨hκn, hρ0⟩
        refine ⟨?_, ?_⟩
        · rw [← hρU ω]; exact hρ0
        · rw [← hκω]; simp [hκn]
      · rintro ⟨hC0, hKn⟩
        refine ⟨?_, ?_⟩
        · have : (κ ω : ℝ≥0∞) = n := by rw [hκω, hKn]
          exact_mod_cast this
        · rw [hρU ω]; exact hC0
    have hevK : {ω | κ ω = n} =ᵐ[P] {ω | ξ ω K = (n : ℝ≥0∞)} := by
      filter_upwards [hκeq] with ω hκω
      apply propext
      constructor
      · intro h; rw [← hκω]; simp [h]
      · intro h
        have hcast : (κ ω : ℝ≥0∞) = (n : ℝ≥0∞) := by rw [hκω, h]
        exact_mod_cast hcast
    have hPκ : P {ω | κ ω = n} = P {ω | ξ ω K = (n : ℝ≥0∞)} := measure_congr hevK
    have hνU : ν U = (μ K)⁻¹ * μ (U ∩ K) := by
      dsimp [ν]
      rw [Measure.restrict_apply hUm]
    have hto : (ν U).toReal = (μ (U ∩ K)).toReal / (μ K).toReal := by
      rw [hνU, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]
    have hνfin : ν U ≠ ∞ := measure_ne_top ν U
    have hνle : ν U ≤ 1 := by simpa using measure_mono (μ := ν) (Set.subset_univ U)
    have hto_le : (ν U).toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hνle
    have hbase_nonneg : 0 ≤ 1 - (ν U).toReal := by linarith
    have hcoeff : ENNReal.ofReal ((1 - (μ (U ∩ K)).toReal / (μ K).toReal) ^ n) =
        (1 - ν U) ^ n := by
      have hbase : ENNReal.ofReal (1 - (ν U).toReal) = 1 - ν U := by
        rw [ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg, ENNReal.ofReal_one,
          ENNReal.ofReal_toReal hνfin]
      rw [← hto, ← hbase, ← ENNReal.ofReal_pow hbase_nonneg]
    have hQset : Q n {m : Measure S | m U = 0} = P {ω | κ ω = n ∧ ρ ω U = 0} := by
      simpa using hQ_val n hAset
    rw [hQset, measure_congr hev]
    rw [measure_subset_void_of_isSymmetricUnder hμ hξ hs hsym hKm hKpos hKfin a hg hgmp
      hNm hN0 hgInj (hUm.inter hKm) Set.inter_subset_right n]
    rw [hcoeff]
    dsimp [B]
    rw [binomialProcessLaw_apply_zero_eq n hUm, ← hPκ, mul_comm]
  have hQ_eq_B : ∀ n, Q n = B n := by
    intro n
    refine measure_eq_of_void_eq_on_bounded_of_simpleSupport ?_ ?_ (hQ_pt n) (hB_pt n) (hQ_void n)
    · rw [hQ_univ n]; exact measure_ne_top P _
    · rw [hB_univ n]; exact measure_ne_top P _
  have hslice : ∀ (n : ℕ) {E : Set (Measure S)}, MeasurableSet E →
      P {ω | κ ω = n ∧ ρ ω ∈ E} =
        (Kernel.ofFunOfCountable (binomialProcessLaw ν) n) E * P {ω | κ ω = n} := by
    intro n E hE
    have hQval := hQ_val n hE
    have hBval : B n E = binomialProcessLaw ν n E * p n := by
      dsimp [B]
      rw [mul_comm]
    rw [show (Kernel.ofFunOfCountable (binomialProcessLaw ν) n) E = binomialProcessLaw ν n E from rfl]
    rw [← hBval, ← hQval, hQ_eq_B n]
  have hcond : HasCondDistrib ρ κ (Kernel.ofFunOfCountable (binomialProcessLaw ν)) P :=
    hasCondDistrib_of_slice_prob hκmeas hρmeas hslice
  exact ⟨hρmeas, hκmeas, hνprob, hcond⟩

/-- Symmetry under a nonzero scalar multiple of a measure is the same as symmetry under the measure.
-/
private lemma isSymmetricUnder_const_smul {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {ξ : Ω → Measure S} {μ : Measure S} {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hct : c ≠ ∞) (h : IsSymmetricUnder ξ μ P) :
    IsSymmetricUnder ξ (c • μ) P := by
  intro f hf
  have hfμ : MeasurePreserving f μ μ := by
    refine ⟨hf.measurable, ?_⟩
    have hmap : (c • μ).map f = c • μ := hf.map_eq
    rw [Measure.map_smul c hf.measurable.aemeasurable] at hmap
    apply Measure.ext
    intro A _
    have hAeq : c * (μ.map f) A = c * μ A := by
      simpa [Measure.smul_apply, smul_eq_mul] using congrArg (fun ν : Measure S => ν A) hmap
    exact (ENNReal.mul_right_inj hc0 hct).mp hAeq
  exact h f hfμ

/-- If a simple symmetric point process is restricted to a sequence of bounded sets, each
restriction is mixed binomial with the conditional measure on the restricting set. -/
private lemma mixedBinomialProcess_restrict_cond_of_isSymmetricUnder {Ω S : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
    {μ : Measure S} [μ.IsBoundedlyFinite] [NullSingletonClass μ]
    (hξ : IsPointProcess ξ P) (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hsym : IsSymmetricUnder ξ μ P) (K : ℕ → Set S) (hKm : ∀ n, MeasurableSet (K n))
    (hKb : ∀ n, Bornology.IsBounded (K n)) (hKpos : ∀ n, 0 < μ (K n))
    (hKfin : ∀ n, μ (K n) < ∞) :
    ∃ κ : ℕ → Ω → ℕ, ∀ n, IsMixedBinomialProcess (fun ω => (ξ ω).restrict (K n))
      (ProbabilityTheory.cond μ (K n)) (κ n) P := by
  have hμne : μ ≠ 0 := by
    intro h0
    have h := hKpos 0
    rw [h0] at h
    simp at h
  refine ⟨fun n ω => ⌊(ξ ω (K n)).toNNReal⌋₊, ?_⟩
  intro n
  have hpos := hKpos n
  have hfin := hKfin n
  have hKne : (K n).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hEmpty
    have h0 : μ (K n) = 0 := by rw [hEmpty, measure_empty]
    exact hpos.ne' h0
  obtain ⟨a, _⟩ := hKne
  obtain ⟨g, _, N, hg, _, hgmp, _, _, hNm, hN0, hgInj⟩ :=
    exists_cdfMap_and_quantile_restrict_inj (μ := μ) hpos hfin
  have hres := isMixedBinomialProcess_restrict_of_isSymmetricUnder (μ := μ) (K := K n) (a := a)
    (g := g) (N := N) hμne hξ hs hsym (hKm n) (hKb n) hpos hfin hg hgmp hNm hN0 hgInj
  simpa only [ProbabilityTheory.cond] using hres

private lemma exists_isMixedPoissonProcess_of_isSymmetricUnder_of_univ_eq_top {Ω S : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
    {μ : Measure S} [μ.IsBoundedlyFinite] [NullSingletonClass μ]
    (hμ : μ ≠ 0) (hξ : IsPointProcess ξ P)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hμtop : μ Set.univ = ∞) (hsym : IsSymmetricUnder ξ μ P) :
    ∃ α : Ω → ℝ≥0, IsMixedPoissonProcess ξ μ α P := by
  obtain ⟨n0, hn0⟩ := exists_localized_seq_positive (μ := μ) hμ
  let K : ℕ → Set S := fun n => LocalizedSpace.seq S (n + n0)
  have hKmono : Monotone K := fun a b hab =>
    LocalizedSpace.monotone_seq (Nat.add_le_add_right hab n0)
  have hKm : ∀ n, MeasurableSet (K n) := fun n => LocalizedSpace.measurableSet_seq _
  have hKb : ∀ n, Bornology.IsBounded (K n) := fun n => LocalizedSpace.isBounded_seq _
  have hKc : ∀ B, Bornology.IsBounded B → ∃ n, B ⊆ K n := by
    intro B hB
    obtain ⟨m, hm⟩ := LocalizedSpace.exists_subset_seq hB
    refine ⟨m, fun x hx => ?_⟩
    exact LocalizedSpace.monotone_seq (Nat.le_add_right m n0) (hm hx)
  have hK0pos : 0 < μ (K 0) := by
    simpa [K] using hn0
  have hK0fin : μ (K 0) < ∞ := Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded (μ := μ) (hKb 0)
  have hc0 : μ (K 0) ≠ 0 := hK0pos.ne'
  have hct : μ (K 0) ≠ ∞ := hK0fin.ne
  let μ' : Measure S := (μ (K 0))⁻¹ • μ
  have hμ'bf : μ'.IsBoundedlyFinite := by
    refine ⟨fun B hB => ?_⟩
    dsimp [μ']
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hc0))
      (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded (μ := μ) hB)
  have hμ'null : NullSingletonClass μ' := by
    refine ⟨fun x => ?_⟩
    dsimp [μ']
    rw [measure_singleton x, mul_zero]
  have hμ'K0 : μ' (K 0) = 1 := by
    dsimp [μ']
    exact ENNReal.inv_mul_cancel hc0 hct
  have hμ'ne : μ' ≠ 0 := by
    intro h0
    rw [h0] at hμ'K0
    simp at hμ'K0
  have hsym' : IsSymmetricUnder ξ μ' P :=
    isSymmetricUnder_const_smul (c := (μ (K 0))⁻¹)
      (ENNReal.inv_ne_zero.mpr hct) (ENNReal.inv_ne_top.mpr hc0) hsym
  have hKpos' : ∀ n, 0 < μ' (K n) := fun n => by
    have hle : μ' (K 0) ≤ μ' (K n) := measure_mono (hKmono (Nat.zero_le n))
    rw [hμ'K0] at hle
    exact zero_lt_one.trans_le hle
  have hKfin' : ∀ n, μ' (K n) < ∞ := fun n =>
    Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded (μ := μ') (hKb n)
  obtain ⟨κ, hκ⟩ := mixedBinomialProcess_restrict_cond_of_isSymmetricUnder
    (μ := μ') hξ hs hsym' K hKm hKb hKpos' hKfin'
  have hμ'top : μ' Set.univ = ∞ := by
    dsimp [μ']
    rw [hμtop]
    exact ENNReal.mul_top (ENNReal.inv_ne_zero.mpr hct)
  obtain ⟨α', hα'⟩ := exists_isMixedPoissonProcess_of_base
    (hξ := hξ) (K := K) (hK := hKmono) (hKm := hKm) (hKb := hKb) (hKc := hKc)
    (μ := μ') (hμ := inferInstance) (hμ0 := hμ'K0) (hμt := hμ'top) (hκ := hκ)
  let α : Ω → ℝ≥0 := fun ω => (μ (K 0))⁻¹.toNNReal * α' ω
  have hαmeas : Measurable α := measurable_const.mul hα'.measurable_mixing
  have hdir : (fun ω : Ω => (α ω : ℝ≥0∞) • μ) =
      (fun ω : Ω => (α' ω : ℝ≥0∞) • μ') := by
    funext ω
    dsimp [α, μ']
    rw [ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hc0), mul_comm, ENNReal.smul_def, smul_smul]
  refine ⟨α, ⟨inferInstance, hαmeas, ?_⟩⟩
  rw [hdir]
  exact hα'.isCoxProcess

private lemma exists_isMixedBinomialProcess_of_isSymmetricUnder_of_univ_lt_top {Ω S : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
    [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
    {μ : Measure S} [μ.IsBoundedlyFinite] [NullSingletonClass μ]
    (hμ : μ ≠ 0) (hξ : IsPointProcess ξ P)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hμlt : μ Set.univ < ∞) (hsym : IsSymmetricUnder ξ μ P) :
    ∃ κ : Ω → ℕ, IsMixedBinomialProcess ξ ((μ Set.univ)⁻¹ • μ) κ P := by
  obtain ⟨n0, hn0⟩ := exists_localized_seq_positive (μ := μ) hμ
  let K : ℕ → Set S := fun n => LocalizedSpace.seq S (n + n0)
  have hKmono : Monotone K := fun a b hab =>
    LocalizedSpace.monotone_seq (Nat.add_le_add_right hab n0)
  have hKm : ∀ n, MeasurableSet (K n) := fun n => LocalizedSpace.measurableSet_seq _
  have hKb : ∀ n, Bornology.IsBounded (K n) := fun n => LocalizedSpace.isBounded_seq _
  have hKc : ∀ B, Bornology.IsBounded B → ∃ n, B ⊆ K n := by
    intro B hB
    obtain ⟨m, hm⟩ := LocalizedSpace.exists_subset_seq hB
    refine ⟨m, fun x hx => ?_⟩
    exact LocalizedSpace.monotone_seq (Nat.le_add_right m n0) (hm hx)
  have hK0pos : 0 < μ (K 0) := by
    simpa [K] using hn0
  have hK0fin : μ (K 0) < ∞ := Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded (μ := μ) (hKb 0)
  have hc0 : μ (K 0) ≠ 0 := hK0pos.ne'
  have hct : μ (K 0) ≠ ∞ := hK0fin.ne
  let μ' : Measure S := (μ (K 0))⁻¹ • μ
  have hμ'bf : μ'.IsBoundedlyFinite := by
    refine ⟨fun B hB => ?_⟩
    dsimp [μ']
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hc0))
      (Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded (μ := μ) hB)
  have hμ'null : NullSingletonClass μ' := by
    refine ⟨fun x => ?_⟩
    dsimp [μ']
    rw [measure_singleton x, mul_zero]
  have hμ'K0 : μ' (K 0) = 1 := by
    dsimp [μ']
    exact ENNReal.inv_mul_cancel hc0 hct
  have hsym' : IsSymmetricUnder ξ μ' P :=
    isSymmetricUnder_const_smul (c := (μ (K 0))⁻¹)
      (ENNReal.inv_ne_zero.mpr hct) (ENNReal.inv_ne_top.mpr hc0) hsym
  have hKpos' : ∀ n, 0 < μ' (K n) := fun n => by
    have hle : μ' (K 0) ≤ μ' (K n) := measure_mono (hKmono (Nat.zero_le n))
    rw [hμ'K0] at hle
    exact zero_lt_one.trans_le hle
  have hKfin' : ∀ n, μ' (K n) < ∞ := fun n =>
    Measure.IsBoundedlyFinite.measure_lt_top_of_isBounded (μ := μ') (hKb n)
  obtain ⟨κ, hκ⟩ := mixedBinomialProcess_restrict_cond_of_isSymmetricUnder
    (μ := μ') hξ hs hsym' K hKm hKb hKpos' hKfin'
  have hμ'univ_lt : μ' Set.univ < ∞ := by
    dsimp [μ']
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.inv_ne_top.mpr hc0)) hμlt
  obtain ⟨κ, hκfinal⟩ := exists_isMixedBinomialProcess_of_base
    (hξ := hξ) (K := K) (hK := hKmono) (hKm := hKm) (hKb := hKb) (hKc := hKc)
    (μ := μ') (hμ0 := hμ'K0) (hμt := hμ'univ_lt.ne) (hκ := hκ)
  have hcondEq : ProbabilityTheory.cond μ' Set.univ = (μ Set.univ)⁻¹ • μ := by
    dsimp [ProbabilityTheory.cond, μ']
    rw [Measure.restrict_smul, Measure.restrict_univ]
    have hU0 : μ Set.univ ≠ 0 := by
      have hle : μ (K 0) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      exact (lt_of_lt_of_le hK0pos hle).ne'
    have hUt : μ Set.univ ≠ ∞ := hμlt.ne
    rw [ENNReal.mul_inv (Or.inr hUt) (Or.inl (ENNReal.inv_ne_top.mpr hc0)), inv_inv]
    rw [smul_smul]
    congr 1
    rw [mul_right_comm, ENNReal.mul_inv_cancel hc0 hct, one_mul]
  exact ⟨κ, by simpa [hcondEq] using hκfinal⟩

section

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]
  [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {μ : Measure S}
  [μ.IsBoundedlyFinite] [NullSingletonClass μ]

/-- [kallenberg2021], Theorem 15.14 (i) and closing sentence: for a nonzero diffuse measure `μ`
finite on bounded sets and a simple point process `ξ`, symmetry under `μ`, the mixed Poisson or
mixed binomial representation, and dependence of the one-dimensional laws only on `μ B` (for all or
for bounded measurable sets) are equivalent. -/
theorem isSymmetricUnder_tfae_of_simple (hμ : μ ≠ 0) (hξ : IsPointProcess ξ P)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) :
    [IsSymmetricUnder ξ μ P,
      (∃ α : Ω → ℝ≥0, IsMixedPoissonProcess ξ μ α P) ∨
        ∃ κ : Ω → ℕ, IsMixedBinomialProcess ξ ((μ Set.univ)⁻¹ • μ) κ P,
      ∀ B B', MeasurableSet B → MeasurableSet B' → μ B = μ B' →
        IdentDistrib (fun ω ↦ ξ ω B) (fun ω ↦ ξ ω B') P P,
      ∀ B B', MeasurableSet B → Bornology.IsBounded B → MeasurableSet B' → Bornology.IsBounded B' → μ B = μ B' →
        IdentDistrib (fun ω ↦ ξ ω B) (fun ω ↦ ξ ω B') P P].TFAE := by
  refine isSymmetricUnder_tfae_of_simple_of_imp hξ hs ?_ ?_
  · intro htop hsym
    exact exists_isMixedPoissonProcess_of_isSymmetricUnder_of_univ_eq_top hμ hξ hs htop hsym
  · intro hfin hsym
    exact exists_isMixedBinomialProcess_of_isSymmetricUnder_of_univ_lt_top hμ hξ hs hfin hsym

/-- [kallenberg2021], Theorem 15.14 (i), depending on whether `μ S` is infinite or finite: a simple
`μ`-symmetric process is mixed Poisson based on `μ` when `μ S = ∞`, and mixed binomial based on
`(μ S)⁻¹ • μ` when `μ S < ∞`. -/
theorem isSymmetricUnder_iff_of_simple (hμ : μ ≠ 0) (hξ : IsPointProcess ξ P)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) :
    (μ Set.univ = ∞ → (IsSymmetricUnder ξ μ P ↔ ∃ α : Ω → ℝ≥0, IsMixedPoissonProcess ξ μ α P)) ∧
      (μ Set.univ < ∞ →
        (IsSymmetricUnder ξ μ P ↔ ∃ κ : Ω → ℕ, IsMixedBinomialProcess ξ ((μ Set.univ)⁻¹ • μ) κ P)) := by
  refine isSymmetricUnder_iff_of_simple_of_imp hξ hs ?_ ?_
  · intro htop hsym
    exact exists_isMixedPoissonProcess_of_isSymmetricUnder_of_univ_eq_top hμ hξ hs htop hsym
  · intro hfin hsym
    exact exists_isMixedBinomialProcess_of_isSymmetricUnder_of_univ_lt_top hμ hξ hs hfin hsym

end

end Kallenberg.Internal.PointProcesses
