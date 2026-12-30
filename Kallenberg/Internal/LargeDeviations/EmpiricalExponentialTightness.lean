/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.LargeDeviations.LargeDeviationEmpiricalDistributions
public import Kallenberg.Internal.LargeDeviations.LargeDeviationExponentialMoments
public import Kallenberg.Internal.LargeDeviations.ExponentialRateCalculus
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Tight

/-! # Auxiliary results: Exponential tightness of empirical distributions

Lemmas for the proofs of the statements of `Kallenberg.LargeDeviations.EmpiricalDistributions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory TopologicalSpace Classical
open scoped BoundedContinuousFunction ENNReal NNReal RealInnerProductSpace Topology

namespace Kallenberg.Internal.LargeDeviations

private lemma empiricalDistribution_apply_eq_sum {S : Type*} [MeasurableSpace S]
    (x : ℕ → S) (n : ℕ) (B : Set S) :
    ((empiricalDistribution x n : ProbabilityMeasure S) B : ℝ≥0∞) =
      ((n : ℝ≥0∞) + 1)⁻¹ * ∑ j ∈ Finset.range (n + 1), Measure.dirac (x j) B := by
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  change (((n : ℝ≥0∞) + 1)⁻¹ • ∑ j ∈ Finset.range (n + 1), Measure.dirac (x j)) B = _
  rw [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]

private lemma empiricalDistribution_apply_eq_sum_real {S : Type*} [MeasurableSpace S]
    (x : ℕ → S) (n : ℕ) {B : Set S} (hB : MeasurableSet B) :
    (((empiricalDistribution x n : ProbabilityMeasure S) B : ℝ≥0) : ℝ) =
      (((n : ℝ) + 1)⁻¹) *
        ∑ j ∈ Finset.range (n + 1), B.indicator (fun _ => (1 : ℝ)) (x j) := by
  have h := congrArg ENNReal.toReal (empiricalDistribution_apply_eq_sum x n B)
  rw [ENNReal.toReal_mul] at h
  have hfin : ∀ j ∈ Finset.range (n + 1), Measure.dirac (x j) B ≠ ∞ := by
    intro j _
    rw [Measure.dirac_apply' _ hB]
    classical
    by_cases hx : x j ∈ B <;> simp [hx]
  rw [ENNReal.toReal_sum hfin] at h
  have h1 : (ENNReal.toReal ((n : ℝ≥0∞) + 1)⁻¹) = ((n : ℝ) + 1)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top]
    simp
  have h2 : ∀ j ∈ Finset.range (n + 1), ENNReal.toReal (Measure.dirac (x j) B) =
      B.indicator (fun _ => (1 : ℝ)) (x j) := by
    intro j _
    rw [Measure.dirac_apply' _ hB]
    by_cases hx : x j ∈ B
    · simp [hx]
    · simp [hx]
  simp only [ENNReal.coe_toReal, h1] at h
  rw [h, Finset.sum_congr rfl h2]

private lemma lintegral_if_mem_eq {S : Type*} [MeasurableSpace S] {μ : Measure S}
    {B : Set S} (hB : MeasurableSet B) (c : ℝ≥0∞) :
    ∫⁻ x, (if x ∈ B then c else 1) ∂μ = c * μ B + μ Bᶜ := by
  have h_eq : (fun x : S => (if x ∈ B then c else 1 : ℝ≥0∞)) =
      B.indicator (fun _ => c) + Bᶜ.indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext x
    by_cases hx : x ∈ B <;> simp [hx]
  rw [h_eq]
  change ∫⁻ x, B.indicator (fun _ => c) x + Bᶜ.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ = _
  rw [lintegral_add_left (measurable_const.indicator hB)]
  rw [lintegral_indicator_const hB, lintegral_indicator_const hB.compl]
  simp

private lemma lintegral_if_mem_le_exp_one {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] {B : Set S} (hB : MeasurableSet B) {lam : ℝ}
    (hp : μ B ≤ ENNReal.ofReal (Real.exp (-lam))) :
    ∫⁻ x, (if x ∈ B then ENNReal.ofReal (Real.exp lam) else 1) ∂μ ≤
      ENNReal.ofReal (Real.exp 1) := by
  rw [lintegral_if_mem_eq hB]
  have hcp : ENNReal.ofReal (Real.exp lam) * μ B ≤ 1 := by
    calc
      ENNReal.ofReal (Real.exp lam) * μ B
          ≤ ENNReal.ofReal (Real.exp lam) * ENNReal.ofReal (Real.exp (-lam)) := by gcongr
      _ = ENNReal.ofReal (Real.exp lam * Real.exp (-lam)) := by
            rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ = ENNReal.ofReal (Real.exp (lam + -lam)) := by rw [← Real.exp_add]
      _ = 1 := by simp
  have hcompl : μ Bᶜ ≤ 1 := by
    calc μ Bᶜ ≤ μ Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have htwo : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp 1) := by
    rw [← ENNReal.ofReal_ofNat 2]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [Real.add_one_le_exp 1]
  calc
    ENNReal.ofReal (Real.exp lam) * μ B + μ Bᶜ ≤ 1 + 1 := add_le_add hcp hcompl
    _ = 2 := by norm_num
    _ ≤ ENNReal.ofReal (Real.exp 1) := htwo

/-- Chernoff's bound for the mass that an empirical distribution gives to a set `B` with
`μ B ≤ exp (-λ)`. -/
private lemma measure_empiricalDistribution_gt_le {S Ω : Type*} [MeasurableSpace S] {m : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : ℕ → Ω → S} {μ : Measure S} [IsProbabilityMeasure μ]
    (hξ : iIndepFun ξ P) (hμ : ∀ j, HasLaw (ξ j) μ P)
    {B : Set S} (hB : MeasurableSet B) {lam : ℝ} (hlam : 0 ≤ lam)
    (hp : μ B ≤ ENNReal.ofReal (Real.exp (-lam)))
    (n : ℕ) {δ : ℝ} :
    P {ω | δ < (((empiricalDistribution (fun j ↦ ξ j ω) n : ProbabilityMeasure S) B : ℝ≥0) : ℝ)} ≤
      ENNReal.ofReal (Real.exp ((1 - lam * δ) * ((n : ℝ) + 1))) := by
  have hL : cumulantFunctional μ (fun s ↦ lam * B.indicator (fun _ ↦ (1 : ℝ)) s) ≤ ((1 : ℝ) : EReal) := by
    rw [cumulantFunctional, ← Real.log_exp 1, ← ENNReal.log_ofReal_of_pos (Real.exp_pos 1), ENNReal.log_le_log_iff]
    refine (lintegral_congr fun s ↦ ?_).trans_le (lintegral_if_mem_le_exp_one hB hp)
    by_cases hs : s ∈ B <;> simp [hs]
  refine (measure_mono fun ω hω ↦ ?_).trans ((measure_le_sum_le_exp hξ hμ ((measurable_const.indicator hB).const_mul lam) hL
    (lam * δ) (n + 1)).trans_eq ?_)
  · rw [Set.mem_ofPred_eq, empiricalDistribution_apply_eq_sum_real _ n hB, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at hω
    rw [Set.mem_ofPred_eq, ← Finset.mul_sum, Nat.cast_add_one]
    calc ((n : ℝ) + 1) * (lam * δ) = lam * (δ * (n + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hω.le hlam
  · rw [Nat.cast_add_one, mul_comm]

private lemma measurable_probabilityMeasure_apply {S : Type*} [MeasurableSpace S]
    {B : Set S} (hB : MeasurableSet B) :
    Measurable (fun ν : ProbabilityMeasure S => ν B) := by
  rw [← measurable_coe_nnreal_ennreal_iff]
  have h : (fun ν : ProbabilityMeasure S => ((ν B : ℝ≥0) : ℝ≥0∞)) =
      fun ν : ProbabilityMeasure S => (ν : Measure S) B := by
    funext ν
    exact ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure ν B
  rw [h]
  exact (Measure.measurable_coe hB).comp measurable_subtype_coe

section Sanov
variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
  {ξ : ℕ → Ω → S} {μ : Measure S}

/-- [kallenberg2021], Lemma 24.17: the empirical distributions of Theorem 24.15 are exponentially
tight in the space of probability measures. -/
theorem isExponentiallyTight_empiricalDistribution [PolishSpace S] (hξ : iIndepFun ξ P)
    (hμ : ∀ n, HasLaw (ξ n) μ P) :
    IsExponentiallyTight (fun n ↦ P.map fun ω ↦ empiricalDistribution (fun k ↦ ξ k ω) n) (fun n ↦ ((n : ℝ) + 1)⁻¹) atTop := by
  have hP : IsProbabilityMeasure P := hξ.isProbabilityMeasure
  have hμprob : IsProbabilityMeasure μ := (hμ 0).isProbabilityMeasure_iff.mp inferInstance
  have hmeas : ∀ n, AEMeasurable (fun ω : Ω => empiricalDistribution (fun k => ξ k ω) n) P :=
    aemeasurable_empiricalDistribution fun k => (hμ k).aemeasurable
  rw [IsExponentiallyTight, iInf_eq_bot]
  intro b hb
  obtain ⟨y, -, hyb⟩ := EReal.exists_between_coe_real hb
  let r : ℝ := max 1 (-y + 1)
  have hr1 : 1 ≤ r := le_max_left _ _
  have hneg_lt : ((-r : ℝ) : EReal) < b := by
    have hle : -r ≤ y - 1 := by
      have : -y + 1 ≤ r := le_max_right _ _
      linarith
    have hlt : (-r : ℝ) < y := by linarith
    calc ((-r : ℝ) : EReal) < (y : EReal) := by
          exact_mod_cast hlt
      _ < b := hyb
  -- choose compact sets
  let lam : ℕ → ℝ := fun k => (2 : ℝ) ^ (k + 1) * (r * ((k + 1 : ℕ) : ℝ) + 1)
  have hC_exists : ∀ k : ℕ, ∃ C : Set S, IsCompact C ∧ μ Cᶜ ≤ ENNReal.ofReal (Real.exp (-(lam k))) := by
    intro k
    have htight : IsTightMeasureSet ({μ} : Set (Measure S)) := isTightMeasureSet_singleton
    have hε : 0 < ENNReal.ofReal (Real.exp (-(lam k))) := ENNReal.ofReal_pos.2 (Real.exp_pos _)
    obtain ⟨C, hCcomp, hCmeas⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight) _ hε
    exact ⟨C, hCcomp, hCmeas μ (Set.mem_singleton μ)⟩
  choose C hC_compact hC_measure using hC_exists
  have hC_closed : ∀ k, IsClosed (C k) := fun k => (hC_compact k).isClosed
  let u : ℕ → ℝ≥0 := fun k => (2 : ℝ≥0)⁻¹ ^ (k + 1)
  have hu : Tendsto u atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ≥0)⁻¹) (by norm_num) (by norm_num)
    exact h.comp (tendsto_add_atTop_nat 1)
  let Kset : Set (ProbabilityMeasure S) := {ν | ∀ k, ν (C k)ᶜ ≤ u k}
  have hKset_compact : IsCompact Kset := by
    refine isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le (E := S) hu hC_compact (Or.inl inferInstance)
  have hKset_meas : MeasurableSet Kset := by
    have hKset_eq : Kset = ⋂ k : ℕ, {ν : ProbabilityMeasure S | ν (C k)ᶜ ≤ u k} := by
      ext ν
      simp [Kset]
    rw [hKset_eq]
    refine MeasurableSet.iInter fun k => ?_
    exact measurableSet_le (measurable_probabilityMeasure_apply (hC_closed k).measurableSet.compl) measurable_const
  have hKset_compl_meas : MeasurableSet Ksetᶜ := hKset_meas.compl
  -- bound for each n
  have hbound : ∀ n : ℕ,
      (P.map (fun ω => empiricalDistribution (fun k => ξ k ω) n)) Ksetᶜ ≤
        (2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-r * ((n : ℝ) + 1))) := by
    intro n
    let δ : ℕ → ℝ := fun k => ((u k : ℝ≥0) : ℝ)
    have hpre : (fun ω : Ω => empiricalDistribution (fun k => ξ k ω) n) ⁻¹' Ksetᶜ =
        ⋃ k : ℕ, {ω | δ k < (((empiricalDistribution (fun j ↦ ξ j ω) n : ProbabilityMeasure S) (C k)ᶜ : ℝ≥0) : ℝ)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, Kset, not_forall, not_le, δ]
      constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
      · exact NNReal.coe_lt_coe.mpr hk
      · exact NNReal.coe_lt_coe.mp hk
    have hδ_eq : ∀ k, δ k = ((1 / 2 : ℝ) ^ (k + 1)) := by
      intro k
      simp [δ, u]
    have hlam_mul : ∀ k, lam k * δ k = r * ((k + 1 : ℕ) : ℝ) + 1 := by
      intro k
      have hpow : (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) = 1 := by
        rw [← mul_pow]
        norm_num
      rw [hδ_eq k]
      simp only [lam]
      calc
        (2 : ℝ) ^ (k + 1) * (r * ((k + 1 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (k + 1)
            = ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1)) * (r * ((k + 1 : ℕ) : ℝ) + 1) := by ring
        _ = r * ((k + 1 : ℕ) : ℝ) + 1 := by rw [hpow, one_mul]
    have hterm : ∀ k : ℕ,
        P {ω : Ω | δ k < (((empiricalDistribution (fun j ↦ ξ j ω) n : ProbabilityMeasure S) (C k)ᶜ : ℝ≥0) : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-r * ((k + 1 : ℕ) : ℝ) * ((n : ℝ) + 1))) := by
      intro k
      have hlam_nonneg : 0 ≤ lam k := by
        simp only [lam]
        positivity
      have h := measure_empiricalDistribution_gt_le hξ hμ
        (B := (C k)ᶜ) (hC_closed k).measurableSet.compl hlam_nonneg (hC_measure k) n (δ := δ k)
      convert h using 2
      rw [hlam_mul k]
      ring_nf
    have hbase : (P.map (fun ω => empiricalDistribution (fun k => ξ k ω) n)) Ksetᶜ ≤
        ∑' k : ℕ, ENNReal.ofReal (Real.exp (-r * ((k + 1 : ℕ) : ℝ) * ((n : ℝ) + 1))) := by
      rw [Measure.map_apply_of_aemeasurable (hmeas n) hKset_compl_meas, hpre]
      calc
        P (⋃ k : ℕ, {ω | δ k < (((empiricalDistribution (fun j ↦ ξ j ω) n : ProbabilityMeasure S) (C k)ᶜ : ℝ≥0) : ℝ)})
            ≤ ∑' k : ℕ, P {ω | δ k < (((empiricalDistribution (fun j ↦ ξ j ω) n : ProbabilityMeasure S) (C k)ᶜ : ℝ≥0) : ℝ)} :=
              measure_iUnion_le _
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp (-r * ((k + 1 : ℕ) : ℝ) * ((n : ℝ) + 1))) := by
              refine ENNReal.tsum_le_tsum hterm
    refine hbase.trans ?_
    let q : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-r * ((n : ℝ) + 1)))
    have hterm_q : ∀ k : ℕ, ENNReal.ofReal (Real.exp (-r * ((k + 1 : ℕ) : ℝ) * ((n : ℝ) + 1))) = q ^ (k + 1) := by
      intro k
      simp only [q]
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le]
      congr 1
      rw [← Real.exp_nat_mul]
      congr 1
      ring_nf
    have hsum_eq : (∑' k : ℕ, ENNReal.ofReal (Real.exp (-r * ((k + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)))) =
        ∑' k : ℕ, q ^ (k + 1) := by
      refine tsum_congr fun k => hterm_q k
    rw [hsum_eq]
    have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hrN : r * ((n : ℝ) + 1) ≥ 1 := by nlinarith
    have hq_real : Real.exp (-r * ((n : ℝ) + 1)) ≤ (1 / 2 : ℝ) := by
      have hexp_le : Real.exp (-r * ((n : ℝ) + 1)) ≤ Real.exp (-1 : ℝ) := by
        refine Real.exp_le_exp.mpr ?_
        linarith
      have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have hinv : Real.exp (-1 : ℝ) = (Real.exp 1)⁻¹ := Real.exp_neg 1
      rw [hinv] at hexp_le
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      calc
        Real.exp (-r * ((n : ℝ) + 1)) ≤ (Real.exp 1)⁻¹ := hexp_le
        _ ≤ (1 / 2 : ℝ) := by
          rw [one_div]
          exact inv_anti₀ (by norm_num) htwo
    have hq_le : q ≤ (2⁻¹ : ℝ≥0∞) := by
      have hhalf : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num]
        rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num
      rw [hhalf]
      exact ENNReal.ofReal_le_ofReal hq_real
    have hsum_le : (∑' k : ℕ, q ^ (k + 1)) ≤ ∑' k : ℕ, q * (2⁻¹ : ℝ≥0∞) ^ k := by
      refine ENNReal.tsum_le_tsum fun k => ?_
      rw [pow_succ']
      gcongr
    refine hsum_le.trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    rw [mul_comm]
  -- limsup bound
  have hspeed : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) := by
    have h := tendsto_inv_natCast_nhdsGT_zero
    -- need shift by 1
    have h' : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
      h.comp (tendsto_add_atTop_nat 1)
    simpa [Nat.cast_add, Nat.cast_one] using h'
  have hlim : limsup (fun n : ℕ => ((((n : ℝ) + 1)⁻¹ : ℝ) : EReal) *
      ENNReal.log ((P.map fun ω ↦ empiricalDistribution (fun k ↦ ξ k ω) n) Ksetᶜ)) atTop ≤ ((-r : ℝ) : EReal) := by
    refine limsup_mul_log_le_of_eventually_le (a := fun n : ℕ => (P.map fun ω ↦ empiricalDistribution (fun k ↦ ξ k ω) n) Ksetᶜ)
      (C := 2) hspeed ENNReal.ofNat_ne_top ?_
    filter_upwards with n
    rw [div_inv_eq_mul]
    exact hbound n
  refine ⟨Kset, ?_⟩
  refine lt_of_le_of_lt ?_ hneg_lt
  refine (iInf_le _ hKset_compact).trans hlim

end Sanov
end Kallenberg.Internal.LargeDeviations

