/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsDecomposition
public import Kallenberg.Internal.Semimartingales.FirstMomentNormComparison
public import Kallenberg.Internal.Semimartingales.MartingaleIntegrandClass
public import Kallenberg.Internal.Semimartingales.IntegralBracketJumpIdentities
public import Kallenberg.Internal.Semimartingales.StoppedCovariation
public import Kallenberg.Internal.StochasticCalculus.RunningSupremum
public import Kallenberg.Internal.StochasticCalculus.LocalMartingaleStopping
public import Kallenberg.Internal.Semimartingales.LocalMartingales
public import Kallenberg.Internal.Semimartingales.StoppedPaths
public import Kallenberg.Internal.StochasticCalculus.IntegralReduction
public import Kallenberg.Internal.StochasticCalculus.MartingaleExitEstimates

/-! # The continuity property (i) of the integral

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.LocalMartingaleIntegral`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
open Kallenberg.Internal.StochasticCalculus

universe u

namespace Kallenberg.Internal.Semimartingales

/-! ### Elementary deterministic helpers -/

private lemma rpow_half_sq (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_two]
  rw [← ENNReal.rpow_mul]
  norm_num

private lemma rpow_half_mul_self (x : ℝ≥0∞) : x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x := by
  have h := ENNReal.rpow_add_of_nonneg (x := x) (y := 1 / 2) (z := 1 / 2) (by norm_num) (by norm_num)
  rw [← h]
  norm_num

private lemma tendstoInMeasure_zero_rpow_half {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Z : ℕ → Ω → ℝ≥0∞}
    (hZ : TendstoInMeasure P Z atTop (fun _ => 0)) :
    TendstoInMeasure P (fun n ω => Z n ω ^ (1 / 2 : ℝ)) atTop (fun _ => 0) := by
  rw [tendstoInMeasure_zero_iff] at hZ ⊢
  intro ε hε
  by_cases hεtop : ε = ⊤
  · subst ε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hZ 1 (by norm_num))
      (fun _ => zero_le) ?_
    intro n
    refine measure_mono fun ω hω => ?_
    have htop : Z n ω ^ (1 / 2 : ℝ) = ⊤ := top_unique hω
    have hZtop : Z n ω = ⊤ := (ENNReal.rpow_eq_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 htop
    change (1 : ℝ≥0∞) ≤ Z n ω
    rw [hZtop]
    exact le_top
  · have hε2 : 0 < ε ^ 2 := ENNReal.pow_pos hε 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hZ (ε ^ 2) hε2)
      (fun _ => zero_le) ?_
    intro n
    refine measure_mono fun ω hω => ?_
    have hmul : ε * ε ≤ (Z n ω ^ (1 / 2 : ℝ)) * (Z n ω ^ (1 / 2 : ℝ)) := mul_le_mul' hω hω
    change ε ^ 2 ≤ Z n ω
    simpa only [sq, rpow_half_mul_self] using hmul

private lemma increasingIntegral_sq_le_of_abs_le {Ω : Type*} {W V : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Ω → ℝ}
    {ω : Ω} (hWV : ∀ s : ℝ≥0, 0 < s → |W s ω| ≤ V s ω) (t : ℝ≥0) :
    increasingIntegral (fun s ω => ‖W s ω‖ₑ ^ 2) Q t ω ≤
      increasingIntegral (fun s ω => ‖V s ω‖ₑ ^ 2) Q t ω := by
  rw [increasingIntegral, increasingIntegral]
  refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
  have hWV' : |W s ω| ≤ V s ω := hWV s hs.1
  have hVnonneg : 0 ≤ V s ω := (abs_nonneg (W s ω)).trans hWV'
  have h1 : ‖W s ω‖ₑ ≤ ‖V s ω‖ₑ := by
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal hVnonneg]
    exact ENNReal.ofReal_le_ofReal hWV'
  calc ‖W s ω‖ₑ ^ 2 = ‖W s ω‖ₑ ^ (2 : ℝ) := (ENNReal.rpow_two _).symm
    _ ≤ ‖V s ω‖ₑ ^ (2 : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)
    _ = ‖V s ω‖ₑ ^ 2 := ENNReal.rpow_two _

private lemma runningSup_zero {Ω : Type*} (M : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    runningSup M 0 ω = ‖M 0 ω‖ₑ := by
  simp only [runningSup]
  refine le_antisymm (iSup_le fun s => iSup_le fun hs => ?_)
    (le_iSup_of_le (0 : ℝ≥0) (le_iSup_of_le le_rfl le_rfl))
  have h : s = 0 := le_antisymm hs zero_le
  rw [h]

private lemma terminalValue_stoppedProcess_le_of_eq
    {Ω : Type*} {R : ℝ≥0 → Ω → ℝ} {ω : Ω} {τ : Ω → WithTop ℝ≥0} {t : ℝ≥0}
    (hτle : τ ω ≤ (t : WithTop ℝ≥0))
    {A : ℝ≥0 → ℝ≥0∞}
    (hEq : ∀ u : ℝ≥0, ENNReal.ofReal (R u ω) = A u)
    {B : ℝ≥0 → ℝ≥0∞}
    (hAB : ∀ u : ℝ≥0, (u : WithTop ℝ≥0) ≤ τ ω → A u ≤ B u)
    (hBmono : ∀ u v : ℝ≥0, u ≤ v → B u ≤ B v) :
    terminalValue (stoppedProcess R τ) ω ≤ B t := by
  simp only [terminalValue]
  refine iSup_le fun s => ?_
  set u : ℝ≥0 := (min (s : WithTop ℝ≥0) (τ ω)).untopA with hu
  have huτ : (u : WithTop ℝ≥0) ≤ τ ω := by
    rw [hu, coe_untopA_min]
    exact min_le_right _ _
  have hut : u ≤ t := by
    refine WithTop.coe_le_coe.1 ?_
    rw [hu, coe_untopA_min]
    exact (min_le_right _ _).trans hτle
  have hstopped : stoppedProcess R τ s ω = R u ω := by
    simp only [stoppedProcess]
    rw [← hu]
  rw [hstopped, hEq]
  exact (hAB u huτ).trans (hBmono u t hut)

private lemma exists_subseq_tendsto_zero_of_tendstoInMeasure_zero
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {Z : ℕ → Ω → ℝ≥0∞}
    (hZ : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun n => P {ω | ε ≤ Z n ω}) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P, Tendsto (fun k => Z (ns k) ω) atTop (𝓝 0) := by
  have hε : ∀ k : ℕ, ∃ N : ℕ,
      ∀ n ≥ N, P {ω | (2 : ℝ≥0∞)⁻¹ ^ k ≤ Z n ω} ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
    intro k
    have hpos : 0 < (2 : ℝ≥0∞)⁻¹ ^ k := ENNReal.pow_pos (by norm_num) k
    have h := hZ ((2 : ℝ≥0∞)⁻¹ ^ k) hpos
    rw [ENNReal.tendsto_atTop_zero] at h
    exact h ((2 : ℝ≥0∞)⁻¹ ^ k) hpos
  choose N hN using hε
  let ns : ℕ → ℕ := Nat.rec (N 0) (fun k prev => max (N (k + 1)) (prev + 1))
  have hns_mono : StrictMono ns := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    exact lt_of_lt_of_le (Nat.lt_succ_self (ns k)) (le_max_right _ _)
  have hns_ge : ∀ k, N k ≤ ns k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact le_max_left _ _
  let S : ℕ → Set Ω := fun k => {ω | (2 : ℝ≥0∞)⁻¹ ^ k ≤ Z (ns k) ω}
  have hS_bound : ∀ k, P (S k) ≤ (2 : ℝ≥0∞)⁻¹ ^ k := fun k => hN k (ns k) (hns_ge k)
  have hsum_le : (∑' k : ℕ, P (S k)) ≤ (2 : ℝ≥0∞) := by
    calc (∑' k : ℕ, P (S k)) ≤ ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ k := ENNReal.tsum_le_tsum hS_bound
      _ = 2 := ENNReal.tsum_geometric_two
  have hsum_ne_top : (∑' k : ℕ, P (S k)) ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) hsum_le
  have hlimsup_null : P (limsup S atTop) = 0 := measure_limsup_atTop_eq_zero hsum_ne_top
  refine ⟨ns, hns_mono, ?_⟩
  have hae : ∀ᵐ ω ∂P, ω ∉ limsup S atTop := by
    rw [ae_iff]
    simpa using hlimsup_null
  filter_upwards [hae] with ω hω
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨K, hK⟩ := ENNReal.exists_inv_two_pow_lt hε.ne'
  have hω' : ¬ ∃ᶠ k in atTop, ω ∈ S k := by
    rwa [← Filter.mem_limsup_iff_frequently_mem]
  have h_not : ∀ᶠ k in atTop, ω ∉ S k := Filter.not_frequently.1 hω'
  filter_upwards [h_not, Filter.Ici_mem_atTop K] with k hnk hkK
  have hlt : Z (ns k) ω < (2 : ℝ≥0∞)⁻¹ ^ k := not_le.1 hnk
  have hpow : (2 : ℝ≥0∞)⁻¹ ^ k ≤ (2 : ℝ≥0∞)⁻¹ ^ K :=
    pow_le_pow_right_of_le_one' (by norm_num : (2 : ℝ≥0∞)⁻¹ ≤ 1) hkK
  exact (hlt.trans_le hpow).le.trans hK.le

private lemma tendsto_lintegral_zero_of_tendstoInMeasure_le
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {Y Z : ℕ → Ω → ℝ≥0∞} {B : Ω → ℝ≥0∞}
    (hYmeas : ∀ n, AEMeasurable (Y n) P)
    (hYZ : ∀ n, Y n ≤ᵐ[P] Z n)
    (hYH : ∀ n, Y n ≤ᵐ[P] B)
    (hB : ∫⁻ ω, B ω ∂P < ∞)
    (hZ : TendstoInMeasure P Z atTop (fun _ => 0)) :
    Tendsto (fun n => ∫⁻ ω, Y n ω ∂P) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hZ_ns : TendstoInMeasure P (fun k => Z (ns k)) atTop (fun _ => 0) := hZ.comp hns
  obtain ⟨ms, -, hms_ae⟩ := exists_subseq_tendsto_zero_of_tendstoInMeasure_zero
    (m := m) (P := P) (Z := fun k => Z (ns k)) ((tendstoInMeasure_zero_iff (fun k => Z (ns k))).1 hZ_ns)
  refine ⟨ms, ?_⟩
  have hYZ_ae : ∀ᵐ ω ∂P, ∀ n, Y n ω ≤ Z n ω := ae_all_iff.2 hYZ
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun k => Y (ns (ms k)) ω) atTop (𝓝 0) := by
    filter_upwards [hms_ae, hYZ_ae] with ω hZlim hYZω
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hZlim
      (fun _ => zero_le) (fun k => hYZω (ns (ms k)))
  have hlim_int : Tendsto (fun k => ∫⁻ ω, Y (ns (ms k)) ω ∂P) atTop (𝓝 0) := by
    have h := tendsto_lintegral_of_dominated_convergence' (μ := P) (bound := B)
      (F := fun k ω => Y (ns (ms k)) ω) (f := fun _ => 0)
      (fun k => hYmeas (ns (ms k))) (fun k => hYH (ns (ms k))) (ne_of_lt hB) hlim_ae
    simpa using h
  exact hlim_int

/-- For a localizing sequence `σ`, the probability of `{σ_k < t}` tends to `0`. -/
private lemma tendsto_measure_stoppingTime_lt {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
    {σ : ℕ → Ω → WithTop ℝ≥0} (hσ : IsLocalizingSequence 𝓕 σ P) (t : ℝ≥0) :
    Tendsto (fun k => P {ω | σ k ω < (t : WithTop ℝ≥0)}) atTop (𝓝 0) := by
  let N : Set Ω := {ω | ¬ Monotone fun k => σ k ω} ∪ {ω | ¬ Tendsto (fun k => σ k ω) atTop (𝓝 ⊤)}
  have hN1 : P {ω | ¬ Monotone fun k => σ k ω} = 0 := ae_iff.1 hσ.mono
  have hN2 : P {ω | ¬ Tendsto (fun k => σ k ω) atTop (𝓝 ⊤)} = 0 := ae_iff.1 hσ.tendsto_top
  have hN : P N = 0 := by
    refine le_antisymm ?_ zero_le
    calc P N ≤ P {ω | ¬ Monotone fun k => σ k ω} + P {ω | ¬ Tendsto (fun k => σ k ω) atTop (𝓝 ⊤)} :=
          measure_union_le _ _
      _ = 0 := by rw [hN1, hN2, add_zero]
  let B : ℕ → Set Ω := fun k => {ω | σ k ω < (t : WithTop ℝ≥0)} ∩ Nᶜ
  have hB_null : ∀ k, NullMeasurableSet (B k) P := by
    intro k
    exact NullMeasurableSet.inter (μ := P)
      (((𝓕.le t) _ ((hσ.isStoppingTime k).measurableSet_lt t)).nullMeasurableSet)
      (NullMeasurableSet.of_null hN).compl
  have hB_anti : Antitone B := by
    intro k l hkl ω hω
    have hnotN : ω ∉ N := hω.2
    have hmono : Monotone fun k => σ k ω := by
      by_contra h
      exact hnotN (Or.inl h)
    exact ⟨lt_of_le_of_lt (hmono hkl) hω.1, hω.2⟩
  have hB_inter : (⋂ k, B k) = ∅ := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro h
    have hnotN : ω ∉ N := (h 0).2
    have htop : Tendsto (fun k => σ k ω) atTop (𝓝 ⊤) := by
      by_contra h
      exact hnotN (Or.inr h)
    obtain ⟨k, hk⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
    exact absurd hk (not_lt.2 (le_of_lt (h k).1))
  have hB_tend : Tendsto (fun k => P (B k)) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop hB_null hB_anti ⟨0, measure_ne_top P (B 0)⟩
    rw [hB_inter, measure_empty] at h
    simpa only [Function.comp_def] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB_tend
    (fun _ => zero_le) fun k => ?_
  calc P {ω | σ k ω < (t : WithTop ℝ≥0)}
      ≤ P (B k ∪ N) := measure_mono fun ω hω => by
        by_cases hNω : ω ∈ N
        · exact Or.inr hNω
        · exact Or.inl ⟨hω, hNω⟩
    _ ≤ P (B k) + P N := measure_union_le _ _
    _ = P (B k) := by rw [hN, add_zero]

/-! ### Main theorem -/

/-- [kallenberg2021], Theorem 20.13 (i): let `V` be in `L(M)` and let `W n` be predictable processes
with `|W n| ≤ V`, outside one null set, at all times `s > 0`. Then the `W n` are in `L(M)`, and for
every `t`, if `(W n² · [M])_t → 0` in probability, then `(W n · M)*_t → 0` in probability. -/
theorem tendstoInMeasure_runningSup_localMartingaleIntegral
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous]
    (h𝓕 : 𝓕.IsCompleteFor P) {M V Q : ℝ≥0 → Ω → ℝ}
    {W : ℕ → ℝ≥0 → Ω → ℝ} (hM : IsLocalMartingale 𝓕 P M)
    (hV : IsPredictableMartingaleIntegrand 𝓕 P M V) (hQ : IsOptionalCovariation 𝓕 P M M Q)
    (hW : ∀ n, IsPredictableProcess 𝓕 P (W n))
    (hbound : ∀ᵐ ω ∂P, ∀ n, ∀ s : ℝ≥0, 0 < s → |W n s ω| ≤ V s ω) :
    (∀ n, IsPredictableMartingaleIntegrand 𝓕 P M (W n)) ∧
      ∀ J : ℕ → ℝ≥0 → Ω → ℝ, (∀ n, IsLocalMartingaleIntegral 𝓕 P M (W n) (J n)) → ∀ t : ℝ≥0,
        TendstoInMeasure P (fun n => increasingIntegral (fun s ω => ‖W n s ω‖ₑ ^ 2) Q t) atTop (fun _ => 0) →
          TendstoInMeasure P (fun n => runningSup (J n) t) atTop (fun _ => 0) := by
  obtain ⟨-, σ, hσ, hVfin⟩ :=
    ((isPredictableMartingaleIntegrand_iff_and_of_isLocallyBoundedPredictable h𝓕 hM hQ V).1).mp hV
  constructor
  · intro n
    refine ((isPredictableMartingaleIntegrand_iff_and_of_isLocallyBoundedPredictable h𝓕 hM hQ (W n)).1).2
      ⟨hW n, σ, hσ, fun k => ?_⟩
    have hcomp : ∀ᵐ ω ∂P,
        (⨆ (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) ≤ σ k ω),
          increasingIntegral (fun s ω => ‖W n s ω‖ₑ ^ 2) Q s ω ^ (1 / 2 : ℝ)) ≤
        (⨆ (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) ≤ σ k ω),
          increasingIntegral (fun s ω => ‖V s ω‖ₑ ^ 2) Q s ω ^ (1 / 2 : ℝ)) := by
      filter_upwards [hbound] with ω hω
      refine iSup_le fun s => iSup_le fun hs => ?_
      calc increasingIntegral (fun s ω => ‖W n s ω‖ₑ ^ 2) Q s ω ^ (1 / 2 : ℝ)
          ≤ increasingIntegral (fun s ω => ‖V s ω‖ₑ ^ 2) Q s ω ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow (increasingIntegral_sq_le_of_abs_le (fun r hr => hω n r hr) s)
              (by norm_num : (0 : ℝ) ≤ 1 / 2)
        _ ≤ ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ σ k ω),
              increasingIntegral (fun s ω => ‖V s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ) :=
            le_iSup₂_of_le s hs le_rfl
    exact (lintegral_mono_ae hcomp).trans_lt (hVfin k)
  · intro J hJ t hlim
    by_cases ht0 : t = 0
    · subst t
      have hae : ∀ᵐ ω ∂P, ∀ n, runningSup (J n) 0 ω = 0 := by
        filter_upwards [ae_all_iff.2 fun n => (hJ n).zero] with ω hω n
        rw [runningSup_zero, hω n, enorm_zero]
      have haeZ : ∀ n, AEMeasurable (fun ω => runningSup (J n) 0 ω) P := fun n =>
        (aemeasurable_const (b := (0 : ℝ≥0∞))).congr (hae.mono fun ω hω => (hω n).symm)
      refine tendstoInMeasure_zero_of_ae haeZ ?_
      filter_upwards [hae] with ω hω
      have hfun : (fun n => runningSup (J n) 0 ω) = fun _ => 0 := by
        funext n
        exact hω n
      rw [hfun]
      exact tendsto_const_nhds
    · have hmain : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ⊤ →
          Tendsto (fun n => P {ω | ε ≤ runningSup (J n) t ω}) atTop (𝓝 0) := by
        intro ε hε hεtop
        let τ : ℕ → Ω → WithTop ℝ≥0 := fun k ω => min (σ k ω) (t : WithTop ℝ≥0)
        have hτ : ∀ k, IsStoppingTime 𝓕 (τ k) := fun k =>
          (hσ.isStoppingTime k).min (isStoppingTime_const 𝓕 t)
        let L : ℕ → ℕ → ℝ≥0 → Ω → ℝ := fun n k => stoppedProcess (J n) (τ k)
        let R : ℕ → ℝ≥0 → Ω → ℝ := fun n => finiteVariationIntegral (fun s ω => W n s ω ^ 2) Q
        let S : ℕ → Ω → ℝ≥0∞ := fun n ω =>
          increasingIntegral (fun s ω => ‖W n s ω‖ₑ ^ 2) Q t ω
        let Mv : ℕ → Ω → ℝ≥0∞ := fun k ω =>
          ⨆ (s : ℝ≥0) (_ : (s : WithTop ℝ≥0) ≤ σ k ω),
            increasingIntegral (fun s ω => ‖V s ω‖ₑ ^ 2) Q s ω ^ (1 / 2 : ℝ)
        have hMv_fin : ∀ k, ∫⁻ ω, Mv k ω ∂P < ∞ := fun k => hVfin k
        have hRcov : ∀ n, IsOptionalCovariation 𝓕 P (J n) (J n) (R n) := fun n =>
          isOptionalCovariation_localMartingaleIntegral_self h𝓕 (hJ n) hQ
        have hRinc : ∀ n, ∀ᵐ ω ∂P, ∀ u : ℝ≥0,
            ENNReal.ofReal (R n u ω) = increasingIntegral (fun s ω => ‖W n s ω‖ₑ ^ 2) Q u ω := fun n =>
          ae_ofReal_finiteVariationIntegral_eq_increasingIntegral h𝓕 (hJ n) hQ
        have hJsemi : ∀ n, IsSemimartingale 𝓕 P (J n) := fun n =>
          (isSemimartingale_of_isOptionalCovariation (hRcov n)).1
        have hRprops : ∀ n, Adapted 𝓕 (R n) ∧ (∀ᵐ ω ∂P, IsCadlag fun s => R n s ω) ∧
            (∀ᵐ ω ∂P, R n 0 ω = 0) ∧ HasLocallyFiniteVariation P (R n) := fun n =>
          (exists_isOptionalCovariation_and_unique h𝓕 (hJsemi n) (hJsemi n)).2.2 (R n) (hRcov n)
        have hRmono : ∀ n, ∀ᵐ ω ∂P, Monotone fun s => R n s ω := fun n =>
          ae_monotone_of_isOptionalCovariation_self h𝓕 (hRcov n)
        have hLlm : ∀ n k, IsLocalMartingale 𝓕 P (L n k) := fun n k =>
          isLocalMartingale_stoppedProcess h𝓕 (hJ n).isLocalMartingale
            ((hJ n).isCadlag.mono fun ω h => h.isRightContinuous) (hτ k)
        have hLcad : ∀ n k, ∀ᵐ ω ∂P, IsCadlag fun s => L n k s ω := by
          intro n k
          filter_upwards [(hJ n).isCadlag] with ω hω
          simpa only [L, stoppedProcess] using
            isCadlag_stoppedPath (x := fun s => J n s ω) (c := τ k ω) hω
        have hL0 : ∀ n k, ∀ᵐ ω ∂P, L n k 0 ω = 0 := fun n k =>
          (hJ n).zero.mono fun ω hω => by
            simp only [L, stoppedProcess_zero_time, hω]
        have hLcov : ∀ n k,
            IsOptionalCovariation 𝓕 P (L n k) (L n k) (stoppedProcess (R n) (τ k)) :=
          fun n k => (isOptionalCovariation_stoppedProcess h𝓕 (hRcov n) (hτ k)).2
        let Y : ℕ → ℕ → Ω → ℝ≥0∞ := fun n k ω =>
          terminalValue (stoppedProcess (R n) (τ k)) ω ^ (1 / 2 : ℝ)
        have hYmeas : ∀ n k, AEMeasurable (Y n k) P := by
          intro n k
          have hP : P.IsComplete := h𝓕.isComplete
          have hAadapted : Adapted 𝓕 (stoppedProcess (R n) (τ k)) :=
            (stronglyAdapted_stoppedProcess_of_rc h𝓕 (hRprops n).1.stronglyAdapted
              ((hRprops n).2.1.mono fun ω h => h.isRightContinuous) (hτ k)).adapted
          have hAmono : ∀ᵐ ω ∂P, Monotone fun s => stoppedProcess (R n) (τ k) s ω :=
            (hRmono n).mono fun ω h => monotone_stoppedProcess h
          exact ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
            (aemeasurable_terminalValue_of_ae_mono (fun s ↦ ((hAadapted s).mono (𝓕.le s) le_rfl).aemeasurable) hAmono)
        have hYZ : ∀ n k, Y n k ≤ᵐ[P] fun ω => S n ω ^ (1 / 2 : ℝ) := by
          intro n k
          filter_upwards [hRinc n, hbound] with ω hRincω hboundω
          have hle : terminalValue (stoppedProcess (R n) (τ k)) ω ≤ S n ω := by
            refine terminalValue_stoppedProcess_le_of_eq (R := R n) (τ := τ k) (t := t)
              (A := fun u => increasingIntegral (fun s ω => ‖W n s ω‖ₑ ^ 2) Q u ω)
              (B := fun u => increasingIntegral (fun s ω => ‖W n s ω‖ₑ ^ 2) Q u ω)
              (hτle := min_le_right _ _) (hEq := hRincω) (fun _ _ => le_rfl)
              (fun u v huv => increasingIntegral_mono_time huv)
          exact ENNReal.rpow_le_rpow hle (by norm_num)
        have hYH : ∀ n k, Y n k ≤ᵐ[P] Mv k := by
          intro n k
          filter_upwards [hRinc n, hbound] with ω hRincω hboundω
          have hle : terminalValue (stoppedProcess (R n) (τ k)) ω ≤ Mv k ω ^ 2 := by
            refine terminalValue_stoppedProcess_le_of_eq (R := R n) (τ := τ k) (t := t)
              (A := fun u => increasingIntegral (fun s ω => ‖W n s ω‖ₑ ^ 2) Q u ω)
              (B := fun _ => Mv k ω ^ 2)
              (hτle := min_le_right _ _) (hEq := hRincω) ?_ (fun _ _ _ => le_rfl)
            intro u huτ
            have huσ : (u : WithTop ℝ≥0) ≤ σ k ω := huτ.trans (min_le_left _ _)
            have hWuV : increasingIntegral (fun s ω => ‖W n s ω‖ₑ ^ 2) Q u ω ≤
                increasingIntegral (fun s ω => ‖V s ω‖ₑ ^ 2) Q u ω :=
              increasingIntegral_sq_le_of_abs_le (fun r hr => hboundω n r hr) u
            have hVuM : increasingIntegral (fun s ω => ‖V s ω‖ₑ ^ 2) Q u ω ^ (1 / 2 : ℝ) ≤ Mv k ω :=
              le_iSup₂_of_le u huσ le_rfl
            calc increasingIntegral (fun s ω => ‖W n s ω‖ₑ ^ 2) Q u ω
                ≤ increasingIntegral (fun s ω => ‖V s ω‖ₑ ^ 2) Q u ω := hWuV
              _ = (increasingIntegral (fun s ω => ‖V s ω‖ₑ ^ 2) Q u ω ^ (1 / 2 : ℝ)) *
                    (increasingIntegral (fun s ω => ‖V s ω‖ₑ ^ 2) Q u ω ^ (1 / 2 : ℝ)) :=
                  (rpow_half_mul_self _).symm
              _ ≤ Mv k ω * Mv k ω := mul_le_mul' hVuM hVuM
              _ = Mv k ω ^ 2 := (sq _).symm
          calc Y n k ω = (terminalValue (stoppedProcess (R n) (τ k)) ω) ^ (1 / 2 : ℝ) := rfl
            _ ≤ (Mv k ω ^ 2) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hle (by norm_num)
            _ = Mv k ω := rpow_half_sq (Mv k ω)
        have hY_tend : ∀ k, Tendsto (fun n => ∫⁻ ω, Y n k ω ∂P) atTop (𝓝 0) := by
          intro k
          have hZ_tend : TendstoInMeasure P (fun n ω => S n ω ^ (1 / 2 : ℝ)) atTop (fun _ => 0) :=
            tendstoInMeasure_zero_rpow_half hlim
          exact tendsto_lintegral_zero_of_tendstoInMeasure_le
            (Y := fun n => Y n k) (Z := fun n ω => S n ω ^ (1 / 2 : ℝ)) (B := Mv k)
            (fun n => hYmeas n k) (fun n => hYZ n k) (fun n => hYH n k) (hMv_fin k) hZ_tend
        obtain ⟨c, -, hc⟩ := exists_lintegral_totalSup_rpow_one_le_optionalCovariation
        have hnorm : ∀ n k, ∫⁻ ω, totalSup (L n k) ω ∂P ≤
            (c : ℝ≥0∞) * ∫⁻ ω, Y n k ω ∂P := by
          intro n k
          have h := (hc Ω m P 𝓕 h𝓕 (L n k) (stoppedProcess (R n) (τ k))
            (hLlm n k) (hLcad n k) (hL0 n k) (hLcov n k)).1
          simpa only [Y, ENNReal.rpow_one] using h
        have hInt_tend : ∀ k, Tendsto (fun n => ∫⁻ ω, runningSup (L n k) t ω ∂P) atTop (𝓝 0) := by
          intro k
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun _ => (0 : ℝ≥0∞))
            (h := fun n => (c : ℝ≥0∞) * ∫⁻ ω, Y n k ω ∂P)
            tendsto_const_nhds ?_ (fun _ => zero_le) ?_
          · have hc_mul : Tendsto (fun n => (c : ℝ≥0∞) * ∫⁻ ω, Y n k ω ∂P) atTop (𝓝 0) := by
              have h := ENNReal.Tendsto.const_mul (a := (c : ℝ≥0∞)) (hY_tend k) (Or.inr ENNReal.coe_ne_top)
              simpa only [mul_zero] using h
            exact hc_mul
          · intro n
            calc ∫⁻ ω, runningSup (L n k) t ω ∂P
                ≤ ∫⁻ ω, totalSup (L n k) ω ∂P := lintegral_mono fun ω => runningSup_le_totalSup (L n k) t ω
              _ ≤ (c : ℝ≥0∞) * ∫⁻ ω, Y n k ω ∂P := hnorm n k
        have hc_tend : ∀ k, Tendsto (fun n => ε⁻¹ * ∫⁻ ω, runningSup (L n k) t ω ∂P) atTop (𝓝 0) := by
          intro k
          have h := ENNReal.Tendsto.const_mul (a := ε⁻¹) (hInt_tend k)
            (Or.inr (ENNReal.inv_ne_top.mpr hε.ne'))
          simpa only [mul_zero] using h
        rw [ENNReal.tendsto_nhds_zero]
        intro δ hδ
        have hb_tend := tendsto_measure_stoppingTime_lt hσ t
        rw [ENNReal.tendsto_atTop_zero] at hb_tend
        have hδ2 : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
        obtain ⟨k, hk⟩ := hb_tend (δ / 2) hδ2
        have hc_k := hc_tend k
        rw [ENNReal.tendsto_atTop_zero] at hc_k
        obtain ⟨N, hN⟩ := hc_k (δ / 2) hδ2
        refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
        have hsub : {ω | ε ≤ runningSup (J n) t ω} ⊆
            {ω | σ k ω < (t : WithTop ℝ≥0)} ∪ {ω | ε ≤ runningSup (L n k) t ω} := by
          intro ω hω
          by_cases hbad : σ k ω < (t : WithTop ℝ≥0)
          · exact Or.inl hbad
          · refine Or.inr ?_
            have hτk : τ k ω = (t : WithTop ℝ≥0) := min_eq_right (not_lt.1 hbad)
            have hEq : runningSup (L n k) t ω = runningSup (J n) t ω := by
              simp only [runningSup]
              refine iSup_congr fun s => iSup_congr fun hs => ?_
              simp only [L]
              rw [stoppedProcess_eq_of_le (by rw [hτk]; exact WithTop.coe_le_coe.2 hs)]
            change ε ≤ runningSup (L n k) t ω
            rw [hEq]
            exact hω
        have hmarkov : P {ω | ε ≤ runningSup (L n k) t ω} ≤
            ε⁻¹ * ∫⁻ ω, runningSup (L n k) t ω ∂P := by
          have hmeas : AEMeasurable (fun ω => runningSup (L n k) t ω) P := by
            refine aemeasurable_runningSup (L n k) ?_ ?_ t
            · intro s
              exact (((hLlm n k).stronglyAdapted s).mono (𝓕.le s)).aestronglyMeasurable.aemeasurable
            · exact (hLcad n k).mono fun ω h => h.isRightContinuous
          calc P {ω | ε ≤ runningSup (L n k) t ω}
              = (ε⁻¹ * ε) * P {ω | ε ≤ runningSup (L n k) t ω} := by
                rw [ENNReal.inv_mul_cancel hε.ne' hεtop, one_mul]
            _ = ε⁻¹ * (ε * P {ω | ε ≤ runningSup (L n k) t ω}) := by rw [mul_assoc]
            _ ≤ ε⁻¹ * ∫⁻ ω, runningSup (L n k) t ω ∂P :=
                mul_le_mul_right (mul_meas_ge_le_lintegral₀ hmeas ε) ε⁻¹
        calc P {ω | ε ≤ runningSup (J n) t ω}
            ≤ P ({ω | σ k ω < (t : WithTop ℝ≥0)} ∪ {ω | ε ≤ runningSup (L n k) t ω}) :=
              measure_mono hsub
          _ ≤ P {ω | σ k ω < (t : WithTop ℝ≥0)} + P {ω | ε ≤ runningSup (L n k) t ω} :=
              measure_union_le _ _
          _ ≤ P {ω | σ k ω < (t : WithTop ℝ≥0)} + ε⁻¹ * ∫⁻ ω, runningSup (L n k) t ω ∂P :=
              add_le_add le_rfl hmarkov
          _ ≤ δ / 2 + δ / 2 := add_le_add (hk k le_rfl) (hN n hn)
          _ = δ := ENNReal.add_halves δ
      rw [tendstoInMeasure_zero_iff]
      intro ε hε
      by_cases hεtop : ε = ⊤
      · subst ε
        have h1 := hmain 1 (by norm_num) ENNReal.one_ne_top
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le) ?_
        intro n
        exact measure_mono fun ω hω => le_trans (by norm_num : (1 : ℝ≥0∞) ≤ ⊤) hω
      · exact hmain ε hε hεtop

end Kallenberg.Internal.Semimartingales
