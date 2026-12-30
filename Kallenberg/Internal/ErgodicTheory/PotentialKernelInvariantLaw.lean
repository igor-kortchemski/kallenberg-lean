/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.ConstantRatePotentials
public import Kallenberg.Internal.ErgodicTheory.SupportingMeasureDensities
public import Kallenberg.Internal.ErgodicTheory.ConservativeFellerMarkov
public import Kallenberg.Internal.Measure.TotalVariation

/-! # Auxiliary results: the invariant distribution of Q when U_h h = 1

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.WeightedPotentials`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

section General

variable {S : Type*} [MeasurableSpace S]

private lemma lintegral_sub_kernel_le_of_oscillation
    (R : Kernel S S) {r : ℝ≥0∞} (hR : ∀ x, R x Set.univ = r)
    {g : S → ℝ≥0∞} {δ : ℝ≥0∞}
    (hosc : ∀ z w, g z ≤ g w + δ) (x y : S) :
    ∫⁻ z, g z ∂(R x) ≤ ∫⁻ z, g z ∂(R y) + r * δ := by
  have hlow : ∀ z, (⨅ w, g w) ≤ g z := fun z => iInf_le _ z
  have hupp : ∀ z, g z ≤ (⨅ w, g w) + δ := by
    intro z
    have h : g z ≤ ⨅ w, (g w + δ) := le_iInf fun w => hosc z w
    rwa [← ENNReal.iInf_add] at h
  calc ∫⁻ z, g z ∂(R x)
      ≤ ∫⁻ z, ((⨅ w, g w) + δ) ∂(R x) := lintegral_mono hupp
    _ = ((⨅ w, g w) + δ) * r := by rw [lintegral_const, hR x]
    _ = (⨅ w, g w) * r + r * δ := by rw [add_mul, mul_comm δ r]
    _ = (∫⁻ z, (⨅ w, g w) ∂(R y)) + r * δ := by rw [lintegral_const, hR y]
    _ ≤ (∫⁻ z, g z ∂(R y)) + r * δ := by
        simpa [add_comm] using add_le_add_left (lintegral_mono hlow) (r * δ)

private lemma kernel_pow_apply_le_add_pow
    (κ R : Kernel S S) (m : Measure S) {r : ℝ≥0∞}
    (hκ : ∀ x, κ x = R x + m) (hR : ∀ x, R x Set.univ = r) :
    ∀ (n : ℕ) (x y : S) {B : Set S}, MeasurableSet B →
      (κ ^ n) x B ≤ (κ ^ n) y B + r ^ n := by
  intro n
  induction n with
  | zero =>
    intro x y B hB
    have hle1 : (κ ^ 0) x B ≤ 1 := by
      rw [pow_zero]
      change (Kernel.id x) B ≤ 1
      rw [Kernel.id_apply]
      exact (measure_mono (Set.subset_univ B)).trans_eq (measure_univ)
    rw [pow_zero, pow_zero]
    calc (κ ^ 0) x B ≤ 1 := hle1
      _ ≤ (κ ^ 0) y B + 1 := le_add_left le_rfl
  | succ n ih =>
    intro x y B hB
    let g : S → ℝ≥0∞ := fun z => (κ ^ n) z B
    have hstep (a b : S) : (κ ^ (n + 1)) a B ≤ (κ ^ (n + 1)) b B + r * r ^ n := by
      have hsplit (u : S) : (κ ^ (n + 1)) u B = ∫⁻ z, g z ∂(R u) + ∫⁻ z, g z ∂m := by
        have h := Kernel.pow_add_apply_eq_lintegral κ 1 n u hB
        have h1 : 1 + n = n + 1 := by omega
        rw [h1, pow_one] at h
        rw [h, hκ u, lintegral_add_measure]
      have hosc : ∀ z w, g z ≤ g w + r ^ n := by
        intro z w
        exact ih z w hB
      have hosc_le := lintegral_sub_kernel_le_of_oscillation R hR hosc a b
      rw [hsplit a, hsplit b]
      calc ∫⁻ z, g z ∂(R a) + ∫⁻ z, g z ∂m
          ≤ (∫⁻ z, g z ∂(R b) + r * r ^ n) + ∫⁻ z, g z ∂m := by
            gcongr
        _ = (∫⁻ z, g z ∂(R b) + ∫⁻ z, g z ∂m) + r * r ^ n := by
            abel
    have hpow : r * r ^ n = r ^ (n + 1) := by
      rw [pow_succ', mul_comm]
    rw [← hpow]
    exact hstep x y

private lemma tendsto_kernel_pow_apply
    (κ : Kernel S S) {ν : Measure S} [IsProbabilityMeasure ν]
    {r : ℝ≥0∞}
    (hbound : ∀ (n : ℕ) (x : S) {B : Set S}, MeasurableSet B →
      (κ ^ n) x B ≤ ν B + r ^ n ∧ ν B ≤ (κ ^ n) x B + r ^ n)
    (hr : r < 1) (x : S) {B : Set S} (hB : MeasurableSet B) :
    Tendsto (fun n : ℕ => (κ ^ n) x B) atTop (𝓝 (ν B)) := by
  have hrpow : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr
  have hνB_ne_top : ν B ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((measure_mono (Set.subset_univ B)).trans_eq (measure_univ))
  have hlow_lim : Tendsto (fun n : ℕ => ν B - r ^ n) atTop (𝓝 (ν B)) := by
    have hcont : Tendsto (fun n : ℕ => ν B - r ^ n) atTop (𝓝 (ν B - 0)) :=
      ((ENNReal.continuous_sub_left hνB_ne_top).tendsto 0).comp hrpow
    simpa using hcont
  have hupp_lim : Tendsto (fun n : ℕ => ν B + r ^ n) atTop (𝓝 (ν B)) := by
    have hconst : Tendsto (fun _ : ℕ => ν B) atTop (𝓝 (ν B)) := tendsto_const_nhds
    have h := hconst.add hrpow
    simpa using h
  rw [tendsto_order]
  constructor
  · intro a' ha'
    have hev : ∀ᶠ n in atTop, a' < ν B - r ^ n :=
      Tendsto.eventually_lt tendsto_const_nhds hlow_lim ha'
    filter_upwards [hev] with n hn
    have hlow : ν B - r ^ n ≤ (κ ^ n) x B := by
      have h := (hbound n x hB).2
      rw [add_comm] at h
      exact tsub_le_iff_left.mpr h
    exact hn.trans_le hlow
  · intro a' ha'
    have hev : ∀ᶠ n in atTop, ν B + r ^ n < a' :=
      Tendsto.eventually_lt hupp_lim tendsto_const_nhds ha'
    filter_upwards [hev] with n hn
    exact ((hbound n x hB).1).trans_lt hn

/-- General minorization theorem: on any measurable space, let `κ` be a Markov kernel and `m` a
nonzero measure dominated by every `κ x`. Then there is a `κ`-invariant distribution `ν` dominating
`m`, such that `κ^n x` converges to `ν` with the uniform geometric bound
`etvDist (κ ^ n x) ν ≤ 2 * (1 - m univ) ^ n`, and every σ-finite invariant measure is a finite
multiple of `ν`. -/
theorem exists_invariant_of_minorization (κ : Kernel S S) [IsMarkovKernel κ]
    (m : Measure S) (hm : ∀ x, m ≤ κ x) (hβ : 0 < m Set.univ) :
    ∃ ν : Measure S, κ.IsInvariantDistribution ν ∧ m ≤ ν ∧
      (∀ x (n : ℕ), etvDist ((κ ^ n) x) ν ≤ 2 * (1 - m Set.univ) ^ n) ∧
      ∀ μ : Measure S, SigmaFinite μ → κ.Invariant μ → ∃ c : ℝ≥0, μ = (c : ℝ≥0∞) • ν := by
  have hS : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : IsEmpty S := h
    simp [Measure.eq_zero_of_isEmpty] at hβ
  have hmfinite : IsFiniteMeasure m := by
    obtain ⟨x⟩ := hS
    exact isFiniteMeasure_of_le (κ x) (hm x)
  set β : ℝ≥0∞ := m Set.univ with hβdef
  set r : ℝ≥0∞ := 1 - β with hrdef
  have hβpos : 0 < β := hβ
  have hβ_le_one : β ≤ 1 := by
    rw [hβdef]
    obtain ⟨x⟩ := hS
    have hprobx : IsProbabilityMeasure (κ x) := IsMarkovKernel.isProbabilityMeasure x
    have h := hm x Set.univ
    rw [measure_univ (μ := κ x)] at h
    exact h
  have hβ_ne_zero : β ≠ 0 := hβpos.ne'
  have hβ_ne_top : β ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hβ_le_one
  have hr_lt_one : r < 1 := by
    rw [hrdef, hβdef]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top (by norm_num) hβ_ne_zero
  have hr_eq : 1 - r = β := by
    rw [hrdef, hβdef]
    exact ENNReal.sub_sub_cancel ENNReal.one_ne_top hβ_le_one
  let R : Kernel S S :=
    ⟨fun x => κ x - m, by
      refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
      have hfun : (fun x => (κ x - m) B) = fun x => κ x B - m B := by
        funext x
        exact Measure.sub_apply hB (hm x)
      rw [hfun]
      exact (ENNReal.continuous_sub_right (m B)).measurable.comp (κ.measurable_coe hB)
    ⟩
  have hRκ : ∀ x, κ x = R x + m := by
    intro x
    change κ x = κ x - m + m
    exact (Measure.sub_add_cancel_of_le (hm x)).symm
  have hR_univ : ∀ x, R x Set.univ = r := by
    intro x
    change (κ x - m) Set.univ = 1 - β
    rw [Measure.sub_apply MeasurableSet.univ (hm x), measure_univ]
  let νn : ℕ → Measure S := fun n => ((R ^ n : Kernel S S) ∘ₘ m)
  let ν : Measure S := Measure.sum νn
  have hRpow_univ : ∀ (n : ℕ) (x : S), (R ^ n) x Set.univ = r ^ n := by
    intro n
    induction n with
    | zero =>
      intro x
      simp only [pow_zero]
      change (Kernel.id x) Set.univ = 1
      rw [Kernel.id_apply, measure_univ]
    | succ n ih =>
      intro x
      have h := Kernel.pow_succ_apply_eq_lintegral R n x MeasurableSet.univ
      rw [h]
      simp_rw [hR_univ]
      rw [lintegral_const, ih x, pow_succ']
  have hνn_univ : ∀ n, νn n Set.univ = r ^ n * β := by
    intro n
    dsimp only [νn]
    rw [Measure.bind_apply MeasurableSet.univ (R ^ n).aemeasurable]
    simp_rw [hRpow_univ n]
    rw [lintegral_const]
  have hν_univ : ν Set.univ = 1 := by
    dsimp only [ν]
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [hνn_univ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, hr_eq,
      ENNReal.inv_mul_cancel hβ_ne_zero hβ_ne_top]
  have hνprob : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have : IsProbabilityMeasure ν := hνprob
  have hνn0 : νn 0 = m := by
    dsimp only [νn]
    rw [pow_zero]
    exact Measure.id_comp
  have hm_le_ν : m ≤ ν := by
    rw [← hνn0]
    exact Measure.le_sum νn 0
  have hκ_eq : κ = R + Kernel.const S m := by
    refine Kernel.ext fun x => ?_
    rw [hRκ x]
    simp [Kernel.const_apply]
  have hbind_sum : ν.bind κ = Measure.sum fun n => (νn n).bind κ := by
    dsimp only [ν]
    exact Measure.bind_sum νn κ κ.aemeasurable
  have hνn_bind : ∀ n, (νn n).bind κ = νn (n + 1) + (r ^ n * β) • m := by
    intro n
    calc (νn n).bind κ
        = (R + Kernel.const S m) ∘ₘ νn n := by rw [← hκ_eq]
      _ = (R ∘ₘ νn n) + ((Kernel.const S m) ∘ₘ νn n) := Measure.add_comp
      _ = νn (n + 1) + (νn n Set.univ) • m := by
            congr 1
            · calc R ∘ₘ νn n = (R ∘ₖ (R ^ n)) ∘ₘ m := by
                    dsimp only [νn]
                    exact Measure.comp_assoc
                _ = (R ^ (n + 1)) ∘ₘ m := by
                    rw [pow_succ']
                    rfl
                _ = νn (n + 1) := rfl
            · dsimp only [νn]
              exact Measure.bind_const
      _ = νn (n + 1) + (r ^ n * β) • m := by rw [hνn_univ n]
  have hfirst : Measure.sum (fun n => νn (n + 1)) + νn 0 = ν := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.add_apply, Measure.sum_apply _ hB]
    have hsum : ∑' n, νn n B = νn 0 B + ∑' n, νn (n + 1) B := by
      rw [tsum_eq_zero_add' (f := fun n => νn n B) ENNReal.summable]
    rw [Measure.sum_apply _ hB, hsum, add_comm]
  have hsecond : Measure.sum (fun n => (r ^ n * β) • m) = m := by
    refine Measure.ext fun B hB => ?_
    rw [Measure.sum_apply _ hB]
    simp_rw [Measure.smul_apply, smul_eq_mul]
    rw [ENNReal.tsum_mul_right]
    have hc : ∑' n, r ^ n * β = 1 := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, hr_eq,
        ENNReal.inv_mul_cancel hβ_ne_zero hβ_ne_top]
    rw [hc, one_mul]
  have hν_inv : κ.Invariant ν := by
    rw [Kernel.Invariant]
    rw [hbind_sum]
    simp_rw [hνn_bind]
    rw [← Measure.sum_add_sum, hsecond, ← hνn0]
    exact hfirst
  have hmarkov_pow : ∀ n, IsMarkovKernel (κ ^ n) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      change IsMarkovKernel (Kernel.id : Kernel S S)
      infer_instance
    | succ n ih =>
      rw [pow_succ']
      change IsMarkovKernel (κ ∘ₖ (κ ^ n))
      infer_instance
  have hκn_inv : ∀ n, (κ ^ n).Invariant ν := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      change (Kernel.id : Kernel S S).Invariant ν
      rw [Kernel.Invariant]
      exact Measure.id_comp
    | succ n ih =>
      have hcomp : (κ ∘ₖ (κ ^ n)).Invariant ν := Kernel.Invariant.comp hν_inv ih
      have hpow : κ ^ (n + 1) = κ ∘ₖ (κ ^ n) := by
        rw [pow_succ']
        rfl
      rwa [hpow]
  have hbound_apply : ∀ (n : ℕ) (x : S) {B : Set S}, MeasurableSet B →
      (κ ^ n) x B ≤ ν B + r ^ n ∧ ν B ≤ (κ ^ n) x B + r ^ n := by
    intro n x B hB
    have : IsMarkovKernel (κ ^ n) := hmarkov_pow n
    have hcontr := kernel_pow_apply_le_add_pow κ R m hRκ hR_univ n
    constructor
    · calc (κ ^ n) x B
          = ∫⁻ _y, (κ ^ n) x B ∂ν := by
              rw [lintegral_const, measure_univ, mul_one]
        _ ≤ ∫⁻ y, ((κ ^ n) y B + r ^ n) ∂ν := lintegral_mono fun y => hcontr x y hB
        _ = (∫⁻ y, (κ ^ n) y B ∂ν) + r ^ n := by
              rw [lintegral_add_left ((κ ^ n).measurable_coe hB), lintegral_const,
                measure_univ, mul_one]
        _ = ν B + r ^ n := by
              rw [← Measure.bind_apply hB ((κ ^ n).aemeasurable)]
              rw [show (κ ^ n) ∘ₘ ν = ν from hκn_inv n]
    · calc ν B
          = ∫⁻ y, (κ ^ n) y B ∂ν := by
              rw [← Measure.bind_apply hB ((κ ^ n).aemeasurable)]
              rw [show (κ ^ n) ∘ₘ ν = ν from hκn_inv n]
        _ ≤ ∫⁻ _y, ((κ ^ n) x B + r ^ n) ∂ν := lintegral_mono fun y => hcontr y x hB
        _ = (κ ^ n) x B + r ^ n := by
              rw [lintegral_const, measure_univ, mul_one]
  have hbound_etv : ∀ x (n : ℕ), etvDist ((κ ^ n) x) ν ≤ 2 * r ^ n := by
    intro x n
    have : IsMarkovKernel (κ ^ n) := hmarkov_pow n
    exact Kallenberg.Internal.Measure.etvDist_le_two_mul_of_forall_le
      (μ := (κ ^ n) x) (ν := ν) (c := r ^ n)
      (fun B hB => (hbound_apply n x hB).1)
      (fun B hB => (hbound_apply n x hB).2)
  have hconv : ∀ x, Tendsto (fun n : ℕ => etvDist ((κ ^ n) x) ν) atTop (𝓝 0) := by
    intro x
    have hrpow : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr_lt_one
    have h2 : Tendsto (fun n : ℕ => 2 * r ^ n) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul hrpow (a := (2 : ℝ≥0∞)) (Or.inr ENNReal.ofNat_ne_top)
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => zero_le) (fun n => hbound_etv x n)
  refine ⟨ν, ⟨hνprob, hν_inv⟩, hm_le_ν, fun x n => by simpa [hrdef, hβdef] using hbound_etv x n, ?_⟩
  intro μ hμsf hμinv
  have hκn_inv_μ : ∀ n, (κ ^ n).Invariant μ := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero]
      change (Kernel.id : Kernel S S).Invariant μ
      rw [Kernel.Invariant]
      exact Measure.id_comp
    | succ n ih =>
      have hcomp : (κ ∘ₖ (κ ^ n)).Invariant μ := Kernel.Invariant.comp hμinv ih
      have hpow : κ ^ (n + 1) = κ ∘ₖ (κ ^ n) := by
        rw [pow_succ']
        rfl
      rwa [hpow]
  obtain ⟨B, hBm, hμB_lt, hνB_pos⟩ : ∃ B : Set S, MeasurableSet B ∧ μ B < ∞ ∧ 0 < ν B := by
    by_contra hnone
    rw [not_exists] at hnone
    have hall : ∀ i, ν (spanningSets μ i) = 0 := by
      intro i
      by_contra hne
      exact hnone (spanningSets μ i)
        ⟨measurableSet_spanningSets μ i, measure_spanningSets_lt_top μ i, pos_iff_ne_zero.mpr hne⟩
    have hzero : ν (⋃ i, spanningSets μ i) = 0 := measure_iUnion_null hall
    rw [iUnion_spanningSets μ] at hzero
    rw [hν_univ] at hzero
    exact one_ne_zero hzero
  have hrpow : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr_lt_one
  have hμfinite : μ Set.univ < ∞ := by
    have hev : ∀ᶠ n in atTop, r ^ n < ν B :=
      hrpow.eventually (isOpen_Iio.mem_nhds hνB_pos)
    obtain ⟨n, hn⟩ := hev.exists
    have hpos : 0 < ν B - r ^ n := tsub_pos_iff_lt.mpr hn
    have hlower : ∀ x : S, ν B - r ^ n ≤ (κ ^ n) x B := by
      intro x
      have h := (hbound_apply n x hBm).2
      rw [add_comm] at h
      exact tsub_le_iff_left.mpr h
    have hint : (ν B - r ^ n) * μ Set.univ ≤ μ B := by
      have h := lintegral_mono (μ := μ) (hlower)
      rw [lintegral_const] at h
      rw [← Measure.bind_apply hBm ((κ ^ n).aemeasurable)] at h
      rw [show (κ ^ n) ∘ₘ μ = μ from hκn_inv_μ n] at h
      exact h
    have hmul_lt : (ν B - r ^ n) * μ Set.univ < ∞ :=
      lt_of_le_of_lt hint hμB_lt
    by_contra htop
    rw [not_lt] at htop
    have htop' : μ Set.univ = ∞ := top_unique htop
    rw [htop', ENNReal.mul_top hpos.ne'] at hmul_lt
    exact (lt_irrefl ∞) hmul_lt
  have hμB_eq : ∀ B : Set S, MeasurableSet B → μ B = μ Set.univ * ν B := by
    intro B hB
    have hconv_pt : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => (κ ^ n) x B) atTop (𝓝 (ν B)) :=
      Eventually.of_forall fun x => tendsto_kernel_pow_apply κ hbound_apply hr_lt_one x hB
    have hbound1 : ∀ n : ℕ, ∀ᵐ x ∂μ, (κ ^ n) x B ≤ (1 : ℝ≥0∞) := by
      intro n
      refine Eventually.of_forall fun x => ?_
      have : IsMarkovKernel (κ ^ n) := hmarkov_pow n
      have hprob : IsProbabilityMeasure ((κ ^ n) x) := IsMarkovKernel.isProbabilityMeasure x
      exact (measure_mono (Set.subset_univ B)).trans_eq (measure_univ)
    have hfinite1 : ∫⁻ _x, (1 : ℝ≥0∞) ∂μ ≠ ∞ := by
      rw [lintegral_const, one_mul]
      exact hμfinite.ne
    have hlim := tendsto_lintegral_of_dominated_convergence (μ := μ)
      (F := fun n x => (κ ^ n) x B) (f := fun _ => ν B) (bound := fun _ => (1 : ℝ≥0∞))
      (fun n => (κ ^ n).measurable_coe hB) hbound1 hfinite1 hconv_pt
    have hconst : ∀ n : ℕ, ∫⁻ x, (κ ^ n) x B ∂μ = μ B := by
      intro n
      rw [← Measure.bind_apply hB ((κ ^ n).aemeasurable)]
      rw [show (κ ^ n) ∘ₘ μ = μ from hκn_inv_μ n]
    simp_rw [hconst] at hlim
    have hlimeq : μ B = ∫⁻ _x, ν B ∂μ := tendsto_nhds_unique tendsto_const_nhds hlim
    rw [lintegral_const] at hlimeq
    rw [hlimeq, mul_comm]
  refine ⟨(μ Set.univ).toNNReal, ?_⟩
  refine Measure.ext fun B hB => ?_
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.coe_toNNReal hμfinite.ne, hμB_eq B hB]

end General

end Kallenberg.Internal.ErgodicTheory

namespace Kallenberg.Internal.ErgodicTheory

section Main

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S]
  [MeasurableSpace S] [BorelSpace S]
  {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ : Measure S}
  {h k : S → ℝ≥0} {Q : Kernel S S}

/-- [kallenberg2021], Lemma 26.16 (ii): if the rate potential kernel `Q = U_h (h ·)` satisfies
`U_h h = 1` identically, then there is a `Q`-invariant distribution `ν`, equivalent to `ρ`, to which
`Q ^ n x` converges in total variation for every `x`, and every σ-finite `Q`-invariant measure is a
finite multiple of `ν`. -/
theorem exists_isInvariantDistribution_of_isRatePotentialKernel [Nonempty S] (hP : IsConservativeFellerFamily κ P)
    (hρ : HasContinuousPositiveDensity κ ρ) (hhk : IsPotentialMinorant P ρ h k)
    (hQ : IsRatePotentialKernel (fun t (ω : CadlagPath S) ↦ ω.1 t) P (fun y ↦ h y) Q)
    (h1 : ∀ x, ratePotential (fun t (ω : CadlagPath S) ↦ ω.1 t) P (fun y ↦ h y) (fun y ↦ h y) x = 1) :
    ∃ ν : Measure S, Q.IsInvariantDistribution ν ∧ ν ≪ ρ ∧ ρ ≪ ν ∧ (∀ x, Tendsto (fun n : ℕ ↦ etvDist ((Q ^ n) x) ν) atTop (𝓝 0)) ∧
      ∀ μ : Measure S, SigmaFinite μ → Q.Invariant μ → ∃ c : ℝ≥0, μ = (c : ℝ≥0∞) • ν := by
  let X : ℝ≥0 → CadlagPath S → S := fun t (ω : CadlagPath S) => ω.1 t
  have hMarkov := Kallenberg.Internal.ErgodicTheory.isMarkovFamily_of_isConservativeFellerFamily hP
  have hPmarkov : IsMarkovKernel P := hMarkov.1.isMarkovKernel
  have hκt : ∀ t : ℝ≥0, κ t = P.map (X t) := hMarkov.2
  have hQuniv : ∀ x, Q x Set.univ = 1 := by
    intro x
    rw [hQ x MeasurableSet.univ, Set.indicator_univ, h1 x]
  have hQmarkov : IsMarkovKernel Q := ⟨fun x => ⟨hQuniv x⟩⟩
  let m : Measure S := ρ.withDensity (fun y : S => (k y : ℝ≥0∞) * (h y : ℝ≥0∞))
  have hfmeas : Measurable (fun y : S => (k y : ℝ≥0∞) * (h y : ℝ≥0∞)) := by
    exact (ENNReal.continuous_coe.measurable.comp hhk.continuous_right.measurable).mul
      (ENNReal.continuous_coe.measurable.comp hhk.continuous_left.measurable)
  have hm : ∀ x, m ≤ Q x := by
    intro x
    refine Measure.le_iff.mpr ?_
    intro B hB
    have hfB : Measurable (B.indicator (fun y : S => (h y : ℝ≥0∞))) :=
      (ENNReal.continuous_coe.measurable.comp hhk.continuous_left.measurable).indicator hB
    have hle := hhk.le_ratePotential (B.indicator (fun y : S => (h y : ℝ≥0∞))) hfB x
    rw [h1 x, mul_one] at hle
    have hLHS : (∫⁻ y, (k y : ℝ≥0∞) * (B.indicator (fun y : S => (h y : ℝ≥0∞))) y ∂ρ) = m B := by
      rw [show (fun y : S => (k y : ℝ≥0∞) * (B.indicator (fun y : S => (h y : ℝ≥0∞))) y) =
          B.indicator (fun y : S => (k y : ℝ≥0∞) * (h y : ℝ≥0∞)) by
        funext y
        by_cases hy : y ∈ B <;> simp [hy]]
      rw [lintegral_indicator hB, withDensity_apply _ hB]
    rw [hQ x hB, ← hLHS]
    exact hle
  have hβ : 0 < m Set.univ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [lintegral_pos_iff_support hfmeas]
    have hsupp : Function.support (fun y : S => (k y : ℝ≥0∞) * (h y : ℝ≥0∞)) = Set.univ := by
      ext y
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact mul_ne_zero
        (ENNReal.coe_ne_zero.mpr (hhk.right_mem y).1.ne')
        (ENNReal.coe_ne_zero.mpr (hhk.left_mem y).1.ne')
    rw [hsupp]
    have hρopen : ρ.IsOpenPosMeasure :=
      Kallenberg.Internal.ErgodicTheory.isOpenPosMeasure_of_hasContinuousPositiveDensity hP.isFellerTransitionSemigroup hρ
    have : ρ.IsOpenPosMeasure := hρopen
    exact isOpen_univ.measure_pos ρ Set.univ_nonempty
  have : IsMarkovKernel Q := hQmarkov
  obtain ⟨ν, hνdist, hm_le_ν, hbound, huniq⟩ :=
    exists_invariant_of_minorization Q m hm hβ
  have hρ_le_ν : ρ ≪ ν := by
    have hρ_ac_m : ρ ≪ m := by
      refine withDensity_absolutelyContinuous' hfmeas.aemeasurable ?_
      filter_upwards with y
      exact mul_ne_zero
        (ENNReal.coe_ne_zero.mpr (hhk.right_mem y).1.ne')
        (ENNReal.coe_ne_zero.mpr (hhk.left_mem y).1.ne')
    exact hρ_ac_m.trans hm_le_ν.absolutelyContinuous
  have hν_le_ρ : ν ≪ ρ := by
    refine Measure.AbsolutelyContinuous.mk ?_
    intro B hB hρB
    have hQzero : ∀ x, Q x B = 0 := by
      intro x
      have hcomp : ratePotential X P (fun y : S => (h y : ℝ≥0∞)) (B.indicator (fun y : S => (h y : ℝ≥0∞))) x
          ≤ ratePotential X P (fun _ : S => (0 : ℝ≥0)) (B.indicator (fun _ : S => (1 : ℝ≥0∞))) x := by
        rw [ratePotential, ratePotential]
        refine lintegral_mono fun ω => ?_
        refine lintegral_mono fun t => ?_
        have hA_nonneg : (0 : EReal) ≤
            ((∫⁻ s in Set.Iic t, (h (X s ω) : ℝ≥0∞) ∂lebesgueNNReal : ℝ≥0∞) : EReal) :=
          EReal.coe_ennreal_nonneg _
        have hexp_le : EReal.exp (-((∫⁻ s in Set.Iic t, (h (X s ω) : ℝ≥0∞) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) ≤ 1 :=
          EReal.exp_le_one_iff.mpr (EReal.neg_le_zero.mpr hA_nonneg)
        have hind_le : B.indicator (fun y : S => (h y : ℝ≥0∞)) (X t ω) ≤
            B.indicator (fun _ : S => (1 : ℝ≥0∞)) (X t ω) := by
          by_cases hmB : X t ω ∈ B
          · simp [hmB, (hhk.left_mem (X t ω)).2]
          · simp [hmB]
        have hzeroA : (∫⁻ s in Set.Iic t, ((0 : ℝ≥0) : ℝ≥0∞) ∂lebesgueNNReal) = 0 := by
          rw [setLIntegral_const]
          simp
        have hRHS_exp : EReal.exp (-((∫⁻ s in Set.Iic t, ((0 : ℝ≥0) : ℝ≥0∞) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) = 1 := by
          rw [hzeroA]
          simp
        rw [hRHS_exp, one_mul]
        calc EReal.exp (-((∫⁻ s in Set.Iic t, (h (X s ω) : ℝ≥0∞) ∂lebesgueNNReal : ℝ≥0∞) : EReal)) *
              B.indicator (fun y : S => (h y : ℝ≥0∞)) (X t ω)
            ≤ 1 * B.indicator (fun _ : S => (1 : ℝ≥0∞)) (X t ω) := by gcongr
          _ = B.indicator (fun _ : S => (1 : ℝ≥0∞)) (X t ω) := one_mul _
      have hf1 : Measurable (B.indicator (fun _ : S => (1 : ℝ≥0∞))) := measurable_const.indicator hB
      have hXmeas : Measurable fun p : ℝ≥0 × CadlagPath S => X p.1 p.2 := by
        simpa [X] using Kallenberg.Internal.ErgodicTheory.measurable_eval_and_shift_cadlagPath.1
      have hrate := Kallenberg.Internal.ErgodicTheory.ratePotential_const (X := X) (P := P) hXmeas (0 : ℝ≥0) hf1
      have hsem : semigroupResolvent (fun t : ℝ≥0 => P.map (X t)) (0 : ℝ≥0)
          (B.indicator (fun _ : S => (1 : ℝ≥0∞))) x = ∫⁻ t : ℝ≥0, κ t x B ∂lebesgueNNReal := by
        rw [semigroupResolvent]
        simp
        refine lintegral_congr fun t => ?_
        rw [Kernel.transitionOpENNReal, ← hκt t]
        exact lintegral_indicator_one hB
      have hint_zero : ∫⁻ t : ℝ≥0, κ t x B ∂lebesgueNNReal = 0 := by
        refine le_antisymm ?_ zero_le
        calc ∫⁻ t : ℝ≥0, κ t x B ∂lebesgueNNReal
            ≤ ∫⁻ t : ℝ≥0, ({0} : Set ℝ≥0).indicator (fun _ => (1 : ℝ≥0∞)) t ∂lebesgueNNReal := by
                refine lintegral_mono fun t => ?_
                by_cases ht : t = 0
                · rw [ht]
                  have : IsMarkovKernel (κ 0) :=
                    hP.isFellerTransitionSemigroup.isTransitionSemigroup.isMarkovKernel 0
                  rw [Set.indicator_of_mem (Set.mem_singleton (0 : ℝ≥0))]
                  exact (measure_mono (Set.subset_univ B)).trans_eq (measure_univ (μ := κ 0 x))
                · have htpos : 0 < t := lt_of_le_of_ne bot_le (Ne.symm ht)
                  rw [Set.indicator_of_notMem (by simpa using ht),
                    (Kallenberg.Internal.ErgodicTheory.kernel_ac_and_ac hρ htpos x).1 hρB]
          _ = lebesgueNNReal {0} := lintegral_indicator_one (measurableSet_singleton 0)
          _ = 0 := Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0
      have hle0 : ratePotential X P (fun y : S => (h y : ℝ≥0∞))
          (B.indicator (fun y : S => (h y : ℝ≥0∞))) x ≤ 0 := by
        calc ratePotential X P (fun y : S => (h y : ℝ≥0∞))
              (B.indicator (fun y : S => (h y : ℝ≥0∞))) x
            ≤ ratePotential X P (fun _ : S => (0 : ℝ≥0))
              (B.indicator (fun _ : S => (1 : ℝ≥0∞))) x := hcomp
          _ = semigroupResolvent (fun t : ℝ≥0 => P.map (X t)) (0 : ℝ≥0)
              (B.indicator (fun _ : S => (1 : ℝ≥0∞))) x := by rw [hrate]
          _ = ∫⁻ t : ℝ≥0, κ t x B ∂lebesgueNNReal := hsem
          _ = 0 := hint_zero
      rw [hQ x hB]
      exact le_antisymm hle0 zero_le
    have hνB : ν B = 0 := by
      have hνinv := hνdist.invariant
      rw [← congrArg (fun m : Measure S => m B) hνinv]
      rw [Measure.bind_apply hB Q.aemeasurable]
      simp [hQzero]
    exact hνB
  have hm_le_one : m Set.univ ≤ 1 := by
    obtain ⟨x⟩ := ‹Nonempty S›
    have h := hm x Set.univ
    rwa [hQuniv x] at h
  have hr_lt_one : 1 - m Set.univ < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top (by norm_num) hβ.ne'
  have hconv : ∀ x, Tendsto (fun n : ℕ => etvDist ((Q ^ n) x) ν) atTop (𝓝 0) := by
    intro x
    have hrpow : Tendsto (fun n : ℕ => (1 - m Set.univ) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr_lt_one
    have h2 : Tendsto (fun n : ℕ => 2 * (1 - m Set.univ) ^ n) atTop (𝓝 0) := by
      have h := ENNReal.Tendsto.const_mul hrpow (a := (2 : ℝ≥0∞)) (Or.inr ENNReal.ofNat_ne_top)
      simpa using h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun _ => zero_le) (fun n => hbound x n)
  exact ⟨ν, hνdist, hν_le_ρ, hρ_le_ν, hconv, huniq⟩

end Main

end Kallenberg.Internal.ErgodicTheory
