/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.BirkhoffMaximalChecks
public import Kallenberg.Internal.ErgodicTheory.FillingOperatorPositivity
public import Kallenberg.Internal.ErgodicTheory.RatioErgodicTerms
public import Kallenberg.Internal.ErgodicTheory.PartialTransferChecks

/-! # Auxiliary results ([kallenberg2021], 26.7: comparison of the filling functionals)

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.RatioErgodic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

section FillingComparison

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S} {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

/-- The effect on the Birkhoff sums of one partial transfer, which moves `t`, and of a factor `d`.
-/
private lemma birkhoffSum_smul_sub_transfer (φ t r : Lp ℝ 1 μ) (d : ℝ) (n : ℕ) :
    birkhoffSum T id n (d • φ - (T t + r)) =
      birkhoffSum T id n (φ - (t + r)) + ((d - 1) • birkhoffSum T id n φ + (t - T^[n] t)) := by
  have h : birkhoffSum T id n (T t) = birkhoffSum T id n t + (T^[n] t - t) := by
    have h' := birkhoffSum_apply_sub_birkhoffSum (f := T) (g := (id : Lp ℝ 1 μ → Lp ℝ 1 μ)) n t
    simp only [id_eq] at h'
    rw [← h']
    abel
  rw [birkhoffSum_sub, birkhoffSum_sub, birkhoffSum_add, birkhoffSum_add, birkhoffSum_smul, h, sub_smul, one_smul]
  abel

/-- One partial transfer from `g` to `g'` keeps the upper limit of the Birkhoff sums of `φ - g`
positive, at almost every point where it is, if `φ` is multiplied by a factor `d > 1`. -/
theorem ae_limsup_birkhoffSum_smul_sub_pos_of_isPartialTransfer (hT : IsPositiveLpContraction T) {φ g g' : Lp ℝ 1 μ} (hφ : 0 ≤ φ)
    (hg : 0 ≤ g) (hgg' : IsPartialTransfer T g g') {d : ℝ} (hd : 1 < d) :
    ∀ᵐ s ∂μ, 0 < limsup (fun n : ℕ ↦ (((birkhoffSum T id n (φ - g) : Lp ℝ 1 μ) s : ℝ) : EReal)) atTop →
      0 < limsup (fun n : ℕ ↦ (((birkhoffSum T id n (d • φ - g') : Lp ℝ 1 μ) s : ℝ) : EReal)) atTop := by
  obtain ⟨t, r, ht, -, hgeq, rfl⟩ := hgg'
  have hstep : ∀ᵐ s ∂μ, ∀ n : ℕ, (birkhoffSum T id n (d • φ - (T t + r)) : Lp ℝ 1 μ) s =
      (birkhoffSum T id n (φ - g) : Lp ℝ 1 μ) s +
        ((d - 1) * (birkhoffSum T id n φ : Lp ℝ 1 μ) s + (t s - (T^[n] t : Lp ℝ 1 μ) s)) := by
    refine ae_all_iff.2 fun n ↦ ?_
    rw [birkhoffSum_smul_sub_transfer, ← hgeq]
    filter_upwards [Lp.coeFn_add (birkhoffSum T id n (φ - g)) ((d - 1) • birkhoffSum T id n φ + (t - T^[n] t)),
      Lp.coeFn_add ((d - 1) • birkhoffSum T id n φ) (t - T^[n] t), Lp.coeFn_smul (d - 1) (birkhoffSum T id n φ),
      Lp.coeFn_sub t (T^[n] t)] with s h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  filter_upwards [ae_birkhoffSum_nonneg_and_monotone hT.nonneg hg, ae_birkhoffSum_sub_apply (T := T) φ g, hstep,
    (Lp.coeFn_nonneg t).mpr ht, ae_tendsto_birkhoffSum_orbitSum hT.nonneg hφ, ae_birkhoffSum_nonneg_and_monotone hT.nonneg hφ,
    ae_tendsto_iterate_div_birkhoffSum_zero hT (T t) hφ] with s hSg hsub hstep ht0 horb hSφ hlim hL
  simp only [Pi.zero_apply] at ht0
  -- the sums of `φ` are positive from some index on
  obtain ⟨N, hN⟩ : ∃ n : ℕ, 0 < (birkhoffSum T id n φ : Lp ℝ 1 μ) s := by
    obtain ⟨n, hn⟩ := (frequently_lt_of_lt_limsup (by isBoundedDefault) hL).exists
    refine ⟨n, ?_⟩
    have h1 : 0 < (birkhoffSum T id n (φ - g) : Lp ℝ 1 μ) s := EReal.coe_pos.1 hn
    rw [hsub n] at h1
    linarith [hSg.1 n]
  have hsmall := (hlim (horb.2.2 ⟨N, hN⟩)).eventually_lt_const (sub_pos.2 hd)
  refine hL.trans_le (limsup_le_limsup ?_)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hsmall.and (eventually_ge_atTop N))
  filter_upwards [eventually_ge_atTop (M + 1)] with k hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  obtain ⟨hn, hNn⟩ := hM n (by omega)
  have hpos : 0 < (birkhoffSum T id (n + 1) φ : Lp ℝ 1 μ) s := hN.trans_le (hSφ.2 (hNn.trans n.le_succ))
  rw [div_lt_iff₀ hpos, ← Function.iterate_succ_apply] at hn
  rw [EReal.coe_le_coe_iff, hstep (n + 1)]
  linarith

/-- If the upper limit of the Birkhoff sums of `f - g` is positive almost everywhere on `B`, then so
is the one of `d ^ m • f - g'`, for every `d > 1` and every `g'` obtained from `g` by `m` partial
transfers. -/
theorem ae_limsup_birkhoffSum_pow_smul_sub_pos (hT : IsPositiveLpContraction T) {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g) {B : Set S}
    (h : ∀ᵐ s ∂μ, s ∈ B → 0 < limsup (fun n : ℕ ↦ (((birkhoffSum T id n (f - g) : Lp ℝ 1 μ) s : ℝ) : EReal)) atTop)
    {d : ℝ} (hd : 1 < d) (m : ℕ) {g' : Lp ℝ 1 μ} (hg' : g' ∈ partialTransfers T m g) :
    ∀ᵐ s ∂μ, s ∈ B →
      0 < limsup (fun n : ℕ ↦ (((birkhoffSum T id n (d ^ m • f - g') : Lp ℝ 1 μ) s : ℝ) : EReal)) atTop := by
  induction m generalizing g' with
  | zero =>
      rw [partialTransfers, Set.mem_singleton_iff] at hg'
      simpa only [hg', pow_zero, one_smul] using h
  | succ m ih =>
      obtain ⟨k, hk, hkg'⟩ := hg'
      have hd0 : 0 ≤ d ^ m := pow_nonneg (zero_le_one.trans hd.le) m
      filter_upwards [ih hk, ae_limsup_birkhoffSum_smul_sub_pos_of_isPartialTransfer hT (const_smul_nonneg hd0 hf)
        (nonneg_of_mem_partialTransfers hT.nonneg hg hk) hkg' hd] with s h1 h2 hs
      rw [pow_succ', ← smul_smul]
      exact h2 (h1 hs)

/-- The maximal partial sum `M_n u` is measurable. -/
private lemma measurable_maximalPartialSum (n : ℕ) (u : Lp ℝ 1 μ) : Measurable (maximalPartialSum T n u) := by
  unfold maximalPartialSum
  exact Measurable.biSup _ (Set.to_countable _) fun k _ ↦ (Lp.stronglyMeasurable _).measurable.coe_real_ereal

/-- For `f, g ≥ 0` in `L¹`, if the upper limit of the Birkhoff sums of `f - g` is positive almost
everywhere on `B`, then `μ(g ; B) ≤ ψ_B f`. -/
theorem setLIntegral_le_fillingFunctional_of_limsup_pos (hT : ∀ f, 0 ≤ f → 0 ≤ T f) {f g : Lp ℝ 1 μ} (hf : 0 ≤ f)
    (hg : 0 ≤ g) {B : Set S} (hB : MeasurableSet B)
    (h : ∀ᵐ s ∂μ, s ∈ B → 0 < limsup (fun n : ℕ ↦ (((birkhoffSum T id n (f - g) : Lp ℝ 1 μ) s : ℝ) : EReal)) atTop) :
    ∫⁻ s in B, ENNReal.ofReal (g s) ∂μ ≤ fillingFunctional T B f := by
  let C : ℕ → Set S := fun n ↦ B ∩ {s | 0 < maximalPartialSum T n (f - g) s}
  have hCmeas : ∀ n, MeasurableSet (C n) := fun n ↦
    hB.inter (measurableSet_lt measurable_const (measurable_maximalPartialSum n (f - g)))
  have hCmono : Monotone C := by
    rintro a b hab s ⟨hsB, hsM⟩
    have hle : maximalPartialSum T a (f - g) s ≤ maximalPartialSum T b (f - g) s :=
      biSup_mono fun k hk ↦ ⟨hk.1, hk.2.trans hab⟩
    rw [Set.mem_ofPred_eq] at hsM
    refine ⟨hsB, ?_⟩
    rw [Set.mem_ofPred_eq]
    exact hsM.trans_le hle
  have hBC : B ≤ᵐ[μ] ⋃ n, C n := by
    filter_upwards [h, ae_maximalAverage_pos_iff (T := T) (f - g)] with s hs hiff hsB
    obtain ⟨n, hn1, hn⟩ := frequently_atTop.1 (frequently_lt_of_lt_limsup (by isBoundedDefault) (hs hsB)) 1
    obtain ⟨N, hN⟩ := hiff.2.1 (hiff.1.2 ⟨n, hn1, EReal.coe_pos.1 hn⟩)
    exact Set.mem_iUnion.2 ⟨N, hsB, hN⟩
  calc ∫⁻ s in B, ENNReal.ofReal (g s) ∂μ
      ≤ ∫⁻ s in ⋃ n, C n, ENNReal.ofReal (g s) ∂μ := lintegral_mono_set' hBC
    _ = ⨆ n, ∫⁻ s in C n, ENNReal.ofReal (g s) ∂μ :=
        setLIntegral_iUnion_of_directed _ hCmono.directed_le
    _ ≤ fillingFunctional T B f := by
        refine iSup_le fun n ↦ ?_
        obtain ⟨f', hf', hF⟩ := exists_fillingOperator_iterate_sub_eq hT hf hg (n - 1)
        have hle : ∫⁻ s in C n, ENNReal.ofReal (g s) ∂μ ≤ ∫⁻ s in C n, ENNReal.ofReal (f' s) ∂μ := by
          refine setLIntegral_mono_ae' (hCmeas n) ?_
          have hfill := ae_fillingOperator_iterate_nonneg hT (f - g) n
          rw [hF] at hfill
          filter_upwards [hfill, Lp.coeFn_sub f' g] with s hs hsub hsC
          have h0 := hs hsC.2
          rw [hsub, Pi.sub_apply] at h0
          exact ENNReal.ofReal_le_ofReal (sub_nonneg.1 h0)
        exact hle.trans ((lintegral_mono_set Set.inter_subset_left).trans
          (le_iSup₂_of_le f' (Set.mem_iUnion.2 ⟨n - 1, hf'⟩) le_rfl))

/-- [kallenberg2021], Lemma 26.7: for a positive `L¹`-contraction, `f, g ≥ 0` in `L¹` and a
measurable set `B`, if `limsup_n S_n (f - g) > 0` almost everywhere on `B`, then `ψ_B f ≥ ψ_B g`.
The upper limit is taken in `EReal`. -/
theorem fillingFunctional_le_of_limsup_birkhoffSum_pos (hT : IsPositiveLpContraction T) {f g : Lp ℝ 1 μ} (hf : 0 ≤ f) (hg : 0 ≤ g) {B : Set S}
    (hB : MeasurableSet B)
    (h : ∀ᵐ s ∂μ, s ∈ B → 0 < limsup (fun n : ℕ ↦ (((birkhoffSum T id n (f - g) : Lp ℝ 1 μ) s : ℝ) : EReal)) atTop) :
    fillingFunctional T B g ≤ fillingFunctional T B f := by
  refine iSup₂_le fun g' hg' ↦ ?_
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hg'
  have hbound : ∀ j : ℕ, ∫⁻ s in B, ENNReal.ofReal (g' s) ∂μ ≤
      ENNReal.ofReal ((1 + 1 / ((j : ℝ) + 1)) ^ m) * fillingFunctional T B f := by
    intro j
    have hd : 1 < 1 + 1 / ((j : ℝ) + 1) := lt_add_of_pos_right 1 Nat.one_div_pos_of_nat
    have hdm : 0 < (1 + 1 / ((j : ℝ) + 1)) ^ m := pow_pos (zero_lt_one.trans hd) m
    rw [← fillingFunctional_smul hdm]
    exact setLIntegral_le_fillingFunctional_of_limsup_pos hT.nonneg (const_smul_nonneg hdm.le hf)
      (nonneg_of_mem_partialTransfers hT.nonneg hg hm) hB (ae_limsup_birkhoffSum_pow_smul_sub_pos hT hf hg h hd m hm)
  have hlim : Tendsto (fun j : ℕ ↦ ENNReal.ofReal ((1 + 1 / ((j : ℝ) + 1)) ^ m) * fillingFunctional T B f) atTop
      (𝓝 (fillingFunctional T B f)) := by
    have h1 : Tendsto (fun j : ℕ ↦ (1 + 1 / ((j : ℝ) + 1)) ^ m) atTop (𝓝 1) := by
      simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).pow m
    have h2 := ENNReal.Tendsto.mul_const (b := fillingFunctional T B f) (ENNReal.tendsto_ofReal h1) (Or.inr (fillingFunctional_ne_top hT hf B))
    simpa using h2
  exact ge_of_tendsto' hlim hbound

end FillingComparison

end Kallenberg.Internal.ErgodicTheory
