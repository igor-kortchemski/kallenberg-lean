/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsProcess
public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Internal.Exchangeability.BridgeEuclidean
public import Kallenberg.Internal.Exchangeability.BridgePartitions
public import Kallenberg.Internal.Exchangeability.BridgePaths
public import Kallenberg.Internal.Exchangeability.UniformJumpConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! # Auxiliary results

The process of formula (11) of Chapter 27: càdlàg version and characteristic function.

* `exists_isCadlag_isBridgeJumpRepresentation_of_isBridgeJumpSystem`, and its form in `ℝᵈ`: the
  series of formula (11) defines a process with càdlàg paths.
* `integral_exp_drift_bridge_add_centeredJumpSum`: the characteristic function of the increments of
  the partial sums of formula (11), for fixed coefficients. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

private noncomputable def dyadicPoint (m k : ℕ) (hk : k ≤ 2 ^ m) : I :=
  ⟨(k : ℝ) / ((2 ^ m : ℕ) : ℝ), by positivity, by
    rw [div_le_one (by positivity)]
    exact_mod_cast hk⟩

private noncomputable def dyadicHat (m k : ℕ) (t : I) : ℝ :=
  max 0 (1 - |((2 ^ m : ℕ) : ℝ) * (t : ℝ) - (k : ℝ)|)

private lemma continuous_dyadicHat (m k : ℕ) : Continuous (dyadicHat m k) := by
  unfold dyadicHat
  fun_prop

private lemma dyadicHat_eq_zero_of_abs_ge_one {m k : ℕ} {t : I}
    (h : 1 ≤ |((2 ^ m : ℕ) : ℝ) * (t : ℝ) - (k : ℝ)|) : dyadicHat m k t = 0 := by
  have h' : 1 - |((2 ^ m : ℕ) : ℝ) * (t : ℝ) - (k : ℝ)| ≤ 0 := by linarith
  unfold dyadicHat
  rw [max_eq_left h']

private lemma dyadicHat_eq_of_nonneg {m k : ℕ} {t : I}
    (h0 : 0 ≤ ((2 ^ m : ℕ) : ℝ) * (t : ℝ) - (k : ℝ))
    (h1 : ((2 ^ m : ℕ) : ℝ) * (t : ℝ) - (k : ℝ) ≤ 1) :
    dyadicHat m k t = 1 - (((2 ^ m : ℕ) : ℝ) * (t : ℝ) - (k : ℝ)) := by
  unfold dyadicHat
  rw [abs_of_nonneg h0, max_eq_right (by linarith)]

private lemma dyadicHat_eq_of_nonpos {m k : ℕ} {t : I}
    (h0 : ((2 ^ m : ℕ) : ℝ) * (t : ℝ) - (k : ℝ) ≤ 0)
    (h1 : -1 ≤ ((2 ^ m : ℕ) : ℝ) * (t : ℝ) - (k : ℝ)) :
    dyadicHat m k t = 1 - ((k : ℝ) - ((2 ^ m : ℕ) : ℝ) * (t : ℝ)) := by
  unfold dyadicHat
  rw [abs_of_nonpos h0, max_eq_right (by linarith)]
  ring

private lemma sum_dyadicHat (m : ℕ) (t : I) :
    ∑ k ∈ Finset.range (2 ^ m + 1), dyadicHat m k t = 1 := by
  set N : ℕ := 2 ^ m
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  set x : ℝ := (N : ℝ) * (t : ℝ)
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg N) t.2.1
  have hxN : x ≤ (N : ℝ) := by
    calc x = (N : ℝ) * (t : ℝ) := rfl
      _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left t.2.2 (Nat.cast_nonneg N)
      _ = (N : ℝ) := mul_one _
  set j : ℕ := Nat.floor x
  have hjx : (j : ℝ) ≤ x := Nat.floor_le hx0
  have hxj : x < (j : ℝ) + 1 := Nat.lt_floor_add_one x
  have hjN : j ≤ N := by
    by_contra h
    have h' : N < j := Nat.lt_of_not_le h
    have : (N : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h'
    linarith
  have hjmem : j ∈ Finset.range (N + 1) := by simpa [Nat.lt_succ_iff] using hjN
  have hNx : ((2 ^ m : ℕ) : ℝ) * (t : ℝ) = x := rfl
  rcases eq_or_lt_of_le hjx with hxjeq | hxjt
  · have hsum : ∑ k ∈ Finset.range (N + 1), dyadicHat m k t = dyadicHat m j t := by
      refine Finset.sum_eq_single j ?_ ?_
      · intro k hk hkj
        apply dyadicHat_eq_zero_of_abs_ge_one
        rw [hNx]
        have hjk : j ≠ k := Ne.symm hkj
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have : (k : ℝ) ≥ (j : ℝ) + 1 := by exact_mod_cast Nat.lt_iff_add_one_le.mp hlt
          rw [← hxjeq, abs_of_nonpos (by linarith)]
          linarith
        · have : (j : ℝ) ≥ (k : ℝ) + 1 := by exact_mod_cast Nat.lt_iff_add_one_le.mp hgt
          rw [← hxjeq, abs_of_nonneg (by linarith)]
          linarith
      · intro hnot
        exact absurd hjmem hnot
    rw [hsum]
    have heq : dyadicHat m j t = 1 := by
      rw [dyadicHat_eq_of_nonneg (by rw [hNx, hxjeq]; linarith) (by rw [hNx, hxjeq]; linarith)]
      rw [hNx, hxjeq]
      norm_num
    exact heq
  · have hj1N : j + 1 ≤ N := by
      by_contra h
      have h' : N ≤ j := Nat.le_of_not_lt h
      have : (N : ℝ) ≤ (j : ℝ) := by exact_mod_cast h'
      linarith
    have hj1mem : j + 1 ∈ Finset.range (N + 1) := by simpa [Nat.lt_succ_iff] using hj1N
    have hsub : ({j, j + 1} : Finset ℕ) ⊆ Finset.range (N + 1) := by
      intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact hjmem
      · exact hj1mem
    have hrest : ∀ k ∈ Finset.range (N + 1), k ∉ ({j, j + 1} : Finset ℕ) → dyadicHat m k t = 0 := by
      intro k hk hknot
      apply dyadicHat_eq_zero_of_abs_ge_one
      rw [hNx]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hknot
      obtain ⟨hkj, hkj1⟩ := hknot
      rcases lt_or_gt_of_ne hkj with hlt | hgt
      · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.lt_iff_add_one_le.mp hlt
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hkj2 : j + 2 ≤ k := by omega
        have : (j : ℝ) + 2 ≤ (k : ℝ) := by exact_mod_cast hkj2
        rw [abs_of_nonpos (by linarith)]
        linarith
    rw [← Finset.sum_subset hsub hrest]
    rw [Finset.sum_pair (by omega)]
    have h1 : dyadicHat m j t = 1 - (x - (j : ℝ)) := by
      rw [dyadicHat_eq_of_nonneg (by rw [hNx]; linarith) (by rw [hNx]; linarith)]
    have h2 : dyadicHat m (j + 1) t = x - (j : ℝ) := by
      rw [dyadicHat_eq_of_nonpos (m := m) (k := j + 1) (t := t) (by rw [hNx]; push_cast; linarith)
        (by rw [hNx]; push_cast; linarith)]
      rw [hNx]
      push_cast
      ring
    rw [h1, h2]
    ring

private lemma dyadicHat_nonneg (m k : ℕ) (t : I) : 0 ≤ dyadicHat m k t := by
  unfold dyadicHat
  exact le_max_left _ _

private lemma abs_sub_lt_div_of_dyadicHat_ne_zero {m k : ℕ} {t : I}
    (h : dyadicHat m k t ≠ 0) :
    |(t : ℝ) - (k : ℝ) / ((2 ^ m : ℕ) : ℝ)| < 1 / ((2 ^ m : ℕ) : ℝ) := by
  have hpos : 0 < dyadicHat m k t := lt_of_le_of_ne (dyadicHat_nonneg m k t) (Ne.symm h)
  have hlt : |((2 ^ m : ℕ) : ℝ) * (t : ℝ) - (k : ℝ)| < 1 := by
    unfold dyadicHat at hpos
    by_contra hge
    have hle : 1 - |((2 ^ m : ℕ) : ℝ) * (t : ℝ) - (k : ℝ)| ≤ 0 := by
      have := le_of_not_gt hge
      linarith
    rw [max_eq_left hle] at hpos
    exact lt_irrefl 0 hpos
  have hNpos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  have hrewrite : (t : ℝ) - (k : ℝ) / ((2 ^ m : ℕ) : ℝ) =
      (((2 ^ m : ℕ) : ℝ) * (t : ℝ) - (k : ℝ)) / ((2 ^ m : ℕ) : ℝ) := by
    field_simp [hNpos.ne']
  rw [hrewrite, abs_div, abs_of_pos hNpos]
  exact div_lt_div_of_pos_right hlt hNpos

private noncomputable def dyadicInterp (m : ℕ) (b : Fin (2 ^ m + 1) → ℝ) (t : I) : ℝ :=
  ∑ k : Fin (2 ^ m + 1), b k * dyadicHat m (k : ℕ) t

private lemma dyadicInterp_tendstoUniformly {f : I → ℝ} (hf : Continuous f) (b : ∀ (m : ℕ), Fin (2 ^ m + 1) → ℝ)
    (hb : ∀ (m : ℕ) (k : Fin (2 ^ m + 1)),
      b m k = f (dyadicPoint m (k : ℕ) (Nat.lt_succ_iff.mp k.isLt))) :
    TendstoUniformly (fun m (t : I) => dyadicInterp m (b m) t) f atTop := by
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.1 huc (ε / 2) (by positivity)
  have hpow : Tendsto (fun m : ℕ => ((2 ^ m : ℕ) : ℝ)) atTop atTop := by
    have h2 : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2
  have hinv : Tendsto (fun m : ℕ => (((2 ^ m : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    Tendsto.inv_tendsto_atTop hpow
  have hev : ∀ᶠ m : ℕ in atTop, (((2 ^ m : ℕ) : ℝ))⁻¹ < δ :=
    hinv.eventually (gt_mem_nhds hδpos)
  refine hev.mono fun m hm t => ?_
  rw [Real.dist_eq]
  have hsum : ∑ k : Fin (2 ^ m + 1), dyadicHat m (k : ℕ) t = 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun k => dyadicHat m k t) (2 ^ m + 1)]
    exact sum_dyadicHat m t
  have hft : f t = ∑ k : Fin (2 ^ m + 1), f t * dyadicHat m (k : ℕ) t := by
    rw [← Finset.mul_sum, hsum, mul_one]
  have hdiff : f t - dyadicInterp m (b m) t =
      ∑ k : Fin (2 ^ m + 1), (f t - f (dyadicPoint m (k : ℕ) (Nat.lt_succ_iff.mp k.isLt))) * dyadicHat m (k : ℕ) t := by
    have hdi : dyadicInterp m (b m) t = ∑ k : Fin (2 ^ m + 1), b m k * dyadicHat m (k : ℕ) t := rfl
    calc f t - dyadicInterp m (b m) t
        = (∑ k : Fin (2 ^ m + 1), f t * dyadicHat m (k : ℕ) t) -
            ∑ k : Fin (2 ^ m + 1), b m k * dyadicHat m (k : ℕ) t := by
          conv_lhs => rw [hft, hdi]
      _ = ∑ k : Fin (2 ^ m + 1),
            (f t * dyadicHat m (k : ℕ) t - b m k * dyadicHat m (k : ℕ) t) := by
          rw [Finset.sum_sub_distrib]
      _ = ∑ k : Fin (2 ^ m + 1),
            (f t - f (dyadicPoint m (k : ℕ) (Nat.lt_succ_iff.mp k.isLt))) * dyadicHat m (k : ℕ) t := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hb m k]
          ring
  have hterm : ∀ k : Fin (2 ^ m + 1),
      |(f t - f (dyadicPoint m (k : ℕ) (Nat.lt_succ_iff.mp k.isLt))) * dyadicHat m (k : ℕ) t| ≤
        (ε / 2) * dyadicHat m (k : ℕ) t := by
    intro k
    rw [abs_mul, abs_of_nonneg (dyadicHat_nonneg m (k : ℕ) t)]
    by_cases hk : dyadicHat m (k : ℕ) t = 0
    · simp [hk]
    · have hd : |(t : ℝ) - ((k : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ)| < δ := by
        have h1 := abs_sub_lt_div_of_dyadicHat_ne_zero hk
        rw [one_div] at h1
        exact h1.trans_le hm.le
      have hdist : dist t (dyadicPoint m (k : ℕ) (Nat.lt_succ_iff.mp k.isLt)) < δ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        exact hd
      have hfδ := hδ hdist
      rw [Real.dist_eq] at hfδ
      have : |f t - f (dyadicPoint m (k : ℕ) (Nat.lt_succ_iff.mp k.isLt))| < ε / 2 := by
        simpa [abs_sub_comm] using hfδ
      exact mul_le_mul_of_nonneg_right this.le (dyadicHat_nonneg m (k : ℕ) t)
  rw [hdiff]
  calc |∑ k : Fin (2 ^ m + 1),
        (f t - f (dyadicPoint m (k : ℕ) (Nat.lt_succ_iff.mp k.isLt))) * dyadicHat m (k : ℕ) t|
      ≤ ∑ k : Fin (2 ^ m + 1),
        |(f t - f (dyadicPoint m (k : ℕ) (Nat.lt_succ_iff.mp k.isLt))) * dyadicHat m (k : ℕ) t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (2 ^ m + 1), (ε / 2) * dyadicHat m (k : ℕ) t := Finset.sum_le_sum fun k _ => hterm k
    _ = (ε / 2) * ∑ k : Fin (2 ^ m + 1), dyadicHat m (k : ℕ) t := by rw [Finset.mul_sum]
    _ = ε / 2 := by rw [hsum, mul_one]
    _ < ε := by linarith

private noncomputable def ratPoint (q : ℚ) : I :=
  Set.projIcc 0 1 zero_le_one (q : ℝ)

private lemma dense_ratPoint : Dense (Set.range ratPoint) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨y, hy⟩ := hUne
  have hVopen : IsOpen ((fun r : ℝ => Set.projIcc 0 1 zero_le_one r) ⁻¹' U) :=
    hU.preimage continuous_projIcc
  have hVne : ((fun r : ℝ => Set.projIcc 0 1 zero_le_one r) ⁻¹' U).Nonempty := by
    refine ⟨(y : ℝ), ?_⟩
    change Set.projIcc 0 1 zero_le_one (y : ℝ) ∈ U
    rw [Set.projIcc_val]
    exact hy
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hVopen hVne
  exact ⟨ratPoint q, hq, ⟨q, rfl⟩⟩

private lemma le_of_ratPoint_le {f : I → ℝ} (hf : Continuous f) {c : ℝ}
    (h : ∀ q : ℚ, f (ratPoint q) ≤ c) : ∀ t : I, f t ≤ c := by
  have hclosed : IsClosed {t : I | f t ≤ c} := isClosed_le hf continuous_const
  have hsub : Set.range ratPoint ⊆ {t : I | f t ≤ c} := by
    rintro t ⟨q, rfl⟩
    exact h q
  have hcl : closure (Set.range ratPoint) ⊆ {t : I | f t ≤ c} := closure_minimal hsub hclosed
  rw [dense_ratPoint.closure_eq] at hcl
  intro t
  exact hcl (Set.mem_univ t)

private noncomputable def goodSet {Ω : Type*} (Q : ℕ → Ω → I → ℝ) : Set Ω :=
  {ω | ∀ k : ℕ, ∃ K : ℕ, ∀ m ≥ K, ∀ n ≥ K, ∀ q : ℚ,
    |Q m ω (ratPoint q) - Q n ω (ratPoint q)| ≤ 1 / (k + 1 : ℝ)}

private lemma measurableSet_goodSet {Ω : Type*} {mΩ : MeasurableSpace Ω} (Q : ℕ → Ω → I → ℝ)
    (hQm : ∀ m t, Measurable (fun ω => Q m ω t)) :
    MeasurableSet (goodSet Q) := by
  rw [show goodSet Q = ⋂ k : ℕ, ⋃ K : ℕ, ⋂ m : ℕ, ⋂ (_ : K ≤ m), ⋂ n : ℕ, ⋂ (_ : K ≤ n),
      ⋂ q : ℚ, {ω | |Q m ω (ratPoint q) - Q n ω (ratPoint q)| ≤ 1 / (k + 1 : ℝ)} by
    ext ω
    simp only [goodSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]]
  refine MeasurableSet.iInter fun k => MeasurableSet.iUnion fun K =>
    MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => MeasurableSet.iInter fun q => ?_
  have hsub : Measurable (fun ω => Q m ω (ratPoint q) - Q n ω (ratPoint q)) :=
    (hQm m (ratPoint q)).sub (hQm n (ratPoint q))
  exact measurableSet_le (continuous_abs.measurable.comp hsub) measurable_const

private lemma bound_of_goodSet {Ω : Type*} {Q : ℕ → Ω → I → ℝ}
    (hQc : ∀ m ω, Continuous (fun t => Q m ω t))
    {ω : Ω} (hω : ω ∈ goodSet Q) {k : ℕ} :
    ∃ K : ℕ, ∀ m ≥ K, ∀ n ≥ K, ∀ t : I, |Q m ω t - Q n ω t| ≤ 1 / (k + 1 : ℝ) := by
  obtain ⟨K, hK⟩ := hω k
  refine ⟨K, fun m hm n hn t => ?_⟩
  have hcont : Continuous (fun s : I => |Q m ω s - Q n ω s|) := ((hQc m ω).sub (hQc n ω)).abs
  exact le_of_ratPoint_le hcont (fun q => hK m hm n hn q) t

private lemma goodSet_tendstoUniformly {Ω : Type*} {Q : ℕ → Ω → I → ℝ}
    (hQc : ∀ m ω, Continuous (fun t => Q m ω t))
    {ω : Ω} (hω : ω ∈ goodSet Q) :
    TendstoUniformly (fun m (t : I) => Q m ω t) (fun t => limUnder atTop (fun m => Q m ω t)) atTop := by
  have hcauchy : ∀ t, CauchySeq (fun m => Q m ω t) := by
    intro t
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨K, hK⟩ := bound_of_goodSet hQc hω (k := k)
    exact ⟨K, fun m hm n hn => lt_of_le_of_lt (by rw [Real.dist_eq]; exact hK m hm n hn t) hk⟩
  have hlim : ∀ t, Tendsto (fun m => Q m ω t) atTop (𝓝 (limUnder atTop (fun m => Q m ω t))) := by
    intro t
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hcauchy t)
    rw [hL.limUnder_eq]
    exact hL
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨K, hK⟩ := bound_of_goodSet hQc hω (k := k)
  refine Filter.eventually_atTop.2 ⟨K, fun m hm t => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  have htend : Tendsto (fun n => |Q m ω t - Q n ω t|) atTop (𝓝 |Q m ω t - limUnder atTop (fun m => Q m ω t)|) :=
    (tendsto_const_nhds.sub (hlim t)).abs
  have hle : |Q m ω t - limUnder atTop (fun m => Q m ω t)| ≤ 1 / (k + 1 : ℝ) := by
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop K] with n hn
    exact hK m hm n hn t
  exact lt_of_le_of_lt hle hk

private lemma goodSet_continuous {Ω : Type*} {Q : ℕ → Ω → I → ℝ}
    (hQc : ∀ m ω, Continuous (fun t => Q m ω t))
    {ω : Ω} (hω : ω ∈ goodSet Q) :
    Continuous (fun t => limUnder atTop (fun m => Q m ω t)) :=
  (goodSet_tendstoUniformly hQc hω).continuous (Eventually.of_forall fun m => hQc m ω).frequently

private lemma eventually_mem_goodSet {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Q : ℕ → Ω → I → ℝ} {f : Ω → I → ℝ}
    (htu : ∀ᵐ ω ∂P, TendstoUniformly (fun m (t : I) => Q m ω t) (f ω) atTop) :
    ∀ᵐ ω ∂P, ω ∈ goodSet Q := by
  filter_upwards [htu] with ω hω k
  rw [Metric.tendstoUniformly_iff] at hω
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (hω (1 / (2 * (k + 1 : ℝ))) (by positivity))
  refine ⟨K, fun m hm n hn q => ?_⟩
  have hm' := hK m hm (ratPoint q)
  have hn' := hK n hn (ratPoint q)
  rw [Real.dist_eq] at hm' hn'
  rw [abs_sub_comm] at hm'
  have htri := abs_sub_le (Q m ω (ratPoint q)) (f ω (ratPoint q)) (Q n ω (ratPoint q))
  have hsum : (1 : ℝ) / (2 * (k + 1 : ℝ)) + 1 / (2 * (k + 1 : ℝ)) = 1 / (k + 1 : ℝ) := by
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    field_simp
    ring
  linarith

private lemma exists_measurable_continuous_eq_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : I → Ω → ℝ} (hXm : ∀ t, AEMeasurable (X t) P)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) :
    ∃ Xhat : I → Ω → ℝ, (∀ t, Measurable (Xhat t)) ∧ (∀ ω, Continuous (fun t => Xhat t ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, Xhat t ω = X t ω := by
  classical
  choose b hbm hbeq using fun (m : ℕ) (k : Fin (2 ^ m + 1)) =>
    hXm (dyadicPoint m k (Nat.lt_succ_iff.mp k.isLt))
  let Q : ℕ → Ω → I → ℝ := fun m ω t => dyadicInterp m (fun k => b m k ω) t
  have hQm : ∀ m t, Measurable (fun ω => Q m ω t) := by
    intro m t
    exact Finset.measurable_sum Finset.univ fun k _ => (hbm m k).mul_const _
  have hQc : ∀ m ω, Continuous (fun t => Q m ω t) := by
    intro m ω
    exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_dyadicHat m k)
  have htu : ∀ᵐ ω ∂P, TendstoUniformly (fun m (t : I) => Q m ω t) (fun t => X t ω) atTop := by
    have hae1 : ∀ᵐ ω ∂P, ∀ (p : Σ m : ℕ, Fin (2 ^ m + 1)),
        X (dyadicPoint p.1 (p.2 : ℕ) (Nat.lt_succ_iff.mp p.2.isLt)) ω = b p.1 p.2 ω := by
      rw [ae_all_iff]
      rintro ⟨m, k⟩
      exact hbeq m k
    filter_upwards [hae1, hXc] with ω hωeq hωcont
    apply dyadicInterp_tendstoUniformly hωcont (fun m k => b m k ω)
    intro m k
    exact (hωeq ⟨m, k⟩).symm
  have hgoods : ∀ᵐ ω ∂P, ω ∈ goodSet Q := eventually_mem_goodSet htu
  let Xhat : I → Ω → ℝ := fun t ω =>
    if ω ∈ goodSet Q then limUnder atTop (fun m => Q m ω t) else 0
  refine ⟨Xhat, fun t => ?_, fun ω => ?_, ?_⟩
  · have hlim : StronglyMeasurable (fun ω => limUnder atTop (fun m => Q m ω t)) :=
      StronglyMeasurable.limUnder (f := fun m ω => Q m ω t) fun m => (hQm m t).stronglyMeasurable
    exact Measurable.ite (measurableSet_goodSet Q hQm) hlim.measurable measurable_const
  · by_cases hω : ω ∈ goodSet Q
    · have : (fun t => Xhat t ω) = fun t => limUnder atTop (fun m => Q m ω t) := by
        funext t; simp [Xhat, hω]
      rw [this]
      exact goodSet_continuous hQc hω
    · have : (fun t => Xhat t ω) = fun _ => 0 := by funext t; simp [Xhat, hω]
      rw [this]; exact continuous_const
  · filter_upwards [htu, hgoods] with ω hωtu hω
    intro t
    have hlimX : Tendsto (fun m => Q m ω t) atTop (𝓝 (X t ω)) := hωtu.tendsto_at t
    have hlimUnder : limUnder atTop (fun m => Q m ω t) = X t ω := hlimX.limUnder_eq
    simp [Xhat, hω, hlimUnder]

private lemma indepFun_jump_times_of_indepFun_coefficients {Ω A S E F : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace S] [MeasurableSpace E] [MeasurableSpace F]
    {P : Measure Ω} {α : Ω → A} {σ : Ω → S} {β : ℕ → Ω → E} {B : I → Ω → F} {τ : ℕ → Ω → I}
    (h : IndepFun (fun ω => (α ω, σ ω, fun j => β j ω)) (fun ω => (fun t => B t ω, fun j => τ j ω)) P) :
    IndepFun (fun ω j => β j ω) (fun ω j => τ j ω) P := by
  have hφ : Measurable fun p : A × S × (ℕ → E) => (fun j => p.2.2 j) := by
    exact measurable_pi_iff.2 fun j => (measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)
  have hψ : Measurable fun q : (I → F) × (ℕ → I) => (fun j => q.2 j) := by
    exact measurable_pi_iff.2 fun j => (measurable_pi_apply j).comp measurable_snd
  have hcomp := h.comp hφ hψ
  simpa only [Function.comp_def] using hcomp

/-- [kallenberg2021], Theorem 27.10, last assertion, for `d = 1`: for any variables as in formula
(11), the series converges almost surely, uniformly on `[0, 1]`, and the sum defines a measurable
right-continuous process with left limits and the bridge-jump representation. -/
theorem exists_isCadlag_isBridgeJumpRepresentation_of_isBridgeJumpSystem {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {α σ : Ω → ℝ} {β : ℕ → Ω → ℝ} {B : I → Ω → ℝ} {τ : ℕ → Ω → I}
    (h : IsBridgeJumpSystem α σ β B τ P) :
    ∃ Z : I → Ω → ℝ, (∀ t, Measurable (Z t)) ∧ (∀ ω, IsCadlag fun t ↦ Z t ω) ∧
      IsBridgeJumpRepresentation Z α σ β B τ P := by
  obtain ⟨Bhat, hBm, hBc, hBeq⟩ := exists_measurable_continuous_eq_ae
    (h.isBrownianBridgeReal.isGaussianProcess.aemeasurable) h.isBrownianBridgeReal.cont
  have hindep : IndepFun (fun ω j => β j ω) (fun ω j => τ j ω) P :=
    indepFun_jump_times_of_indepFun_coefficients h.indepFun_coefficients
  have hsum : ∀ᵐ ω ∂P, Summable fun j => ‖β j ω‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using h.ae_summable
  have htfae := summable_sq_tendstoUniformly_centeredJumpSum_tfae (E := ℝ) h.measurable_jump h.isUniformFamily hindep
  obtain ⟨Y, hYm, hYc, hYconv⟩ := (htfae.out 1 3).1 hsum
  let Z : I → Ω → ℝ := fun t ω => α ω * (t : ℝ) + σ ω * Bhat t ω + Y t ω
  have hZm : ∀ t, Measurable (Z t) := by
    intro t
    exact (((h.measurable_drift.mul measurable_const).add (h.measurable_diffusion.mul (hBm t))).add (hYm t))
  have hZc : ∀ ω, IsCadlag fun t => Z t ω := by
    intro ω
    have hcont : Continuous fun t : I => α ω * (t : ℝ) + σ ω * Bhat t ω :=
      (continuous_const.mul continuous_subtype_val).add (continuous_const.mul (hBc ω))
    have hadd : IsCadlag fun t : I => (α ω * (t : ℝ) + σ ω * Bhat t ω) + Y t ω :=
      IsCadlag.add hcont.isCadlag (hYc ω)
    simpa only [Z, Pi.add_apply] using hadd
  refine ⟨Z, hZm, hZc, { toIsBridgeJumpSystem := h, ae_tendstoUniformly := ?_ }⟩
  filter_upwards [hYconv, hBeq] with ω hωY hωB
  rw [Metric.tendstoUniformly_iff] at hωY ⊢
  intro ε hε
  filter_upwards [hωY ε hε] with n hn t
  simp only [Z]
  rw [← hωB t, dist_add_left]
  exact hn t

/-- [kallenberg2021], Theorem 27.10, last assertion, in `ℝᵈ`: for any variables as in formula (11),
the series converges almost surely, uniformly on `[0, 1]`, and the sum defines a measurable
right-continuous process with left limits and the bridge-jump representation. -/
theorem exists_isCadlag_isBridgeJumpRepresentationVec_of_isBridgeJumpSystemVec {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {d : ℕ} {α : Ω → EuclideanSpace ℝ (Fin d)}
    {σ : Ω → Matrix (Fin d) (Fin d) ℝ}
    {β : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {B : I → Ω → EuclideanSpace ℝ (Fin d)} {τ : ℕ → Ω → I}
    (h : IsBridgeJumpSystemVec α σ β B τ P) :
    ∃ Z : I → Ω → EuclideanSpace ℝ (Fin d), (∀ t, Measurable (Z t)) ∧ (∀ ω, IsCadlag fun t ↦ Z t ω) ∧
      IsBridgeJumpRepresentationVec Z α σ β B τ P := by
  choose Bi hBim hBic hBieq using fun i : Fin d =>
    exists_measurable_continuous_eq_ae
      (h.isBrownianBridgeVec.isBrownianBridgeReal i).isGaussianProcess.aemeasurable
      (h.isBrownianBridgeVec.isBrownianBridgeReal i).cont
  let Bhat : I → Ω → EuclideanSpace ℝ (Fin d) := fun t ω =>
    WithLp.toLp 2 (fun i : Fin d => Bi i t ω)
  have hBm : ∀ t, Measurable (Bhat t) := by
    intro t
    have hcoord : Measurable (fun ω : Ω => fun i : Fin d => Bi i t ω) :=
      measurable_pi_iff.2 fun i => hBim i t
    exact (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp hcoord
  have hBc : ∀ ω, Continuous (fun t : I => Bhat t ω) := by
    intro ω
    have hcoord : Continuous (fun t : I => fun i : Fin d => Bi i t ω) :=
      continuous_pi fun i => hBic i ω
    exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hcoord
  have hBeq : ∀ᵐ ω ∂P, ∀ t, Bhat t ω = B t ω := by
    have hall : ∀ᵐ ω ∂P, ∀ i : Fin d, ∀ t, Bi i t ω = B t ω i := by
      rw [eventually_all]
      intro i
      exact hBieq i
    filter_upwards [hall] with ω hω t
    rw [WithLp.ext_iff]
    funext i
    simpa [Bhat] using hω i t
  have hindep : IndepFun (fun ω j => β j ω) (fun ω j => τ j ω) P :=
    indepFun_jump_times_of_indepFun_coefficients h.indepFun_coefficients
  have htfae := summable_sq_tendstoUniformly_centeredJumpSum_tfae (E := EuclideanSpace ℝ (Fin d))
    h.measurable_jump h.isUniformFamily hindep
  obtain ⟨Y, hYm, hYc, hYconv⟩ := (htfae.out 1 3).1 h.ae_summable
  let Z : I → Ω → EuclideanSpace ℝ (Fin d) := fun t ω =>
    (t : ℝ) • α ω + Matrix.toEuclideanLin (σ ω) (Bhat t ω) + Y t ω
  have hZm (t : I) : Measurable (Z t) :=
    ((h.measurable_drift.const_smul (t : ℝ)).add (measurable_toEuclideanLin_comp h.measurable_diffusion (hBm t))).add (hYm t)
  have hZc : ∀ ω, IsCadlag fun t => Z t ω := by
    intro ω
    have hlincont : Continuous fun t : I => Matrix.toEuclideanLin (σ ω) (Bhat t ω) :=
      (LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin (σ ω))).comp (hBc ω)
    have hcont : Continuous fun t : I => (t : ℝ) • α ω + Matrix.toEuclideanLin (σ ω) (Bhat t ω) :=
      (continuous_subtype_val.smul continuous_const).add hlincont
    have hadd : IsCadlag fun t : I =>
        ((t : ℝ) • α ω + Matrix.toEuclideanLin (σ ω) (Bhat t ω)) + Y t ω :=
      IsCadlag.add hcont.isCadlag (hYc ω)
    simpa only [Z, Pi.add_apply] using hadd
  refine ⟨Z, hZm, hZc, { toIsBridgeJumpSystemVec := h, ae_tendstoUniformly := ?_ }⟩
  filter_upwards [hYconv, hBeq] with ω hωY hωB
  rw [Metric.tendstoUniformly_iff] at hωY ⊢
  intro ε hε
  filter_upwards [hωY ε hε] with n hn t
  simp only [Z]
  rw [← hωB t, dist_add_left]
  exact hn t

/-! ### The characteristic function, for fixed coefficients -/

private lemma cov_bridge_increments {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : I → Ω → ℝ} (hX : IsBrownianBridgeReal X P)
    {K : ℕ} {t : Fin (K + 1) → I} (htmono : Monotone t) (k l : Fin K) :
    cov[fun ω => X (t k.succ) ω - X (t k.castSucc) ω,
        fun ω => X (t l.succ) ω - X (t l.castSucc) ω; P] =
      (if k = l then bridgeWeight t k else 0) - bridgeWeight t k * bridgeWeight t l := by
  have hmem (s : I) : MemLp (X s) 2 P :=
    (hX.isGaussianProcess.hasGaussianLaw_eval s).memLp (by simp)
  have hkey : cov[fun ω => X (t k.succ) ω - X (t k.castSucc) ω,
      fun ω => X (t l.succ) ω - X (t l.castSucc) ω; P] =
      cov[X (t k.succ), X (t l.succ); P] - cov[X (t k.succ), X (t l.castSucc); P] -
        cov[X (t k.castSucc), X (t l.succ); P] + cov[X (t k.castSucc), X (t l.castSucc); P] := by
    change cov[X (t k.succ) - X (t k.castSucc), X (t l.succ) - X (t l.castSucc); P] = _
    rw [covariance_sub_left (hmem _) (hmem _) ((hmem _).sub (hmem _)),
      covariance_sub_right (hmem _) (hmem _) (hmem _),
      covariance_sub_right (hmem _) (hmem _) (hmem _)]
    ring
  rw [hkey, hX.covariance_eval, hX.covariance_eval, hX.covariance_eval, hX.covariance_eval]
  have hcast_le (i j : Fin (K + 1)) (hij : i ≤ j) : (t i : ℝ) ≤ (t j : ℝ) :=
    (htmono hij : t i ≤ t j)
  rcases le_total k l with hkl | hkl
  · rcases eq_or_lt_of_le hkl with hEq | hlt
    · rw [← hEq]
      have hle : (t k.castSucc : ℝ) ≤ (t k.succ : ℝ) := hcast_le _ _ (Fin.castSucc_le_succ k)
      simp only [ite_true, bridgeWeight]
      rw [min_self, min_eq_left hle, min_eq_right hle, min_self]
      ring
    · have hle1 : (t k.succ : ℝ) ≤ (t l.castSucc : ℝ) :=
        hcast_le _ _ (by exact Fin.le_def.mpr (Nat.succ_le_of_lt hlt))
      have hle2 : (t k.castSucc : ℝ) ≤ (t l.succ : ℝ) :=
        hcast_le _ _ (by exact Fin.le_def.mpr (Nat.le_succ_of_le (Nat.le_of_lt hlt)))
      have hle3 : (t k.castSucc : ℝ) ≤ (t l.castSucc : ℝ) :=
        hcast_le _ _ (by exact Fin.le_def.mpr (Nat.le_of_lt hlt))
      have hkne : k ≠ l := ne_of_lt hlt
      simp [hkne, bridgeWeight]
      rw [min_eq_left (hle1.trans (hcast_le _ _ (Fin.castSucc_le_succ l))),
        min_eq_left hle1, min_eq_left hle2, min_eq_left hle3]
      ring
  · rcases eq_or_lt_of_le hkl with hEq | hlt
    · rw [hEq]
      have hle : (t k.castSucc : ℝ) ≤ (t k.succ : ℝ) := hcast_le _ _ (Fin.castSucc_le_succ k)
      simp only [ite_true, bridgeWeight]
      rw [min_self, min_eq_left hle, min_eq_right hle, min_self]
      ring
    · have hle1 : (t l.succ : ℝ) ≤ (t k.castSucc : ℝ) :=
        hcast_le _ _ (by exact Fin.le_def.mpr (Nat.succ_le_of_lt hlt))
      have hle2 : (t l.castSucc : ℝ) ≤ (t k.succ : ℝ) :=
        hcast_le _ _ (by exact Fin.le_def.mpr (Nat.le_succ_of_le (Nat.le_of_lt hlt)))
      have hle3 : (t l.castSucc : ℝ) ≤ (t k.castSucc : ℝ) :=
        hcast_le _ _ (by exact Fin.le_def.mpr (Nat.le_of_lt hlt))
      have hkne : k ≠ l := ne_of_gt hlt
      simp [hkne, bridgeWeight]
      rw [min_eq_right (hle1.trans (hcast_le _ _ (Fin.castSucc_le_succ k))),
        min_eq_right hle2, min_eq_right hle1, min_eq_right hle3]
      ring

private lemma integral_exp_sum_mul_sub_brownianBridge {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : I → Ω → ℝ} (hX : IsBrownianBridgeReal X P)
    {K : ℕ} {t : Fin (K + 1) → I} (htmono : Monotone t) (a : Fin K → ℝ) :
    ∫ ω, Complex.exp (Complex.I * ((∑ k : Fin K, a k * (X (t k.succ) ω - X (t k.castSucc) ω)) : ℂ)) ∂P
      = Complex.exp (-(((∑ k : Fin K, bridgeWeight t k * a k ^ 2 -
          (∑ k : Fin K, bridgeWeight t k * a k) ^ 2) / 2 : ℝ)) : ℂ) := by
  let Y : Fin K → Ω → ℝ := fun k ω => X (t k.succ) ω - X (t k.castSucc) ω
  let Zω : Ω → ℝ := fun ω => ∑ k : Fin K, a k * Y k ω
  have hmemX (s : I) : MemLp (X s) 2 P :=
    (hX.isGaussianProcess.hasGaussianLaw_eval s).memLp (by simp)
  have hmemY (k : Fin K) : MemLp (Y k) 2 P := (hmemX _).sub (hmemX _)
  have hmemZk (k : Fin K) : MemLp (fun ω => a k * Y k ω) 2 P :=
    (hmemY k).const_mul (a k)
  have hY : HasGaussianLaw (fun ω (k : Fin K) => Y k ω) P :=
    hX.isGaussianProcess.hasGaussianLaw_increments (n := K) (t := t)
  let L : (Fin K → ℝ) →L[ℝ] ℝ := ∑ k : Fin K, a k • ContinuousLinearMap.proj k
  have hZ : HasGaussianLaw Zω P := by
    have := hY.map L
    convert this using 1
    funext ω
    simp [Zω, Y, L]
  have hmean : ∫ ω, Zω ω ∂P = 0 := by
    have hEq : Zω = fun ω => ∑ k : Fin K, a k * Y k ω := rfl
    rw [hEq]
    rw [integral_finsetSum Finset.univ (fun k _ =>
      ((hmemY k).integrable (by norm_num)).const_mul (a k))]
    simp_rw [integral_const_mul]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hYk : Y k = fun ω => X (t k.succ) ω - X (t k.castSucc) ω := rfl
    rw [hYk, integral_sub ((hmemX _).integrable (by norm_num)) ((hmemX _).integrable (by norm_num)),
      hX.integral_eval, hX.integral_eval, sub_self, mul_zero]
  have hvar : Var[Zω; P] = ∑ k : Fin K, bridgeWeight t k * a k ^ 2 -
      (∑ k : Fin K, bridgeWeight t k * a k) ^ 2 := by
    have hsumZ : Zω = ∑ k : Fin K, fun ω => a k * Y k ω := by
      funext ω; simp [Zω]
    rw [hsumZ, variance_sum hmemZk]
    have hcov (k l : Fin K) := cov_bridge_increments hX htmono k l
    calc ∑ k : Fin K, ∑ l : Fin K,
          cov[fun ω => a k * Y k ω, fun ω => a l * Y l ω; P]
        = ∑ k : Fin K, ∑ l : Fin K, a k * (a l * cov[Y k, Y l; P]) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [covariance_const_mul_left (c := a k), covariance_const_mul_right (c := a l)]
      _ = ∑ k : Fin K, ∑ l : Fin K,
            a k * (a l * ((if k = l then bridgeWeight t k else 0) -
              bridgeWeight t k * bridgeWeight t l)) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
          rw [hcov k l]
    have hsplit : ∀ k l : Fin K,
        a k * (a l * ((if k = l then bridgeWeight t k else 0) - bridgeWeight t k * bridgeWeight t l)) =
          a k * a l * (if k = l then bridgeWeight t k else 0) -
            (a k * bridgeWeight t k) * (a l * bridgeWeight t l) := by
      intro k l; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    have hdiag : ∑ k : Fin K, ∑ l : Fin K, a k * a l * (if k = l then bridgeWeight t k else 0) =
        ∑ k : Fin K, bridgeWeight t k * a k ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · simp only [ite_true]; ring
      · intro l _ hlk
        simp [Ne.symm hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hdiag]
    have hprod : ∑ k : Fin K, ∑ l : Fin K, (a k * bridgeWeight t k) * (a l * bridgeWeight t l) =
        (∑ k : Fin K, bridgeWeight t k * a k) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hprod]
  have hinner (x : Ω) : inner ℝ (1 : ℝ) (Zω x) = Zω x := by simp
  have hchar : ∫ ω, Complex.exp (Complex.I * ((Zω ω : ℝ) : ℂ)) ∂P = charFun (P.map Zω) 1 := by
    rw [charFun_apply_real]
    rw [integral_map hZ.aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp [mul_comm]
  have hmap := hZ.charFun_map_eq (1 : ℝ)
  have hinner_eq : (fun ω => inner ℝ (1 : ℝ) (Zω ω)) = Zω := funext hinner
  rw [hinner_eq, hmean, hvar] at hmap
  have hcongr : (fun ω => Complex.exp (Complex.I * ((∑ k : Fin K,
        a k * (X (t k.succ) ω - X (t k.castSucc) ω)) : ℂ))) =
      fun ω => Complex.exp (Complex.I * ((Zω ω : ℝ) : ℂ)) := by
    funext ω; simp [Zω, Y]
  rw [hcongr, hchar, hmap]
  congr 1
  push_cast
  ring

private lemma integral_exp_bridge_vec {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : I → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianBridgeVec B P)
    {K : ℕ} {t : Fin (K + 1) → I} (htmono : Monotone t) (w : Fin K → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, Complex.exp (Complex.I * ((∑ k : Fin K, inner ℝ (w k) (B (t k.succ) ω - B (t k.castSucc) ω)) : ℂ)) ∂P
      = Complex.exp (-(((∑ k : Fin K, bridgeWeight t k * ‖w k‖ ^ 2 -
          ‖∑ k : Fin K, bridgeWeight t k • w k‖ ^ 2) / 2 : ℝ)) : ℂ) := by
  let Xi : Fin d → Ω → ℝ := fun i ω =>
    ∑ k : Fin K, (w k i) * (B (t k.succ) ω i - B (t k.castSucc) ω i)
  let g : (i : Fin d) → (I → ℝ) → ℝ := fun i x =>
    ∑ k : Fin K, (w k i) * (x (t k.succ) - x (t k.castSucc))
  have hg (i : Fin d) : Measurable (g i) := by
    refine Finset.measurable_sum Finset.univ fun k _ => ?_
    have h1 : Measurable fun x : I → ℝ => x (t k.succ) :=
      measurable_pi_apply (t k.succ)
    have h2 : Measurable fun x : I → ℝ => x (t k.castSucc) :=
      measurable_pi_apply (t k.castSucc)
    exact measurable_const.mul (h1.sub h2)
  have hXi_indep : iIndepFun Xi P := by
    have h := hB.iIndepFun.comp g hg
    simpa [Xi, g, Function.comp_def] using h
  have hinner : ∀ (ω : Ω) (k : Fin K),
      inner ℝ (w k) (B (t k.succ) ω - B (t k.castSucc) ω) =
        ∑ i : Fin d, (w k i) * (B (t k.succ) ω i - B (t k.castSucc) ω i) := by
    intro ω k
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have hcongr : (fun ω : Ω => Complex.exp (Complex.I *
        ((∑ k : Fin K, inner ℝ (w k) (B (t k.succ) ω - B (t k.castSucc) ω)) : ℂ))) =
      fun ω => ∏ i : Fin d, Complex.exp (Complex.I * ((Xi i ω : ℝ) : ℂ)) := by
    funext ω
    have hsum : (∑ k : Fin K, inner ℝ (w k) (B (t k.succ) ω - B (t k.castSucc) ω)) =
        ∑ i : Fin d, Xi i ω := by
      simp_rw [hinner ω]
      rw [Finset.sum_comm]
    have hsumC : Complex.I * (∑ k : Fin K,
        ((inner ℝ (w k) (B (t k.succ) ω - B (t k.castSucc) ω) : ℝ) : ℂ)) =
        ∑ i : Fin d, Complex.I * ((Xi i ω : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sum, hsum, Complex.ofReal_sum, Finset.mul_sum]
    change Complex.exp (Complex.I * (∑ k : Fin K,
      ((inner ℝ (w k) (B (t k.succ) ω - B (t k.castSucc) ω) : ℝ) : ℂ))) =
      ∏ i : Fin d, Complex.exp (Complex.I * ((Xi i ω : ℝ) : ℂ))
    rw [hsumC, ← Complex.exp_sum]
  rw [hcongr]
  let Yexp : Fin d → Ω → ℂ := fun i ω => Complex.exp (Complex.I * ((Xi i ω : ℝ) : ℂ))
  have hXim (i : Fin d) : AEMeasurable (Xi i) P := by
    have hBmeas (s : I) : AEMeasurable (fun ω => B s ω i) P :=
      (hB.isBrownianBridgeReal i).isGaussianProcess.aemeasurable s
    have hsum := Finset.aemeasurable_sum (μ := P) Finset.univ
      (f := fun k ω => (w k i) * (B (t k.succ) ω i - B (t k.castSucc) ω i))
      (fun k _ => AEMeasurable.const_mul ((hBmeas _).sub (hBmeas _)) (w k i))
    convert hsum using 1
    funext ω
    simp [Xi, Finset.sum_apply]
  have hgC : Measurable fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)) := by
    exact Complex.continuous_exp.measurable.comp (measurable_const.mul Complex.ofRealCLM.measurable)
  have hYindep : iIndepFun Yexp P := by
    have h := hXi_indep.comp (fun _ : Fin d => fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
      (fun _ => hgC)
    simpa [Yexp, Function.comp_def] using h
  have hYmeas (i : Fin d) : AEStronglyMeasurable (Yexp i) P :=
    AEMeasurable.aestronglyMeasurable ((hgC.comp_aemeasurable (hXim i)))
  have hprod_int := hYindep.integral_fun_prod_eq_prod_integral hYmeas
  change ∫ ω, ∏ i : Fin d, Yexp i ω ∂P = _
  rw [hprod_int]
  change ∏ i : Fin d, ∫ ω, Complex.exp (Complex.I * ((Xi i ω : ℝ) : ℂ)) ∂P = _
  have hcoord (i : Fin d) :
      ∫ ω, Complex.exp (Complex.I * ((Xi i ω : ℝ) : ℂ)) ∂P =
        Complex.exp (-(((∑ k : Fin K, bridgeWeight t k * (w k i) ^ 2 -
          (∑ k : Fin K, bridgeWeight t k * (w k i)) ^ 2) / 2 : ℝ)) : ℂ) := by
    have hscalar := integral_exp_sum_mul_sub_brownianBridge (hB.isBrownianBridgeReal i) htmono (fun k => w k i)
    convert hscalar using 2 with ω
    simp [Xi]
  simp_rw [hcoord]
  rw [← Complex.exp_sum]
  congr 1
  -- compare real exponents
  have hnorm1 : ∑ k : Fin K, bridgeWeight t k * ‖w k‖ ^ 2 =
      ∑ i : Fin d, ∑ k : Fin K, bridgeWeight t k * (w k i) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  have hnorm2 : ‖∑ k : Fin K, bridgeWeight t k • w k‖ ^ 2 =
      ∑ i : Fin d, (∑ k : Fin K, bridgeWeight t k * (w k i)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp [Finset.sum_apply]
  rw [hnorm1, hnorm2]
  rw [Finset.sum_neg_distrib]
  congr 1
  rw [← Complex.ofReal_sum]
  congr 1
  rw [← Finset.sum_div, Finset.sum_sub_distrib]

private lemma exists_interval_index {K : ℕ} {t : Fin (K + 1) → I}
    (htmono : Monotone t) (ht0 : (t 0 : ℝ) = 0) (htK : (t (Fin.last K) : ℝ) = 1)
    {r : I} (hr : r ≠ 0) :
    ∃ k : Fin K, t k.castSucc < r ∧ r ≤ t k.succ ∧
      (∀ j : Fin K, j < k → r > t j.succ) ∧ (∀ j : Fin K, k < j → r ≤ t j.castSucc) := by
  rcases Nat.eq_zero_or_pos K with rfl | hKpos
  · exfalso
    have h0 : (t 0 : ℝ) = 0 := ht0
    have h1 : (t (Fin.last 0) : ℝ) = 1 := htK
    have : Fin.last 0 = (0 : Fin 1) := rfl
    rw [this] at h1
    linarith
  have hrpos : (0 : ℝ) < (r : ℝ) := by
    have hr0 : (r : ℝ) ≠ 0 := by
      intro h; exact hr (Subtype.ext h)
    exact lt_of_le_of_ne r.2.1 (Ne.symm hr0)
  let P : ℕ → Prop := fun n => ∃ hn : n < K, (r : ℝ) ≤ (t ⟨n + 1, Nat.succ_lt_succ hn⟩ : ℝ)
  have hP : ∃ n, P n := by
    refine ⟨K - 1, Nat.sub_lt hKpos Nat.one_pos, ?_⟩
    have heq : (⟨K - 1 + 1, Nat.succ_lt_succ (Nat.sub_lt hKpos Nat.one_pos)⟩ : Fin (K + 1)) = Fin.last K := by
      apply Fin.ext
      simp [Nat.sub_add_cancel hKpos]
    rw [heq, htK]
    exact r.2.2
  let n0 := Nat.find hP
  have hspec := Nat.find_spec hP
  obtain ⟨hn0, hle⟩ := hspec
  let k : Fin K := ⟨n0, hn0⟩
  have hk_succ : (⟨n0 + 1, Nat.succ_lt_succ hn0⟩ : Fin (K + 1)) = k.succ := by
    apply Fin.ext; simp [k]
  have hrle : r ≤ t k.succ := by
    rwa [hk_succ] at hle
  have hcast_lt : t k.castSucc < r := by
    rcases Nat.eq_zero_or_pos n0 with hn0z | hn0pos
    · have hkc : k.castSucc = (0 : Fin (K + 1)) := by
        apply Fin.ext; simp [k, hn0z]
      rw [hkc]
      change (t 0 : ℝ) < (r : ℝ)
      rw [ht0]
      exact hrpos
    · have hnot : ¬ P (n0 - 1) := Nat.find_min hP (Nat.sub_lt hn0pos Nat.one_pos)
      have hltK : n0 - 1 < K := lt_of_le_of_lt (Nat.sub_le n0 1) hn0
      have hnot' : ¬ (r : ℝ) ≤ (t ⟨(n0 - 1) + 1, Nat.succ_lt_succ hltK⟩ : ℝ) := by
        intro h; exact hnot ⟨hltK, h⟩
      have heq : (⟨(n0 - 1) + 1, Nat.succ_lt_succ hltK⟩ : Fin (K + 1)) = k.castSucc := by
        apply Fin.ext; simp [k, Nat.sub_add_cancel hn0pos]
      rw [heq] at hnot'
      exact lt_of_not_ge hnot'
  have hbefore : ∀ j : Fin K, j < k → r > t j.succ := by
    intro j hj
    have hjlt : j.val < n0 := hj
    have hnot : ¬ P j.val := Nat.find_min hP hjlt
    have hnot' : ¬ (r : ℝ) ≤ (t ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : ℝ) := by
      intro h; exact hnot ⟨j.isLt, h⟩
    have heq : (⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ : Fin (K + 1)) = j.succ := by
      apply Fin.ext; simp
    rw [heq] at hnot'
    exact lt_of_not_ge hnot'
  have hafter : ∀ j : Fin K, k < j → r ≤ t j.castSucc := by
    intro j hj
    have hle1 : k.succ ≤ j.castSucc := by
      apply Fin.le_def.mpr
      simp only [Fin.val_succ, Fin.val_castSucc]
      exact hj
    exact hrle.trans (htmono hle1)
  exact ⟨k, hcast_lt, hrle, hbefore, hafter⟩

private lemma integral_step_eq_sum {K : ℕ} {t : Fin (K + 1) → I}
    (htmono : Monotone t) (c : Fin K → ℂ) :
    ∫ r : I, (∑ k : Fin K, (Set.Ioc (t k.castSucc) (t k.succ)).indicator (fun _ => c k) r) ∂volume
      = ∑ k : Fin K, ((t k.succ : ℝ) - (t k.castSucc : ℝ) : ℂ) * c k := by
  rw [integral_finsetSum Finset.univ]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real,
      unitInterval.volume_Ioc]
    have hle : (t k.castSucc : ℝ) ≤ (t k.succ : ℝ) := htmono (Fin.castSucc_le_succ k)
    rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hle), ← Complex.ofReal_sub, Complex.real_smul]
  · intro k _
    exact (integrable_const (c k)).indicator measurableSet_Ioc

private lemma integral_jump_exp_single {d : ℕ} {K : ℕ} {t : Fin (K + 1) → I}
    (htmono : Monotone t) (ht0 : (t 0 : ℝ) = 0) (htK : (t (Fin.last K) : ℝ) = 1)
    (u : Fin K → EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin d)) :
    ∫ r : I, Complex.exp (Complex.I * (∑ k : Fin K,
        ((Set.Iic (t k.succ)).indicator (fun _ => (1 : ℝ)) r -
          (Set.Iic (t k.castSucc)).indicator (fun _ => (1 : ℝ)) r -
            bridgeWeight t k) * inner ℝ (u k) b : ℝ)) ∂volume
      = ∑ k : Fin K, (bridgeWeight t k : ℂ) *
          Complex.exp (Complex.I * ((inner ℝ (u k - ∑ j : Fin K, bridgeWeight t j • u j) b : ℝ) : ℂ)) := by
  let a : Fin K → ℝ := fun k => inner ℝ (u k) b
  let abar : ℝ := ∑ j : Fin K, bridgeWeight t j * a j
  let c : Fin K → ℂ := fun k => Complex.exp (Complex.I * ((a k - abar : ℝ) : ℂ))
  have hc (k : Fin K) :
      Complex.exp (Complex.I * ((inner ℝ (u k - ∑ j : Fin K, bridgeWeight t j • u j) b : ℝ) : ℂ)) = c k := by
    simp only [c]
    congr 2
    simp only [a, abar]
    rw [inner_sub_left, sum_inner]
    simp only [inner_smul_left, starRingEnd_apply, star_trivial]
  have hpoint : ∀ r : I, r ≠ 0 →
      Complex.exp (Complex.I * (∑ k : Fin K,
        ((Set.Iic (t k.succ)).indicator (fun _ => (1 : ℝ)) r -
          (Set.Iic (t k.castSucc)).indicator (fun _ => (1 : ℝ)) r -
            bridgeWeight t k) * a k : ℝ)) =
      ∑ k : Fin K, (Set.Ioc (t k.castSucc) (t k.succ)).indicator (fun _ => c k) r := by
    intro r hr
    obtain ⟨k0, hk0cast, hk0succ, hbefore, hafter⟩ := exists_interval_index htmono ht0 htK hr
    have hsum1 : ∑ k : Fin K, (((Set.Iic (t k.succ)).indicator (fun _ => (1 : ℝ)) r -
          (Set.Iic (t k.castSucc)).indicator (fun _ => (1 : ℝ)) r -
            bridgeWeight t k) * a k) = a k0 - abar := by
      have hstep : ∀ k : Fin K, (((Set.Iic (t k.succ)).indicator (fun _ => (1 : ℝ)) r -
          (Set.Iic (t k.castSucc)).indicator (fun _ => (1 : ℝ)) r -
            bridgeWeight t k) * a k) =
          (((Set.Iic (t k.succ)).indicator (fun _ => (1 : ℝ)) r -
            (Set.Iic (t k.castSucc)).indicator (fun _ => (1 : ℝ)) r) * a k) - bridgeWeight t k * a k := by
        intro k; ring
      simp_rw [hstep, Finset.sum_sub_distrib]
      have hind : ∑ k : Fin K, (((Set.Iic (t k.succ)).indicator (fun _ => (1 : ℝ)) r -
            (Set.Iic (t k.castSucc)).indicator (fun _ => (1 : ℝ)) r) * a k) =
          (((Set.Iic (t k0.succ)).indicator (fun _ => (1 : ℝ)) r -
            (Set.Iic (t k0.castSucc)).indicator (fun _ => (1 : ℝ)) r) * a k0) := by
        refine Finset.sum_eq_single (s := Finset.univ) k0 ?_ ?_
        · intro k _ hkne
          rcases lt_or_gt_of_ne hkne with hlt | hgt
          · have h1 : r ∉ Set.Iic (t k.succ) := by
              simp only [Set.mem_Iic]; exact not_le.mpr (hbefore k hlt)
            have h2 : r ∉ Set.Iic (t k.castSucc) := by
              simp only [Set.mem_Iic]
              exact not_le.mpr (lt_of_le_of_lt (htmono (Fin.castSucc_le_succ k)) (hbefore k hlt))
            simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
          · have h1 : r ∈ Set.Iic (t k.castSucc) := hafter k hgt
            have h2 : r ∈ Set.Iic (t k.succ) := le_trans h1 (htmono (Fin.castSucc_le_succ k))
            simp [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · intro hnot; exact absurd (Finset.mem_univ k0) hnot
      have hk0val : (((Set.Iic (t k0.succ)).indicator (fun _ => (1 : ℝ)) r -
          (Set.Iic (t k0.castSucc)).indicator (fun _ => (1 : ℝ)) r) * a k0) = a k0 := by
        simp [Set.indicator_of_mem (show r ∈ Set.Iic (t k0.succ) from hk0succ),
          Set.indicator_of_notMem (show r ∉ Set.Iic (t k0.castSucc) from not_le.mpr hk0cast)]
      rw [hind, hk0val]
    have hind2 : ∑ k : Fin K, (Set.Ioc (t k.castSucc) (t k.succ)).indicator (fun _ => c k) r =
        (Set.Ioc (t k0.castSucc) (t k0.succ)).indicator (fun _ => c k0) r := by
      refine Finset.sum_eq_single (s := Finset.univ) k0 ?_ ?_
      · intro k _ hkne
        rcases lt_or_gt_of_ne hkne with hlt | hgt
        · have h1 : r ∉ Set.Ioc (t k.castSucc) (t k.succ) := by
            simp only [Set.mem_Ioc, not_and]
            intro _ h2
            exact not_le.mpr (hbefore k hlt) h2
          simp [Set.indicator_of_notMem h1]
        · have h1 : r ∉ Set.Ioc (t k.castSucc) (t k.succ) := by
            simp only [Set.mem_Ioc, not_and]
            intro h2 _
            exact not_lt.mpr (hafter k hgt) h2
          simp [Set.indicator_of_notMem h1]
      · intro hnot; exact absurd (Finset.mem_univ k0) hnot
    have hk0val2 : (Set.Ioc (t k0.castSucc) (t k0.succ)).indicator (fun _ => c k0) r = c k0 := by
      have h1 : r ∈ Set.Ioc (t k0.castSucc) (t k0.succ) := ⟨hk0cast, hk0succ⟩
      simp [Set.indicator_of_mem h1]
    rw [hsum1, hind2, hk0val2]
  have hne0 : ∀ᵐ r : I ∂volume, r ≠ 0 := by
    rw [ae_iff]
    simp
  have hae : (fun r : I => Complex.exp (Complex.I * (∑ k : Fin K,
        ((Set.Iic (t k.succ)).indicator (fun _ => (1 : ℝ)) r -
          (Set.Iic (t k.castSucc)).indicator (fun _ => (1 : ℝ)) r -
            bridgeWeight t k) * a k : ℝ))) =ᵐ[volume]
      fun r : I => ∑ k : Fin K, (Set.Ioc (t k.castSucc) (t k.succ)).indicator (fun _ => c k) r := by
    filter_upwards [hne0] with r hr
    exact hpoint r hr
  have hcongr : (fun r : I => Complex.exp (Complex.I * (∑ k : Fin K,
        ((Set.Iic (t k.succ)).indicator (fun _ => (1 : ℝ)) r -
          (Set.Iic (t k.castSucc)).indicator (fun _ => (1 : ℝ)) r -
            bridgeWeight t k) * inner ℝ (u k) b : ℝ))) =
      fun r : I => Complex.exp (Complex.I * (∑ k : Fin K,
        ((Set.Iic (t k.succ)).indicator (fun _ => (1 : ℝ)) r -
          (Set.Iic (t k.castSucc)).indicator (fun _ => (1 : ℝ)) r -
            bridgeWeight t k) * a k : ℝ)) := by
    funext r
    congr 2
  rw [hcongr, integral_congr_ae hae, integral_step_eq_sum htmono c]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hc k]
  unfold bridgeWeight
  push_cast
  ring

private lemma inner_centeredJumpSum_diff {d : ℕ} {K : ℕ} {t : Fin (K + 1) → I}
    (b : ℕ → EuclideanSpace ℝ (Fin d)) (τ : ℕ → I) (n : ℕ)
    (u : Fin K → EuclideanSpace ℝ (Fin d)) :
    (∑ k : Fin K, inner ℝ (u k) (centeredJumpSum b τ n (t k.succ) - centeredJumpSum b τ n (t k.castSucc)))
      = ∑ j ∈ Finset.range n, ∑ k : Fin K,
          ((Set.Iic (t k.succ)).indicator (fun _ => (1 : ℝ)) (τ j) -
            (Set.Iic (t k.castSucc)).indicator (fun _ => (1 : ℝ)) (τ j) -
              bridgeWeight t k) * inner ℝ (u k) (b j) := by
  simp only [centeredJumpSum, inner_sub_right, inner_sum, inner_smul_right]
  have hinner : ∀ k : Fin K,
      (∑ j ∈ Finset.range n, ((Set.Iic (t k.succ)).indicator (fun _ => (1 : ℝ)) (τ j) - (t k.succ : ℝ)) *
          inner ℝ (u k) (b j)) -
        (∑ j ∈ Finset.range n, ((Set.Iic (t k.castSucc)).indicator (fun _ => (1 : ℝ)) (τ j) - (t k.castSucc : ℝ)) *
          inner ℝ (u k) (b j)) =
      ∑ j ∈ Finset.range n, ((Set.Iic (t k.succ)).indicator (fun _ => (1 : ℝ)) (τ j) -
        (Set.Iic (t k.castSucc)).indicator (fun _ => (1 : ℝ)) (τ j) - bridgeWeight t k) *
          inner ℝ (u k) (b j) := by
    intro k
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold bridgeWeight
    ring
  rw [Finset.sum_congr rfl (fun k _ => hinner k)]
  rw [Finset.sum_comm]

private noncomputable def jumpExp {d : ℕ} {K : ℕ} (t : Fin (K + 1) → I)
    (u : Fin K → EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin d)) (r : I) : ℝ :=
  ∑ k : Fin K, ((Set.Iic (t k.succ)).indicator (fun _ => (1 : ℝ)) r -
    (Set.Iic (t k.castSucc)).indicator (fun _ => (1 : ℝ)) r - bridgeWeight t k) *
      inner ℝ (u k) b

private lemma measurable_jumpExp {d : ℕ} {K : ℕ} (t : Fin (K + 1) → I)
    (u : Fin K → EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin d)) :
    Measurable (jumpExp t u b) := by
  unfold jumpExp
  refine Finset.measurable_sum Finset.univ fun k _ => ?_
  have h1 : Measurable fun r : I => (Set.Iic (t k.succ)).indicator (fun _ => (1 : ℝ)) r :=
    measurable_const.indicator measurableSet_Iic
  have h2 : Measurable fun r : I => (Set.Iic (t k.castSucc)).indicator (fun _ => (1 : ℝ)) r :=
    measurable_const.indicator measurableSet_Iic
  exact ((h1.sub h2).sub measurable_const).mul measurable_const

private lemma integral_jump_exp {d : ℕ} {K : ℕ} {t : Fin (K + 1) → I}
    (htmono : Monotone t) (ht0 : (t 0 : ℝ) = 0) (htK : (t (Fin.last K) : ℝ) = 1)
    (u : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) (b : ℕ → EuclideanSpace ℝ (Fin d))
    {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {τ : ℕ → Ω → I} (hτ : IsUniformFamily τ P) :
    ∫ ω, Complex.exp (Complex.I * ((∑ k : Fin K,
        inner ℝ (u k) (centeredJumpSum b (fun j => τ j ω) n (t k.succ) -
          centeredJumpSum b (fun j => τ j ω) n (t k.castSucc)) : ℝ) : ℂ)) ∂P
      = ∏ j ∈ Finset.range n, ∑ k : Fin K, (bridgeWeight t k : ℂ) *
          Complex.exp (Complex.I * ((inner ℝ (u k - ∑ j' : Fin K, bridgeWeight t j' • u j') (b j) : ℝ) : ℂ)) := by
  let bFin : Fin n → EuclideanSpace ℝ (Fin d) := fun j => b j.val
  let τFin : Fin n → Ω → I := fun j ω => τ j.val ω
  have hτ_indep : iIndepFun τFin P := by
    have h := hτ.iIndepFun.precomp (g := fun j : Fin n => (j : ℕ)) Fin.val_injective
    simpa [τFin] using h
  have hτ_law : HasLaw (fun ω (j : Fin n) => τFin j ω)
      (Measure.pi fun _ : Fin n => (volume : Measure I)) P :=
    hτ_indep.hasLaw_pi (fun j => hτ.hasLaw j.val)
  have hmeas_prod : Measurable fun x : Fin n → I => ∏ j : Fin n,
      Complex.exp (Complex.I * ((jumpExp t u (bFin j) (x j) : ℝ) : ℂ)) := by
    refine Finset.measurable_prod Finset.univ fun j _ => ?_
    refine Complex.continuous_exp.measurable.comp ?_
    refine measurable_const.mul ?_
    exact Complex.ofRealCLM.measurable.comp ((measurable_jumpExp t u (bFin j)).comp (measurable_pi_apply j))
  have hfun : (fun ω : Ω => Complex.exp (Complex.I * ((∑ k : Fin K,
        inner ℝ (u k) (centeredJumpSum b (fun j => τ j ω) n (t k.succ) -
          centeredJumpSum b (fun j => τ j ω) n (t k.castSucc)) : ℝ) : ℂ))) =
      fun ω => ∏ j : Fin n, Complex.exp (Complex.I * ((jumpExp t u (bFin j) (τFin j ω) : ℝ) : ℂ)) := by
    funext ω
    rw [inner_centeredJumpSum_diff b (fun j => τ j ω) n u]
    have hsumexp : (∑ j ∈ Finset.range n, ∑ k : Fin K,
        ((Set.Iic (t k.succ)).indicator (fun _ => (1 : ℝ)) (τ j ω) -
          (Set.Iic (t k.castSucc)).indicator (fun _ => (1 : ℝ)) (τ j ω) -
            bridgeWeight t k) * inner ℝ (u k) (b j)) =
        ∑ j : Fin n, jumpExp t u (bFin j) (τFin j ω) := by
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => jumpExp t u (b j) (τ j ω)) n]
      rfl
    have hexp : Complex.I * ((∑ j : Fin n, jumpExp t u (bFin j) (τFin j ω) : ℝ) : ℂ) =
        ∑ j : Fin n, Complex.I * ((jumpExp t u (bFin j) (τFin j ω) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
    rw [hsumexp, hexp, Complex.exp_sum]
  rw [hfun]
  have hcomp : ∫ ω, ∏ j : Fin n, Complex.exp (Complex.I * ((jumpExp t u (bFin j) (τFin j ω) : ℝ) : ℂ)) ∂P =
      ∫ x : Fin n → I, ∏ j : Fin n, Complex.exp (Complex.I * ((jumpExp t u (bFin j) (x j) : ℝ) : ℂ))
        ∂(Measure.pi fun _ : Fin n => (volume : Measure I)) := by
    have h := hτ_law.integral_comp (f := fun x : Fin n → I => ∏ j : Fin n,
      Complex.exp (Complex.I * ((jumpExp t u (bFin j) (x j) : ℝ) : ℂ))) hmeas_prod.aestronglyMeasurable
    simpa [Function.comp_def] using h
  rw [hcomp, integral_fintype_prod_eq_prod (fun j r => Complex.exp (Complex.I * ((jumpExp t u (bFin j) r : ℝ) : ℂ)))]
  rw [← Fin.prod_univ_eq_prod_range
    (fun j => ∑ k : Fin K, (bridgeWeight t k : ℂ) *
      Complex.exp (Complex.I * ((inner ℝ (u k - ∑ j' : Fin K, bridgeWeight t j' • u j') (b j) : ℝ) : ℂ))) n]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hsingle := integral_jump_exp_single (d := d) htmono ht0 htK u (bFin j)
  simpa [bFin, jumpExp] using hsingle

private lemma sum_weight_norm_sub_sq {d : ℕ} {K : ℕ} (p : Fin K → ℝ) (hp : ∑ k : Fin K, p k = 1)
    (w : Fin K → EuclideanSpace ℝ (Fin d)) :
    ∑ k : Fin K, p k * ‖w k‖ ^ 2 - ‖∑ k : Fin K, p k • w k‖ ^ 2 =
      ∑ k : Fin K, p k * ‖w k - ∑ j : Fin K, p j • w j‖ ^ 2 := by
  let wbar : EuclideanSpace ℝ (Fin d) := ∑ j : Fin K, p j • w j
  have hterm : ∀ k : Fin K,
      ‖w k - wbar‖ ^ 2 = ‖w k‖ ^ 2 - 2 * inner ℝ (w k) wbar + ‖wbar‖ ^ 2 := by
    intro k; exact norm_sub_sq_real _ _
  have hmain : ∑ k : Fin K, p k * ‖w k - wbar‖ ^ 2 = ∑ k : Fin K, p k * ‖w k‖ ^ 2 - ‖wbar‖ ^ 2 := by
    calc ∑ k : Fin K, p k * ‖w k - wbar‖ ^ 2
        = ∑ k : Fin K, p k * (‖w k‖ ^ 2 - 2 * inner ℝ (w k) wbar + ‖wbar‖ ^ 2) := by
          simp_rw [hterm]
      _ = ∑ k : Fin K, p k * ‖w k‖ ^ 2 - 2 * (∑ k : Fin K, inner ℝ (p k • w k) wbar) +
            (∑ k : Fin K, p k) * ‖wbar‖ ^ 2 := by
          have hpt (k : Fin K) :
              p k * (‖w k‖ ^ 2 - 2 * inner ℝ (w k) wbar + ‖wbar‖ ^ 2) =
                p k * ‖w k‖ ^ 2 - 2 * inner ℝ (p k • w k) wbar + p k * ‖wbar‖ ^ 2 := by
            rw [inner_smul_left, starRingEnd_apply, star_trivial]
            ring
          simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            ← Finset.sum_mul]
      _ = ∑ k : Fin K, p k * ‖w k‖ ^ 2 - ‖wbar‖ ^ 2 := by
          have hsumint : ∑ k : Fin K, inner ℝ (p k • w k) wbar = ‖wbar‖ ^ 2 := by
            rw [← sum_inner]
            have hw : (∑ k : Fin K, p k • w k) = wbar := rfl
            rw [hw, inner_self_eq_norm_sq_to_K]
            simp
          rw [hsumint, hp]
          ring
  simpa [wbar] using hmain.symm

private lemma integral_exp_drift_bridge {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {B : I → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianBridgeVec B P)
    {K : ℕ} {t : Fin (K + 1) → I} (htmono : Monotone t) (ht0 : (t 0 : ℝ) = 0)
    (htK : (t (Fin.last K) : ℝ) = 1)
    (a : EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, Complex.exp (Complex.I * ((∑ k : Fin K,
        inner ℝ (u k) ((bridgeWeight t k) • a +
          Matrix.toEuclideanLin M (B (t k.succ) ω - B (t k.castSucc) ω)) : ℝ) : ℂ)) ∂P
      = Complex.exp (Complex.I * ((inner ℝ (∑ k : Fin K, bridgeWeight t k • u k) a : ℝ) : ℂ)) *
        Complex.exp (-(((1 / 2 : ℝ) * ∑ k : Fin K, bridgeWeight t k *
          ‖Matrix.toEuclideanLin M.transpose (u k - ∑ j : Fin K, bridgeWeight t j • u j)‖ ^ 2 : ℝ) : ℂ)) := by
  let p : Fin K → ℝ := bridgeWeight t
  let ubar : EuclideanSpace ℝ (Fin d) := ∑ k : Fin K, p k • u k
  let w : Fin K → EuclideanSpace ℝ (Fin d) := fun k => Matrix.toEuclideanLin M.transpose (u k)
  have hfun : (fun ω : Ω => Complex.exp (Complex.I * ((∑ k : Fin K,
        inner ℝ (u k) (p k • a +
          Matrix.toEuclideanLin M (B (t k.succ) ω - B (t k.castSucc) ω)) : ℝ) : ℂ))) =
      fun ω => Complex.exp (Complex.I * ((inner ℝ ubar a : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((∑ k : Fin K,
          inner ℝ (w k) (B (t k.succ) ω - B (t k.castSucc) ω) : ℝ) : ℂ)) := by
    funext ω
    have hsum : (∑ k : Fin K, inner ℝ (u k) (p k • a +
        Matrix.toEuclideanLin M (B (t k.succ) ω - B (t k.castSucc) ω))) =
        inner ℝ ubar a + ∑ k : Fin K, inner ℝ (w k) (B (t k.succ) ω - B (t k.castSucc) ω) := by
      have hterm : ∀ k : Fin K, inner ℝ (u k) (p k • a +
          Matrix.toEuclideanLin M (B (t k.succ) ω - B (t k.castSucc) ω)) =
          p k * inner ℝ (u k) a + inner ℝ (w k) (B (t k.succ) ω - B (t k.castSucc) ω) := by
        intro k
        rw [inner_add_right, inner_smul_right, inner_toEuclideanLin_eq_inner_transpose]
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      have hsm (k : Fin K) : p k * inner ℝ (u k) a = inner ℝ (p k • u k) a := by
        rw [inner_smul_left, starRingEnd_apply, star_trivial]
      simp_rw [hsm]
      rw [← sum_inner]
    rw [hsum, Complex.ofReal_add, mul_add, Complex.exp_add]
  change ∫ ω, Complex.exp (Complex.I * ((∑ k : Fin K,
      inner ℝ (u k) (bridgeWeight t k • a +
        Matrix.toEuclideanLin M (B (t k.succ) ω - B (t k.castSucc) ω)) : ℝ) : ℂ)) ∂P = _
  rw [hfun]
  rw [integral_const_mul]
  -- now integral of exp(bridge)
  have hbridge := integral_exp_bridge_vec hB htmono w
  have hbridge' : ∫ ω, Complex.exp (Complex.I * ((∑ k : Fin K,
      inner ℝ (w k) (B (t k.succ) ω - B (t k.castSucc) ω)) : ℝ) : ℂ) ∂P =
      Complex.exp (-(((∑ k : Fin K, bridgeWeight t k * ‖w k‖ ^ 2 -
        ‖∑ k : Fin K, bridgeWeight t k • w k‖ ^ 2) / 2 : ℝ)) : ℂ) := by
    simpa only [← Complex.ofReal_sum] using hbridge
  rw [hbridge']
  -- rewrite variance
  have hp : ∑ k : Fin K, p k = 1 := sum_bridgeWeight (Subtype.ext ht0) (Subtype.ext htK)
  have hvar := sum_weight_norm_sub_sq p hp w
  have hlin : ∀ k : Fin K, w k - ∑ j : Fin K, p j • w j =
      Matrix.toEuclideanLin M.transpose (u k - ∑ j : Fin K, p j • u j) := by
    intro k
    simp only [w]
    rw [map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
  have hvar' : (∑ k : Fin K, p k * ‖w k‖ ^ 2 - ‖∑ k : Fin K, p k • w k‖ ^ 2) =
      ∑ k : Fin K, p k * ‖Matrix.toEuclideanLin M.transpose
        (u k - ∑ j : Fin K, p j • u j)‖ ^ 2 := by
    rw [hvar]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hlin k]
  rw [hvar']
  congr 1
  apply congrArg Complex.exp
  apply congrArg Neg.neg
  apply congrArg Complex.ofReal
  simp only [p]
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma measurable_sum_inner_centeredJumpSum_sub {d K : ℕ} (t : Fin (K + 1) → I) (u : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (b : ℕ → EuclideanSpace ℝ (Fin d)) :
    Measurable fun r : ℕ → I => ∑ k : Fin K, inner ℝ (u k)
      (centeredJumpSum b r n (t k.succ) - centeredJumpSum b r n (t k.castSucc)) := by
  have hcjs (s : I) : Measurable fun r : ℕ → I => centeredJumpSum b r n s :=
    measurable_centeredJumpSum_comp measurable_const measurable_id n s
  exact Finset.measurable_fun_sum _ fun k _ =>
    continuous_inner.measurable.comp (measurable_const.prodMk ((hcjs _).sub (hcjs _)))

/-- Step for [kallenberg2021], Theorem 27.10: for fixed coefficients `a`, `M`, `b`, a bridge `B` and
jump times `τ`, the characteristic function of the sum of the drift, the matrix-transformed bridge
increments and a finite jump sum factors into the drift-bridge factor and the product of the jump
factors. -/
theorem integral_exp_drift_bridge_add_centeredJumpSum {d : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B : I → Ω → EuclideanSpace ℝ (Fin d)} {τ : ℕ → Ω → I}
    (hB : IsBrownianBridgeVec B P) (hτ : IsUniformFamily τ P)
    (hindep : IndepFun (fun ω (s : I) => B s ω) (fun ω j => τ j ω) P)
    {K : ℕ} {t : Fin (K + 1) → I} (htmono : Monotone t) (ht0 : (t 0 : ℝ) = 0)
    (htK : (t (Fin.last K) : ℝ) = 1)
    (a : EuclideanSpace ℝ (Fin d)) (M : Matrix (Fin d) (Fin d) ℝ)
    (u : Fin K → EuclideanSpace ℝ (Fin d)) (n : ℕ) (b : ℕ → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, Complex.exp (Complex.I * ((∑ k : Fin K,
        inner ℝ (u k) ((bridgeWeight t k) • a +
          Matrix.toEuclideanLin M (B (t k.succ) ω - B (t k.castSucc) ω) +
            (centeredJumpSum b (fun j => τ j ω) n (t k.succ) -
              centeredJumpSum b (fun j => τ j ω) n (t k.castSucc))) : ℝ) : ℂ)) ∂P
      = Complex.exp (Complex.I * ((inner ℝ (∑ k : Fin K, bridgeWeight t k • u k) a : ℝ) : ℂ)) *
        Complex.exp (-(((1 / 2 : ℝ) * ∑ k : Fin K, bridgeWeight t k *
          ‖Matrix.toEuclideanLin M.transpose (u k - ∑ j : Fin K, bridgeWeight t j • u j)‖ ^ 2 : ℝ) : ℂ)) *
        ∏ j ∈ Finset.range n, ∑ k : Fin K, (bridgeWeight t k : ℂ) *
          Complex.exp (Complex.I * ((inner ℝ (u k - ∑ j' : Fin K, bridgeWeight t j' • u j') (b j) : ℝ) : ℂ)) := by
  let Bvals : Ω → Fin (K + 1) → EuclideanSpace ℝ (Fin d) := fun ω k => B (t k) ω
  let τpath : Ω → ℕ → I := fun ω j => τ j ω
  let φB : (Fin (K + 1) → EuclideanSpace ℝ (Fin d)) → ℂ := fun w =>
    Complex.exp (Complex.I * ((∑ k : Fin K, inner ℝ (u k) ((bridgeWeight t k) • a +
      Matrix.toEuclideanLin M (w k.succ - w k.castSucc))) : ℝ) : ℂ)
  let φT : (ℕ → I) → ℂ := fun r =>
    Complex.exp (Complex.I * ((∑ k : Fin K, inner ℝ (u k)
      (centeredJumpSum b r n (t k.succ) - centeredJumpSum b r n (t k.castSucc))) : ℝ) : ℂ)
  have hMcont : Continuous (Matrix.toEuclideanLin M) :=
    LinearMap.continuous_of_finiteDimensional (Matrix.toEuclideanLin M)
  have htermB (k : Fin K) : Measurable fun w : Fin (K + 1) → EuclideanSpace ℝ (Fin d) =>
      inner ℝ (u k) ((bridgeWeight t k) • a +
        Matrix.toEuclideanLin M (w k.succ - w k.castSucc)) := by
    have h1 : Measurable fun w : Fin (K + 1) → EuclideanSpace ℝ (Fin d) => w k.succ :=
      measurable_pi_apply _
    have h2 : Measurable fun w : Fin (K + 1) → EuclideanSpace ℝ (Fin d) => w k.castSucc :=
      measurable_pi_apply _
    have hz : Measurable fun w : Fin (K + 1) → EuclideanSpace ℝ (Fin d) =>
        (bridgeWeight t k) • a + Matrix.toEuclideanLin M (w k.succ - w k.castSucc) :=
      measurable_const.add (hMcont.measurable.comp (h1.sub h2))
    exact continuous_inner.measurable.comp (measurable_const.prodMk hz)
  have hφB : Measurable φB := by
    refine Complex.continuous_exp.measurable.comp ?_
    refine measurable_const.mul ?_
    exact Complex.ofRealCLM.measurable.comp (Finset.measurable_sum Finset.univ fun k _ => htermB k)
  have hφT : Measurable φT :=
    Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.ofRealCLM.measurable.comp (measurable_sum_inner_centeredJumpSum_sub t u n b)))
  have hBvals : AEMeasurable Bvals P := by
    refine aemeasurable_pi_iff.2 fun k => ?_
    exact aemeasurable_of_isBrownianBridgeVec hB (t k)
  have hτpath : AEMeasurable τpath P :=
    aemeasurable_pi_iff.2 fun j => (hτ.measurable j).aemeasurable
  let projB : (I → EuclideanSpace ℝ (Fin d)) → (Fin (K + 1) → EuclideanSpace ℝ (Fin d)) := fun w k => w (t k)
  have hprojB : Measurable projB := measurable_pi_iff.2 fun k => measurable_pi_apply (t k)
  have hindep_fin : IndepFun Bvals τpath P := by
    have h := hindep.comp hprojB measurable_id
    simpa [Bvals, projB, Function.comp_def] using h
  have hcomp : IndepFun (φB ∘ Bvals) (φT ∘ τpath) P :=
    hindep_fin.comp hφB hφT
  have hX : AEStronglyMeasurable (φB ∘ Bvals) P :=
    (hφB.comp_aemeasurable hBvals).aestronglyMeasurable
  have hY : AEStronglyMeasurable (φT ∘ τpath) P :=
    (hφT.comp_aemeasurable hτpath).aestronglyMeasurable
  have hfun : (fun ω : Ω => Complex.exp (Complex.I * ((∑ k : Fin K,
        inner ℝ (u k) ((bridgeWeight t k) • a +
          Matrix.toEuclideanLin M (B (t k.succ) ω - B (t k.castSucc) ω) +
            (centeredJumpSum b (fun j => τ j ω) n (t k.succ) -
              centeredJumpSum b (fun j => τ j ω) n (t k.castSucc))) : ℝ) : ℂ))) =
      fun ω => (φB ∘ Bvals) ω * (φT ∘ τpath) ω := by
    funext ω
    simp only [φB, φT, Bvals, τpath, Function.comp_def]
    rw [← Complex.exp_add]
    congr 1
    simp_rw [inner_add_right]
    rw [Finset.sum_add_distrib, Complex.ofReal_add, mul_add]
  rw [hfun, hcomp.integral_fun_mul_eq_mul_integral hX hY]
  have hXint : ∫ ω, (φB ∘ Bvals) ω ∂P =
      Complex.exp (Complex.I * ((inner ℝ (∑ k : Fin K, bridgeWeight t k • u k) a : ℝ) : ℂ)) *
        Complex.exp (-(((1 / 2 : ℝ) * ∑ k : Fin K, bridgeWeight t k *
          ‖Matrix.toEuclideanLin M.transpose (u k - ∑ j : Fin K, bridgeWeight t j • u j)‖ ^ 2 : ℝ) : ℂ)) := by
    simp only [Function.comp_def, φB, Bvals]
    exact integral_exp_drift_bridge hB htmono ht0 htK a M u
  have hYint : ∫ ω, (φT ∘ τpath) ω ∂P =
      ∏ j ∈ Finset.range n, ∑ k : Fin K, (bridgeWeight t k : ℂ) *
        Complex.exp (Complex.I * ((inner ℝ (u k - ∑ j' : Fin K, bridgeWeight t j' • u j') (b j) : ℝ) : ℂ)) := by
    simp only [Function.comp_def, φT, τpath]
    exact integral_jump_exp htmono ht0 htK u n b hτ
  rw [hXint, hYint]

end Kallenberg.Internal.Exchangeability
