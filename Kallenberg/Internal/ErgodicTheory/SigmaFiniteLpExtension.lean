/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsContractions
public import Kallenberg.Internal.ErgodicTheory.LpContractionBounds
public import Kallenberg.Internal.ErgodicTheory.LpOperatorAction
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Auxiliary results: σ-finite measures: from L¹ to all L^p, L^∞ included

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.L1LinftyContractions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.ErgodicTheory

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S}

section PosPartFacts

private lemma posPart_nonneg {p : ℝ≥0∞} (g : Lp ℝ p μ) : 0 ≤ Lp.posPart g := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [Lp.coeFn_posPart g] with x hx
  rw [hx]
  exact le_max_right _ _

private lemma negPart_nonneg {p : ℝ≥0∞} (g : Lp ℝ p μ) : 0 ≤ Lp.negPart g := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [Lp.coeFn_negPart_eq_max g] with x hx
  rw [hx]
  exact le_max_right _ _

private lemma posPart_sub_negPart {p : ℝ≥0∞} (g : Lp ℝ p μ) :
    Lp.posPart g - Lp.negPart g = g := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (Lp.posPart g) (Lp.negPart g),
    Lp.coeFn_posPart g, Lp.coeFn_negPart_eq_max g] with x hsub hpos hneg
  rw [hsub, Pi.sub_apply, hpos, hneg]
  rcases le_total (g x) 0 with hle | hle
  · have hle' : 0 ≤ -g x := by linarith
    rw [max_eq_right hle, max_eq_left hle']
    linarith
  · have hle' : -g x ≤ 0 := by linarith
    rw [max_eq_left hle, max_eq_right hle']
    linarith

end PosPartFacts

section TopTruncation

variable [SigmaFinite μ]

/-- The truncation of an `L^∞` function to a spanning set of finite measure. -/
private noncomputable def topTruncFun (g : Lp ℝ ∞ μ) (n : ℕ) : S → ℝ :=
  (spanningSets μ n).indicator (g : S → ℝ)

private lemma memLp_topTruncFun_one (g : Lp ℝ ∞ μ) (n : ℕ) :
    MemLp (topTruncFun g n) 1 μ := by
  have hmeas : NullMeasurableSet (spanningSets μ n) μ :=
    (measurableSet_spanningSets μ n).nullMeasurableSet
  have htop : MemLp (topTruncFun g n) ∞ μ :=
    MemLp.indicator hmeas (Lp.memLp g)
  exact htop.mono_exponent_of_measure_support_ne_top
    (s := spanningSets μ n)
    (fun x hx => Set.indicator_of_notMem hx (g : S → ℝ))
    (ne_of_lt (measure_spanningSets_lt_top μ n)) le_top

private noncomputable def topTruncLp (g : Lp ℝ ∞ μ) (n : ℕ) : Lp ℝ 1 μ :=
  (memLp_topTruncFun_one g n).toLp (topTruncFun g n)

private lemma coeFn_topTruncLp (g : Lp ℝ ∞ μ) (n : ℕ) :
    (topTruncLp g n : S → ℝ) =ᵐ[μ] topTruncFun g n :=
  MemLp.coeFn_toLp _

private lemma ae_norm_topTruncFun_le_norm (g : Lp ℝ ∞ μ) (n : ℕ) :
    ∀ᵐ x ∂μ, ‖topTruncFun g n x‖ ≤ ‖g‖ := by
  have hnorm : lpNorm (g : S → ℝ) ∞ μ = ‖g‖ := by
    rw [Lp.norm_def]
    rfl
  filter_upwards [ae_le_lpNorm_exponent_top (Lp.memLp g)] with x hx
  rw [hnorm] at hx
  by_cases hmem : x ∈ spanningSets μ n
  · rw [topTruncFun, Set.indicator_of_mem hmem]
    exact hx
  · rw [topTruncFun, Set.indicator_of_notMem hmem]
    simp

private lemma topTruncLp_mono {g : Lp ℝ ∞ μ} (hg : 0 ≤ g) :
    Monotone (fun n => topTruncLp g n) := by
  intro m n hmn
  rw [← Lp.coeFn_le]
  filter_upwards [coeFn_topTruncLp g m, coeFn_topTruncLp g n,
      (Lp.coeFn_nonneg g).mpr hg] with x hm hn hg0
  rw [hm, hn, topTruncFun, topTruncFun]
  by_cases hx : x ∈ spanningSets μ m
  · have hx' : x ∈ spanningSets μ n := monotone_spanningSets μ hmn hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
  · rw [Set.indicator_of_notMem hx]
    by_cases hx' : x ∈ spanningSets μ n
    · rw [Set.indicator_of_mem hx']
      exact hg0
    · rw [Set.indicator_of_notMem hx']

private lemma topTruncLp_add (g h : Lp ℝ ∞ μ) (n : ℕ) :
    topTruncLp (g + h) n = topTruncLp g n + topTruncLp h n := by
  apply Lp.ext
  filter_upwards [coeFn_topTruncLp (g + h) n,
    Lp.coeFn_add (topTruncLp g n) (topTruncLp h n),
    coeFn_topTruncLp g n, coeFn_topTruncLp h n,
    Lp.coeFn_add g h] with x h1 h2 h3 h4 hgh
  have h2' : ((topTruncLp g n + topTruncLp h n : Lp ℝ 1 μ) : S → ℝ) x =
      (topTruncLp g n : S → ℝ) x + (topTruncLp h n : S → ℝ) x := by
    simpa [Pi.add_apply] using h2
  rw [h1, h2', h3, h4]
  rw [topTruncFun, topTruncFun, topTruncFun]
  by_cases hx : x ∈ spanningSets μ n
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    exact hgh
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    simp

private lemma topTruncLp_smul (c : ℝ) (g : Lp ℝ ∞ μ) (n : ℕ) :
    topTruncLp (c • g) n = c • topTruncLp g n := by
  apply Lp.ext
  filter_upwards [coeFn_topTruncLp (c • g) n,
    Lp.coeFn_smul c (topTruncLp g n),
    coeFn_topTruncLp g n,
    Lp.coeFn_smul c g] with x h1 h2 h3 hcg
  have h2' : ((c • topTruncLp g n : Lp ℝ 1 μ) : S → ℝ) x =
      c * (topTruncLp g n : S → ℝ) x := by
    simpa [Pi.smul_apply, smul_eq_mul] using h2
  have hcg' : ((c • g : Lp ℝ ∞ μ) : S → ℝ) x = c * (g : S → ℝ) x := by
    simpa [Pi.smul_apply, smul_eq_mul] using hcg
  rw [h1, h2', h3]
  rw [topTruncFun, topTruncFun]
  by_cases hx : x ∈ spanningSets μ n
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    simpa [Pi.smul_apply, smul_eq_mul] using hcg
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
    simp

private lemma topTruncLp_neg (g : Lp ℝ ∞ μ) (n : ℕ) :
    topTruncLp (-g) n = -topTruncLp g n := by
  simpa using topTruncLp_smul (-1) g n

private lemma topTruncLp_sub (g h : Lp ℝ ∞ μ) (n : ℕ) :
    topTruncLp g n - topTruncLp h n = topTruncLp (g - h) n := by
  calc
    topTruncLp g n - topTruncLp h n = topTruncLp g n + topTruncLp (-h) n := by
      rw [topTruncLp_neg, sub_eq_add_neg]
    _ = topTruncLp (g + -h) n := (topTruncLp_add g (-h) n).symm
    _ = topTruncLp (g - h) n := by rw [sub_eq_add_neg]

private lemma topLimit_exists_nonneg {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) {h : Lp ℝ ∞ μ} (hh : 0 ≤ h) :
    ∀ᵐ x ∂μ, ∃ l : ℝ, Tendsto (fun n => (T (topTruncLp h n) : S → ℝ) x) atTop (𝓝 l) := by
  let c : ℝ := ‖h‖
  have hc : 0 ≤ c := norm_nonneg h
  have hTmono := (monotone_iff_map_nonneg T).2 hT.toIsPositiveLpContraction.nonneg
  have hstep : ∀ n, ∀ᵐ x ∂μ, (T (topTruncLp h n) : S → ℝ) x ≤
      (T (topTruncLp h (n + 1)) : S → ℝ) x := by
    intro n
    exact (Lp.coeFn_le _ _).mpr (hTmono (topTruncLp_mono hh (Nat.le_succ n)))
  have hmono_ae : ∀ᵐ x ∂μ, Monotone (fun n => (T (topTruncLp h n) : S → ℝ) x) := by
    filter_upwards [ae_all_iff.mpr hstep] with x hx
    exact monotone_nat_of_le_succ hx
  have hbound : ∀ᵐ x ∂μ, ∀ n, (T (topTruncLp h n) : S → ℝ) x ≤ c := by
    refine ae_all_iff.mpr fun n => ?_
    have hle : ∀ᵐ x ∂μ, topTruncLp h n x ≤ c := by
      filter_upwards [coeFn_topTruncLp h n, ae_norm_topTruncFun_le_norm h n] with x hcoef hnorm
      rw [hcoef]
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hnorm)
    exact ae_map_le_of_ae_le hT (topTruncLp h n) hc hle
  filter_upwards [hmono_ae, hbound] with x hmono_x hbound_x
  have hbdd : BddAbove (Set.range (fun n => (T (topTruncLp h n) : S → ℝ) x)) :=
    ⟨c, by
      rintro _ ⟨n, rfl⟩
      exact hbound_x n⟩
  exact ⟨⨆ n, (T (topTruncLp h n) : S → ℝ) x, tendsto_atTop_ciSup hmono_x hbdd⟩

private lemma topLimit_exists {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) (g : Lp ℝ ∞ μ) :
    ∀ᵐ x ∂μ, ∃ l : ℝ, Tendsto (fun n => (T (topTruncLp g n) : S → ℝ) x) atTop (𝓝 l) := by
  let gp : Lp ℝ ∞ μ := Lp.posPart g
  let gm : Lp ℝ ∞ μ := Lp.negPart g
  have hlin_ae : ∀ᵐ x ∂μ, ∀ n, (T (topTruncLp g n) : S → ℝ) x =
      (T (topTruncLp gp n) : S → ℝ) x - (T (topTruncLp gm n) : S → ℝ) x := by
    refine ae_all_iff.mpr fun n => ?_
    have heq : topTruncLp g n = topTruncLp gp n - topTruncLp gm n := by
      rw [topTruncLp_sub gp gm n, posPart_sub_negPart g]
    have hTsub : T (topTruncLp g n) = T (topTruncLp gp n) - T (topTruncLp gm n) := by
      rw [heq, map_sub]
    filter_upwards [Lp.coeFn_sub (T (topTruncLp gp n)) (T (topTruncLp gm n))] with x hx
    rw [hTsub, hx, Pi.sub_apply]
  filter_upwards [topLimit_exists_nonneg hT (posPart_nonneg g),
    topLimit_exists_nonneg hT (negPart_nonneg g), hlin_ae] with x hpos hneg hlin
  obtain ⟨l1, hl1⟩ := hpos
  obtain ⟨l2, hl2⟩ := hneg
  refine ⟨l1 - l2, ?_⟩
  have hsub : Tendsto (fun n => (T (topTruncLp gp n) : S → ℝ) x -
      (T (topTruncLp gm n) : S → ℝ) x) atTop (𝓝 (l1 - l2)) := hl1.sub hl2
  exact hsub.congr' (Eventually.of_forall fun n => (hlin n).symm)

private lemma topLimit_spec {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) (g : Lp ℝ ∞ μ) :
    ∃ f_lim : S → ℝ, Measurable f_lim ∧
      ∀ᵐ x ∂μ, Tendsto (fun n => (T (topTruncLp g n) : S → ℝ) x) atTop (𝓝 (f_lim x)) :=
  measurable_limit_of_tendsto_metrizable_ae (μ := μ) (L := atTop)
    (f := fun n => (T (topTruncLp g n) : S → ℝ))
    (fun n => (Lp.aestronglyMeasurable (T (topTruncLp g n))).aemeasurable)
    (topLimit_exists hT g)

private noncomputable def topLimitFun {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) (g : Lp ℝ ∞ μ) : S → ℝ :=
  (topLimit_spec hT g).choose

private lemma topLimitFun_measurable {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) (g : Lp ℝ ∞ μ) :
    Measurable (topLimitFun hT g) :=
  (topLimit_spec hT g).choose_spec.1

private lemma topLimitFun_tendsto {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) (g : Lp ℝ ∞ μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n => (T (topTruncLp g n) : S → ℝ) x) atTop (𝓝 (topLimitFun hT g x)) :=
  (topLimit_spec hT g).choose_spec.2

private lemma norm_map_topTruncLp_le {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) (g : Lp ℝ ∞ μ) (n : ℕ) :
    ∀ᵐ x ∂μ, ‖(T (topTruncLp g n) : S → ℝ) x‖ ≤ ‖g‖ := by
  have hc : 0 ≤ ‖g‖ := norm_nonneg g
  have hle : ∀ᵐ x ∂μ, topTruncLp g n x ≤ ‖g‖ := by
    filter_upwards [coeFn_topTruncLp g n, ae_norm_topTruncFun_le_norm g n] with x hcoef hnorm
    rw [hcoef]
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hnorm)
  have hle_neg : ∀ᵐ x ∂μ, ((-topTruncLp g n : Lp ℝ 1 μ) : S → ℝ) x ≤ ‖g‖ := by
    filter_upwards [coeFn_topTruncLp g n, ae_norm_topTruncFun_le_norm g n,
      Lp.coeFn_neg (topTruncLp g n)] with x hcoef hnorm hneg
    rw [hneg, Pi.neg_apply, hcoef]
    exact (neg_le_abs _).trans (by simpa [Real.norm_eq_abs] using hnorm)
  filter_upwards [ae_map_le_of_ae_le hT (topTruncLp g n) hc hle,
    ae_map_le_of_ae_le hT (-topTruncLp g n) hc hle_neg,
    Lp.coeFn_neg (T (topTruncLp g n))] with x h1 h2 hnegcoef
  have hTneg : T (-topTruncLp g n) = -T (topTruncLp g n) := map_neg T _
  rw [hTneg, hnegcoef, Pi.neg_apply] at h2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

private lemma topLimitFun_norm_le {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) (g : Lp ℝ ∞ μ) :
    ∀ᵐ x ∂μ, ‖topLimitFun hT g x‖ ≤ ‖g‖ := by
  have hbound_all : ∀ᵐ x ∂μ, ∀ n, ‖(T (topTruncLp g n) : S → ℝ) x‖ ≤ ‖g‖ :=
    ae_all_iff.mpr fun n => norm_map_topTruncLp_le hT g n
  filter_upwards [hbound_all, topLimitFun_tendsto hT g] with x hbound hlim
  exact le_of_tendsto' hlim.norm hbound

private lemma memLp_topLimitFun {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) (g : Lp ℝ ∞ μ) :
    MemLp (topLimitFun hT g) ∞ μ :=
  memLp_top_of_bound (topLimitFun_measurable hT g).aestronglyMeasurable ‖g‖
    (topLimitFun_norm_le hT g)

private noncomputable def topLimitLp {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) (g : Lp ℝ ∞ μ) : Lp ℝ ∞ μ :=
  (memLp_topLimitFun hT g).toLp (topLimitFun hT g)

private lemma coeFn_topLimitLp {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) (g : Lp ℝ ∞ μ) :
    (topLimitLp hT g : S → ℝ) =ᵐ[μ] topLimitFun hT g :=
  MemLp.coeFn_toLp _

private lemma topLimitFun_add {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) (g h : Lp ℝ ∞ μ) :
    topLimitFun hT (g + h) =ᵐ[μ] topLimitFun hT g + topLimitFun hT h := by
  have hlin_ae : ∀ᵐ x ∂μ, ∀ n, (T (topTruncLp (g + h) n) : S → ℝ) x =
      (T (topTruncLp g n) : S → ℝ) x + (T (topTruncLp h n) : S → ℝ) x := by
    refine ae_all_iff.mpr fun n => ?_
    have htap : T (topTruncLp (g + h) n) = T (topTruncLp g n) + T (topTruncLp h n) := by
      rw [topTruncLp_add g h n, map_add]
    filter_upwards [Lp.coeFn_add (T (topTruncLp g n)) (T (topTruncLp h n))] with x hx
    rw [htap, hx, Pi.add_apply]
  filter_upwards [topLimitFun_tendsto hT (g + h), topLimitFun_tendsto hT g,
    topLimitFun_tendsto hT h, hlin_ae] with x hlim_gh hlim_g hlim_h hlin
  have hsum : Tendsto (fun n => (T (topTruncLp g n) : S → ℝ) x +
      (T (topTruncLp h n) : S → ℝ) x) atTop
      (𝓝 (topLimitFun hT g x + topLimitFun hT h x)) := hlim_g.add hlim_h
  have hsum' : Tendsto (fun n => (T (topTruncLp (g + h) n) : S → ℝ) x) atTop
      (𝓝 (topLimitFun hT g x + topLimitFun hT h x)) :=
    hsum.congr' (Eventually.of_forall fun n => (hlin n).symm)
  exact tendsto_nhds_unique hlim_gh hsum'

private lemma topLimitFun_smul {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) (c : ℝ) (g : Lp ℝ ∞ μ) :
    topLimitFun hT (c • g) =ᵐ[μ] fun x => c * topLimitFun hT g x := by
  have hlin_ae : ∀ᵐ x ∂μ, ∀ n, (T (topTruncLp (c • g) n) : S → ℝ) x =
      c * (T (topTruncLp g n) : S → ℝ) x := by
    refine ae_all_iff.mpr fun n => ?_
    have htsmul : T (topTruncLp (c • g) n) = c • T (topTruncLp g n) := by
      rw [topTruncLp_smul c g n, map_smul]
    filter_upwards [Lp.coeFn_smul c (T (topTruncLp g n))] with x hx
    have hx' : ((c • T (topTruncLp g n) : Lp ℝ 1 μ) : S → ℝ) x =
        c * (T (topTruncLp g n) : S → ℝ) x := by
      simpa [Pi.smul_apply, smul_eq_mul] using hx
    rw [htsmul, hx']
  filter_upwards [topLimitFun_tendsto hT (c • g), topLimitFun_tendsto hT g,
    hlin_ae] with x hlim_cg hlim_g hlin
  have hsmul : Tendsto (fun n => c * (T (topTruncLp g n) : S → ℝ) x) atTop
      (𝓝 (c * topLimitFun hT g x)) := hlim_g.const_mul c
  have hsmul' : Tendsto (fun n => (T (topTruncLp (c • g) n) : S → ℝ) x) atTop
      (𝓝 (c * topLimitFun hT g x)) :=
    hsmul.congr' (Eventually.of_forall fun n => (hlin n).symm)
  exact tendsto_nhds_unique hlim_cg hsmul'

private noncomputable def topLinearMap {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) :
    Lp ℝ ∞ μ →ₗ[ℝ] Lp ℝ ∞ μ where
  toFun := topLimitLp hT
  map_add' g h := by
    apply Lp.ext
    filter_upwards [coeFn_topLimitLp hT (g + h),
      Lp.coeFn_add (topLimitLp hT g) (topLimitLp hT h),
      coeFn_topLimitLp hT g, coeFn_topLimitLp hT h,
      topLimitFun_add hT g h] with x h1 h2 h3 h4 h5
    have h2' : ((topLimitLp hT g + topLimitLp hT h : Lp ℝ ∞ μ) : S → ℝ) x =
        (topLimitLp hT g : S → ℝ) x + (topLimitLp hT h : S → ℝ) x := by
      simpa [Pi.add_apply] using h2
    have h5' : topLimitFun hT (g + h) x =
        topLimitFun hT g x + topLimitFun hT h x := by
      simpa [Pi.add_apply] using h5
    rw [h1, h2', h3, h4, h5']
  map_smul' c g := by
    apply Lp.ext
    filter_upwards [coeFn_topLimitLp hT (c • g),
      Lp.coeFn_smul c (topLimitLp hT g),
      coeFn_topLimitLp hT g,
      topLimitFun_smul hT c g] with x h1 h2 h3 h4
    have h2' : ((c • topLimitLp hT g : Lp ℝ ∞ μ) : S → ℝ) x =
        c * (topLimitLp hT g : S → ℝ) x := by
      simpa [Pi.smul_apply, smul_eq_mul] using h2
    rw [h1, h4]
    change c * topLimitFun hT g x = ((c • topLimitLp hT g : Lp ℝ ∞ μ) : S → ℝ) x
    rw [h2', h3]

private lemma norm_topLimitLp_le {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) (g : Lp ℝ ∞ μ) :
    ‖topLimitLp hT g‖ ≤ ‖g‖ := by
  have hbound := topLimitFun_norm_le hT g
  have hle : eLpNorm (topLimitFun hT g) ∞ μ ≤ ENNReal.ofReal ‖g‖ := by
    rw [eLpNorm_exponent_top (topLimitFun_measurable hT g).aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound hbound
  have htoReal : ‖topLimitLp hT g‖ = (eLpNorm (topLimitFun hT g) ∞ μ).toReal := by
    change ‖(memLp_topLimitFun hT g).toLp (topLimitFun hT g)‖ = _
    rw [Lp.norm_toLp]
  rw [htoReal]
  calc (eLpNorm (topLimitFun hT g) ∞ μ).toReal
      ≤ (ENNReal.ofReal ‖g‖).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = ‖g‖ := ENNReal.toReal_ofReal (norm_nonneg g)

private lemma topLinearMap_apply {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) (g : Lp ℝ ∞ μ) :
    topLinearMap hT g = topLimitLp hT g :=
  rfl

private noncomputable def topCLM {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) :
    Lp ℝ ∞ μ →L[ℝ] Lp ℝ ∞ μ :=
  (topLinearMap hT).mkContinuous 1 (fun g => by
    rw [topLinearMap_apply]
    simpa using norm_topLimitLp_le hT g)

private lemma topCLM_apply {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) (g : Lp ℝ ∞ μ) :
    topCLM hT g = topLimitLp hT g := by
  rw [topCLM, ContinuousLinearMap.coe_mk']
  exact topLinearMap_apply hT g

private lemma isPositiveLpContraction_topCLM {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) :
    IsPositiveLpContraction (topCLM hT) where
  nonneg g hg := by
    have htrunc_nonneg : ∀ n, 0 ≤ topTruncLp g n := by
      intro n
      rw [← Lp.coeFn_nonneg]
      filter_upwards [coeFn_topTruncLp g n, (Lp.coeFn_nonneg g).mpr hg] with x hcoef hgx
      rw [hcoef, topTruncFun]
      by_cases hx : x ∈ spanningSets μ n
      · rw [Set.indicator_of_mem hx]
        exact hgx
      · rw [Set.indicator_of_notMem hx]
        simp
    have hT_nonneg : ∀ n, ∀ᵐ x ∂μ, 0 ≤ (T (topTruncLp g n) : S → ℝ) x := by
      intro n
      exact (Lp.coeFn_nonneg (T (topTruncLp g n))).mpr
        (hT.toIsPositiveLpContraction.nonneg (topTruncLp g n) (htrunc_nonneg n))
    rw [← Lp.coeFn_nonneg, topCLM_apply]
    change 0 ≤ᵐ[μ] (topLimitLp hT g : S → ℝ)
    filter_upwards [coeFn_topLimitLp hT g, topLimitFun_tendsto hT g,
      ae_all_iff.mpr hT_nonneg] with x hcoef hlim hnn
    rw [hcoef]
    simpa using ge_of_tendsto' hlim hnn
  norm_le g := norm_topLimitLp_le hT g

end TopTruncation

section FiniteTruncation

/-- The set where a function is nonzero but bounded away from zero and infinity. -/
private def finiteTruncSet (F : S → ℝ) (n : ℕ) : Set S :=
  {x | (1 : ℝ) / ((n : ℝ) + 1) < |F x| ∧ |F x| < (n : ℝ) + 1}

/-- Truncation of a function to the set where it is bounded away from zero and infinity. -/
private noncomputable def finiteTruncFun (F : S → ℝ) (n : ℕ) : S → ℝ :=
  (finiteTruncSet F n).indicator F

private lemma nullMeasurableSet_finiteTruncSet (F : S → ℝ) (n : ℕ) (hF : AEMeasurable F μ) :
    NullMeasurableSet (finiteTruncSet F n) μ := by
  have hmeas : MeasurableSet (Set.Ioo (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)) := measurableSet_Ioo
  have hpre : finiteTruncSet F n = (fun x => |F x|) ⁻¹' Set.Ioo (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) := by
    ext x
    simp [finiteTruncSet, Set.mem_Ioo]
  rw [hpre]
  have hFabs : AEMeasurable (fun x => |F x|) μ := by
    simpa [Real.norm_eq_abs] using hF.norm
  exact hFabs.nullMeasurableSet_preimage hmeas

private lemma lintegral_enorm_rpow_ne_top_of_memLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {G : S → ℝ} (hG : MemLp G p μ) :
    ∫⁻ x, ‖G x‖ₑ ^ p.toReal ∂μ ≠ ∞ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have he := eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hG.aestronglyMeasurable
  have hlt : eLpNorm G p μ < ∞ := hG.eLpNorm_lt_top
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos)] at he
  rw [he] at hlt
  exact (lt_irrefl _) hlt

private lemma tendsto_eLpNorm_zero_of_ae_tendsto_of_norm_le
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {F : ℕ → S → ℝ} {G : S → ℝ}
    (hG_meas : AEStronglyMeasurable G μ)
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (G x)))
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖F n x - G x‖ ≤ ‖G x‖)
    (hG_fin : ∫⁻ x, ‖G x‖ₑ ^ p.toReal ∂μ ≠ ∞) :
    Tendsto (fun n => eLpNorm (F n - G) p μ) atTop (𝓝 0) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hnb_meas : ∀ n, AEMeasurable (fun x => ‖F n x - G x‖ₑ ^ p.toReal) μ := by
    intro n
    exact ((hF_meas n).aemeasurable.sub hG_meas.aemeasurable).enorm.pow_const p.toReal
  have hnb_bound : ∀ n, (fun x => ‖F n x - G x‖ₑ ^ p.toReal) ≤ᵐ[μ]
      fun x => ‖G x‖ₑ ^ p.toReal := by
    intro n
    filter_upwards [hbound n] with x hx
    have hle : ‖F n x - G x‖ₑ ≤ ‖G x‖ₑ := by
      simpa [Real.enorm_eq_ofReal_abs, Real.norm_eq_abs] using hx
    exact ENNReal.rpow_le_rpow hle hp_pos.le
  have hlim_pow : ∀ᵐ x ∂μ, Tendsto (fun n => ‖F n x - G x‖ₑ ^ p.toReal) atTop (𝓝 0) := by
    filter_upwards [hlim] with x hx
    have hconst : Tendsto (fun _ : ℕ => G x) atTop (𝓝 (G x)) := tendsto_const_nhds
    have hsub : Tendsto (fun n => F n x - G x) atTop (𝓝 (G x - G x)) :=
      hx.sub hconst
    have hsub0 : Tendsto (fun n => F n x - G x) atTop (𝓝 0) := by
      simpa using hsub
    have h1 : Tendsto (fun n => ‖F n x - G x‖ₑ) atTop (𝓝 0) := by
      simpa using hsub0.enorm
    have h2 : Tendsto (fun n => ‖F n x - G x‖ₑ ^ p.toReal) atTop
        (𝓝 ((0 : ℝ≥0∞) ^ p.toReal)) :=
      ((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto (0 : ℝ≥0∞)).comp h1
    simpa [Function.comp_def, ENNReal.zero_rpow_of_pos hp_pos] using h2
  have hint := tendsto_lintegral_of_dominated_convergence'
    (fun x => ‖G x‖ₑ ^ p.toReal) hnb_meas hnb_bound hG_fin hlim_pow
  have hint' : Tendsto (fun n => ∫⁻ x, ‖F n x - G x‖ₑ ^ p.toReal ∂μ) atTop (𝓝 0) := by
    simpa using hint
  have hcomp := ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto (0 : ℝ≥0∞)).comp hint'
  have hcomp' : Tendsto (fun n => (∫⁻ x, ‖F n x - G x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal))
      atTop (𝓝 0) := by
    simpa [Function.comp_def, one_div, ENNReal.zero_rpow_of_pos (inv_pos.mpr hp_pos)] using hcomp
  exact hcomp'.congr' (Eventually.of_forall fun n =>
    (eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp ((hF_meas n).sub hG_meas)).symm)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private lemma measure_finiteTruncSet_lt_top (hp : p ≠ ∞) (f : Lp ℝ p μ) (n : ℕ) :
    μ (finiteTruncSet (f : S → ℝ) n) < ∞ := by
  let ε : ℝ≥0∞ := ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hε_pos : 0 < ε := ENNReal.ofReal_pos.mpr (by positivity)
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one (Fact.out : (1 : ℝ≥0∞) ≤ p)).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hmarkov := Lp.mul_meas_ge_le_pow_enorm' (f := f) hp0 hp ε
  have hεpow_pos : 0 < ε ^ p.toReal := ENNReal.rpow_pos_of_nonneg hε_pos hp_pos.le
  have hRHS_lt : ENNReal.ofReal ‖f‖ ^ p.toReal < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top
  have hsubset : finiteTruncSet (f : S → ℝ) n ⊆ {x | ε ≤ ‖(f : S → ℝ) x‖ₑ} := by
    intro x hx
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ |(f : S → ℝ) x| := le_of_lt hx.1
    simpa [ε, Real.enorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hle
  have hM_lt : μ {x | ε ≤ ‖(f : S → ℝ) x‖ₑ} < ∞ := by
    have hprod_lt : ε ^ p.toReal * μ {x | ε ≤ ‖(f : S → ℝ) x‖ₑ} < ∞ :=
      lt_of_le_of_lt hmarkov hRHS_lt
    rcases ENNReal.mul_lt_top_iff.mp hprod_lt with ⟨_, hM_lt⟩ | hε0 | hM0
    · exact hM_lt
    · exact False.elim (hεpow_pos.ne' hε0)
    · simp [hM0]
  exact lt_of_le_of_lt (measure_mono hsubset) hM_lt

omit [Fact (1 ≤ p)] in
private lemma memLp_finiteTruncFun_top (f : Lp ℝ p μ) (n : ℕ) :
    MemLp (finiteTruncFun (f : S → ℝ) n) ∞ μ := by
  have hF_aemeas : AEMeasurable (f : S → ℝ) μ := (Lp.aestronglyMeasurable f).aemeasurable
  have hE_null := nullMeasurableSet_finiteTruncSet (f : S → ℝ) n hF_aemeas
  have hmeas : AEStronglyMeasurable (finiteTruncFun (f : S → ℝ) n) μ :=
    (Lp.aestronglyMeasurable f).indicator₀ hE_null
  have hbound : ∀ᵐ x ∂μ, ‖finiteTruncFun (f : S → ℝ) n x‖ ≤ (n : ℝ) + 1 := by
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ finiteTruncSet (f : S → ℝ) n
    · rw [finiteTruncFun, Set.indicator_of_mem hx, Real.norm_eq_abs]
      exact le_of_lt hx.2
    · rw [finiteTruncFun, Set.indicator_of_notMem hx]
      simp
      positivity
  exact memLp_top_of_bound hmeas ((n : ℝ) + 1) hbound

private lemma memLp_finiteTruncFun (hp : p ≠ ∞) (f : Lp ℝ p μ) (n : ℕ) (r : ℝ≥0∞) :
    MemLp (finiteTruncFun (f : S → ℝ) n) r μ := by
  have htop := memLp_finiteTruncFun_top f n
  exact htop.mono_exponent_of_measure_support_ne_top
    (s := finiteTruncSet (f : S → ℝ) n)
    (fun x hx => Set.indicator_of_notMem hx (f : S → ℝ))
    (ne_of_lt (measure_finiteTruncSet_lt_top hp f n)) le_top

private noncomputable def finiteTruncLp (hp : p ≠ ∞) (f : Lp ℝ p μ) (n : ℕ)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] : Lp ℝ r μ :=
  (memLp_finiteTruncFun hp f n r).toLp (finiteTruncFun (f : S → ℝ) n)

private lemma coeFn_finiteTruncLp (hp : p ≠ ∞) (f : Lp ℝ p μ) (n : ℕ)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    (finiteTruncLp hp f n r : S → ℝ) =ᵐ[μ] finiteTruncFun (f : S → ℝ) n :=
  MemLp.coeFn_toLp _

private lemma tendsto_finiteTruncLp_toLp (hp : p ≠ ∞) (f : Lp ℝ p μ)
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞) {G : S → ℝ} (hG : MemLp G r μ)
    (hFG : (f : S → ℝ) =ᵐ[μ] G) :
    Tendsto (fun n => finiteTruncLp hp f n r) atTop (𝓝 (hG.toLp G)) := by
  have hF_meas : AEStronglyMeasurable (f : S → ℝ) μ := Lp.aestronglyMeasurable f
  have hF_aemeas : AEMeasurable (f : S → ℝ) μ := hF_meas.aemeasurable
  have hfn_meas : ∀ n, AEStronglyMeasurable (finiteTruncFun (f : S → ℝ) n) μ := fun n =>
    hF_meas.indicator₀ (nullMeasurableSet_finiteTruncSet (f : S → ℝ) n hF_aemeas)
  have hpoint : ∀ x, Tendsto (fun n => finiteTruncFun (f : S → ℝ) n x) atTop
      (𝓝 ((f : S → ℝ) x)) := by
    intro x
    by_cases hx0 : (f : S → ℝ) x = 0
    · rw [hx0]
      have hzero : ∀ n, finiteTruncFun (f : S → ℝ) n x = 0 := fun n => by
        have hnot : x ∉ finiteTruncSet (f : S → ℝ) n := by
          intro hxmem
          have hpos : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
          have hlt : (1 : ℝ) / ((n : ℝ) + 1) < |(f : S → ℝ) x| := hxmem.1
          rw [hx0, abs_zero] at hlt
          linarith
        rw [finiteTruncFun, Set.indicator_of_notMem hnot]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hzero n).symm)
    · have habs_pos : 0 < |(f : S → ℝ) x| := abs_pos.mpr hx0
      have h1 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / ((n : ℝ) + 1) < |(f : S → ℝ) x| :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (Iio_mem_nhds habs_pos)
      have h2 : ∀ᶠ n : ℕ in atTop, |(f : S → ℝ) x| < (n : ℝ) + 1 := by
        filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
          (Ioi_mem_atTop |(f : S → ℝ) x|)] with n hn
        linarith
      have hevent : ∀ᶠ n : ℕ in atTop, finiteTruncFun (f : S → ℝ) n x = (f : S → ℝ) x := by
        filter_upwards [h1, h2] with n hn1 hn2
        rw [finiteTruncFun, Set.indicator_of_mem]
        exact ⟨hn1, hn2⟩
      exact tendsto_const_nhds.congr' (hevent.mono fun n hn => hn.symm)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => finiteTruncFun (f : S → ℝ) n x) atTop (𝓝 (G x)) := by
    filter_upwards [hFG] with x hFGx
    rw [← hFGx]
    exact hpoint x
  have hbound : ∀ n, ∀ᵐ x ∂μ,
      ‖finiteTruncFun (f : S → ℝ) n x - G x‖ ≤ ‖G x‖ := by
    intro n
    filter_upwards [hFG] with x hFGx
    by_cases hx : x ∈ finiteTruncSet (f : S → ℝ) n
    · rw [finiteTruncFun, Set.indicator_of_mem hx, hFGx, sub_self, norm_zero]
      exact norm_nonneg _
    · rw [finiteTruncFun, Set.indicator_of_notMem hx, zero_sub, norm_neg]
  have hG_fin := lintegral_enorm_rpow_ne_top_of_memLp hr hG
  have hconv := tendsto_eLpNorm_zero_of_ae_tendsto_of_norm_le hr hG.aestronglyMeasurable
    hfn_meas hlim hbound hG_fin
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (f := fun n => finiteTruncFun (f : S → ℝ) n)
    (f_ℒp := fun n => memLp_finiteTruncFun hp f n r)
    (f_lim := G) (f_lim_ℒp := hG)).mpr hconv
  simpa [finiteTruncLp] using h

private lemma tendsto_finiteTruncLp (hp : p ≠ ∞) (f : Lp ℝ p μ) :
    Tendsto (fun n => finiteTruncLp hp f n p) atTop (𝓝 f) := by
  have h := tendsto_finiteTruncLp_toLp hp f hp (Lp.memLp f) EventuallyEq.rfl
  simpa using h

end FiniteTruncation

section SpanningTruncation

variable [SigmaFinite μ] {p : ℝ≥0∞}

private noncomputable def spanningTruncFun (f : Lp ℝ p μ) (n : ℕ) : S → ℝ :=
  (spanningSets μ n).indicator (f : S → ℝ)

private lemma memLp_spanningTruncFun {r : ℝ≥0∞} (f : Lp ℝ p μ) (n : ℕ) (hrp : r ≤ p) :
    MemLp (spanningTruncFun f n) r μ := by
  have hmeas : NullMeasurableSet (spanningSets μ n) μ :=
    (measurableSet_spanningSets μ n).nullMeasurableSet
  have : Fact (μ (spanningSets μ n) < ∞) := ⟨measure_spanningSets_lt_top μ n⟩
  have hres : MemLp (f : S → ℝ) r (μ.restrict (spanningSets μ n)) :=
    (Lp.memLp f).restrict (spanningSets μ n) |>.mono_exponent hrp
  exact (memLp_indicator_iff_restrict hmeas).mpr hres

private noncomputable def spanningTruncLp {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (f : Lp ℝ p μ) (n : ℕ) (hrp : r ≤ p) : Lp ℝ r μ :=
  (memLp_spanningTruncFun f n hrp).toLp (spanningTruncFun f n)

private lemma coeFn_spanningTruncLp {r : ℝ≥0∞} [Fact (1 ≤ r)]
    (f : Lp ℝ p μ) (n : ℕ) (hrp : r ≤ p) :
    (spanningTruncLp f n hrp : S → ℝ) =ᵐ[μ] spanningTruncFun f n :=
  MemLp.coeFn_toLp _

private lemma tendsto_spanningTruncLp [Fact (1 ≤ p)] (hp : p ≠ ∞) (f : Lp ℝ p μ) :
    Tendsto (fun n => spanningTruncLp (r := p) f n le_rfl) atTop (𝓝 f) := by
  have hF_meas : AEStronglyMeasurable (f : S → ℝ) μ := Lp.aestronglyMeasurable f
  have hfn_meas : ∀ n, AEStronglyMeasurable (spanningTruncFun f n) μ := fun n =>
    hF_meas.indicator₀ (measurableSet_spanningSets μ n).nullMeasurableSet
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => spanningTruncFun f n x) atTop (𝓝 ((f : S → ℝ) x)) := by
    refine Eventually.of_forall fun x => ?_
    have hevent : ∀ᶠ n in atTop, x ∈ spanningSets μ n := eventually_mem_spanningSets μ x
    have heq : ∀ᶠ n in atTop, spanningTruncFun f n x = (f : S → ℝ) x :=
      hevent.mono fun n hn => by rw [spanningTruncFun, Set.indicator_of_mem hn]
    exact tendsto_const_nhds.congr' (heq.mono fun n hn => hn.symm)
  have hbound : ∀ n, ∀ᵐ x ∂μ,
      ‖spanningTruncFun f n x - (f : S → ℝ) x‖ ≤ ‖(f : S → ℝ) x‖ := by
    intro n
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ spanningSets μ n
    · rw [spanningTruncFun, Set.indicator_of_mem hx, sub_self, norm_zero]
      exact norm_nonneg _
    · rw [spanningTruncFun, Set.indicator_of_notMem hx, zero_sub, norm_neg]
  have hG_fin := lintegral_enorm_rpow_ne_top_of_memLp hp (Lp.memLp f)
  have hconv := tendsto_eLpNorm_zero_of_ae_tendsto_of_norm_le hp hF_meas
    hfn_meas hlim hbound hG_fin
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm''
    (f := fun n => spanningTruncFun f n)
    (f_ℒp := fun n => memLp_spanningTruncFun f n le_rfl)
    (f_lim := (f : S → ℝ)) (f_lim_ℒp := Lp.memLp f)).mpr hconv
  simpa [spanningTruncLp] using h

end SpanningTruncation

section ContractedAction

variable [SigmaFinite μ] {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}

private noncomputable def contractedLp (hT : IsPositiveL1LinftyContractionOnL1 T)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp ℝ p μ →L[ℝ] Lp ℝ p μ := by
  classical
  by_cases hp : p = ∞
  · subst hp
    exact topCLM hT
  · exact (existsUnique_isLpVersion hT hp).choose

private lemma contractedLp_top (hT : IsPositiveL1LinftyContractionOnL1 T) [Fact (1 ≤ ∞)] :
    contractedLp hT ∞ = topCLM hT := by
  unfold contractedLp
  simp

private lemma contractedLp_isLpVersion (hT : IsPositiveL1LinftyContractionOnL1 T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsLpVersion T (contractedLp hT p) := by
  unfold contractedLp
  simp [hp]
  exact (existsUnique_isLpVersion hT hp).choose_spec.1

private lemma contractedLp_isPositive (hT : IsPositiveL1LinftyContractionOnL1 T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    IsPositiveLpContraction (contractedLp hT p) := by
  unfold contractedLp
  simp [hp]
  exact (existsUnique_isLpVersion hT hp).choose_spec.2.1

private lemma ae_eq_contractedLp_finite_finite (hT : IsPositiveL1LinftyContractionOnL1 T)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (hq : q ≠ ∞)
    {f : Lp ℝ p μ} {g : Lp ℝ q μ} (hfg : f =ᵐ[μ] g) :
    contractedLp hT p f =ᵐ[μ] contractedLp hT q g := by
  have hIsLp_p : IsLpVersion T (contractedLp hT p) := contractedLp_isLpVersion hT hp
  have hIsLp_q : IsLpVersion T (contractedLp hT q) := contractedLp_isLpVersion hT hq
  have h_up_eq_uq : ∀ n, contractedLp hT p (finiteTruncLp hp f n p) =ᵐ[μ]
      contractedLp hT q (finiteTruncLp hp f n q) := by
    intro n
    have h1 : (finiteTruncLp hp f n 1 : S → ℝ) =ᵐ[μ]
        (finiteTruncLp hp f n p : S → ℝ) :=
      (coeFn_finiteTruncLp hp f n 1).trans (coeFn_finiteTruncLp hp f n p).symm
    have h2 : (finiteTruncLp hp f n 1 : S → ℝ) =ᵐ[μ]
        (finiteTruncLp hp f n q : S → ℝ) :=
      (coeFn_finiteTruncLp hp f n 1).trans (coeFn_finiteTruncLp hp f n q).symm
    have hTp : (T (finiteTruncLp hp f n 1) : S → ℝ) =ᵐ[μ]
        (contractedLp hT p (finiteTruncLp hp f n p) : S → ℝ) :=
      hIsLp_p _ _ h1
    have hTq : (T (finiteTruncLp hp f n 1) : S → ℝ) =ᵐ[μ]
        (contractedLp hT q (finiteTruncLp hp f n q) : S → ℝ) :=
      hIsLp_q _ _ h2
    exact hTp.symm.trans hTq
  have hconv_p : Tendsto (fun n => finiteTruncLp hp f n p) atTop (𝓝 f) :=
    tendsto_finiteTruncLp hp f
  have hconv_q : Tendsto (fun n => finiteTruncLp hp f n q) atTop (𝓝 g) := by
    have h := tendsto_finiteTruncLp_toLp hp f hq (Lp.memLp g) hfg
    simpa using h
  have hconv_up : Tendsto (fun n => contractedLp hT p (finiteTruncLp hp f n p)) atTop
      (𝓝 (contractedLp hT p f)) :=
    ((contractedLp hT p).continuous.tendsto f).comp hconv_p
  have hconv_uq : Tendsto (fun n => contractedLp hT q (finiteTruncLp hp f n q)) atTop
      (𝓝 (contractedLp hT q g)) :=
    ((contractedLp hT q).continuous.tendsto g).comp hconv_q
  have htim_up := tendstoInMeasure_of_tendsto_Lp hconv_up
  have htim_uq := tendstoInMeasure_of_tendsto_Lp hconv_uq
  have htim_uq_to_up : TendstoInMeasure μ
      (fun n => (contractedLp hT q (finiteTruncLp hp f n q) : S → ℝ)) atTop
      (contractedLp hT p f : S → ℝ) :=
    htim_up.congr (fun n => h_up_eq_uq n) EventuallyEq.rfl
  exact tendstoInMeasure_ae_unique htim_uq_to_up htim_uq

private lemma ae_eq_contractedLp_finite_top (hT : IsPositiveL1LinftyContractionOnL1 T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {f : Lp ℝ p μ} {g : Lp ℝ ∞ μ} (hfg : f =ᵐ[μ] g) :
    contractedLp hT p f =ᵐ[μ] contractedLp hT ∞ g := by
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hIsLp_p : IsLpVersion T (contractedLp hT p) := contractedLp_isLpVersion hT hp
  have htop_eq_fn1 : ∀ n, topTruncLp g n = spanningTruncLp (r := 1) f n hp1 := by
    intro n
    apply Lp.ext
    filter_upwards [coeFn_topTruncLp g n, coeFn_spanningTruncLp f n hp1, hfg] with
      x htop hspan hfgx
    rw [htop, hspan, topTruncFun, spanningTruncFun]
    by_cases hx : x ∈ spanningSets μ n
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
      exact hfgx.symm
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
  have hT_eq_top : ∀ n, (T (topTruncLp g n) : S → ℝ) =ᵐ[μ]
      (contractedLp hT p (spanningTruncLp (r := p) f n le_rfl) : S → ℝ) := by
    intro n
    have hfn_ae : (spanningTruncLp (r := 1) f n hp1 : S → ℝ) =ᵐ[μ]
        (spanningTruncLp (r := p) f n le_rfl : S → ℝ) :=
      (coeFn_spanningTruncLp f n hp1).trans (coeFn_spanningTruncLp f n le_rfl).symm
    have hTp : (T (spanningTruncLp (r := 1) f n hp1) : S → ℝ) =ᵐ[μ]
        (contractedLp hT p (spanningTruncLp (r := p) f n le_rfl) : S → ℝ) :=
      hIsLp_p _ _ hfn_ae
    have hTprod : T (topTruncLp g n) = T (spanningTruncLp (r := 1) f n hp1) := by
      rw [htop_eq_fn1 n]
    have hTprod_ae : (T (topTruncLp g n) : S → ℝ) =ᵐ[μ]
        (T (spanningTruncLp (r := 1) f n hp1) : S → ℝ) := by
      rw [hTprod]
    exact hTprod_ae.trans hTp
  have hconv_fn : Tendsto (fun n => spanningTruncLp (r := p) f n le_rfl) atTop (𝓝 f) :=
    tendsto_spanningTruncLp hp f
  have hconv_up : Tendsto (fun n => contractedLp hT p
      (spanningTruncLp (r := p) f n le_rfl)) atTop (𝓝 (contractedLp hT p f)) :=
    ((contractedLp hT p).continuous.tendsto f).comp hconv_fn
  have htim_up := tendstoInMeasure_of_tendsto_Lp hconv_up
  obtain ⟨ns, hns_strict, hns_ae⟩ := htim_up.exists_seq_tendsto_ae
  have htop_ae : ∀ᵐ x ∂μ, Tendsto (fun i => (T (topTruncLp g (ns i)) : S → ℝ) x)
      atTop (𝓝 (topLimitFun hT g x)) := by
    filter_upwards [topLimitFun_tendsto hT g] with x hx
    exact hx.comp hns_strict.tendsto_atTop
  have heq_sub : ∀ᵐ x ∂μ, ∀ i, (T (topTruncLp g (ns i)) : S → ℝ) x =
      (contractedLp hT p (spanningTruncLp (r := p) f (ns i) le_rfl) : S → ℝ) x :=
    ae_all_iff.mpr fun i => hT_eq_top (ns i)
  have hlim_eq : ∀ᵐ x ∂μ, topLimitFun hT g x =
      (contractedLp hT p f : S → ℝ) x := by
    filter_upwards [htop_ae, hns_ae, heq_sub] with x htop hup heq
    have hup' : Tendsto (fun i => (T (topTruncLp g (ns i)) : S → ℝ) x) atTop
        (𝓝 (contractedLp hT p f x)) :=
      hup.congr' (Eventually.of_forall fun i => (heq i).symm)
    exact tendsto_nhds_unique htop hup'
  have htop_g : contractedLp hT ∞ g = topLimitLp hT g := by
    rw [contractedLp_top, topCLM_apply]
  rw [htop_g]
  filter_upwards [hlim_eq, coeFn_topLimitLp hT g] with x hx hcoef
  rw [hcoef]
  exact hx.symm

private lemma ae_eq_contractedLp_top_finite (hT : IsPositiveL1LinftyContractionOnL1 T)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {f : Lp ℝ ∞ μ} {g : Lp ℝ p μ} (hfg : f =ᵐ[μ] g) :
    contractedLp hT ∞ f =ᵐ[μ] contractedLp hT p g :=
  (ae_eq_contractedLp_finite_top hT hp hfg.symm).symm

private lemma isPositiveL1LinftyContraction_contractedLp
    (hT : IsPositiveL1LinftyContractionOnL1 T) :
    IsPositiveL1LinftyContraction (contractedLp hT) := by
  refine ⟨?_, ?_⟩
  · intro p _
    by_cases hp : p = ∞
    · subst hp
      rw [contractedLp_top]
      exact isPositiveLpContraction_topCLM hT
    · exact contractedLp_isPositive hT hp
  · intro p q _ _ f g hfg
    by_cases hpq : p = q
    · subst hpq
      have hfg_eq : f = g := Lp.ext hfg
      rw [hfg_eq]
    · by_cases hp : p = ∞
      · subst hp
        by_cases hq : q = ∞
        · subst hq
          exact False.elim (hpq rfl)
        · exact ae_eq_contractedLp_top_finite hT hq hfg
      · by_cases hq : q = ∞
        · subst hq
          exact ae_eq_contractedLp_finite_top hT hp hfg
        · exact ae_eq_contractedLp_finite_finite hT hp hq hfg

end ContractedAction

/-- [kallenberg2021], before Lemma 26.1: if `μ` is σ-finite, a positive `L¹`-contraction satisfying
the `L¹`-`L^∞` bound extends to a positive `L¹`-`L^∞`-contraction on all `L^p`, with the same action
on `L¹`. -/
theorem exists_isPositiveL1LinftyContraction_of_onL1 [SigmaFinite μ]
    {T : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ}
    (hT : IsPositiveL1LinftyContractionOnL1 T) :
    ∃ U : (p : ℝ≥0∞) → [Fact (1 ≤ p)] → Lp ℝ p μ →L[ℝ] Lp ℝ p μ,
      IsPositiveL1LinftyContraction U ∧ U 1 = T := by
  refine ⟨contractedLp hT, isPositiveL1LinftyContraction_contractedLp hT, ?_⟩
  have hT_self : IsLpVersion T T := by
    intro f g hfg
    have hfg' : f = g := Lp.ext hfg
    rw [hfg']
  have h1_ne_top : (1 : ℝ≥0∞) ≠ ∞ := by norm_num
  have huniq := (existsUnique_isLpVersion hT (p := 1) h1_ne_top).choose_spec.2.2
  have h1 := huniq (contractedLp hT 1) (contractedLp_isLpVersion hT h1_ne_top)
  have h2 := huniq T hT_self
  exact h1.trans h2.symm

end Kallenberg.Internal.ErgodicTheory
