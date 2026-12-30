/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.CylinderCalculus
public import Kallenberg.Internal.MalliavinCalculus.MidpointGap
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Topology.Order.MonotoneConvergence

/-! # Auxiliary results: Strong convex combinations of Hilbert-valued tails

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.MalliavinOperators`. -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.MalliavinCalculus
namespace ConvexTails

private lemma energy_eq_integral {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    {P : Measure Ω} {p : ℝ≥0∞} (hp0 : p ≠ 0) (ht : p ≠ ∞)
    (z : Lp H p P) :
    ‖z‖ ^ p.toReal = ∫ ω, ‖(z : Ω → H) ω‖ ^ p.toReal ∂P := by
  rw [Lp.norm_def, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal hp0 ht (Lp.aestronglyMeasurable z)]
  exact Real.rpow_inv_rpow (integral_nonneg fun ω ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (ENNReal.toReal_pos hp0 ht).ne'

private lemma energy_ineq {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {P : Measure Ω} {p : ℝ≥0∞} (hp0 : p ≠ 0) (ht : p ≠ ∞)
    {ε K : ℝ}
    (hK : ∀ a b : H, ‖a - b‖ ^ p.toReal ≤
      ε * (‖a‖ ^ p.toReal + ‖b‖ ^ p.toReal) +
        K * ((‖a‖ ^ p.toReal + ‖b‖ ^ p.toReal) / 2 -
          ‖(2 : ℝ)⁻¹ • (a + b)‖ ^ p.toReal))
    (x y : Lp H p P) :
    ‖x - y‖ ^ p.toReal ≤ ε * (‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal) +
      K * ((‖x‖ ^ p.toReal + ‖y‖ ^ p.toReal) / 2 -
        ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ p.toReal) := by
  let s := p.toReal
  let f : Ω → ℝ := fun ω ↦ ‖(x : Ω → H) ω‖ ^ s
  let g : Ω → ℝ := fun ω ↦ ‖(y : Ω → H) ω‖ ^ s
  let h : Ω → ℝ := fun ω ↦ ‖((2 : ℝ)⁻¹ • (x + y : Lp H p P)) ω‖ ^ s
  let l : Ω → ℝ := fun ω ↦ ‖(x - y : Lp H p P) ω‖ ^ s
  have hint : ∀ z : Lp H p P, Integrable (fun ω ↦ ‖(z : Ω → H) ω‖ ^ s) P :=
    fun z ↦ (Lp.memLp z).integrable_norm_rpow hp0 ht
  have hf : Integrable f P := hint x
  have hg : Integrable g P := hint y
  have hh : Integrable h P := hint ((2 : ℝ)⁻¹ • (x + y : Lp H p P))
  have hl : Integrable l P := hint (x - y)
  have hpoint : l ≤ᵐ[P] fun ω ↦ ε * (f ω + g ω) + K * ((f ω + g ω) / 2 - h ω) := by
    filter_upwards [Lp.coeFn_sub x y, Lp.coeFn_add x y,
      Lp.coeFn_smul (2 : ℝ)⁻¹ (x + y)] with ω hsub hadd hsmul
    simp only [l, f, g, h, hsub, hadd, hsmul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
    exact hK (x ω) (y ω)
  have hfg : Integrable (fun ω ↦ f ω + g ω) P := hf.add hg
  have hmid_int : Integrable (fun ω ↦ (f ω + g ω) / 2 - h ω) P :=
    (hfg.div_const 2).sub hh
  have hrhs_int : Integrable (fun ω ↦ ε * (f ω + g ω) + K * ((f ω + g ω) / 2 - h ω)) P :=
    (hfg.const_mul ε).add (hmid_int.const_mul K)
  have hInt := integral_mono_ae hl hrhs_int hpoint
  rw [integral_add (hfg.const_mul ε) (hmid_int.const_mul K),
    integral_const_mul, integral_const_mul,
    integral_sub (hfg.div_const 2) hh, integral_div, integral_add hf hg] at hInt
  rw [← energy_eq_integral hp0 ht (x - y), ← energy_eq_integral hp0 ht x,
    ← energy_eq_integral hp0 ht y,
    ← energy_eq_integral hp0 ht ((2 : ℝ)⁻¹ • (x + y : Lp H p P))] at hInt
  exact hInt

/-- A bounded sequence in `Lp H p P`, for `1 < p < ∞`, admits a sequence of convex combinations of
its tails that converges in `Lp H p P`. -/
theorem tails {Ω : Type*} {H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {P : Measure Ω}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (ht : p ≠ ∞) (u : ℕ → Lp H p P)
    (hb : ∃ B : ℝ, ∀ n, ‖u n‖ ≤ B) :
    ∃ (v : ℕ → Lp H p P) (x : Lp H p P),
      (∀ n, v n ∈ convexHull ℝ (u '' Set.Ici n)) ∧ Tendsto v atTop (𝓝 x) := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  let s := p.toReal
  have hs : 1 < s := by
    dsimp [s]
    simpa using (ENNReal.toReal_lt_toReal (a := 1) ENNReal.one_ne_top ht).mpr hp
  have hs0 : 0 ≤ s := zero_le_one.trans hs.le
  have hspos : 0 < s := zero_lt_one.trans hs
  let C : ℕ → Set (Lp H p P) := fun n ↦ convexHull ℝ (u '' Set.Ici n)
  have hCanti : ∀ N n, N ≤ n → C n ⊆ C N := fun N n hn ↦
    convexHull_mono (Set.image_mono (Set.Ici_subset_Ici.2 hn))
  have hxK : ∀ n, u n ∈ C n := fun n ↦
    subset_convexHull ℝ _ ⟨n, Set.mem_Ici.2 le_rfl, rfl⟩
  let φ : Lp H p P → ℝ := fun z ↦ ‖z‖ ^ s
  have hφ_nonneg : ∀ z, 0 ≤ φ z := fun z ↦ Real.rpow_nonneg (norm_nonneg z) s
  let d : ℕ → ℝ := fun n ↦ sInf (φ '' C n)
  have hbdd : ∀ n, BddBelow (φ '' C n) := fun n ↦
    ⟨0, by rintro _ ⟨z, -, rfl⟩; exact hφ_nonneg z⟩
  have hne : ∀ n, (φ '' C n).Nonempty := fun n ↦
    ⟨φ (u n), u n, hxK n, rfl⟩
  have hdle : ∀ n z, z ∈ C n → d n ≤ φ z := fun n z hz ↦
    csInf_le (hbdd n) ⟨z, hz, rfl⟩
  have hd0 : ∀ n, 0 ≤ d n := fun n ↦
    le_csInf (hne n) (by rintro _ ⟨z, -, rfl⟩; exact hφ_nonneg z)
  have hdmono : Monotone d := fun N n hn ↦
    csInf_le_csInf (hbdd N) (hne n) (Set.image_mono (hCanti N n hn))
  rcases hb with ⟨B, hB⟩
  have hdbdd : BddAbove (Set.range d) := by
    refine ⟨B ^ s, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (hdle n (u n) (hxK n)).trans (Real.rpow_le_rpow (norm_nonneg _) (hB n) hs0)
  let D : ℝ := ⨆ n, d n
  have hD0 : 0 ≤ D := (hd0 0).trans (le_ciSup hdbdd 0)
  have hdD : ∀ n, d n ≤ D := fun n ↦ le_ciSup hdbdd n
  have hdlim : Tendsto d atTop (𝓝 D) := tendsto_atTop_ciSup hdmono hdbdd
  have hex : ∀ n : ℕ, ∃ z ∈ C n, φ z < d n + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hlt' : d n < d n + 1 / ((n : ℝ) + 1) := by linarith
    obtain ⟨_, ⟨z, hz, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hne n) hlt'
    exact ⟨z, hz, hlt⟩
  choose v hvK hvlt using hex
  have hcau : CauchySeq v := by
    rw [Metric.cauchySeq_iff]
    intro t htpos
    have hts : 0 < t ^ s := Real.rpow_pos_of_pos htpos s
    let ε : ℝ := t ^ s / (8 * (D + 1))
    have hD1 : 0 < D + 1 := by linarith
    have hε : 0 < ε := div_pos hts (by positivity)
    obtain ⟨K, hK0, hK⟩ := MidpointGap.gap (H := H) (s := s) (ε := ε) hs hε
    let δ : ℝ := min 1 (t ^ s / (8 * (K + 1)))
    have hK1 : 0 < K + 1 := by linarith
    have hδ : 0 < δ := lt_min zero_lt_one (div_pos hts (by positivity))
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδK : δ ≤ t ^ s / (8 * (K + 1)) := min_le_right _ _
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.1 hdiv) δ hδ
    have hDlim : Tendsto (fun n : ℕ ↦ D - d n) atTop (𝓝 0) := by
      have hDconst : Tendsto (fun _ : ℕ ↦ D) atTop (𝓝 D) := tendsto_const_nhds
      simpa using hDconst.sub hdlim
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hDlim) δ hδ
    let N : ℕ := max N₁ N₂
    refine ⟨N, ?_⟩
    intro m hm n hn
    have hm₁ : 1 / ((m : ℝ) + 1) ≤ δ := by
      have h := hN₁ m ((le_max_left N₁ N₂).trans hm)
      rw [Real.dist_eq, sub_zero] at h
      rw [abs_of_pos (by positivity)] at h
      exact h.le
    have hn₁ : 1 / ((n : ℝ) + 1) ≤ δ := by
      have h := hN₁ n ((le_max_left N₁ N₂).trans hn)
      rw [Real.dist_eq, sub_zero] at h
      rw [abs_of_pos (by positivity)] at h
      exact h.le
    have hdN : D - δ ≤ d N := by
      have h := hN₂ N (le_max_right N₁ N₂)
      rw [Real.dist_eq, sub_zero] at h
      have hnonneg : 0 ≤ D - d N := sub_nonneg.mpr (hdD N)
      rw [abs_of_nonneg hnonneg] at h
      linarith
    have hvm : φ (v m) ≤ D + δ :=
      (hvlt m).le.trans (add_le_add (hdD m) hm₁)
    have hvn : φ (v n) ≤ D + δ :=
      (hvlt n).le.trans (add_le_add (hdD n) hn₁)
    let w : Lp H p P := (2 : ℝ)⁻¹ • (v m + v n)
    have hwC : w ∈ C N := by
      have hvmC : v m ∈ C N := hCanti N m hm (hvK m)
      have hvnC : v n ∈ C N := hCanti N n hn (hvK n)
      have hw : w = (2 : ℝ)⁻¹ • v m + (2 : ℝ)⁻¹ • v n := by
        dsimp [w]
        rw [smul_add]
      rw [hw]
      exact convex_convexHull ℝ (u '' Set.Ici N) hvmC hvnC (by norm_num) (by norm_num) (by norm_num)
    have hw_ge : D - δ ≤ φ w := hdN.trans (hdle N w hwC)
    have hdefect : (φ (v m) + φ (v n)) / 2 - φ w ≤ 2 * δ := by linarith
    have hgap := energy_ineq hp0 ht hK (v m) (v n)
    have hterm1 : ε * (φ (v m) + φ (v n)) ≤ t ^ s / 4 := by
      have hsum : φ (v m) + φ (v n) ≤ 2 * (D + 1) := by linarith
      calc
        ε * (φ (v m) + φ (v n)) ≤ ε * (2 * (D + 1)) := mul_le_mul_of_nonneg_left hsum hε.le
        _ = t ^ s / 4 := by
          dsimp [ε]
          field_simp [hD1.ne']
          ring
    have hterm2 : K * ((φ (v m) + φ (v n)) / 2 - φ w) ≤ t ^ s / 4 := by
      have h1 : K * ((φ (v m) + φ (v n)) / 2 - φ w) ≤ K * (2 * δ) :=
        mul_le_mul_of_nonneg_left hdefect hK0
      have h2 : K * (2 * δ) ≤ K * (2 * (t ^ s / (8 * (K + 1)))) := by
        apply mul_le_mul_of_nonneg_left _ hK0
        exact mul_le_mul_of_nonneg_left hδK (by norm_num)
      have h3 : K * (2 * (t ^ s / (8 * (K + 1)))) < t ^ s / 4 := by
        have hpos4 : 0 < t ^ s / 4 := div_pos hts (by norm_num)
        have hKlt : K / (K + 1) < 1 := (div_lt_one hK1).mpr (by linarith)
        have heq : K * (2 * (t ^ s / (8 * (K + 1)))) = (K / (K + 1)) * (t ^ s / 4) := by
          field_simp [hK1.ne']
          ring
        rw [heq]
        simpa using mul_lt_mul_of_pos_right hKlt hpos4
      linarith
    have hgap' : ‖v m - v n‖ ^ s ≤ t ^ s / 4 + t ^ s / 4 := by
      calc
        ‖v m - v n‖ ^ s ≤
            ε * (φ (v m) + φ (v n)) + K * ((φ (v m) + φ (v n)) / 2 - φ w) := hgap
        _ ≤ t ^ s / 4 + t ^ s / 4 := add_le_add hterm1 hterm2
    have hlt_pow : ‖v m - v n‖ ^ s < t ^ s := by linarith
    have hnorm_lt : ‖v m - v n‖ < t :=
      (Real.rpow_lt_rpow_iff (norm_nonneg _) htpos.le hspos).mp hlt_pow
    rwa [dist_eq_norm]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcau
  exact ⟨v, x, hvK, hx⟩

end ConvexTails
end Kallenberg.Internal.MalliavinCalculus
