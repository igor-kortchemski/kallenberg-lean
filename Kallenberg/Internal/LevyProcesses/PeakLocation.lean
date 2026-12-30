/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.IncrementDefinitions
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.GridLaws
public import Kallenberg.Internal.LevyProcesses.UniquePeak
-- `import all` for the private `bddAbove_image_Iic_one`
import all Kallenberg.Internal.LevyProcesses.UniquePeak

import Kallenberg.Internal.RandomWalk.FirstMaximum
import Kallenberg.Internal.LevyProcesses.CadlagPaths
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.Bornology
import Mathlib.Topology.Order.Cadlag
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Sequences

/-! # Auxiliary results: Compactness of maximizing grid times

Lemmas for the proofs of the statements of `Kallenberg.LevyProcesses.ArcsineLaws`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.LevyProcesses

/-- The left limit of a càdlàg path at a time in `[0, 1]` is at most its supremum over `[0, 1]`. -/
private lemma peak_leftLim_le_ciSup {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (hBdd : BddAbove (Set.range fun s : Set.Iic (1 : ℝ≥0) ↦ x s))
    {t : ℝ≥0} (ht : t ≤ 1) :
    Function.leftLim x t ≤ ⨆ s : Set.Iic (1 : ℝ≥0), x s := by
  by_cases ht0 : t = 0
  · subst t
    have hlim0 : Function.leftLim x 0 = x 0 := by
      have h := pathJump_zero_eq x
      rw [pathJump] at h
      exact (sub_eq_zero.mp h).symm
    rw [hlim0]
    exact le_ciSup hBdd ⟨0, by simp⟩
  · have htpos : (0 : ℝ≥0) < t := pos_iff_ne_zero.mpr ht0
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_pos htpos
    refine le_of_tendsto (hx.tendsto_nhdsLT_leftLim t) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact le_ciSup hBdd ⟨u, le_trans hu.le ht⟩

/-- A limit of maximizing grid times is a time at which `max (x t) (x t-)` equals the supremum. -/
private lemma peak_mem_of_tendsto {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    {w : ℕ → ℕ} (hw_atTop : Tendsto w atTop atTop)
    {v : ℕ → ℝ≥0} {a : ℝ≥0}
    (hv1 : ∀ n, v n ≤ 1)
    (hvmax : ∀ n : ℕ, 1 ≤ w n → ∀ k ≤ w n,
      x ((k : ℝ≥0) / (w n : ℝ≥0)) ≤ x (v n))
    (hv_tend : Tendsto v atTop (𝓝 a)) :
    a ≤ 1 ∧ max (x a) (Function.leftLim x a) = ⨆ s : Set.Iic (1 : ℝ≥0), x s := by
  have hBdd : BddAbove (Set.range fun s : Set.Iic (1 : ℝ≥0) ↦ x s) := by
    simpa only [Set.image_eq_range] using UniquePeak.bddAbove_image_Iic_one hx
  let M := ⨆ s : Set.Iic (1 : ℝ≥0), x s
  have ha1 : a ≤ 1 := by
    refine le_of_tendsto hv_tend ?_
    exact Eventually.of_forall hv1
  have hxa : x a ≤ M := le_ciSup hBdd ⟨a, ha1⟩
  have hla : Function.leftLim x a ≤ M := peak_leftLim_le_ciSup hx hBdd ha1
  have hmax_le : max (x a) (Function.leftLim x a) ≤ M := max_le hxa hla
  refine ⟨ha1, le_antisymm hmax_le ?_⟩
  by_contra hle
  have hmax_lt_M : max (x a) (Function.leftLim x a) < M := not_le.mp hle
  set c : ℝ := (max (x a) (Function.leftLim x a) + M) / 2 with hc
  have hmax_lt_c : max (x a) (Function.leftLim x a) < c := by
    rw [hc]
    linarith
  have hc_lt_M : c < M := by
    rw [hc]
    linarith
  have hl_nhds : ∀ᶠ t in 𝓝[<] a, x t < c :=
    (hx.tendsto_nhdsLT_leftLim a).eventually
      (Iio_mem_nhds (lt_of_le_of_lt (le_max_right _ _) hmax_lt_c))
  have hr_nhds : ∀ᶠ t in 𝓝[≥] a, x t < c :=
    (tendsto_nhdsGE_of_isCadlag hx a).eventually
      (Iio_mem_nhds (lt_of_le_of_lt (le_max_left _ _) hmax_lt_c))
  have hnhds : ∀ᶠ t in 𝓝 a, x t < c := by
    rw [← nhdsLT_sup_nhdsGE a]
    exact Filter.mem_sup.2 ⟨hl_nhds, hr_nhds⟩
  have hex : ∃ s : Set.Iic (1 : ℝ≥0), c < x s := by
    by_contra h
    have hle : ∀ s : Set.Iic (1 : ℝ≥0), x s ≤ c :=
      fun s => le_of_not_gt fun hcs => h ⟨s, hcs⟩
    have hMle : M ≤ c := ciSup_le hle
    linarith
  obtain ⟨s0, hcs0⟩ := hex
  let s : ℝ≥0 := s0
  have hs1 : s ≤ 1 := s0.2
  have hxs : c < x s := hcs0
  let k : ℕ → ℕ := fun n => ⌈(s : ℝ) * (w n : ℝ)⌉₊
  let t : ℕ → ℝ≥0 := fun n => (k n : ℝ≥0) / (w n : ℝ≥0)
  have hwR_atTop : Tendsto (fun n : ℕ => (w n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp hw_atTop
  have hceilR : Tendsto (fun n : ℕ => (k n : ℝ) / (w n : ℝ)) atTop (𝓝 (s : ℝ)) := by
    have h := (tendsto_nat_ceil_mul_div_atTop (R := ℝ) (a := (s : ℝ))
      (NNReal.coe_nonneg s)).comp hwR_atTop
    exact h
  have hceilNN : Tendsto t atTop (𝓝 s) := by
    rw [← NNReal.tendsto_coe]
    exact hceilR.congr (fun n => by simp [t, NNReal.coe_div])
  have hw_ge_one : ∀ᶠ n in atTop, 1 ≤ w n :=
    hw_atTop (eventually_atTop.2 ⟨1, fun m hm => hm⟩)
  have ht_ge : ∀ᶠ n in atTop, s ≤ t n := by
    filter_upwards [hw_ge_one] with n hn
    have hnposR : (0 : ℝ) < (w n : ℝ) := Nat.cast_pos.mpr hn
    have hleR : (s : ℝ) ≤ (k n : ℝ) / (w n : ℝ) := by
      rw [le_div_iff₀ hnposR]
      have hceil := Nat.le_ceil ((s : ℝ) * (w n : ℝ))
      simpa [k] using hceil
    have ht_eq : (t n : ℝ) = (k n : ℝ) / (w n : ℝ) := by
      simp [t, NNReal.coe_div]
    rw [← NNReal.coe_le_coe, ht_eq]
    exact hleR
  have hk_le : ∀ n : ℕ, 1 ≤ w n → k n ≤ w n := by
    intro n hn
    have hsR : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
    have hwn_nonneg : (0 : ℝ) ≤ (w n : ℝ) := Nat.cast_nonneg (w n)
    have hsn : (s : ℝ) * (w n : ℝ) ≤ (w n : ℝ) := by
      calc
        (s : ℝ) * (w n : ℝ) ≤ 1 * (w n : ℝ) := mul_le_mul_of_nonneg_right hsR hwn_nonneg
        _ = (w n : ℝ) := one_mul _
    exact Nat.ceil_le.mpr hsn
  have ht_tend : Tendsto t atTop (𝓝[≥] s) :=
    tendsto_nhdsWithin_iff.2 ⟨hceilNN, ht_ge⟩
  have hx_tend : Tendsto (fun n => x (t n)) atTop (𝓝 (x s)) :=
    (tendsto_nhdsGE_of_isCadlag hx s).comp ht_tend
  have hx_gt : ∀ᶠ n in atTop, c < x (t n) := hx_tend (Ioi_mem_nhds hxs)
  have hx_v_gt : ∀ᶠ n in atTop, c < x (v n) := by
    filter_upwards [hx_gt, hw_ge_one] with n hgt hn
    exact lt_of_lt_of_le hgt (hvmax n hn (k n) (hk_le n hn))
  have hx_v_lt : ∀ᶠ n in atTop, x (v n) < c := hv_tend hnhds
  obtain ⟨n, hn1, hn2⟩ := (hx_v_gt.and hx_v_lt).exists
  exact (lt_irrefl c) (lt_trans hn1 hn2)

/-- For a càdlàg path with a unique maximizing time, the normalized first grid maximum times
converge to the infimum of the maximizing set. -/
private lemma peak_tendsto_firstMax {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (huniq : Set.Subsingleton {t : ℝ≥0 | t ≤ 1 ∧
      max (x t) (Function.leftLim x t) = ⨆ s : Set.Iic (1 : ℝ≥0), x s}) :
    Tendsto (fun n : ℕ ↦ ((firstMaxTime (fun k ↦ x ((k : ℝ≥0) / (n : ℝ≥0))) n : ℝ≥0) / (n : ℝ≥0)))
      atTop (𝓝 (sInf {t : ℝ≥0 | t ≤ 1 ∧
        max (x t) (Function.leftLim x t) = ⨆ s : Set.Iic (1 : ℝ≥0), x s})) := by
  let u : ℕ → ℝ≥0 := fun n ↦
    (firstMaxTime (fun k ↦ x ((k : ℝ≥0) / (n : ℝ≥0))) n : ℝ≥0) / (n : ℝ≥0)
  let A : Set ℝ≥0 := {t : ℝ≥0 | t ≤ 1 ∧
    max (x t) (Function.leftLim x t) = ⨆ s : Set.Iic (1 : ℝ≥0), x s}
  have hu_le_one : ∀ n : ℕ, u n ≤ 1 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [u]
    · have hnpos : (0 : ℝ≥0) < (n : ℝ≥0) := Nat.cast_pos.mpr hn
      rw [show u n = (firstMaxTime (fun k ↦ x ((k : ℝ≥0) / (n : ℝ≥0))) n : ℝ≥0) / (n : ℝ≥0) from rfl]
      rw [div_le_one hnpos]
      exact_mod_cast (Kallenberg.Internal.RandomWalk.firstMaxTime_spec
        (fun k ↦ x ((k : ℝ≥0) / (n : ℝ≥0))) n).1
  have hu_max : ∀ n : ℕ, 1 ≤ n → ∀ k ≤ n,
      x ((k : ℝ≥0) / (n : ℝ≥0)) ≤ x (u n) := by
    intro n hn k hk
    have h := (Kallenberg.Internal.RandomWalk.firstMaxTime_spec
      (fun k ↦ x ((k : ℝ≥0) / (n : ℝ≥0))) n).2.1 k hk
    simpa [u] using h
  have hmain : Tendsto u atTop (𝓝 (sInf A)) := by
    refine Filter.tendsto_of_subseq_tendsto ?_
    intro ns hns
    obtain ⟨a, haIcc, φ, hφmono, hφtend⟩ :=
      (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).tendsto_subseq
        (show ∀ n, u (ns n) ∈ Set.Icc (0 : ℝ≥0) 1 from fun n => ⟨zero_le, hu_le_one (ns n)⟩)
    have hw_atTop : Tendsto (fun n => ns (φ n)) atTop atTop := hns.comp hφmono.tendsto_atTop
    have hmem : a ∈ A :=
      peak_mem_of_tendsto (x := x) (w := fun n => ns (φ n)) hx hw_atTop
        (v := fun n => u (ns (φ n))) (a := a)
        (fun n => hu_le_one (ns (φ n)))
        (fun n hn => hu_max (ns (φ n)) hn)
        hφtend
    have hAeq : A = {a} := by
      rw [Set.eq_singleton_iff_unique_mem]
      exact ⟨hmem, fun b hb => huniq hb hmem⟩
    have hsInf : sInf A = a := by
      rw [hAeq, csInf_singleton]
    refine ⟨φ, ?_⟩
    rw [hsInf]
    exact hφtend
  simpa [u, A] using hmain

section Arcsine

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], Theorem 16.18, the time `τ₂`: for a real Lévy process with càdlàg paths,
symmetric at time `1` and not hitting `0` at time `1`, the first time in `[0, 1]` at which the
running maximum is attained or approached from the left has the arcsine law. -/
theorem hasLaw_sInf_max_leftLim_eq_maxProcess_arcsineLaw (hX : IsLevyProcess X P)
    (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω)
    (hsymm : IdentDistrib (fun ω ↦ -X 1 ω) (X 1) P P) (hne : ∀ᵐ ω ∂P, X 1 ω ≠ 0) :
    HasLaw (fun ω ↦ ((sInf {t : ℝ≥0 | t ≤ 1 ∧ max (X t ω) (Function.leftLim (fun s ↦ X s ω) t) = maxProcess X 1 ω} : ℝ≥0) : ℝ))
      arcsineLaw P := by
  refine Kallenberg.Internal.LevyProcesses.GridLaws.hasLaw_arcsineLaw_of_tendsto hX hcadlag hsymm hne
    (fun ω ↦ ((sInf {t : ℝ≥0 | t ≤ 1 ∧ max (X t ω) (Function.leftLim (fun s ↦ X s ω) t) = maxProcess X 1 ω} : ℝ≥0) : ℝ)) ?_
  right
  filter_upwards [hcadlag, Kallenberg.Internal.LevyProcesses.UniquePeak.unique hX hcadlag hsymm hne] with ω hx huniq
  let x : ℝ≥0 → ℝ := fun t ↦ X t ω
  have hx' : IsCadlag x := hx
  have huniq' : Set.Subsingleton {t : ℝ≥0 | t ≤ 1 ∧
      max (x t) (Function.leftLim x t) = ⨆ s : Set.Iic (1 : ℝ≥0), x s} := by
    simpa [x, maxProcess] using huniq
  have hyNN : Tendsto (fun n : ℕ ↦ ((firstMaxTime (fun k ↦ x ((k : ℝ≥0) / (n : ℝ≥0))) n : ℝ≥0) / (n : ℝ≥0)))
      atTop (𝓝 (sInf {t : ℝ≥0 | t ≤ 1 ∧
        max (x t) (Function.leftLim x t) = ⨆ s : Set.Iic (1 : ℝ≥0), x s})) :=
    peak_tendsto_firstMax hx' huniq'
  have hyR := NNReal.tendsto_coe.2 hyNN
  refine hyR.congr (fun n => ?_)
  simp [x, div_eq_mul_inv, mul_comm]

end Arcsine

end Kallenberg.Internal.LevyProcesses
