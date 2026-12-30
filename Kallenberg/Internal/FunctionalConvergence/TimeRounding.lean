/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.FunctionalConvergence.PathTightness
public import Kallenberg.Internal.Martingale.OptionalTimes
-- `import all` for the private `dyadic_le_iff`
import all Kallenberg.Internal.Martingale.OptionalTimes
public import Kallenberg.Internal.Markov.Shift
-- `import all` for the private `exists_countable_approx`
import all Kallenberg.Internal.Markov.Shift
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # Auxiliary results: Finite upper rounding and random evaluation

Lemmas for the proofs of the statements of `Kallenberg.FunctionalConvergence.OptionalTimeCriteria`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.FunctionalConvergence.TimeRounding

variable {Ω : Type*} {m : MeasurableSpace Ω} {F : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0}

/-- A finite random time that is weakly optional for a filtration is measurable. -/
theorem measurable_of_isWeaklyOptional (h : IsWeaklyOptional F (fun ω => (τ ω : WithTop ℝ≥0))) :
    Measurable τ := by
  refine measurable_of_Iio fun y => ?_
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ y) with rfl | hy
  · have hempty : τ ⁻¹' Set.Iio 0 = ∅ := by
      ext ω
      simp
    rw [hempty]
    exact MeasurableSet.empty
  · have hmeas : MeasurableSet[F y] {ω | (τ ω : WithTop ℝ≥0) < (y : WithTop ℝ≥0)} := h y hy
    have heq : τ ⁻¹' Set.Iio y = {ω | (τ ω : WithTop ℝ≥0) < (y : WithTop ℝ≥0)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_ofPred_eq, WithTop.coe_lt_coe]
    rw [heq]
    exact F.le y _ hmeas

/-- The strict upper rounding of `s` to the grid `2^(-q) ℕ`. -/
noncomputable def dyadicRound (q : ℕ) (s : ℝ≥0) : ℝ≥0 := ((⌊2 ^ q * s⌋₊ + 1 : ℕ) : ℝ≥0) / 2 ^ q

/-- The strict upper rounding `dyadicRound q s` lies in `(s, s + 2^(-q)]`. -/
theorem dyadicRound_bounds (q : ℕ) (s : ℝ≥0) :
    s < dyadicRound q s ∧ dyadicRound q s ≤ s + (1 / 2 : ℝ≥0) ^ q := by
  have h2 : (0 : ℝ≥0) < (2 : ℝ≥0) ^ q := by positivity
  have hpow : (1 / 2 : ℝ≥0) ^ q * (2 : ℝ≥0) ^ q = 1 := by
    rw [← mul_pow]
    norm_num
  constructor
  · rw [dyadicRound, lt_div_iff₀ h2, mul_comm s]
    simpa using Nat.lt_floor_add_one ((2 : ℝ≥0) ^ q * s)
  · rw [dyadicRound, div_le_iff₀ h2]
    have hle : ((⌊2 ^ q * s⌋₊ : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ q * s + 1 := by
      gcongr
      exact Nat.floor_le (by positivity)
    have hle' : ((⌊2 ^ q * s⌋₊ + 1 : ℕ) : ℝ≥0) ≤ ((2 : ℝ≥0) ^ q * s + 1) := by
      push_cast
      exact hle
    calc ((⌊2 ^ q * s⌋₊ + 1 : ℕ) : ℝ≥0)
        ≤ (2 : ℝ≥0) ^ q * s + 1 := hle'
      _ = (s + (1 / 2 : ℝ≥0) ^ q) * (2 : ℝ≥0) ^ q := by
        rw [add_mul, hpow, mul_comm ((2 : ℝ≥0) ^ q) s]

/-- If a weakly optional random time `τ` is bounded by `t`, then its strict upper rounding at
level `q` is an optional time with finite range. -/
theorem isStoppingTime_dyadicRound_and_finite_range (q : ℕ)
    (h : IsWeaklyOptional F (fun ω => (τ ω : WithTop ℝ≥0))) {t : ℝ≥0} (ht : ∀ ω, τ ω ≤ t) :
    IsStoppingTime F (fun ω => (dyadicRound q (τ ω) : WithTop ℝ≥0)) ∧
      (Set.range (dyadicRound q ∘ τ)).Finite := by
  have h2 : (0 : ℝ≥0) < (2 : ℝ≥0) ^ q := by positivity
  constructor
  · intro u
    have hiff (ω : Ω) : dyadicRound q (τ ω) ≤ u ↔ τ ω < (⌊2 ^ q * u⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ q :=
      Kallenberg.Internal.Martingale.dyadic_le_iff q (τ ω) u
    by_cases he : (⌊2 ^ q * u⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ q = 0
    · have hempty : {ω | (dyadicRound q (τ ω) : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hle
        rw [WithTop.coe_le_coe] at hle
        have hlt := (hiff ω).mp hle
        rw [he] at hlt
        exact not_lt.mpr (zero_le : (0 : ℝ≥0) ≤ τ ω) hlt
      rw [hempty]
      exact @MeasurableSet.empty Ω (F u)
    · have hepos : 0 < (⌊2 ^ q * u⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ q :=
        lt_of_le_of_ne (zero_le : (0 : ℝ≥0) ≤ _) (Ne.symm he)
      have heu : (⌊2 ^ q * u⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ q ≤ u := by
        rw [div_le_iff₀ h2, mul_comm]
        exact Nat.floor_le (by positivity)
      have hset : {ω | (dyadicRound q (τ ω) : WithTop ℝ≥0) ≤ (u : WithTop ℝ≥0)} =
          {ω | (τ ω : WithTop ℝ≥0) <
            (((⌊2 ^ q * u⌋₊ : ℝ≥0) / (2 : ℝ≥0) ^ q : ℝ≥0) : WithTop ℝ≥0)} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        rw [WithTop.coe_le_coe, hiff ω]
        exact WithTop.coe_lt_coe.symm
      rw [hset]
      exact F.mono heu _ (h _ hepos)
  · have hsub : Set.range (dyadicRound q ∘ τ) ⊆
        (fun n : ℕ => (((n + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ q)) '' Set.Iic (⌊2 ^ q * t⌋₊) := by
      rintro _ ⟨ω, rfl⟩
      refine ⟨⌊2 ^ q * τ ω⌋₊, ?_, ?_⟩
      · exact Nat.floor_mono (by gcongr; exact ht ω)
      · simp [dyadicRound]
    exact ((Set.finite_Iic _).image _).subset hsub

/-- Evaluation of a right-continuous process at a measurable random time is measurable, in a
pseudo-metric space. -/
theorem measurable_eval_of_isRightContinuous {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [BorelSpace S] {Y : ℝ≥0 → Ω → S} (hy : ∀ s, Measurable (Y s))
    (hr : ∀ ω, IsRightContinuous fun t => Y t ω) (ht : Measurable τ) :
    Measurable fun ω => Y (τ ω) ω := by
  obtain ⟨g, k, hk, hlim⟩ := Kallenberg.Internal.Markov.exists_countable_approx
  refine measurable_of_tendsto_metrizable (f := fun n ω => Y (g n (k n (τ ω))) ω) (fun n => ?_)
    (tendsto_pi_nhds.2 fun ω => (hr ω (τ ω)).tendsto.comp (hlim (τ ω)))
  have h1 : Measurable fun p : ℕ × Ω => Y (g n p.1) p.2 :=
    measurable_from_prod_countable_right fun j => hy (g n j)
  exact h1.comp (((hk n).comp ht).prodMk measurable_id)

end Kallenberg.Internal.FunctionalConvergence.TimeRounding
