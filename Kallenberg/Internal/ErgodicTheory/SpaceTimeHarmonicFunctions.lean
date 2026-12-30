/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.Markov.Period
public import Kallenberg.Internal.Measure.TotalVariation

/-! # Auxiliary results

Independent steps, the chain that never moves, and functions of the state alone.

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ShiftMixing`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg.Internal.ErgodicTheory

section ShiftPath

variable {S : Type*} [MeasurableSpace S]

/-- The law of the shifted path started from an initial measure `μ` is the law obtained after `n`
steps. -/
private theorem map_shiftPath_bind_pathKernel {κ : Kernel S S} [IsMarkovKernel κ]
    (μ : Measure S) (n : ℕ) :
    (μ.bind κ.pathKernel).map (shiftPath n) = (μ.bind (κ ^ n)).bind κ.pathKernel := by
  have hs : Measurable (shiftPath n : (ℕ → S) → ℕ → S) :=
    Measurable.of_eval fun s ↦ measurable_pi_apply (s + n)
  ext A hA
  rw [Measure.map_apply hs hA, Measure.bind_apply (hs hA) (Kernel.aemeasurable _),
    Measure.bind_apply hA (Kernel.aemeasurable _)]
  simp only [Kallenberg.Internal.Markov.pathKernel_shiftPath_preimage _ n hA]
  rw [← Measure.lintegral_bind (κ ^ n).aemeasurable (κ.pathKernel.measurable_coe hA).aemeasurable]

/-- The `n`-th power of a constant kernel with probability law `ν` is the kernel itself for `n ≥ 1`.
-/
private theorem pow_const_eq_const {ν : Measure S} [IsProbabilityMeasure ν] {n : ℕ} (hn : 1 ≤ n) :
    (Kernel.const S ν) ^ n = Kernel.const S ν := by
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one]
  | succ n hn ih =>
    rw [pow_succ, ih]
    exact Kernel.const_comp' ν (Kernel.const S ν)

/-- Binding a constant kernel against a probability measure gives its constant law. -/
private theorem bind_const_kernel_eq {ν : Measure S} (μ : Measure S) [IsProbabilityMeasure μ] :
    μ.bind (Kernel.const S ν) = ν := by
  change μ.bind (fun _ : S ↦ ν) = ν
  rw [Measure.bind_const, measure_univ, one_smul]

/-- [kallenberg2021], before formula (5) of Chapter 26: a function of the state alone is bounded and
space-time invariant iff it is bounded, measurable and invariant, or harmonic: `f = T_t f` for all
`t`. -/
theorem isSpaceTimeInvariant_fst_iff {ι : Type*} [AddMonoid ι] [MeasurableSpace ι] {κ : ι → Kernel S S} (f : S → ℝ) :
    IsSpaceTimeInvariant κ (fun p : S × ι ↦ f p.1) ↔
      Measurable f ∧ (∃ C, ∀ x, |f x| ≤ C) ∧ ∀ t x, f x = (κ t).transitionOp f x := by
  constructor
  · intro h
    refine ⟨h.measurable.comp (measurable_prodMk_right (y := (0 : ι))), ?_, ?_⟩
    · obtain ⟨C, hC⟩ := h.exists_le
      exact ⟨C, fun x ↦ hC (x, 0)⟩
    · intro t x
      change f x = ∫ y, f y ∂κ t x
      simpa using h.eq_integral x 0 t
  · rintro ⟨hf, ⟨C, hC⟩, hEq⟩
    refine ⟨hf.comp measurable_fst, ⟨C, fun p ↦ hC p.1⟩, ?_⟩
    intro x s t
    change ∀ t x, f x = ∫ y, f y ∂κ t x at hEq
    exact hEq t x

/-- Check of `IsStronglyErgodic`: the chain whose steps are independent with law `ν` is strongly
ergodic, and the chain on `{0, 1}` which never moves is not. -/
theorem isStronglyErgodic_const_and_not_id (ν : Measure S) [IsProbabilityMeasure ν] :
    IsStronglyErgodic shiftPath (Kernel.const S ν).pathKernel ∧ ¬ IsStronglyErgodic shiftPath (Kernel.id : Kernel Bool Bool).pathKernel := by
  constructor
  · intro μ μ' hμ hμ'
    have hmap (μ : Measure S) [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) :
        (μ.bind (Kernel.const S ν).pathKernel).map (shiftPath n) =
          ν.bind (Kernel.const S ν).pathKernel := by
      rw [map_shiftPath_bind_pathKernel, pow_const_eq_const hn, bind_const_kernel_eq]
    have hev : (fun n : ℕ ↦ etvDist
          ((μ.bind (Kernel.const S ν).pathKernel).map (shiftPath n))
          ((μ'.bind (Kernel.const S ν).pathKernel).map (shiftPath n)))
        =ᶠ[atTop] fun _ : ℕ ↦ (0 : ℝ≥0∞) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [hmap μ hn, hmap μ' hn, etvDist_self]
    exact tendsto_const_nhds.congr' hev.symm
  · intro h
    let K : Kernel Bool Bool := Kernel.id
    let B : Set (ℕ → Bool) := (fun w : ℕ → Bool ↦ w 0) ⁻¹' {true}
    have hB : MeasurableSet B := measurable_pi_apply 0 (measurableSet_singleton true)
    have hcoord (x : Bool) (n : ℕ) :
        (((Measure.dirac x).bind K.pathKernel).map (shiftPath n)) B =
          Measure.dirac x {true} := by
      have hs : Measurable (shiftPath n : (ℕ → Bool) → ℕ → Bool) :=
        Measurable.of_eval fun s ↦ measurable_pi_apply (s + n)
      rw [Measure.map_apply hs hB, Measure.dirac_bind (Kernel.measurable _),
        show shiftPath n ⁻¹' B = (fun w : ℕ → Bool ↦ w n) ⁻¹' {true} from by
          ext w
          simp [B, shiftPath],
        ← Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton true),
        Kallenberg.Internal.Markov.map_eval_pathKernel]
      have hpow : K ^ n = Kernel.id := one_pow n
      rw [hpow, Kernel.id_apply]
    have htrue (n : ℕ) :
        (((Measure.dirac true).bind K.pathKernel).map (shiftPath n)) B = 1 := by
      simpa using hcoord true n
    have hfalse (n : ℕ) :
        (((Measure.dirac false).bind K.pathKernel).map (shiftPath n)) B = 0 := by
      simpa using hcoord false n
    have hge : ∀ n : ℕ, (1 : ℝ≥0∞) ≤
        etvDist (((Measure.dirac true).bind K.pathKernel).map (shiftPath n))
          (((Measure.dirac false).bind K.pathKernel).map (shiftPath n)) := by
      intro n
      have hle := Kallenberg.Internal.Measure.apply_le_add_etvDist
        (μ := ((Measure.dirac true).bind K.pathKernel).map (shiftPath n))
        (ν := ((Measure.dirac false).bind K.pathKernel).map (shiftPath n)) hB
      simp only [htrue n, hfalse n, zero_add] at hle
      exact hle
    have hlim := h (Measure.dirac true) (Measure.dirac false)
    change Tendsto (fun n : ℕ ↦
        etvDist (((Measure.dirac true).bind K.pathKernel).map (shiftPath n))
          (((Measure.dirac false).bind K.pathKernel).map (shiftPath n))) atTop (𝓝 0) at hlim
    have h1le0 : (1 : ℝ≥0∞) ≤ 0 := ge_of_tendsto' hlim hge
    exact (zero_lt_one : (0 : ℝ≥0∞) < 1).not_ge h1le0

end ShiftPath

end Kallenberg.Internal.ErgodicTheory
