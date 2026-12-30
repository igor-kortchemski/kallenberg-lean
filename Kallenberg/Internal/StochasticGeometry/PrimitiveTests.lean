/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.StochasticGeometry.SubmanifoldRateData
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! # Auxiliary results: Differentiating time integrals and comparing densities

Lemmas for the proofs of the statements of `Kallenberg.StochasticGeometry.CharacteristicChecks`: a
function on `ℝ≥0` which is integrable on every `(0, t]` is recovered almost everywhere, by backward
difference quotients, from its time integral. -/

@[expose] public section

open Filter Manifold MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Manifold

/-- The order of differentiability `∞` of Mathlib, as in
`Kallenberg.StochasticGeometry.ConnectionDefinitions`. -/
local notation3 "∞" => ((⊤ : ℕ∞) : WithTop ℕ∞)

namespace Kallenberg.Internal.StochasticGeometry

/-- The backward difference quotient of `a` at time `s`, with step `1 / (n + 1)` truncated at time
`0`. It only uses the values of `a` up to time `s`. At `s = 0` it is `0 / 0 = 0`. -/
noncomputable def PrimitiveTests.back (a : ℝ≥0 → ℝ) (s : ℝ≥0) (n : ℕ) :=
  let r := s - ((n : ℝ≥0) + 1)⁻¹
  (a s - a r) / ((s : ℝ) - (r : ℝ))

/-- The zero extension to `ℝ` of a function integrable on `(0, t]` in `ℝ≥0` is interval integrable
between `0` and `t`. -/
private lemma intervalIntegrable_extendNNReal {f : ℝ≥0 → ℝ} {t : ℝ≥0} (hf : IntegrableOn f (Set.Ioc 0 t) lebesgueNNReal) :
    IntervalIntegrable (Internal.BrownianCalculus.extendNNReal f) volume 0 t := by
  have hme : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) := MeasurableEmbedding.subtype_coe measurableSet_Ici
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg, IntegrableOn, ← NNReal.coe_zero,
    ← Internal.BrownianCalculus.map_lebesgueNNReal_restrict_Ioc, hme.integrable_map_iff]
  exact hf.congr (ae_of_all _ fun x ↦ (Internal.BrownianCalculus.extendNNReal_coe f x).symm)

/-- At almost every time `s`, the primitive of the zero extension of `f` has derivative `f s`. -/
private lemma ae_hasDerivAt_primitive {f : ℝ≥0 → ℝ} (hi : ∀ t, IntegrableOn f (Set.Ioc 0 t) lebesgueNNReal) :
    ∀ᵐ s ∂lebesgueNNReal, HasDerivAt (fun y : ℝ ↦ ∫ r in (0 : ℝ)..y, Internal.BrownianCalculus.extendNNReal f r) (f s) (s : ℝ) := by
  have hreal : ∀ᵐ x ∂(volume : Measure ℝ), ∀ n : ℕ, x ∈ Set.uIcc (0 : ℝ) ((n : ℝ≥0) : ℝ) →
      ∀ c ∈ Set.uIcc (0 : ℝ) ((n : ℝ≥0) : ℝ),
        HasDerivAt (fun y : ℝ ↦ ∫ r in c..y, Internal.BrownianCalculus.extendNNReal f r) (Internal.BrownianCalculus.extendNNReal f x) x :=
    ae_all_iff.2 fun n ↦ (intervalIntegrable_extendNNReal (hi n)).ae_hasDerivAt_integral
  have hmap := ae_restrict_of_ae (s := Set.Ici (0 : ℝ)) hreal
  rw [← Internal.BrownianCalculus.lebesgueNNReal_map_coe] at hmap
  filter_upwards [ae_of_ae_map NNReal.continuous_coe.measurable.aemeasurable hmap] with s hs
  obtain ⟨n, hn⟩ := exists_nat_ge s
  have h := hs n (Set.mem_uIcc_of_le s.coe_nonneg (NNReal.coe_le_coe.2 hn)) 0 Set.left_mem_uIcc
  rwa [Internal.BrownianCalculus.extendNNReal_coe] at h

/-- For `s > 0`, the truncated backward times `s - 1 / (n + 1)` tend to `s` and differ from `s`. -/
private lemma tendsto_backward_times {s : ℝ≥0} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ ((s - ((n : ℝ≥0) + 1)⁻¹ : ℝ≥0) : ℝ)) atTop (𝓝[≠] (s : ℝ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
  · have h : Tendsto (fun n : ℕ ↦ max ((s : ℝ) - 1 / ((n : ℝ) + 1)) 0) atTop (𝓝 (max ((s : ℝ) - 0) 0)) :=
      (tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat).max tendsto_const_nhds
    rw [sub_zero, max_eq_left s.coe_nonneg] at h
    refine h.congr fun n ↦ ?_
    rw [NNReal.coe_sub_def]
    push_cast
    rw [one_div]
  · have hlt : s - ((n : ℝ≥0) + 1)⁻¹ < s := tsub_lt_self hs (by positivity)
    exact (NNReal.coe_lt_coe.2 hlt).ne

/-- A function `f` which is integrable on every `(0, t]` is recovered at almost every time from its
time integral: the backward difference quotients of `t ↦ ∫ r in (0, t], f r` at `s` tend to `f s`
for almost every `s`. -/
theorem PrimitiveTests.recover {f : ℝ≥0 → ℝ} (hi : ∀ t, IntegrableOn f (Set.Ioc 0 t) lebesgueNNReal) :
    ∀ᵐ s ∂lebesgueNNReal, Tendsto (PrimitiveTests.back (fun t ↦ ∫ r in Set.Ioc 0 t, f r ∂lebesgueNNReal) s)
      atTop (𝓝 (f s)) := by
  have hne : ∀ᵐ s ∂lebesgueNNReal, s ≠ 0 := by
    rw [ae_iff]
    simpa using Kallenberg.Internal.JumpProcess.lebesgueNNReal_singleton 0
  filter_upwards [ae_hasDerivAt_primitive hi, hne] with s hs hs0
  refine (hs.tendsto_slope.comp (tendsto_backward_times (pos_iff_ne_zero.2 hs0))).congr fun n ↦ ?_
  have hprim (t : ℝ≥0) : (∫ r in (0 : ℝ)..t, Internal.BrownianCalculus.extendNNReal f r) = ∫ r in Set.Ioc 0 t, f r ∂lebesgueNNReal := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg, Internal.BrownianCalculus.setIntegral_Ioc_eq_integral_extendNNReal]
  rw [Function.comp_apply, slope_comm, slope_def_field, hprim, hprim, PrimitiveTests.back]

/-- Two functions on `ℝ≥0` which are integrable on every `(0, t]` and have the same time integrals
are equal almost everywhere. -/
theorem PrimitiveTests.unique {f g : ℝ≥0 → ℝ}
    (hf : ∀ t, IntegrableOn f (Set.Ioc 0 t) lebesgueNNReal)
    (hg : ∀ t, IntegrableOn g (Set.Ioc 0 t) lebesgueNNReal)
    (he : ∀ t, (∫ r in Set.Ioc 0 t, f r ∂lebesgueNNReal) =
      ∫ r in Set.Ioc 0 t, g r ∂lebesgueNNReal) : f =ᵐ[lebesgueNNReal] g := by
  filter_upwards [PrimitiveTests.recover hf, PrimitiveTests.recover hg] with s hfs hgs
  rw [funext he] at hfs
  exact tendsto_nhds_unique hfs hgs

end Kallenberg.Internal.StochasticGeometry
