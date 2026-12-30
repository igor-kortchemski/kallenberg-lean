/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.FunctionalConvergence.CompactCriterion
public import Kallenberg.Internal.FunctionalConvergence.CompactRange
public import Kallenberg.Internal.FunctionalConvergence.ContinuousLimits
public import Kallenberg.Internal.FunctionalConvergence.CutSets
public import Kallenberg.Internal.FunctionalConvergence.DensePathLimit
public import Kallenberg.Internal.FunctionalConvergence.GridApproximation
public import Kallenberg.Internal.FunctionalConvergence.JumpBounds
public import Kallenberg.Internal.FunctionalConvergence.MeasurableCuts
public import Kallenberg.Internal.FunctionalConvergence.PartitionTransport
public import Kallenberg.Internal.FunctionalConvergence.TerminalJump
public import Kallenberg.FunctionalConvergence.SkorohodSpace

/-! # Path moduli, compactness and convergence for the Skorohod topology

[kallenberg2021], 23.10, A5.4. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Uniformity

/-! ### A5.3: properties of the Skorohod topology -/

namespace Kallenberg

/-! ### Checks of the path space and of the modified modulus -/

/-- [kallenberg2021], after formula (10) of Chapter 23 and after formula (3) of Appendix 5: for a
fixed càdlàg path `x` and a fixed `t`, `w̃_t (x, h) → 0` as `h → 0`. -/
theorem tendsto_modifiedModulus {S : Type*} [PseudoMetricSpace S] (x : CadlagMap ℝ≥0 S) (t : ℝ≥0) :
    Tendsto (modifiedModulus x t) (𝓝[>] 0) (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.tendsto_modifiedModulus x t

/-- In the setting of [kallenberg2021], Chapter 23, formula (12), let `x` be a càdlàg path in a
pseudometric space and let `J = sup_{s ≤ t} ρ (x (s-), x s)` be the supremum of its jump sizes up to
and including `t`. For `h > 0`, `w̃_t (x, h) ∨ J ≤ w_t (x, h) ≤ 2 w̃_t (x, h) + 2 J`, where `w_t` is
the ordinary modulus on `[0, t]`. For an example with a jump at `t` and
`2 w̃_t (x, h) + J < w_t (x, h)`, see `exists_two_mul_modifiedModulus_add_lt_modulusOfContinuityOn`.
-/
theorem modifiedModulus_sup_le_modulusOfContinuityOn_le {S : Type*} [PseudoMetricSpace S] (x : CadlagMap ℝ≥0 S) (t : ℝ≥0) {h : ℝ}
    (hh : 0 < h) :
    modifiedModulus x t h ⊔ ⨆ s ∈ Set.Iic t, edist (Function.leftLim x s) (x s) ≤ modulusOfContinuityOn (Set.Iic t) x h ∧
      modulusOfContinuityOn (Set.Iic t) x h ≤
        2 * modifiedModulus x t h + 2 * ⨆ s ∈ Set.Iic t, edist (Function.leftLim x s) (x s) := by
  exact Kallenberg.Internal.FunctionalConvergence.modifiedModulus_sup_le_modulusOfContinuityOn_le x t hh

/-- A counterexample for the upper bound `w_t (x, h) ≤ 2 w̃_t (x, h) + J` in the setting of
[kallenberg2021], Chapter 23, formula (12), without a restriction on jumps at the terminal time. The
real càdlàg path with successive values `0, 1, 2` and jumps at `3/4` and `1` has
`2 w̃_t (x, h) + J < w_t (x, h)` for `t = 1` and `h = 1/2`, where `J` is the supremum of the jump
sizes up to and including `t`. -/
theorem exists_two_mul_modifiedModulus_add_lt_modulusOfContinuityOn :
    ∃ (x : CadlagMap ℝ≥0 ℝ) (t : ℝ≥0) (h : ℝ), 0 < t ∧ 0 < h ∧
      2 * modifiedModulus x t h + ⨆ s ∈ Set.Iic t, edist (Function.leftLim x s) (x s) < modulusOfContinuityOn (Set.Iic t) x h := by
  exact Kallenberg.Internal.FunctionalConvergence.exists_two_mul_modifiedModulus_add_lt_modulusOfContinuityOn

/-- Check of `modifiedModulus` and of `modulusOfContinuityOn`: for fixed `t` and `h`, both moduli of
a càdlàg path are measurable for the σ-field of the evaluations, so that the expectations in
Theorems 23.8 and 23.9 are those of random variables. -/
theorem measurable_modifiedModulus_and_modulusOfContinuityOn {S : Type*} [PseudoMetricSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (t : ℝ≥0) (h : ℝ) :
    (Measurable fun x : CadlagMap ℝ≥0 S ↦ modifiedModulus x t h) ∧
      Measurable fun x : CadlagMap ℝ≥0 S ↦ modulusOfContinuityOn (Set.Iic t) x h := by
  exact Kallenberg.Internal.FunctionalConvergence.measurable_modifiedModulus_and_modulusOfContinuityOn t h

/-! ### A5.4: compactness for the Skorohod topology -/

/-- [kallenberg2021], Theorem A5.4 (Prohorov): let `S` be a complete metric space and `A` dense in
`ℝ≥0`. A set `B` of càdlàg paths is relatively compact for the Skorohod topology iff (i) the set of
the values `x t`, `x ∈ B`, is relatively compact in `S`, for every `t ∈ A`, and (ii)
`sup_{x ∈ B} w̃_t (x, h) → 0` as `h → 0`, for every `t > 0`. The space `S` need not be separable. -/
theorem isCompact_closure_cadlagMap_iff {S : Type*} [MetricSpace S] [CompleteSpace S] {A : Set ℝ≥0} (hA : Dense A)
    {B : Set (CadlagMap ℝ≥0 S)} :
    IsCompact (closure B) ↔ (∀ t ∈ A, IsCompact (closure ((fun x : CadlagMap ℝ≥0 S ↦ x t) '' B))) ∧
      ∀ t : ℝ≥0, 0 < t → Tendsto (fun h ↦ ⨆ x ∈ B, modifiedModulus x t h) (𝓝[>] 0) (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.isCompact_closure_cadlagMap_iff hA

/-- [kallenberg2021], Theorem A5.4 (iii): if a set `B` of càdlàg paths is relatively compact for the
Skorohod topology, then for every `t` the values `x s`, for all `x ∈ B` and all `s ≤ t` together,
form a relatively compact set in `S`. -/
theorem isCompact_closure_biUnion_eval_of_isCompact_closure {S : Type*} [TopologicalSpace S] [TopologicalSpace.MetrizableSpace S]
    {B : Set (CadlagMap ℝ≥0 S)} (hB : IsCompact (closure B)) (t : ℝ≥0) :
    IsCompact (closure (⋃ s ∈ Set.Iic t, (fun x : CadlagMap ℝ≥0 S ↦ x s) '' B)) := by
  exact Kallenberg.Internal.FunctionalConvergence.isCompact_closure_biUnion_eval_of_isCompact_closure hB t

/-! ### 23.10: convergence of càdlàg paths -/

section PathConvergence

variable {ι S : Type*} [PseudoMetricSpace S] {l : Filter ι} {x : ι → CadlagMap ℝ≥0 S} {y : CadlagMap ℝ≥0 S} {A : Set ℝ≥0}

/-- For [kallenberg2021], Lemma 23.10 (i), let `A` be a dense set of times at which the path `y` is
continuous. Along a filter `l`, `x_i → y` for the Skorohod topology if and only if `x_i t → y t` for
every `t ∈ A` and `limsup_i w̃_t (x_i, h) → 0` as `h ↓ 0` for every `t > 0`, with the limsup taken
along `l`. In particular, the values converge at all continuity times of `y`, which form a dense
set. It is not needed that the paths form a sequence or that `S` be separable or complete. -/
theorem tendsto_cadlagMap_iff_modifiedModulus (hA : Dense A) (hAy : ∀ t ∈ A, ContinuousAt y t) :
    Tendsto x l (𝓝 y) ↔ (∀ t ∈ A, Tendsto (fun i ↦ x i t) l (𝓝 (y t))) ∧
      ∀ t : ℝ≥0, 0 < t → Tendsto (fun h ↦ limsup (fun i ↦ modifiedModulus (x i) t h) l) (𝓝[>] 0) (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.tendsto_cadlagMap_iff_modifiedModulus hA hAy

/-- [kallenberg2021], Lemma 23.10 (ii): let `A` be dense in `ℝ≥0`. Then `x_i → y` locally uniformly
and `y` is continuous, iff `x_i t → y t` for every `t ∈ A`, and `limsup_i w_t (x_i, h) → 0` as
`h → 0`, for every `t > 0`, where `w_t` is the ordinary modulus on `[0, t]`. The continuity of `y`
is a part of the conclusion in the second implication; for this the filter must be proper. -/
theorem tendstoLocallyUniformly_and_continuous_iff_modulusOfContinuityOn [l.NeBot] (hA : Dense A) :
    (TendstoLocallyUniformly (fun i t ↦ x i t) y l ∧ Continuous y) ↔ (∀ t ∈ A, Tendsto (fun i ↦ x i t) l (𝓝 (y t))) ∧
      ∀ t : ℝ≥0, 0 < t → Tendsto (fun h ↦ limsup (fun i ↦ modulusOfContinuityOn (Set.Iic t) (x i) h) l) (𝓝[>] 0) (𝓝 0) := by
  exact Kallenberg.Internal.FunctionalConvergence.tendstoLocallyUniformly_and_continuous_iff_modulusOfContinuityOn hA

/-- [kallenberg2021], Lemma 23.10 (iii): for a continuous limit `y`, Skorohod convergence and
locally uniform convergence are the same. -/
theorem tendsto_cadlagMap_iff_tendstoLocallyUniformly (hy : Continuous y) :
    Tendsto x l (𝓝 y) ↔ TendstoLocallyUniformly (fun i t ↦ x i t) y l := by
  exact Kallenberg.Internal.FunctionalConvergence.tendsto_cadlagMap_iff_tendstoLocallyUniformly hy

end PathConvergence

end Kallenberg
