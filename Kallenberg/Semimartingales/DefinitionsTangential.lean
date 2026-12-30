/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Conditioning.Definitions
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Semimartingales.DefinitionsDecomposition

/-! # Definitions: local characteristics and tangential processes

[kallenberg2021], 16.20 to 16.24. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-! ### Definitions -/

namespace NNReal

/-- The extension to `[0, ∞]` of a non-decreasing function `φ` on `ℝ₊`, by
`φ x = sup {φ r ; r ≤ x, r < ∞}`. So `φ ∞` is the limit of `φ` at infinity. It is meant for `φ`
non-decreasing; it is then equal to `φ` on `ℝ₊`, see
`Kallenberg.monotoneExtension_coe_and_totalSup`. -/
noncomputable def monotoneExtension (φ : ℝ≥0 → ℝ≥0) (x : ℝ≥0∞) : ℝ≥0∞ := ⨆ (r : ℝ≥0) (_ : (r : ℝ≥0∞) ≤ x), (φ r : ℝ≥0∞)

/-- [kallenberg2021], before Theorem 16.22: the function `φ` on `ℝ₊` has moderate growth, with the
constant `c > 0`: it is non-decreasing and continuous, with `φ 0 = 0` and `φ (2 x) ≤ c φ x`. The
function has moderate growth in the sense of the book if this holds for some `c`. The constant is
kept, since the constants of the comparison theorems depend on `φ` through `c` only. -/
structure HasModerateGrowth (φ : ℝ≥0 → ℝ≥0) (c : ℝ≥0) : Prop where
  pos : 0 < c
  monotone : Monotone φ
  continuous : Continuous φ
  zero : φ 0 = 0
  map_two_mul_le : ∀ x, φ (2 * x) ≤ c * φ x

end NNReal

namespace ProbabilityTheory

/-- [kallenberg2021], Theorem 16.20: the process `X` has conditionally independent increments, given
the σ-field `𝓖`: for all times `t_0 ≤ ⋯ ≤ t_n`, the increments
`X_{t_1} - X_{t_0}, …, X_{t_n} - X_{t_{n-1}}` are conditionally independent given `𝓖`. It is the
conditional form of Mathlib's `HasIndepIncrements`. The conditioning σ-field is contained in the
ambient one. The variables `X t` and their increments are measurable. -/
def HasCondIndepIncrements {Ω T E : Type*} [Preorder T] [Sub E] [MeasurableSpace E] [MeasurableSub₂ E] (𝓖 : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω} (X : T → Ω → E)
    (P : Measure Ω) : Prop :=
  𝓖 ≤ mΩ ∧ (∀ t, Measurable (X t)) ∧ ∀ (n : ℕ) (t : Fin (n + 1) → T), Monotone t →
    iCondIndepField 𝓖 (fun i : Fin n ↦ MeasurableSpace.comap (fun ω ↦ X (t i.succ) ω - X (t i.castSucc) ω) inferInstance) P

end ProbabilityTheory

namespace MeasureTheory

section LocalCharacteristics

variable {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}

/-- The sum `∑_{s ≤ t} ΔX_s 1 {|ΔX_s| > 1}` of the large jumps of a process in `ℝᵈ` up to the time
`t`. It is meant for right-continuous paths with left limits, where the sum is finite. -/
noncomputable def largeJumpSum (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  ∫ p in largeJumps (EuclideanSpace ℝ (Fin d)) t, p.2.val ∂jumpMeasure X ω

/-- Before [kallenberg2021], Theorem 16.20, the triple `(ν, C, A)` gives local characteristics of
the semi-martingale `X` in `ℝᵈ` for the filtration `𝓕`. The random measure `ν` is the compensator of
a version of the jump measure of `X` on time and nonzero jump vectors. The matrix `C` gives the
covariations `[M^i, M^j]` of the continuous martingale part `M`. The drift `A` uses truncation at
`1`. Each coordinate of `X - X_0 - ∑ ΔX_s 1 {|ΔX_s| > 1}` has a special semi-martingale
decomposition whose predictable part of locally finite variation is the corresponding coordinate of
`A`. Equivalently `X = X_0 + M + A + Z`, where `Z` is the sum of the large jumps and the small jumps
centered by `ν`, see `Kallenberg.IsLocalCharacteristics.exists_tendstoInMeasure_compensatedJumpSum`.
For quasi-left-continuous `X` the drift is almost surely continuous under the usual filtration
conditions. For an example with a jump in the drift, see
`Kallenberg.isLocalCharacteristics_unitStep_and_not_exists_continuous`. -/
structure IsLocalCharacteristics (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (C : ℝ≥0 → Ω → Fin d → Fin d → ℝ)
    (A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  exists_isCompensatorMeasure : ∃ ξ : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))),
    (∀ᵐ ω ∂P, ξ ω = jumpMeasure X ω) ∧ IsCompensatorMeasure 𝓕 P ξ ν
  exists_isContinuousMartingalePart : ∃ M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
    (∀ i, IsContinuousMartingalePart 𝓕 P (fun t ω ↦ X t ω i) fun t ω ↦ M t ω i) ∧
      ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ M t ω i) (fun t ω ↦ M t ω j) fun t ω ↦ C t ω i j
  exists_isSpecialSemimartingaleDecomposition : ∀ i, ∃ N : ℝ≥0 → Ω → ℝ,
    IsSpecialSemimartingaleDecomposition 𝓕 P (fun t ω ↦ X t ω i - X 0 ω i - largeJumpSum X t ω i) N fun t ω ↦ A t ω i

/-- The local characteristics `(ν, C, A)` as one random element: a measure, a matrix-valued path and
a path in `ℝᵈ`. The paths are elements of product spaces, with the product σ-fields. -/
def characteristicTriple (ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (C : ℝ≥0 → Ω → Fin d → Fin d → ℝ)
    (A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))) × (ℝ≥0 → Fin d → Fin d → ℝ) × (ℝ≥0 → EuclideanSpace ℝ (Fin d)) :=
  (ν ω, fun t ↦ C t ω, fun t ↦ A t ω)

/-- [kallenberg2021], before Theorem 16.20: the semi-martingales `X` and `Y` are `𝓕`-tangential:
they have the same local characteristics, for the same filtration `𝓕`. The initial values are not
compared. -/
def IsTangential (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (C : ℝ≥0 → Ω → Fin d → Fin d → ℝ) (A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
    IsLocalCharacteristics 𝓕 P X ν C A ∧ IsLocalCharacteristics 𝓕 P Y ν C A

/-- [kallenberg2021], before Corollary 16.24: the semi-martingales `X` and `Y`, on two filtered
probability spaces, are weakly tangential: their local characteristics have the same law, as
triples. The initial values are not compared. -/
def IsWeaklyTangential {Ω' : Type*} {m' : MeasurableSpace Ω'} (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (𝓖 : Filtration ℝ≥0 m') (P' : Measure Ω') (Y : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (C : ℝ≥0 → Ω → Fin d → Fin d → ℝ) (A : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (ν' : Ω' → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (C' : ℝ≥0 → Ω' → Fin d → Fin d → ℝ)
    (A' : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)),
    IsLocalCharacteristics 𝓕 P X ν C A ∧ IsLocalCharacteristics 𝓖 P' Y ν' C' A' ∧
      IdentDistrib (characteristicTriple ν C A) (characteristicTriple ν' C' A') P P'

/-- [kallenberg2021], before Theorem 16.20: the semi-martingale `X` is locally symmetric: the
compensator `ν` of its jumps is almost surely symmetric, that is invariant under `(t, x) ↦ (t, -x)`,
and its drift is `0`. The symmetry is stated for the images of `ν` in `ℝ₊ × ℝᵈ`. Since `ν` is
symmetric, the drift does not depend on the choice of an odd truncation function. -/
def IsLocallySymmetric (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ (ν : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (C : ℝ≥0 → Ω → Fin d → Fin d → ℝ),
    IsLocalCharacteristics 𝓕 P X ν C (fun _ _ ↦ 0) ∧
      ∀ᵐ ω ∂P, (ν ω).map (fun p ↦ (p.1, -p.2.val)) = (ν ω).map fun p ↦ (p.1, p.2.val)

end LocalCharacteristics

section Construction

variable {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]

/-- [kallenberg2021], proof of Lemma 16.21: the σ-field generated by the restriction `ξ^t` of a
random measure on `ℝ₊ × S` to `[0, t] × S`. For a random measure without mass at time `0` it is the
σ-field of `Filtration.ofRandomMeasure`, see `Kallenberg.timePast_eq_ofRandomMeasure`. -/
@[instance_reducible]
noncomputable def timePast (ξ : Ω → Measure (ℝ≥0 × S)) (t : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict (Set.Iic t ×ˢ Set.univ)) inferInstance

/-- [kallenberg2021], Lemma 16.21: the process `B ∘ V`, that is `B` run with the clock `V`. The
clock is real, and meant to be non-negative. -/
noncomputable def clockedProcess (B V : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ := B (V t ω).toNNReal ω

/-- [kallenberg2021], Lemma 16.21: the σ-field at the time `t` generated by `𝓕 t`, by the
restriction of `ζ` to `[0, t] × S`, and by the variables `N s`, `s ≤ t`. -/
@[instance_reducible]
noncomputable def jointPast (𝓕 : Filtration ℝ≥0 m) (ζ : Ω → Measure (ℝ≥0 × S)) (N : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : MeasurableSpace Ω :=
  𝓕 t ⊔ timePast ζ t ⊔ ⨆ (s : ℝ≥0) (_ : s ≤ t), MeasurableSpace.comap (N s) inferInstance

/-- In the tangential construction of [kallenberg2021], Lemma 16.21, all the processes are on one
probability space. The process `M` is a continuous local `𝓕`-martingale, and `V` is a version of
`[M]`. The random measure `ξ` has `𝓕`-compensator `η`, which almost surely has no mass at any single
time. It is not needed that `ξ` be a marked point process. The marked random measure `ζ` is a Cox
process directed by `η`, conditionally independent of `𝓕_∞` given `η`. Its version has no mass at
time `0` and is finite on bounded sets for every `ω`. The Brownian motion `B` is independent of the
joint σ-field of `ζ` and `𝓕_∞`. The filtration `𝓖` lies between the raw filtration generated by `𝓕`,
`ζ` and `B ∘ V` and its right-continuous version. The objects `ζ` and `B` exist on an extension of
the space, see `Kallenberg.exists_isCoxBrownianConstruction`. -/
structure IsCoxBrownianConstruction [Bornology S] [LocalizedSpace S] (𝓕 𝓖 : Filtration ℝ≥0 m) (P : Measure Ω) (M V : ℝ≥0 → Ω → ℝ) (ξ η ζ : Ω → Measure (ℝ≥0 × S))
    (B : ℝ≥0 → Ω → ℝ) : Prop where
  isContinuousLocalMartingale : IsContinuousLocalMartingale 𝓕 P M
  isCovariation : IsCovariation 𝓕 P M M V
  isCompensatorMeasure : IsCompensatorMeasure 𝓕 P ξ η
  measure_singleton_prod : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, η ω ({t} ×ˢ Set.univ) = 0
  isCoxProcess : IsCoxProcess ζ η P
  isMarkedRandomMeasure : IsMarkedRandomMeasure ζ
  condIndepField : CondIndepField (MeasurableSpace.comap η inferInstance) (MeasurableSpace.comap ζ inferInstance) (⨆ t, 𝓕 t) P
  isBrownianReal : IsBrownianReal B P
  indep : Indep (MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance) (MeasurableSpace.comap ζ inferInstance ⊔ ⨆ t, 𝓕 t) P
  jointPast_le : ∀ t, jointPast 𝓕 ζ (clockedProcess B V) t ≤ 𝓖 t
  le_jointPast : ∀ s t, s < t → 𝓖 s ≤ jointPast 𝓕 ζ (clockedProcess B V) t

end Construction

end MeasureTheory
