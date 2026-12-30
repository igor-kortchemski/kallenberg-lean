/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Probability.Distributions.Geometric
public import Kallenberg.InfinitelyDivisible.Definitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.LocalTime.Definitions
public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional

/-! # Definitions: excursion intervals, excursion laws and local time

[kallenberg2021], Corollary 29.3 and Lemma 29.9 to Proposition 29.12.

Conventions:
* **Paths.** The regenerative process is a random path `X : Ω → CadlagPath S`, so that `X_t` is
  `(X ω).1 t`. This loses nothing, since `IsRegenerativeAt` asks that all paths be right-continuous
  with left limits. The state is `a`, and the set `Ξ` is `(X ω).timesAt a`.
* **Excursion intervals** are the gaps of `Ξ`, the components `(σ, τ)` of the complement of its
  closure. A gap is named by its left end `σ`, in `gapStarts Ξ`; its right end `gapEnd Ξ σ` is in
  `[0, ∞]`.
* **The excursion space** `D₀` is the set `excursionPaths a` of paths in `CadlagPath S`: no new type
  is made. An excursion has positive length, and stays at `a` after its length. It need not start at
  `a`, since `X` can leave `a` by a jump. An excursion law is a measure on `CadlagPath S` carried by
  `D₀`.
* **Measurability.** The set `D_h` of the excursions longer than `h` is defined through projections
  of Borel sets. It is not claimed to be a Borel set; it is measurable for the completion of every
  σ-finite measure, see `nullMeasurableSet_longExcursions`.
* **The recurrence time** is `returnTime a`, the book's `τ_a = inf {t > γ_a ; X_t = a}`, where
  `γ_a = inf {t > 0 ; X_t ≠ a}` is the first exit time. It is not the first return time
  `inf {t > 0 ; X_t = a}`, see `excursionLength_eq_zero_of_perfect_closure`.
* **Numbering.** Excursions longer than `h` are numbered from `0`: the book's `Y_j^h` is
  `nthLongExcursion a h (j - 1)`.
* **Extensions** of the probability space are surjective, measure preserving maps `π : Ω' → Ω`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-! ### Definitions: gaps of a set of times -/

namespace MeasureTheory

section Gaps

/-- [kallenberg2021], before Lemma 29.9: the first time `inf {t > s ; t ∈ C}` after `s` of a set `C`
of times, in `[0, ∞]`, equal to `∞` if there is no such time. If `s` is the left end of a gap of
`C`, this is its right end. In contrast with `entryTime`, the time `s` itself is not counted. -/
noncomputable def gapEnd (C : Set ℝ≥0) (s : ℝ≥0) : ℝ≥0∞ := sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t | s < t ∧ t ∈ C})

/-- [kallenberg2021], before Lemma 29.9: the left ends `σ` of the gaps `(σ, τ)` of a set `C` of
times: the points of the closure of `C` that are isolated from the right. The gaps are the
components of the complement of the closure, see `compl_closure_eq_iUnion_gaps`; an initial
component `[0, τ)`, which exists if `0` is not in the closure, is not a gap. -/
def gapStarts (C : Set ℝ≥0) : Set ℝ≥0 := {s | s ∈ closure C ∧ (s : ℝ≥0∞) < gapEnd C s}

/-- The left ends of the gaps of `C` that are longer than `h`. For `h = 0` these are all the gaps.
-/
def longGapStarts (C : Set ℝ≥0) (h : ℝ≥0) : Set ℝ≥0 := {s ∈ gapStarts C | (s + h : ℝ≥0∞) < gapEnd C s}

/-- The left end of the gap number `n` among the gaps of `C` longer than `h`, in the order of time
and starting at `n = 0`: the one with exactly `n` such gaps before it. The value is `∞` if there are
at most `n` such gaps. It is meant for the case where these gaps are locally finite in number, for
instance for `h > 0`. -/
noncomputable def nthLongGapStart (C : Set ℝ≥0) (h : ℝ≥0) (n : ℕ) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {s ∈ longGapStarts C h | (longGapStarts C h ∩ Set.Iio s).encard = n})

end Gaps

/-! ### Definitions: excursions of a path from a state -/

section Excursions

variable {S : Type*} [TopologicalSpace S]

/-- [kallenberg2021], before Theorem 29.7: the set `Ξ = {t ≥ 0 ; x_t = a}` of the times spent by a
path `x` at the state `a`. -/
def CadlagPath.timesAt (a : S) (x : CadlagPath S) : Set ℝ≥0 := {t | x.1 t = a}

/-- [kallenberg2021], before Lemma 29.9: the length `l(u) = inf {t > 0 ; u_t = a}` of an excursion
path `u` from `a`, in `[0, ∞]`. -/
noncomputable def CadlagPath.excursionLength (a : S) (u : CadlagPath S) : ℝ≥0∞ := gapEnd (u.timesAt a) 0

/-- A path replaced by a constant from some time on keeps left limits and right-continuity. -/
theorem isCadlag_ite_coe_lt_const {f : ℝ≥0 → S} (hf : IsCadlag f) (a : S) (l : ℝ≥0∞) :
    IsCadlag fun r : ℝ≥0 ↦ if (r : ℝ≥0∞) < l then f r else a := by
  have hcoe : Continuous fun r : ℝ≥0 ↦ (r : ℝ≥0∞) := ENNReal.continuous_coe
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · by_cases ht : (t : ℝ≥0∞) < l
    · have he : (fun r : ℝ≥0 ↦ if (r : ℝ≥0∞) < l then f r else a) =ᶠ[𝓝 t] f := by
        filter_upwards [(isOpen_lt hcoe continuous_const).mem_nhds ht] with r hr
        exact ite_eq_left hr
      exact (hf.isRightContinuous t).congr_of_eventuallyEq (he.filter_mono nhdsWithin_le_nhds) (ite_eq_left ht)
    · refine (continuousWithinAt_const (b := a)).congr (fun r hr ↦ ite_eq_right ?_) (ite_eq_right ht)
      exact not_lt.2 ((not_lt.1 ht).trans (ENNReal.coe_le_coe.2 (le_of_lt hr)))
  · by_cases ht : (t : ℝ≥0∞) ≤ l
    · obtain ⟨y, hy⟩ := hf.tendsto_nhdsLT t
      refine ⟨y, hy.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact (ite_eq_left ((ENNReal.coe_lt_coe.2 hr).trans_le ht)).symm
    · refine ⟨a, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const hcoe).mem_nhds (not_le.1 ht))] with r hr
      exact (ite_eq_right (not_lt.2 (le_of_lt hr))).symm

/-- The path `u` absorbed at `a` at its first return time: `u_t` for `t < l(u)`, and `a` for
`t ≥ l(u)`. If `l(u) = ∞` it is `u`. -/
noncomputable def CadlagPath.absorbAt (a : S) (u : CadlagPath S) : CadlagPath S :=
  ⟨fun r ↦ if (r : ℝ≥0∞) < u.excursionLength a then u.1 r else a, isCadlag_ite_coe_lt_const u.2 a _⟩

/-- [kallenberg2021], before Lemma 29.9: the excursion of the path `x` from `a` on the gap `(σ, τ)`
with left end `σ = s`: the shifted path `θ_σ x`, absorbed at `a` at the time `τ - σ`. If the points
of `S` are closed, it is the book's `θ_σ x^τ`, the path stopped at `τ` and then shifted, since
`x_τ = a` if `τ < ∞`: see `excursionFrom_apply`. It is meant for `s` in `gapStarts (x.timesAt a)`.
-/
noncomputable def CadlagPath.excursionFrom (a : S) (x : CadlagPath S) (s : ℝ≥0) : CadlagPath S := (x.shift s).absorbAt a

/-- [kallenberg2021], before Lemma 29.9: the space `D₀` of the excursion paths from `a`: the paths
of positive length `l(u)`, possibly infinite, that stay at `a` from the time `l(u)` on. The initial
value `u_0` is not prescribed: it is not `a` if the excursion starts with a jump. -/
def excursionPaths (a : S) : Set (CadlagPath S) := {u | 0 < u.excursionLength a ∧ ∀ t : ℝ≥0, u.excursionLength a ≤ t → u.1 t = a}

/-- [kallenberg2021], before Lemma 29.9: the set `D_h` of the excursion paths from `a` longer than
`h`. For `h = 0` it is `D₀`. -/
def longExcursions (a : S) (h : ℝ≥0) : Set (CadlagPath S) := {u ∈ excursionPaths a | (h : ℝ≥0∞) < u.excursionLength a}

/-- [kallenberg2021], before Lemma 29.9 and before Proposition 29.12: the number `η_t A` of the
excursions of `x` from `a` that are in the set `A` and are completed at the time `t ∈ [0, ∞]`, which
means that their right end `τ` satisfies `τ ≤ t`. An infinite excursion is completed at the time `∞`
only. -/
noncomputable def CadlagPath.excursionCount (a : S) (x : CadlagPath S) (t : ℝ≥0∞) (A : Set (CadlagPath S)) : ℕ∞ :=
  {s ∈ gapStarts (x.timesAt a) | gapEnd (x.timesAt a) s ≤ t ∧ x.excursionFrom a s ∈ A}.encard

/-- [kallenberg2021], before Lemma 29.9: the number `κ_h` of the excursions of `x` from `a` longer
than `h`, an infinite one included. -/
noncomputable def CadlagPath.longExcursionCount (a : S) (x : CadlagPath S) (h : ℝ≥0) : ℕ∞ := x.excursionCount a ⊤ (longExcursions a h)

/-- [kallenberg2021], Lemma 29.9: the excursion number `n` among the excursions of `x` from `a`
longer than `h`, in the order of time and starting at `n = 0`; the book's `Y_j^h` is the number
`j - 1`. It has a meaning only for `n < κ_h`, and if the excursions longer than `h` are locally
finite in number, which holds for `h > 0`. -/
noncomputable def CadlagPath.nthLongExcursion (a : S) (x : CadlagPath S) (h : ℝ≥0) (n : ℕ) : CadlagPath S :=
  x.excursionFrom a (nthLongGapStart (x.timesAt a) h n).toNNReal

/-- [kallenberg2021], Theorem 29.11 (ii): the excursions of `x` from `a` with their `L`-values, as a
point measure `∑ δ_{(L_σ, Y_{σ,τ})}` on `ℝ₊ × D₀`, where the sum is over the gaps `(σ, τ)`. Here `L`
is a path of the local time; it is constant on each gap, so that `L_σ` is its value on the whole
gap. It is meant for `L ≥ 0`. -/
noncomputable def CadlagPath.excursionPointMeasure [MeasurableSpace S] (a : S) (x : CadlagPath S) (L : ℝ≥0 → ℝ) :
    Measure (ℝ≥0 × CadlagPath S) :=
  Measure.sum fun s : gapStarts (x.timesAt a) ↦ Measure.dirac ((L s).toNNReal, x.excursionFrom a s)

end Excursions

end MeasureTheory

/-! ### Definitions: excursion law, excursion local time, excursion point process -/

namespace ProbabilityTheory

section ExcursionTheory

variable {Ω : Type u} {m : MeasurableSpace Ω} {S : Type v} [TopologicalSpace S] [MeasurableSpace S]

/-- [kallenberg2021], Lemma 29.9: the three cases for the number `κ_h` of the excursions longer than
`h`. The case `i` here is the case `i + 1` of the book: (i) `κ_h = 0` almost surely; (ii) `κ_h = ∞`
almost surely; (iii) `κ_h` is geometric on `{1, 2, …}`, with mean `1 / p` in `[1, ∞)`. Mathlib's
geometric law is on `{0, 1, …}`, whence the shift by `1`; its parameter `0` has a default value and
is excluded. -/
def LongExcursionCase (a : S) (X : Ω → CadlagPath S) (h : ℝ≥0) (P : Measure Ω) : Fin 3 → Prop
  | 0 => ∀ᵐ ω ∂P, (X ω).longExcursionCount a h = 0
  | 1 => ∀ᵐ ω ∂P, (X ω).longExcursionCount a h = ⊤
  | 2 => ∃ p : unitInterval, p ≠ 0 ∧
      HasLaw (fun ω ↦ (X ω).longExcursionCount a h) ((geometricMeasure p).map fun n : ℕ ↦ ((n + 1 : ℕ) : ℕ∞)) P

/-- [kallenberg2021], before Lemma 29.10: the critical length `ĥ = inf {h > 0 ; κ_h = 0 a.s.}`, in
`[0, ∞]`. It is `0` if there are no excursions, and it can be finite and positive, for excursions of
bounded length. -/
noncomputable def criticalExcursionLength (a : S) (X : Ω → CadlagPath S) (P : Measure Ω) : ℝ≥0∞ :=
  sInf ((fun h : ℝ≥0 ↦ (h : ℝ≥0∞)) '' {h | 0 < h ∧ ∀ᵐ ω ∂P, (X ω).longExcursionCount a h = 0})

/-- [kallenberg2021], Lemma 29.10 (Itô): the measure `ν` is an excursion law of the process `X` at
the state `a`: it is carried by the space `D₀` of excursions, and for every `h ∈ (0, ĥ)` one has
`0 < ν D_h < ∞` and `ν_h = ν(· | D_h)`, where `ν_h` is the common law of the excursions longer than
`h`, that is, the law of the first one. If `X_0 = a` almost surely under a probability measure `P`,
the condition `ν D_h = 0` for `h ≥ ĥ` follows from the others when `ĥ > 0`; if `a` is absorbing,
then `ĥ = 0` and it says that `ν = 0`. -/
structure IsExcursionLaw (a : S) (X : Ω → CadlagPath S) (ν : Measure (CadlagPath S)) (P : Measure Ω) : Prop where
  measure_compl : ν (excursionPaths a)ᶜ = 0
  measure_ne_zero : ∀ h : ℝ≥0, 0 < h → h < criticalExcursionLength a X P → ν (longExcursions a h) ≠ 0
  measure_ne_top : ∀ h : ℝ≥0, 0 < h → h < criticalExcursionLength a X P → ν (longExcursions a h) ≠ ∞
  hasLaw_first : ∀ h : ℝ≥0, 0 < h → h < criticalExcursionLength a X P →
    HasLaw (fun ω ↦ (X ω).nthLongExcursion a h 0) (cond ν (longExcursions a h)) P
  measure_eq_zero : ∀ h : ℝ≥0, 0 < h → criticalExcursionLength a X P ≤ h → ν (longExcursions a h) = 0

/-- [kallenberg2021], Theorem 29.11 (ii): `ξ` is an excursion point process of `X` at `a`, for the
excursion law `ν` and the local time `L`. It is a Poisson process on `ℝ₊ × D₀` with intensity
`λ ⊗ ν`, on an extension `(Ω', P')` of the probability space with projection `π`, and almost surely
the excursions of `X` with their `L`-values are given by the restriction of `ξ` to the levels in
`[0, L_∞]`. The end `L_∞` is included: it is the level of the infinite excursion, if there is one.
The points of `ξ` at higher levels do not come from `X`. That the measure `ν` is σ-finite is part of
the definition, since the product measure `λ ⊗ ν` is `0` by convention when `ν` is not s-finite. -/
structure IsExcursionPointProcess {Ω' : Type*} {m' : MeasurableSpace Ω'} (a : S) (X : Ω → CadlagPath S) (ν : Measure (CadlagPath S))
    (L : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (π : Ω' → Ω) (ξ : Ω' → Measure (ℝ≥0 × CadlagPath S)) (P' : Measure Ω') : Prop where
  measurePreserving : MeasurePreserving π P' P
  surjective : Function.Surjective π
  sigmaFinite : SigmaFinite ν
  isPoissonProcess : IsPoissonProcess ξ (lebesgueNNReal.prod ν) P'
  ae_restrict_eq : ∀ᵐ ω ∂P', (ξ ω).restrict ({s : ℝ≥0 | (s : ℝ≥0∞) ≤ terminalValue L (π ω)} ×ˢ Set.univ) =
    (X (π ω)).excursionPointMeasure a fun t ↦ L t (π ω)

/-- [kallenberg2021], Theorem 29.11: `L` is an excursion local time of `X` at `a`, normalized by the
measure `ν` on `D₀`. It is adapted, almost surely non-decreasing and continuous with `L_0 = 0`, and
its support is the closure of `Ξ`; the time spent at `a` is `Ξ · λ = c L`; and some excursion point
process with intensity `λ ⊗ ν` exists on an extension of the probability space. The condition
`L_0 = 0` corresponds to `L_t = ζ [0, t]` for a diffuse random measure `ζ`. -/
structure IsExcursionLocalTime (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (a : S) (X : Ω → CadlagPath S) (ν : Measure (CadlagPath S)) (c : ℝ≥0)
    (L : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : Adapted 𝓕 L
  ae_zero : ∀ᵐ ω ∂P, L 0 ω = 0
  ae_monotone : ∀ᵐ ω ∂P, Monotone fun t ↦ L t ω
  ae_continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ L t ω
  ae_support_eq : ∀ᵐ ω ∂P, (pathMeasure fun t ↦ L t ω).support = closure ((X ω).timesAt a)
  ae_lebesgueNNReal_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, lebesgueNNReal ((X ω).timesAt a ∩ Set.Iic t) = ENNReal.ofReal (c * L t ω)
  exists_isExcursionPointProcess : ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω)
    (ξ : Ω' → Measure (ℝ≥0 × CadlagPath S)), IsExcursionPointProcess a X ν L P π ξ P'

end ExcursionTheory

end ProbabilityTheory
