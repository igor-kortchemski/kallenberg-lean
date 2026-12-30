/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LimitTheorems.NullArrays
public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.VagueConvergence.Definitions
public import Mathlib.Probability.Kernel.WithDensity

/-! # Definitions: null arrays of random measures, comparison of laws and sub-Markov transforms

[kallenberg2021], 30.1 to 30.8. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v w

/-! ### Definitions -/

namespace ProbabilityTheory

section NullArrays

/-- [kallenberg2021], before Theorem 30.1: a null array of random measures. The terms are random
measures, those of one row are independent, and `sup_j E (ξ_{nj} B ∧ 1) → 0` for every bounded
measurable set `B`. The rows `ι n` are arbitrary types, countable in the theorems. For each `B` this
is the notion of Chapter 6, see `isNullRandomMeasureArray_iff_forall_isNullArray`. -/
structure IsNullRandomMeasureArray {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] [Bornology S] {ι : ℕ → Type*}
    (ξ : (n : ℕ) → ι n → Ω → Measure S) (P : Measure Ω) : Prop where
  isRandomMeasure : ∀ n j, IsRandomMeasure (ξ n j) P
  iIndepFun_row : ∀ n, iIndepFun (ξ n) P
  tendsto_iSup_lintegral : ∀ B, MeasurableSet B → Bornology.IsBounded B →
    Tendsto (fun n ↦ ⨆ j, ∫⁻ ω, min (ξ n j ω B) 1 ∂P) atTop (𝓝 0)

end NullArrays

section CompoundPoisson

/-- In the setting before Lemma 30.2 of [kallenberg2021], a measurable `ζ` is a compound Poisson
random measure with characteristic measure `Λ` if it has the law of the superposition `∫ μ η(dμ)`,
where `η` is a Poisson process with intensity `Λ.restrict {0}ᶜ`. The superposition is
`Measure.join`, and `η` is the identity map under some probability measure `Q`. The intensity is
supported on measures `μ ≠ 0`, since the zero measure contributes nothing to the superposition. The
mass `Λ {0}` can be infinite. The compound Poisson random measure associated with `ξ` uses
characteristic measure `P.map ξ`. The resulting `ζ` need not be finite on bounded sets. -/
structure IsCompoundPoissonRandomMeasure {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] (ζ : Ω → Measure S)
    (Λ : Measure (Measure S)) (P : Measure Ω) : Prop where
  measurable : Measurable ζ
  exists_isPoissonProcess : ∃ Q : Measure (Measure (Measure S)), IsProbabilityMeasure Q ∧
    IsPoissonProcess (fun η : Measure (Measure S) ↦ η) (Λ.restrict {0}ᶜ) Q ∧ HasLaw ζ (Q.map Measure.join) P

end CompoundPoisson

section Equivalence

variable {ι : Type*} {Ω : ι → Type*} {m : ∀ i, MeasurableSpace (Ω i)} {Ω' : ι → Type*} {m' : ∀ i, MeasurableSpace (Ω' i)}

/-- In the setting before Lemma 30.2 of [kallenberg2021], this is the relation `∼` for the vague
topology (`vd` in the book) between two sequences of random measures. Along every subsequence and
for every probability law `ρ` on `Measure S` concentrated on measures finite on bounded sets, one
sequence converges in distribution to `ρ` for the vague topology if and only if the other does. The
random measures may be defined on different probability spaces. -/
def SubseqEquivInLawVague {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [Bornology S] {Ω : ℕ → Type*}
    {m : ∀ n, MeasurableSpace (Ω n)} {Ω' : ℕ → Type*} {m' : ∀ n, MeasurableSpace (Ω' n)} (ξ : ∀ n, Ω n → Measure S)
    (η : ∀ n, Ω' n → Measure S) (P : ∀ n, Measure (Ω n)) (P' : ∀ n, Measure (Ω' n)) : Prop :=
  ∀ k : ℕ → ℕ, StrictMono k → ∀ ρ : Measure (Measure S), IsProbabilityMeasure ρ → (∀ᵐ μ ∂ρ, μ.IsBoundedlyFinite) →
    (TendstoInLawVague (fun n ↦ ξ (k n)) atTop (fun μ : Measure S ↦ μ) (fun n ↦ P (k n)) ρ ↔
      TendstoInLawVague (fun n ↦ η (k n)) atTop (fun μ : Measure S ↦ μ) (fun n ↦ P' (k n)) ρ)

/-- In [kallenberg2021], Lemma 30.4, this is the relation `∼` for convergence in total variation
(`ud` in the book). The distance in total variation between the laws of `ξ_i` and `η_i` tends to `0`
along the filter `l`. This is what the proofs of Lemmas 30.4 and 30.6 give, and it is stronger than
an equivalence along subsequences. -/
def EquivInLawTotalVariation {S : Type*} [MeasurableSpace S] (ξ : ∀ i, Ω i → Measure S) (η : ∀ i, Ω' i → Measure S) (l : Filter ι)
    (P : ∀ i, Measure (Ω i)) (P' : ∀ i, Measure (Ω' i)) : Prop :=
  Tendsto (fun i ↦ etvDist ((P i).map (ξ i)) ((P' i).map (η i))) l (𝓝 0)

/-- In [kallenberg2021], Lemma 30.6 (ii), this is the local version (`uld` in the book) of
`EquivInLawTotalVariation`. For every bounded measurable set `B`, the distance in total variation
between the laws of the restrictions of `ξ_i` and `η_i` to `B` tends to `0` along the filter `l`. -/
def EquivInLawLocalTotalVariation {S : Type*} [MeasurableSpace S] [Bornology S] (ξ : ∀ i, Ω i → Measure S)
    (η : ∀ i, Ω' i → Measure S) (l : Filter ι) (P : ∀ i, Measure (Ω i)) (P' : ∀ i, Measure (Ω' i)) : Prop :=
  ∀ B, MeasurableSet B → Bornology.IsBounded B →
    EquivInLawTotalVariation (fun i ω ↦ (ξ i ω).restrict B) (fun i ω ↦ (η i ω).restrict B) l P P'

/-- For [kallenberg2021], Lemma 30.6 (i), the masses of a family of random measures are tight on
each bounded measurable set `B` if `sup_i P_i {ξ_i B > r} → 0` as `r → ∞`. This is the first of the
two conditions of Theorem 23.15 for vague tightness. It is the condition used in the proof of Lemma
30.6 (i), and it needs no topology. -/
def HasTightBoundedMasses {S : Type*} [MeasurableSpace S] [Bornology S] (ξ : ∀ i, Ω i → Measure S) (P : ∀ i, Measure (Ω i)) : Prop :=
  ∀ B, MeasurableSet B → Bornology.IsBounded B →
    Tendsto (fun r : ℝ≥0 ↦ ⨆ i, P i {ω | (r : ℝ≥0∞) < ξ i ω B}) atTop (𝓝 0)

end Equivalence

section Transforms

variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]

/-- [kallenberg2021], before Theorem 30.5: kernels `ν_i` from `T` to `S` are dissipative, along the
filter `l`, if `sup_t ν_i (t, B) → 0` for every bounded measurable set `B` of `S`. -/
def Kernel.IsDissipativeAlong {ι : Type*} [Bornology S] (ν : ι → Kernel T S) (l : Filter ι) : Prop :=
  ∀ B, MeasurableSet B → Bornology.IsBounded B → Tendsto (fun i ↦ ⨆ t, ν i t B) l (𝓝 0)

/-- Used for [kallenberg2021], Corollary 30.7: the kernel from `T` to `S ⊕ Unit` that adds to `ν t`
the missing mass `1 - ν t S`, at the extra point. If `ν t S ≤ 1` for all `t`, it is a probability
kernel. -/
noncomputable def Kernel.withCemetery (ν : Kernel T S) : Kernel T (S ⊕ Unit) where
  toFun t := (ν t).map Sum.inl + (1 - ν t Set.univ) • Measure.dirac (Sum.inr ())
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, Measure.map_apply measurable_inl hB]
    exact (ν.measurable_coe (measurable_inl hB)).add
      ((measurable_const.sub (ν.measurable_coe MeasurableSet.univ)).mul_const _)

/-- Used for [kallenberg2021], Theorem 30.5 and Corollary 30.7: the law of the transforms by a
kernel `ν` with `ν t S ≤ 1`. For a point measure finite on bounded sets, each point `t` moves,
independently, into a measurable set `A` with probability `ν t A`, and is deleted with probability
`1 - ν t S`. It is the transform by `ν.withCemetery`, of which only the points in `S` are kept. The
space `T` is a localized Borel space, so that the transform by `ν.withCemetery` exists. On other
input measures the value is `Measure.dirac 0`. -/
noncomputable def subMarkovTransformKernel [StandardBorelSpace T] [Bornology T] [LocalizedSpace T] (ν : Kernel T S) : Kernel (Measure T) (Measure S) :=
  (transformKernel ν.withCemetery).map fun μ : Measure (S ⊕ Unit) ↦ μ.comap Sum.inl

/-- Used for [kallenberg2021], Theorem 30.5 and Corollary 30.7: `ζ` is a `ν`-transform of the point
process `ξ` on `T`, for a kernel `ν` with `ν t S ≤ 1`. Each point `t` of `ξ` moves, independently,
into a measurable set `A` with probability `ν t A`, and disappears with probability `1 - ν t S`. For
a probability kernel this is `IsKernelTransform`, and for the kernel `t ↦ p t δ_t` it is
`IsThinning`, see `isKernelTransform_iff_isSubMarkovTransform` and
`isThinning_iff_isSubMarkovTransform`. As there, `ζ` is almost surely finite on bounded sets. -/
structure IsSubMarkovTransform {Ω : Type*} {m : MeasurableSpace Ω} [Bornology S] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
    (ζ : Ω → Measure S) (ξ : Ω → Measure T) (ν : Kernel T S) (P : Measure Ω) : Prop where
  apply_univ_le_one : ∀ t, ν t Set.univ ≤ 1
  source : IsPointProcess ξ P
  target : IsPointProcess ζ P
  hasCondDistrib : HasCondDistrib ζ ξ (subMarkovTransformKernel ν) P

/-- Used for [kallenberg2021], Corollary 30.7: the kernel `s ↦ p s δ_s` from `S` to `S`, of total
mass `p s`. A thinning is the transform by this kernel. If `p` is not measurable, the value is `0`.
-/
noncomputable def retentionKernel (p : S → I) : Kernel S S := Kernel.withDensity Kernel.id fun s _ ↦ ENNReal.ofReal (p s)

end Transforms

end ProbabilityTheory
