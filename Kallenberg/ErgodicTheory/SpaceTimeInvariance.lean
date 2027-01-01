/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.Internal.ErgodicTheory.SpaceTimeMartingales
public import Kallenberg.Internal.ErgodicTheory.StrongErgodicityMarkov
public import Kallenberg.Internal.ErgodicTheory.StrongErgodicityPathSpace
public import Kallenberg.Internal.ErgodicTheory.SpaceTimeCounterexample
public import Kallenberg.Internal.ErgodicTheory.HarrisRecurrenceErgodicity

/-! # Space-time invariance and strong ergodicity

[kallenberg2021], 26.9, 26.10, 26.12. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace Kallenberg

/-! ### Space-time invariance, 26.9 -/

section SpaceTime

variable {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], Lemma 26.9: for a continuous-time Markov process and a bounded, measurable
function `f` on `S × ℝ₊`, these are equivalent: (i) `f` is space-time invariant; (ii) for every
initial distribution `μ` and every `s ≥ 0`, the process `f(X_t, s + t)` is a martingale under `P_μ`.
The state space is any measurable space, and the sample space and the filtration are any ones for
which the Markov property holds, with the transition kernels `κ` and the initial law `δ_x` under
`P_x`. The book also assumes that `κ` is a transition semigroup; it is not needed. The points of the
state space need not be separated by measurable sets, so only the law of `X_0` is given. -/
theorem isSpaceTimeInvariant_iff_forall_martingale {Ω : Type*} {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m}
    {P : Kernel S Ω} [IsMarkovKernel P] {κ : ℝ≥0 → Kernel S S}
    (h0 : ∀ x, (P x).map (X 0) = Measure.dirac x) (hP : ∀ x, HasTransitionKernels X 𝓕 (fun s t ↦ κ (t - s)) (P x))
    {f : S × ℝ≥0 → ℝ} (hf : Measurable f) (hb : ∃ C : ℝ, ∀ p, |f p| ≤ C) :
    IsSpaceTimeInvariant κ f ↔
      ∀ (μ : Measure S) [IsProbabilityMeasure μ] (s : ℝ≥0), Martingale (fun t ω ↦ f (X t ω, s + t)) 𝓕 (μ.bind P) := by
  exact Kallenberg.Internal.ErgodicTheory.isSpaceTimeInvariant_iff_forall_martingale h0 hP hf hb

/-- [kallenberg2021], Lemma 26.9, in discrete time: the same equivalence for the Markov chain with
one-step kernel `κ`. The book states the lemma in continuous time only. -/
theorem isSpaceTimeInvariant_iff_forall_martingale_nat {κ : Kernel S S} [IsMarkovKernel κ] {f : S × ℕ → ℝ} (hf : Measurable f)
    (hb : ∃ C, ∀ p, |f p| ≤ C) :
    IsSpaceTimeInvariant (fun n ↦ κ ^ n) f ↔
      ∀ (μ : Measure S) [IsProbabilityMeasure μ] (s : ℕ),
        Martingale (fun n (x : ℕ → S) ↦ f (x n, s + n)) Filtration.piLE (μ.bind κ.pathKernel) := by
  exact Kallenberg.Internal.ErgodicTheory.isSpaceTimeInvariant_iff_forall_martingale_nat hf hb

/-! ### Strong ergodicity and mixing, 26.10 -/

/-- [kallenberg2021], Theorem 26.10 (Orey), in discrete time: for the Markov chain with one-step
kernel `κ`, on any measurable space, these are equivalent: (i) the tail σ-field is trivial under
`P_μ`, for every initial distribution `μ`; (ii) all the laws `P_μ` are mixing; (iii) the only
bounded, space-time invariant functions are the constants; (iv) the distance in total variation
between the laws of `θ_n X` under `P_μ` and `P_ν` tends to `0`, for all `μ` and `ν`. -/
theorem isStronglyErgodic_nat_tfae (κ : Kernel S S) [IsMarkovKernel κ] :
    List.TFAE [
      ∀ (μ : Measure S) [IsProbabilityMeasure μ] (A : Set (ℕ → S)),
        MeasurableSet[MeasurableSpace.shiftTail (shiftPath : ℕ → (ℕ → S) → ℕ → S)] A →
          (μ.bind κ.pathKernel) A = 0 ∨ (μ.bind κ.pathKernel) A = 1,
      ∀ (μ : Measure S) [IsProbabilityMeasure μ], IsShiftMixing shiftPath (μ.bind κ.pathKernel),
      ∀ f : S × ℕ → ℝ, IsSpaceTimeInvariant (fun n ↦ κ ^ n) f → ∃ c, ∀ p, f p = c,
      IsStronglyErgodic shiftPath κ.pathKernel] := by
  exact Kallenberg.Internal.ErgodicTheory.isStronglyErgodic_nat_tfae κ

/-- [kallenberg2021], Theorem 26.10 (Orey), in continuous time: for transition kernels `κ` on `S`,
with laws `P_x` on the space of all paths `ℝ₊ → S`, these are equivalent: (i) the tail σ-field is
trivial under `P_μ`, for every initial distribution `μ`; (ii) all the laws `P_μ` are mixing; (iii)
the only bounded, space-time invariant functions are the constants; (iv) the distance in total
variation between the laws of `θ_t X` under `P_μ` and `P_ν` tends to `0`, for all `μ` and `ν`. The
book also assumes that `κ` is a transition semigroup; it is not needed. The hypothesis `hmeas`, that
the kernels are measurable in the pair of the time and the state, cannot be omitted, see
`exists_forall_isSpaceTimeInvariant_const_and_not_isStronglyErgodic`. -/
theorem isStronglyErgodic_tfae {κ : ℝ≥0 → Kernel S S}
    (hmeas : ∀ B, MeasurableSet B → Measurable fun p : ℝ≥0 × S ↦ κ p.1 p.2 B) {P : Kernel S (ℝ≥0 → S)}
    (hP : ∀ x, IsPathLaw (fun s t ↦ κ (t - s)) (Measure.dirac x) (P x)) :
    List.TFAE [
      ∀ (μ : Measure S) [IsProbabilityMeasure μ] (A : Set (ℝ≥0 → S)),
        MeasurableSet[MeasurableSpace.shiftTail (shiftPath : ℝ≥0 → (ℝ≥0 → S) → ℝ≥0 → S)] A → (μ.bind P) A = 0 ∨ (μ.bind P) A = 1,
      ∀ (μ : Measure S) [IsProbabilityMeasure μ], IsShiftMixing shiftPath (μ.bind P),
      ∀ f : S × ℝ≥0 → ℝ, IsSpaceTimeInvariant κ f → ∃ c, ∀ p, f p = c,
      IsStronglyErgodic shiftPath P] := by
  exact Kallenberg.Internal.ErgodicTheory.isStronglyErgodic_tfae hmeas hP

/-- [kallenberg2021], Theorem 26.10 (Orey), in continuous time, on other path spaces: the same
equivalence for any Markov family whose shifts are surjective, whose filtration generates the
σ-field, and whose transition kernels are measurable in the pair of the time and the state, for
example on the space of right-continuous paths with left limits. The transition kernels are
`P_x(X_t ∈ ·)`. -/
theorem isStronglyErgodic_of_isMarkovFamily_tfae {Ω : Type*} {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m}
    {θ : ℝ≥0 → Ω → Ω} {P : Kernel S Ω} (hP : IsMarkovFamily X 𝓕 θ P) (h𝓕 : ⨆ t, 𝓕 t = m) (hθ : ∀ t, Function.Surjective (θ t))
    (hmeas : ∀ B, MeasurableSet B → Measurable fun p : ℝ≥0 × S ↦ P p.2 {ω | X p.1 ω ∈ B}) :
    List.TFAE [
      ∀ (μ : Measure S) [IsProbabilityMeasure μ] (A : Set Ω),
        MeasurableSet[MeasurableSpace.shiftTail θ] A → (μ.bind P) A = 0 ∨ (μ.bind P) A = 1,
      ∀ (μ : Measure S) [IsProbabilityMeasure μ], IsShiftMixing θ (μ.bind P),
      ∀ f : S × ℝ≥0 → ℝ, IsSpaceTimeInvariant (fun t ↦ P.map (X t)) f → ∃ c, ∀ p, f p = c,
      IsStronglyErgodic θ P] := by
  exact Kallenberg.Internal.ErgodicTheory.isStronglyErgodic_of_isMarkovFamily_tfae hP h𝓕 hθ hmeas

/-- [kallenberg2021], Theorem 26.10 in continuous time, the reading without measurability in the
time does not hold: there is a transition semigroup on `ℚ`, with laws on the space of all paths, for
which (iii) holds, and (i), (ii) and (iv) fail. The process is `X_t = X_0 + φ(t)`, where `φ : ℝ → ℚ`
is additive and not `0`; the kernels are not measurable in the time. -/
theorem exists_forall_isSpaceTimeInvariant_const_and_not_isStronglyErgodic :
    ∃ (κ : ℝ≥0 → Kernel ℚ ℚ) (P : Kernel ℚ (ℝ≥0 → ℚ)), Kernel.IsTransitionSemigroup κ ∧
      (∀ x, IsPathLaw (fun s t ↦ κ (t - s)) (Measure.dirac x) (P x)) ∧
      (∀ f : ℚ × ℝ≥0 → ℝ, IsSpaceTimeInvariant κ f → ∃ c, ∀ p, f p = c) ∧
      (∃ μ : Measure ℚ, IsProbabilityMeasure μ ∧ ∃ A : Set (ℝ≥0 → ℚ),
        MeasurableSet[MeasurableSpace.shiftTail (shiftPath : ℝ≥0 → (ℝ≥0 → ℚ) → ℝ≥0 → ℚ)] A ∧ (μ.bind P) A ≠ 0 ∧ (μ.bind P) A ≠ 1) ∧
      (∃ μ : Measure ℚ, IsProbabilityMeasure μ ∧ ¬ IsShiftMixing shiftPath (μ.bind P)) ∧ ¬ IsStronglyErgodic shiftPath P := by
  exact Kallenberg.Internal.ErgodicTheory.exists_forall_isSpaceTimeInvariant_const_and_not_isStronglyErgodic

end SpaceTime

/-! ### Harris recurrence and strong ergodicity, 26.12 -/

section Harris

variable {S : Type*} [TopologicalSpace S] [LocallyCompactSpace S] [SecondCountableTopology S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
  {κ : ℝ≥0 → Kernel S S} {P : Kernel S (CadlagPath S)} {ρ : Measure S}

/-- [kallenberg2021], Theorem 26.12 (Orey): a Harris recurrent Feller process is strongly ergodic:
it has all four properties of Theorem 26.10. The first one listed is (iv), then come (i), (ii) and
(iii). -/
theorem isStronglyErgodic_of_isHarrisRecurrent (h : IsHarrisRecurrent κ P ρ) :
    IsStronglyErgodic CadlagPath.shift P ∧
      (∀ (μ : Measure S) [IsProbabilityMeasure μ] (A : Set (CadlagPath S)),
        MeasurableSet[MeasurableSpace.shiftTail (CadlagPath.shift : ℝ≥0 → CadlagPath S → CadlagPath S)] A →
          (μ.bind P) A = 0 ∨ (μ.bind P) A = 1) ∧
      (∀ (μ : Measure S) [IsProbabilityMeasure μ], IsShiftMixing CadlagPath.shift (μ.bind P)) ∧
      ∀ f : S × ℝ≥0 → ℝ, IsSpaceTimeInvariant κ f → ∃ c, ∀ p, f p = c := by
  exact Kallenberg.Internal.ErgodicTheory.isStronglyErgodic_of_isHarrisRecurrent h

end Harris

end Kallenberg

