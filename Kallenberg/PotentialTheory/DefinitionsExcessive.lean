/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsContinuousAdditive
public import Kallenberg.PotentialTheory.Definitions
public import Kallenberg.StochasticIntegrators.Definitions
public import Mathlib.MeasureTheory.Measure.Support

/-! # Definitions: compensators before a lifetime, harmonic minorants and additive functionals of killed Brownian motion

[kallenberg2021], 34.29 to 34.32. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions: local martingales and compensators on `[0, ζ)` -/

namespace MeasureTheory

section Before

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], Theorem 34.29 (ii): `M` is a continuous local martingale on `[0, ζ)`: up to a
null set, `M` agrees on `[0, ζ)` with a process `N`, and for some optional times `σ n` announcing
`ζ`, every stopped process `N^{σ n}` is a continuous local martingale. The variable `M_0` need not
be integrable. The process `N` is there because the filtration need not be complete: `M` itself is
not claimed to be adapted. -/
def IsContinuousLocalMartingaleBefore (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ζ : Ω → WithTop ℝ≥0) (M : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ (N : ℝ≥0 → Ω → ℝ) (σ : ℕ → Ω → WithTop ℝ≥0), IsAnnouncedBy 𝓕 P ζ σ ∧
    (∀ n, IsContinuousLocalMartingale 𝓕 P (stoppedProcess N (σ n))) ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → M t ω = N t ω

/-- [kallenberg2021], Lemma 34.30 and Theorem 34.31 (iii): `A` is a compensator of `Y` on `[0, ζ)`:
up to a null set, `Y` and `A` agree on `[0, ζ)` with processes `Z` and `B`, and for some optional
times `σ n` announcing `ζ`, every stopped process `B^{σ n}` is a compensator of `Z^{σ n}`. In
particular, almost surely on `0 < ζ`, `A` starts at `0` and is nondecreasing on `[0, ζ)`; on `ζ = 0`
its values are unrestricted. -/
def IsCompensatorBefore (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ζ : Ω → WithTop ℝ≥0) (Y A : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ (Z B : ℝ≥0 → Ω → ℝ) (σ : ℕ → Ω → WithTop ℝ≥0), IsAnnouncedBy 𝓕 P ζ σ ∧
    (∀ n, IsCompensator 𝓕 P (stoppedProcess Z (σ n)) (stoppedProcess B (σ n))) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < ζ ω → Y t ω = Z t ω ∧ A t ω = B t ω

end Before

/-! ### Definitions: the process `f(X)`, harmonic minorants -/

/-- [kallenberg2021], before Theorem 34.29: the real process `t ↦ f(X_t)` on the space of continuous
paths, for a function `f ≥ 0` on `D`. It is `0` when the path is outside `D`, so that it depends
only on the restriction of `f` to `D`. Meant for `f` finite on `D`: where `f = ∞` it is `0`. For a
path started in `D`, it is `f(X_t)` for all `t < ζ_D`. After `ζ_D` it can again take nonzero values,
when the path comes back to `D`. -/
noncomputable def valueInDomain {E : Type*} [TopologicalSpace E] (D : Set E) (f : E → ℝ≥0∞) (t : ℝ≥0) (ω : ContinuousPath E) : ℝ :=
  (D.indicator f (ω.1 t)).toReal

/-- [kallenberg2021], before Theorem 34.31: `h` is the greatest harmonic minorant of `f ≥ 0` on `D`:
it is harmonic, at most `f`, and it dominates all the harmonic functions `k ≤ f` on `D`, also those
that change sign. Since `f ≥ 0`, `k ≤ f` is the same as `k⁺ ≤ f`, which is what is written. -/
structure IsGreatestHarmonicMinorant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (f : E → ℝ≥0∞) (h : E → ℝ)
    (D : Set E) : Prop where
  harmonicOnNhd : InnerProductSpace.HarmonicOnNhd h D
  le : ∀ x ∈ D, ENNReal.ofReal (h x) ≤ f x
  ge_of_harmonicOnNhd : ∀ k : E → ℝ, InnerProductSpace.HarmonicOnNhd k D → (∀ x ∈ D, ENNReal.ofReal (k x) ≤ f x) → ∀ x ∈ D, k x ≤ h x

end MeasureTheory

/-! ### Definitions: additive functionals of the killed motion, functionals induced by a measure -/

namespace ProbabilityTheory

/-- [kallenberg2021], Theorem 34.29 (i): `A` is a continuous additive functional of the motion with
laws `Q`, killed at the exit from `D`. This is `IsContinuousAdditiveFunctional` with the lifetime
`ζ_D`, for the laws `P_x` with `x ∈ D` only: the first argument is the family `Q` restricted to the
points of `D`. So almost surely `A` is continuous on `[0, ∞)`, finite at every finite time, also at
`ζ_D` if `ζ_D < ∞`, and then constant from `ζ_D` on; its limit at infinity can be infinite if
`ζ_D = ∞`. The additivity is the ordinary one, not the perfect one. -/
abbrev IsKilledAdditiveFunctional {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (Q : Kernel E (ContinuousPath E)) (D : Set E)
    (A : ℝ≥0 → ContinuousPath E → ℝ) : Prop :=
  IsContinuousAdditiveFunctional (Q.comap ((↑) : D → E) measurable_subtype_coe) (Filtration.pathRightCont Continuous) ContinuousPath.shift
    (domainExitTime D) A

section Induced

variable {d : ℕ}

/-- In the setting of [kallenberg2021], Proposition 34.32, the Green potential `G^D ν` is bounded on
`D` for every bounded open set `D`, with a bound that may depend on `D`. A bound on the whole-space
potential of `1_D ν` implies the bound on `G^D ν`. In dimensions `d ≤ 2`, bounded whole-space
potentials for all such restrictions force `ν = 0`. -/
def HasBoundedGreenPotentials (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ D : Set (EuclideanSpace ℝ (Fin d)), IsOpen D → Bornology.IsBounded D → ∃ C : ℝ≥0, ∀ x ∈ D, greenPotential Q D ν x ≤ C

/-- [kallenberg2021], Proposition 34.32 (i): `A` is a continuous additive functional of Brownian
motion, on the whole space and without killing, induced by the measure `ν`: `E_x A_{ζ_D} = G^D ν(x)`
for every bounded open set `D` and every `x ∈ D`. Here `A_{ζ_D}` is the supremum of the process
stopped at `ζ_D`. -/
structure IsInducedAdditiveFunctional (Q : Kernel (EuclideanSpace ℝ (Fin d)) (ContinuousPath (EuclideanSpace ℝ (Fin d))))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (A : ℝ≥0 → ContinuousPath (EuclideanSpace ℝ (Fin d)) → ℝ) : Prop where
  isContinuousPathAdditiveFunctional : IsContinuousPathAdditiveFunctional Q A
  lintegral_eq : ∀ D : Set (EuclideanSpace ℝ (Fin d)), IsOpen D → Bornology.IsBounded D → ∀ x ∈ D,
    ∫⁻ ω, terminalValue (stoppedProcess A (domainExitTime D)) ω ∂Q x = greenPotential Q D ν x

end Induced

end ProbabilityTheory
