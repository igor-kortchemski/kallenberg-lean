/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional

/-! # Continuous additive functionals and Revuz measures

[kallenberg2021], 29.19, 29.20, 29.24. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

namespace ProbabilityTheory

section Definitions

variable {E Ω : Type*} [MeasurableSpace E] {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Lemma 29.19, formula (11): `A` is a continuous additive functional of
the family `P`, with lifetime `ζ`. It is adapted; almost surely it is `0` at time `0`,
nondecreasing, continuous, and constant from the time `ζ` on; and for every `s`, almost surely
`A_{s+t} = A_s + A_t ∘ θ_s` for all `t` together, if `s < ζ`. The exceptional null set may depend on
`s` and on the law `P_x`, not on `t`.

The conditions on the paths hold almost surely under each `P_x`, and the null set of the additivity
is independent of `t`, as the book says after (11). If all the paths were continuous this would
follow from the additivity for each `t`; if they are only continuous almost surely under each `P_x`,
it does not, so it is part of the definition. The restriction to `s < ζ` is for a lifetime given
from outside; for the lifetime of a Feller process it can be omitted, see
`isFellerAdditiveFunctional_iff_forall_add`. -/
structure IsContinuousAdditiveFunctional (P : Kernel E Ω) (𝓕 : Filtration ℝ≥0 m) (θ : ℝ≥0 → Ω → Ω) (ζ : Ω → WithTop ℝ≥0)
    (A : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : Adapted 𝓕 A
  ae_zero : ∀ x, ∀ᵐ ω ∂P x, A 0 ω = 0
  ae_monotone : ∀ x, ∀ᵐ ω ∂P x, Monotone fun t ↦ A t ω
  ae_continuous : ∀ x, ∀ᵐ ω ∂P x, Continuous fun t ↦ A t ω
  ae_eq_of_lifetime_le : ∀ x, ∀ᵐ ω ∂P x, ∀ s t : ℝ≥0, ζ ω ≤ s → s ≤ t → A t ω = A s ω
  ae_add : ∀ x (s : ℝ≥0), ∀ᵐ ω ∂P x, ∀ t : ℝ≥0, (s : WithTop ℝ≥0) < ζ ω → A (s + t) ω = A s ω + A t (θ s ω)

/-- [kallenberg2021], before Lemma 29.19: a continuous additive functional is perfect if, for every
law `P_x`, the additivity holds outside one null set for all `s` and `t` together. -/
structure IsPerfectAdditiveFunctional (P : Kernel E Ω) (𝓕 : Filtration ℝ≥0 m) (θ : ℝ≥0 → Ω → Ω) (ζ : Ω → WithTop ℝ≥0)
    (A : ℝ≥0 → Ω → ℝ) : Prop extends IsContinuousAdditiveFunctional P 𝓕 θ ζ A where
  ae_forall_add : ∀ x, ∀ᵐ ω ∂P x, ∀ s t : ℝ≥0, (s : WithTop ℝ≥0) < ζ ω → A (s + t) ω = A s ω + A t (θ s ω)

/-- [kallenberg2021], before Lemma 29.19: the `α`-potential `U_A^α (x) = E_x ∫_0^∞ e^{-α t} dA_t`,
in `[0, ∞]`, for `α ≥ 0`. -/
noncomputable def additivePotential (P : Kernel E Ω) (A : ℝ≥0 → Ω → ℝ) (α : ℝ≥0) (x : E) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ t, ENNReal.ofReal (Real.exp (-(α * t))) ∂pathMeasure (fun t ↦ A t ω) ∂P x

/-- [kallenberg2021], before Lemma 29.20: the Revuz measure `ν_A` of `A` for the reference measure
`μ` on the state space, given by `ν_A g = ∫ μ(dx) E_x ∫_0^1 g(X_t) dA_t`. The book takes Brownian
motion and Lebesgue measure `μ`. The integrals over `Ω` are taken for each `x` before that over `x`:
the properties of `A` hold almost surely under each `P_x`, and need not hold almost surely under the
mixture. -/
noncomputable def revuzMeasure (μ : Measure E) (P : Kernel E Ω) (X : ℝ≥0 → Ω → E) (A : ℝ≥0 → Ω → ℝ) : Measure E :=
  μ.bind fun x ↦ (P x).bind fun ω ↦ ((pathMeasure fun t ↦ A t ω).restrict (Set.Iic 1)).map fun t ↦ X t ω

/-- [kallenberg2021], before Theorem 29.24: `A` is supported by the set `B` of states: almost
surely, the points of increase of `A` are in the closure of `{t ≥ 0 ; X_t ∈ B}`. The set of the
points of increase is the closed support of `dA`. -/
def IsSupportedByVisits (P : Kernel E Ω) (X : ℝ≥0 → Ω → E) (A : ℝ≥0 → Ω → ℝ) (B : Set E) : Prop :=
  ∀ x, ∀ᵐ ω ∂P x, (pathMeasure fun t ↦ A t ω).support ⊆ closure {t | X t ω ∈ B}

/-- [kallenberg2021], before Theorem 29.24: `L` is a local time at the state `a`, in the sense of
additive functionals: a perfect continuous additive functional, supported by `{a}`, and not almost
surely `0`. No normalization is chosen. -/
structure IsAdditiveLocalTime (P : Kernel E Ω) (𝓕 : Filtration ℝ≥0 m) (θ : ℝ≥0 → Ω → Ω) (ζ : Ω → WithTop ℝ≥0) (X : ℝ≥0 → Ω → E) (a : E)
    (L : ℝ≥0 → Ω → ℝ) : Prop where
  isPerfectAdditiveFunctional : IsPerfectAdditiveFunctional P 𝓕 θ ζ L
  isSupportedByVisits : IsSupportedByVisits P X L {a}
  not_ae_zero : ¬ ∀ x, ∀ᵐ ω ∂P x, ∀ t, L t ω = 0

end Definitions

/-- [kallenberg2021], before Lemma 29.19: `A` is a continuous additive functional of the canonical
Feller process with laws `Q`. The lifetime is `terminalTime`, and the filtration is right-continuous
and not completed. -/
abbrev IsFellerAdditiveFunctional {S : Type*} [TopologicalSpace S] [T2Space (OnePoint S)] [MeasurableSpace (OnePoint S)]
    (Q : Kernel (OnePoint S) (FellerPath S)) (A : ℝ≥0 → FellerPath S → ℝ) : Prop :=
  IsContinuousAdditiveFunctional Q (fellerFiltration S) FellerPath.shift (fun ω ↦ terminalTime ω.1) A

/-- `A` is a continuous additive functional of a family `Q` of laws on the space of continuous
paths, without killing. The filtration is right-continuous and not completed. It is used for
Brownian motion. -/
abbrev IsContinuousPathAdditiveFunctional {E : Type*} [TopologicalSpace E] [MeasurableSpace E] (Q : Kernel E (ContinuousPath E))
    (A : ℝ≥0 → ContinuousPath E → ℝ) : Prop :=
  IsContinuousAdditiveFunctional Q (Filtration.pathRightCont Continuous) ContinuousPath.shift (fun _ ↦ ⊤) A

end ProbabilityTheory
