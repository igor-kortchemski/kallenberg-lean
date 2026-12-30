/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange

/-! # Definitions for semimartingale integration

[kallenberg2021], Chapter 20.

Time is nonnegative, paths are right-continuous with left limits almost surely, and process
equalities are up to indistinguishability. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace MeasureTheory

section Paths

variable {Ω : Type*}

/-- [kallenberg2021], after Theorem 20.4: the process `X_-` of left limits, with `X_{0-} = X_0`. It
is meant for paths with left limits; where there is no left limit, the value is `X_t`. -/
noncomputable def leftLimProcess {E : Type*} [TopologicalSpace E] (X : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) : E :=
  Function.leftLim (fun s ↦ X s ω) t

/-- [kallenberg2021], before Theorem 20.7: the continuous component `A^c_t = A_t - ∑_{s ≤ t} ΔA_s`
of a process `A` of locally finite variation, with `A^c_0 = A_0`. It is meant for such a process
only, where the sum converges absolutely. It is not the continuous martingale component `X^c` of a
semi-martingale in Theorem 20.14. -/
noncomputable def finiteVariationContinuousPart (A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  A t ω - ∑' s : Set.Iic t, pathJump (fun r ↦ A r ω) (s : ℝ≥0)

/-- [kallenberg2021], formula (6) of Chapter 20: the Doléans exponential
`exp (X_t - [X]^c_t / 2) ∏_{s ≤ t} (1 + ΔX_s) exp (-ΔX_s)`. Here `Q` is a version of `[X]`. The
product converges unconditionally; it is `0` as soon as one factor is `0`. -/
noncomputable def doleansExponential (X Q : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (X t ω - finiteVariationContinuousPart Q t ω / 2) *
    ∏' s : Set.Iic t, (1 + pathJump (fun r ↦ X r ω) (s : ℝ≥0)) * Real.exp (-pathJump (fun r ↦ X r ω) (s : ℝ≥0))

end Paths

section Processes

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- A process is predictable, for the filtration `𝓕` and up to a null set of `P`, if it is
indistinguishable from a process measurable for the predictable σ-field. For instance `X_-` has this
property if `X` is adapted, with almost surely regular paths, and `𝓕` is complete. -/
def IsPredictableProcess (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (V : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ V' : ℝ≥0 → Ω → ℝ, IsStronglyPredictable 𝓕 V' ∧ Indistinguishable P V V'

/-- [kallenberg2021], before Theorem 20.4: a locally bounded, predictable process `V`: for some
localizing sequence `τ n`, almost surely `V` is bounded by a constant on `(0, τ n]`. The value `V_0`
is left free, since integrals do not depend on it and stopping cannot make it bounded. -/
structure IsLocallyBoundedPredictable (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (V : ℝ≥0 → Ω → ℝ) : Prop where
  isPredictableProcess : IsPredictableProcess 𝓕 P V
  exists_localizing : ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧
    ∀ n, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 < t → (t : WithTop ℝ≥0) ≤ τ n ω → |V t ω| ≤ C

/-- [kallenberg2021], before Theorem 20.4: a process `A` has locally integrable variation if its
variation is locally finite and, for some localizing sequence `τ n`, the total variation of
`A^{τ n}` on `[0, ∞)` has a finite expectation. The value `A_0` does not matter. It is meant for
adapted processes with almost surely regular paths. -/
structure HasLocallyIntegrableVariation (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (A : ℝ≥0 → Ω → ℝ) : Prop where
  hasLocallyFiniteVariation : HasLocallyFiniteVariation P A
  exists_localizing : ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧
    ∀ n, ∫⁻ ω, eVariationOn (fun t ↦ stoppedProcess A (τ n) t ω) Set.univ ∂P < ∞

/-- [kallenberg2021], start of Chapter 20 and before Theorem 20.4: `A` is a compensator of the
process `X`, where `A` need not be nondecreasing: `A` is predictable, `0` at time `0`, of locally
integrable variation, and `X - A` is a local martingale. For an increasing process `A` it is the
notion `IsCompensator` of Chapter 10. -/
structure IsSignedCompensator (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X A : ℝ≥0 → Ω → ℝ) : Prop where
  isCadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω
  isPredictableProcess : IsPredictableProcess 𝓕 P A
  isCadlag_compensator : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω
  zero : ∀ᵐ ω ∂P, A 0 ω = 0
  hasLocallyIntegrableVariation : HasLocallyIntegrableVariation 𝓕 P A
  isLocalMartingale : IsLocalMartingale 𝓕 P fun t ω ↦ X t ω - A t ω

/-- [kallenberg2021], start of Chapter 20: the class `𝓜²` of uniformly square-integrable
martingales, with almost surely regular paths. The initial value is not assumed to be `0`, contrary
to the class of Chapter 18. -/
structure IsL2BoundedMartingale (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) : Prop where
  martingale : Martingale M 𝓕 P
  isCadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω
  bounded : ⨆ t, eLpNorm (M t) 2 P < ∞

/-- [kallenberg2021], start of Chapter 20: the class `𝓜²_loc` of local `L²`-martingales: `M` is
adapted and, for some localizing sequence `τ n`, every `M^{τ n}` is in `𝓜²`. There is no centering,
so `M_0` is in `L²`. The class `𝓜²_{0,loc}` is given by the further condition `M_0 = 0`. -/
structure IsLocalL2Martingale (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) : Prop where
  stronglyAdapted : StronglyAdapted 𝓕 M
  exists_localizing : ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧
    ∀ n, IsL2BoundedMartingale 𝓕 P (stoppedProcess M (τ n))

/-- [kallenberg2021], start of Chapter 20: `V` is a version of the predictable covariation `⟨M, N⟩`,
the compensator of `M N`. It is meant for local `L²`-martingales, where it exists. For two regular
local martingales it is also the compensator of `[M, N]`, when there is one; Theorem 20.9 uses it in
this sense. -/
def IsPredictableCovariation (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M N V : ℝ≥0 → Ω → ℝ) : Prop :=
  IsSignedCompensator 𝓕 P (fun t ω ↦ M t ω * N t ω) V

/-- [kallenberg2021], before Theorem 20.2: the class `L²(M)` of integrands of a local
`L²`-martingale `M`: the predictable processes `V` such that, almost surely, `(V² · ⟨M⟩)_t < ∞` for
all `t`. The class does not depend on the version of `⟨M⟩`. -/
structure IsPredictableL2Integrand (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M V : ℝ≥0 → Ω → ℝ) : Prop where
  isPredictableProcess : IsPredictableProcess 𝓕 P V
  exists_lt_top : ∃ Q : ℝ≥0 → Ω → ℝ, IsPredictableCovariation 𝓕 P M M Q ∧
    ∀ᵐ ω ∂P, ∀ t, increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω < ∞

/-- [kallenberg2021], Theorem 20.2: `I` is a version of the integral `V · M`, for a local
`L²`-martingale `M` and `V` in `L²(M)`. It is a local `L²`-martingale, `0` at time `0`, with
`⟨I, N⟩ = V · ⟨M, N⟩` for every local `L²`-martingale `N`. The last integral is the Stieltjes
integral, for each `ω`. That `V` is predictable is essential, see
`isPredictableCovariation_zero_and_not_isPredictableProcess_of_isPoissonCounting`. -/
structure IsL2MartingaleIntegral (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M V I : ℝ≥0 → Ω → ℝ) : Prop where
  integrator : IsLocalL2Martingale 𝓕 P M
  integrand : IsPredictableL2Integrand 𝓕 P M V
  isLocalL2Martingale : IsLocalL2Martingale 𝓕 P I
  zero : ∀ᵐ ω ∂P, I 0 ω = 0
  isPredictableCovariation : ∀ N C : ℝ≥0 → Ω → ℝ, IsLocalL2Martingale 𝓕 P N → IsPredictableCovariation 𝓕 P M N C →
    IsPredictableCovariation 𝓕 P I N (finiteVariationIntegral V C)

/-- [kallenberg2021], Theorem 20.2: a map `Φ` of an integrator and an integrand is a continuous
bilinear extension of the elementary integral on the class `𝓔` to the local `L²`-martingales `M` and
the integrands of `L²(M)`. All equalities are up to indistinguishability, and nothing is said of the
other values of `Φ`. The values of `Φ` are not assumed adapted, or regular in time. -/
structure IsContinuousBilinearIntegral (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω)
    (Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) : Prop where
  elementary : ∀ (M : ℝ≥0 → Ω → ℝ) (V : StepProcess 𝓕), IsLocalL2Martingale 𝓕 P M → V.IsElementary →
    Indistinguishable P (Φ M V.toProcess) (V.integral M)
  linear_integrand : ∀ M U V : ℝ≥0 → Ω → ℝ, IsLocalL2Martingale 𝓕 P M → IsPredictableL2Integrand 𝓕 P M U →
    IsPredictableL2Integrand 𝓕 P M V → ∀ a b : ℝ,
      Indistinguishable P (Φ M fun t ω ↦ a * U t ω + b * V t ω) fun t ω ↦ a * Φ M U t ω + b * Φ M V t ω
  linear_integrator : ∀ M N V : ℝ≥0 → Ω → ℝ, IsLocalL2Martingale 𝓕 P M → IsLocalL2Martingale 𝓕 P N →
    IsPredictableL2Integrand 𝓕 P M V → IsPredictableL2Integrand 𝓕 P N V → ∀ a b : ℝ,
      Indistinguishable P (Φ (fun t ω ↦ a * M t ω + b * N t ω) V) fun t ω ↦ a * Φ M V t ω + b * Φ N V t ω
  continuous : ∀ M V Q : ℕ → ℝ≥0 → Ω → ℝ, (∀ n, IsLocalL2Martingale 𝓕 P (M n)) →
    (∀ n, IsPredictableL2Integrand 𝓕 P (M n) (V n)) → (∀ n, IsPredictableCovariation 𝓕 P (M n) (M n) (Q n)) →
      ∀ t : ℝ≥0, 0 < t →
        TendstoInMeasure P (fun n ↦ increasingIntegral (fun s ω ↦ ‖V n s ω‖ₑ ^ 2) (Q n) t) atTop (fun _ ↦ 0) →
          TendstoInMeasure P (fun n ↦ runningSup (Φ (M n) (V n)) t) atTop (fun _ ↦ 0)

end Processes

section Semimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Theorem 20.4: `X = M + A` is a decomposition of a semi-martingale `X`:
`M` is a local martingale, and `A` is adapted, of locally finite variation and `0` at time `0`. The
paths of `M` and `A`, hence those of `X`, are almost surely right-continuous with left limits. The
decomposition is not unique. -/
structure IsSemimartingaleDecomposition (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X M A : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : Adapted 𝓕 X
  isLocalMartingale : IsLocalMartingale 𝓕 P M
  isCadlag_martingale : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω
  adapted_variation : Adapted 𝓕 A
  isCadlag_variation : ∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω
  zero_variation : ∀ᵐ ω ∂P, A 0 ω = 0
  hasLocallyFiniteVariation : HasLocallyFiniteVariation P A
  indistinguishable : Indistinguishable P X fun t ω ↦ M t ω + A t ω

/-- [kallenberg2021], before Theorem 20.4: a semi-martingale is a process with a decomposition
`M + A`. -/
def IsSemimartingale (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ M A : ℝ≥0 → Ω → ℝ, IsSemimartingaleDecomposition 𝓕 P X M A

/-- [kallenberg2021], before Theorem 20.4: `X = M + A` is the canonical decomposition of a special
semi-martingale: `A` is moreover predictable, of locally integrable variation. This decomposition is
almost surely unique. -/
structure IsSpecialSemimartingaleDecomposition (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X M A : ℝ≥0 → Ω → ℝ) : Prop
    extends IsSemimartingaleDecomposition 𝓕 P X M A where
  isPredictableProcess : IsPredictableProcess 𝓕 P A
  hasLocallyIntegrableVariation : HasLocallyIntegrableVariation 𝓕 P A

/-- [kallenberg2021], before Theorem 20.4: a special semi-martingale is a process with a canonical
decomposition. -/
def IsSpecialSemimartingale (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ M A : ℝ≥0 → Ω → ℝ, IsSpecialSemimartingaleDecomposition 𝓕 P X M A

/-- [kallenberg2021], before Theorem 20.7: a semi-martingale in `ℝ^d` is a process whose components
are semi-martingales. Equivalently, it is a sum `M + A` of processes in `ℝ^d`, see
`isVectorSemimartingale_iff_exists_decomposition`. -/
def IsVectorSemimartingale {d : ℕ} (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → Fin d → ℝ) : Prop :=
  ∀ i, IsSemimartingale 𝓕 P fun t ω ↦ X t ω i

/-- [kallenberg2021], Theorem 20.4: `Y` is a version of the integral `V · X`, for a semi-martingale
`X` and a locally bounded, predictable process `V`: for some decomposition `X = M + A` where
`M - M_0` is a local `L²`-martingale, `Y = V · (M - M_0) + V · A`, with the integral of Theorem 20.2
and the Stieltjes integral. Such decompositions exist, and the integral does not depend on the
choice, see `isPredictableIntegral_iff`. -/
def IsPredictableIntegral (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X V Y : ℝ≥0 → Ω → ℝ) : Prop :=
  IsLocallyBoundedPredictable 𝓕 P V ∧ ∃ M A I : ℝ≥0 → Ω → ℝ, IsSemimartingaleDecomposition 𝓕 P X M A ∧
    IsL2MartingaleIntegral 𝓕 P (fun t ω ↦ M t ω - M 0 ω) V I ∧
      Indistinguishable P Y fun t ω ↦ I t ω + finiteVariationIntegral V A t ω

/-- [kallenberg2021], Theorem 20.4: a map `Φ` of an integrator and an integrand is a bilinear
extension, to the semi-martingales and the locally bounded, predictable processes, of the integral
of Theorem 20.2 and of the Stieltjes integral. All equalities are up to indistinguishability. -/
structure IsBilinearIntegralExtension (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω)
    (Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) : Prop where
  martingale : ∀ M V I : ℝ≥0 → Ω → ℝ, IsLocallyBoundedPredictable 𝓕 P V → IsL2MartingaleIntegral 𝓕 P M V I →
    Indistinguishable P (Φ M V) I
  variation : ∀ A V : ℝ≥0 → Ω → ℝ, Adapted 𝓕 A → (∀ᵐ ω ∂P, IsCadlag fun t ↦ A t ω) → HasLocallyFiniteVariation P A →
    IsLocallyBoundedPredictable 𝓕 P V → Indistinguishable P (Φ A V) (finiteVariationIntegral V A)
  linear_integrand : ∀ X U V : ℝ≥0 → Ω → ℝ, IsSemimartingale 𝓕 P X → IsLocallyBoundedPredictable 𝓕 P U →
    IsLocallyBoundedPredictable 𝓕 P V → ∀ a b : ℝ,
      Indistinguishable P (Φ X fun t ω ↦ a * U t ω + b * V t ω) fun t ω ↦ a * Φ X U t ω + b * Φ X V t ω
  linear_integrator : ∀ X Y V : ℝ≥0 → Ω → ℝ, IsSemimartingale 𝓕 P X → IsSemimartingale 𝓕 P Y →
    IsLocallyBoundedPredictable 𝓕 P V → ∀ a b : ℝ,
      Indistinguishable P (Φ (fun t ω ↦ a * X t ω + b * Y t ω) V) fun t ω ↦ a * Φ X V t ω + b * Φ Y V t ω

/-- [kallenberg2021], formula (1) of Chapter 20: `C` is a version of the covariation
`[X, Y] = X Y - X_0 Y_0 - X_- · Y - Y_- · X` of two semi-martingales. The quadratic variation `[X]`
is the case `Y = X`. The process may have jumps, and it is not predictable in general. -/
def IsOptionalCovariation (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X Y C : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ I J : ℝ≥0 → Ω → ℝ, IsPredictableIntegral 𝓕 P Y (leftLimProcess X) I ∧
    IsPredictableIntegral 𝓕 P X (leftLimProcess Y) J ∧
      Indistinguishable P C fun t ω ↦ X t ω * Y t ω - X 0 ω * Y 0 ω - I t ω - J t ω

/-- [kallenberg2021], Theorem 20.8: `Z` is a solution of the equation `Z = 1 + Z_- · X`. In
particular `Z_-` is locally bounded and predictable, and `Z` is a semi-martingale. -/
def IsDoleansSolution (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X Z : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ I : ℝ≥0 → Ω → ℝ, IsPredictableIntegral 𝓕 P X (leftLimProcess Z) I ∧ Indistinguishable P Z fun t ω ↦ 1 + I t ω

end Semimartingales

section ChangeOfMeasure

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], Theorem 20.9: `Z ≥ 0` is a density process of `Q` with respect to `P`:
`Q = Z_t · P` on `𝓕 t` for every `t`. It is a local density in the sense of Chapter 19, with regular
paths almost surely for `P`; so `Z_t ≥ 0` for all `t` at once, almost surely for `P`. It may vanish.
-/
structure IsDensityProcess (𝓕 : Filtration ℝ≥0 m) (P Q : Measure Ω) (Z : ℝ≥0 → Ω → ℝ) : Prop extends IsLocalDensity 𝓕 P Q Z where
  isCadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Z t ω

/-- A filtration is complete on finite horizons if `𝓕 0` contains every subset of a countable union
of null events `N n` with `N n` in `𝓕 n`. This is weaker than `Filtration.IsCompleteFor`: a null
event which depends on the whole future need not be in `𝓕 0`. -/
def Filtration.IsCompleteOnFiniteHorizons (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) : Prop :=
  ∀ N : ℕ → Set Ω, (∀ n : ℕ, MeasurableSet[𝓕 (n : ℝ≥0)] (N n) ∧ P (N n) = 0) → ∀ A ⊆ ⋃ n, N n, MeasurableSet[𝓕 0] A

end ChangeOfMeasure

end MeasureTheory
