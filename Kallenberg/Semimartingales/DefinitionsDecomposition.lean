/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.TightNormed
public import Kallenberg.Compensator.RandomMeasureDefinitions
public import Kallenberg.Semimartingales.DefinitionsIntegral

/-! # Definitions for martingale and semimartingale decomposition

[kallenberg2021], Chapter 20. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

/-! ### Definitions -/

namespace MeasureTheory

section VariationParts

variable {Ω : Type*}

/-- [kallenberg2021], before Theorem 20.14: the jump part `A^d_t = ∑_{s ≤ t} ΔA_s` of a process `A`
of locally finite variation. With `A^c = finiteVariationContinuousPart A`, one has `A = A^c + A^d`.
It is meant for such a process only, where the sum converges absolutely. -/
noncomputable def finiteVariationJumpPart (A : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑' s : Set.Iic t, pathJump (fun r ↦ A r ω) (s : ℝ≥0)

end VariationParts

section MartingaleIntegral

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Theorem 20.13: the class `L(M)` of integrands of a local martingale
`M`: the predictable processes `V` such that `(V² · [M])^{1/2}` is locally integrable. That is, for
some localizing sequence `τ n`, the supremum of this increasing process on `[0, τ n]` has a finite
expectation. The class does not depend on the version of `[M]`. -/
structure IsPredictableMartingaleIntegrand (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M V : ℝ≥0 → Ω → ℝ) : Prop where
  isPredictableProcess : IsPredictableProcess 𝓕 P V
  exists_localizing : ∃ Q : ℝ≥0 → Ω → ℝ, IsOptionalCovariation 𝓕 P M M Q ∧
    ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧ ∀ n,
      ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : (t : WithTop ℝ≥0) ≤ τ n ω),
        increasingIntegral (fun s ω ↦ ‖V s ω‖ₑ ^ 2) Q t ω ^ (1 / 2 : ℝ) ∂P < ∞

/-- [kallenberg2021], Theorem 20.13: `I` is a version of the integral `V · M`, for a regular local
martingale `M` and `V` in `L(M)`. It is a regular local martingale, `0` at time `0`, with
`[I, N] = V · [M, N]` for every regular local martingale `N`. The last integral is the Stieltjes
integral, for each `ω`. As in Theorem 20.2, it is essential that `V` is predictable. -/
structure IsLocalMartingaleIntegral (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M V I : ℝ≥0 → Ω → ℝ) : Prop where
  integrator : IsLocalMartingale 𝓕 P M
  isCadlag_integrator : ∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω
  integrand : IsPredictableMartingaleIntegrand 𝓕 P M V
  isLocalMartingale : IsLocalMartingale 𝓕 P I
  isCadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ I t ω
  zero : ∀ᵐ ω ∂P, I 0 ω = 0
  isOptionalCovariation : ∀ N C : ℝ≥0 → Ω → ℝ, IsLocalMartingale 𝓕 P N → (∀ᵐ ω ∂P, IsCadlag fun t ↦ N t ω) →
    IsOptionalCovariation 𝓕 P M N C → IsOptionalCovariation 𝓕 P I N (finiteVariationIntegral V C)

/-- [kallenberg2021], Theorem 20.13: a map `Φ` of an integrator and an integrand is a bilinear
extension of the elementary integral on the class `𝓔` to the regular local martingales `M` and the
integrands of `L(M)`, with the continuity property (i): if `|W n| ≤ V` with `V` in `L(M)`, and
`(W n² · [M])_t → 0` in probability, then `(W n · M)*_t → 0` in probability. All equalities are up
to indistinguishability, and nothing is said of the other values of `Φ`. The values of `Φ` are not
assumed adapted, or regular in time. -/
structure IsBilinearMartingaleIntegral (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω)
    (Φ : (ℝ≥0 → Ω → ℝ) → (ℝ≥0 → Ω → ℝ) → ℝ≥0 → Ω → ℝ) : Prop where
  elementary : ∀ (M : ℝ≥0 → Ω → ℝ) (V : StepProcess 𝓕), IsLocalMartingale 𝓕 P M → (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) →
    V.IsElementary → Indistinguishable P (Φ M V.toProcess) (V.integral M)
  linear_integrand : ∀ M U V : ℝ≥0 → Ω → ℝ, IsLocalMartingale 𝓕 P M → (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) →
    IsPredictableMartingaleIntegrand 𝓕 P M U → IsPredictableMartingaleIntegrand 𝓕 P M V → ∀ a b : ℝ,
      Indistinguishable P (Φ M fun t ω ↦ a * U t ω + b * V t ω) fun t ω ↦ a * Φ M U t ω + b * Φ M V t ω
  linear_integrator : ∀ M N V : ℝ≥0 → Ω → ℝ, IsLocalMartingale 𝓕 P M → (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) →
    IsLocalMartingale 𝓕 P N → (∀ᵐ ω ∂P, IsCadlag fun t ↦ N t ω) →
    IsPredictableMartingaleIntegrand 𝓕 P M V → IsPredictableMartingaleIntegrand 𝓕 P N V → ∀ a b : ℝ,
      Indistinguishable P (Φ (fun t ω ↦ a * M t ω + b * N t ω) V) fun t ω ↦ a * Φ M V t ω + b * Φ N V t ω
  continuous : ∀ (M V Q : ℝ≥0 → Ω → ℝ) (W : ℕ → ℝ≥0 → Ω → ℝ), IsLocalMartingale 𝓕 P M →
    (∀ᵐ ω ∂P, IsCadlag fun t ↦ M t ω) → IsPredictableMartingaleIntegrand 𝓕 P M V → IsOptionalCovariation 𝓕 P M M Q →
      (∀ n, IsPredictableProcess 𝓕 P (W n)) → (∀ᵐ ω ∂P, ∀ n, ∀ s : ℝ≥0, 0 < s → |W n s ω| ≤ V s ω) → ∀ t : ℝ≥0,
        TendstoInMeasure P (fun n ↦ increasingIntegral (fun s ω ↦ ‖W n s ω‖ₑ ^ 2) Q t) atTop (fun _ ↦ 0) →
          TendstoInMeasure P (fun n ↦ runningSup (Φ M (W n)) t) atTop (fun _ ↦ 0)

end MartingaleIntegral

section Decompositions

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Theorem 20.14: a semi-martingale `X = M + A` is purely discontinuous if
there are regular local martingales `N n` of locally finite variation with `E (M - N n)*_t² → 0` for
every `t > 0`. This does not depend on the decomposition. It is a property of the martingale part
only: a continuous process of locally finite variation is purely discontinuous in this sense. -/
def IsPurelyDiscontinuousSemimartingale (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ M A : ℝ≥0 → Ω → ℝ, IsSemimartingaleDecomposition 𝓕 P X M A ∧ ∃ N : ℕ → ℝ≥0 → Ω → ℝ,
    (∀ n, IsLocalMartingale 𝓕 P (N n) ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ N n t ω) ∧ HasLocallyFiniteVariation P (N n)) ∧
      ∀ t : ℝ≥0, 0 < t →
        Tendsto (fun n ↦ ∫⁻ ω, runningSup (fun s ω ↦ M s ω - N n s ω) t ω ^ 2 ∂P) atTop (𝓝 0)

/-- [kallenberg2021], Theorem 20.14 (i): `Y` is a version of the continuous martingale part `X^c` of
the semi-martingale `X`: it is a continuous local martingale, `0` at time `0`, and
`X^d = X - X_0 - Y` is a purely discontinuous semi-martingale. It is not the process obtained by
removing the jumps of `X`. -/
structure IsContinuousMartingalePart (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X Y : ℝ≥0 → Ω → ℝ) : Prop where
  isSemimartingale : IsSemimartingale 𝓕 P X
  isContinuousLocalMartingale : IsContinuousLocalMartingale 𝓕 P Y
  zero : ∀ᵐ ω ∂P, Y 0 ω = 0
  isPurelyDiscontinuous : IsPurelyDiscontinuousSemimartingale 𝓕 P fun t ω ↦ X t ω - X 0 ω - Y t ω

/-- [kallenberg2021], Corollary 20.16 (i): `M = M_0 + Mq + Ma` almost surely, at all times together,
where `Mq` and `Ma` are purely discontinuous regular local martingales, `0` at time `0`, `Mq` is
quasi-left-continuous and `Ma` has accessible jumps. -/
structure IsMartingaleJumpDecomposition (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (M Mq Ma : ℝ≥0 → Ω → ℝ) : Prop where
  indistinguishable : Indistinguishable P M fun t ω ↦ M 0 ω + Mq t ω + Ma t ω
  isLocalMartingale_left : IsLocalMartingale 𝓕 P Mq
  isLocalMartingale_right : IsLocalMartingale 𝓕 P Ma
  isCadlag_left : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Mq t ω
  isCadlag_right : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Ma t ω
  zero_left : ∀ᵐ ω ∂P, Mq 0 ω = 0
  zero_right : ∀ᵐ ω ∂P, Ma 0 ω = 0
  isPurelyDiscontinuous_left : IsPurelyDiscontinuousSemimartingale 𝓕 P Mq
  isPurelyDiscontinuous_right : IsPurelyDiscontinuousSemimartingale 𝓕 P Ma
  isQuasiLeftContinuous : IsQuasiLeftContinuous 𝓕 P Mq
  hasAccessibleJumps : HasAccessibleJumps 𝓕 P Ma

end Decompositions

section Exponentials

open Classical in
/-- [kallenberg2021], Lemma 20.19: the function `f (c) = -(c + log (1 - c)) / c²`, with
`f (0) = 1 / 2` by continuity. It is meant for `0 ≤ c < 1`. For `c ≥ 1` the book has `f (c) = ∞`;
the value here has no meaning, and no statement uses it. -/
noncomputable def optionalExponentCoeff (c : ℝ) : ℝ :=
  if c = 0 then 1 / 2 else -(c + Real.log (1 - c)) / c ^ 2

open Classical in
/-- [kallenberg2021], Lemma 20.19: the function `g (c) = (exp c - 1 - c) / c²`, with `g (0) = 1 / 2`
by continuity. -/
noncomputable def predictableExponentCoeff (c : ℝ) : ℝ :=
  if c = 0 then 1 / 2 else (Real.exp c - 1 - c) / c ^ 2

end Exponentials

section Quasimartingales

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], formula (16) of Chapter 20: the supremum, over all finite sequences
`0 = t_0 < t_1 < ⋯ < t_n < ∞`, of `∑_{k ≤ n} E |X_{t_k} - E (X_{t_{k+1}} | 𝓕_{t_k})|`, where
`t_{n+1} = ∞` and `X_∞ = 0`. So the last term is `E |X_{t_n}|`. The finite sequence is the beginning
of an infinite one, whose other terms play no role. It is meant for an integrable adapted process.
-/
noncomputable def quasiVariation (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (t : ℕ → ℝ≥0) (_ : t 0 = 0) (_ : StrictMono t),
    ∑ k ∈ Finset.range n, ∫⁻ ω, ‖X (t k) ω - (P[X (t (k + 1)) | 𝓕 (t k)]) ω‖ₑ ∂P + ∫⁻ ω, ‖X (t n) ω‖ₑ ∂P

/-- [kallenberg2021], before Theorem 20.20: a quasi-martingale is an integrable, adapted process
with almost surely right-continuous paths, for which the supremum (16) is finite. The horizon is
infinite: the process `X_t = t` is not a quasi-martingale. -/
structure IsQuasimartingale (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : Adapted 𝓕 X
  integrable : ∀ t, Integrable (X t) P
  isRightContinuous : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ X t ω
  quasiVariation_lt_top : quasiVariation 𝓕 P X < ∞

/-- [kallenberg2021], before Theorem 20.20: an adapted process `X` is a local quasi-martingale if,
for some localizing sequence `τ n`, the stopped and centered processes `X^{τ n} - X_0` are
quasi-martingales. The centering is that of `IsLocalMartingale`; it changes nothing if `X_0 = 0`. -/
structure IsLocalQuasimartingale (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop where
  adapted : Adapted 𝓕 X
  exists_localizing : ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence 𝓕 τ P ∧
    ∀ n, IsQuasimartingale 𝓕 P fun t ω ↦ stoppedProcess X (τ n) t ω - X 0 ω

end Quasimartingales

end MeasureTheory
