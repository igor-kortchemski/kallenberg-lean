/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Internal.BrownianCalculus.ComplexExponentialMartingale
public import Kallenberg.Internal.BrownianCalculus.IsonormalTerminalValues
public import Kallenberg.Internal.BrownianCalculus.LevyBrownianCriterion
public import Kallenberg.Internal.BrownianCalculus.InfiniteClockTimeChange
public import Kallenberg.Internal.BrownianCalculus.BrownianTimeChange

/-! # Brownian criteria and time changes

[kallenberg2021], 19.1 to 19.4. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u

namespace ProbabilityTheory

section Conditional

variable {Ω S T : Type*}

/-! In the next three notions the σ-field `𝓖` is meant to be contained in the ambient one; otherwise
the conditional expectations are `0`. -/

end Conditional

end ProbabilityTheory

namespace Kallenberg

/-! ### 19.1 to 19.3: exponential martingales, isonormal martingales, Lévy's criterion -/

section Levy

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  [𝓕.IsRightContinuous]

/-- [kallenberg2021], Lemma 19.1: for a real continuous local martingale `M` with `M 0 = 0` and
`Q = [M]`, the process `Z = exp (i M + [M] / 2)` is a complex continuous local martingale, and
`Z = 1 + i (Z · M)` almost surely, at all times together. The integral is the complex one of Chapter
18, for the integrator `M`. -/
theorem isContinuousLocalMartingale_complexExponential (h𝓕 : 𝓕.IsCompleteFor P) {M Q : ℝ≥0 → Ω → ℝ}
    (hM : IsContinuousLocalMartingale 𝓕 P M) (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hQ : IsCovariation 𝓕 P M M Q) :
    IsContinuousLocalMartingale 𝓕 P (complexExponential M Q) ∧
      ∃ J : ℝ≥0 → Ω → ℂ, IsComplexIntegral 𝓕 P (fun t ω ↦ (M t ω : ℂ)) (complexExponential M Q) J ∧
        Indistinguishable P (complexExponential M Q) fun t ω ↦ 1 + Complex.I * J t ω := by
  exact Kallenberg.Internal.BrownianCalculus.isContinuousLocalMartingale_complexExponential h𝓕 hM hM0 hQ

/-- [kallenberg2021], Lemma 19.2: let `K` be a subset of a real inner product space `H` that
generates `H` as a closed linear space, and let `M h`, `h ∈ K`, be continuous local martingales, `0`
at time `0`, with `[M h, M k]_∞ = ⟪h, k⟫` almost surely. Then there is an isonormal Gaussian process
`ζ` on `H`, independent of `𝓕 0`, such that `M h` tends to `ζ h` almost surely, for each `h ∈ K`. -/
theorem exists_isIsonormal_terminal (h𝓕 : 𝓕.IsCompleteFor P) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} (hK : (Submodule.span ℝ K).topologicalClosure = ⊤) {M : K → ℝ≥0 → Ω → ℝ}
    {C : K → K → ℝ≥0 → Ω → ℝ} (hM : ∀ h, IsContinuousLocalMartingale 𝓕 P (M h)) (hM0 : ∀ h, ∀ᵐ ω ∂P, M h 0 ω = 0)
    (hC : ∀ h k, IsCovariation 𝓕 P (M h) (M k) (C h k))
    (hlim : ∀ h k, ∀ᵐ ω ∂P, Tendsto (fun t ↦ C h k t ω) atTop (𝓝 (inner ℝ (h : H) (k : H)))) :
    ∃ ζ : H → Ω → ℝ, IsIsonormal ζ P ∧ Indep (MeasurableSpace.comap (fun ω h ↦ ζ h ω) inferInstance) (𝓕 0) P ∧
      ∀ h : K, ∀ᵐ ω ∂P, Tendsto (fun t ↦ M h t ω) atTop (𝓝 (ζ h ω)) := by
  exact Kallenberg.Internal.BrownianCalculus.exists_isIsonormal_terminal h𝓕 hK hM hM0 hC hlim

/-- [kallenberg2021], Theorem 19.3 (Lévy): a continuous process `B` in `ℝ^d`, `0` at time `0`, is an
`𝓕`-Brownian motion iff it is a local `𝓕`-martingale with `[B^i, B^j]_t = δ_{ij} t` almost surely.
-/
theorem isFiltrationBrownianVec_iff_isCovariation (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) (h0 : ∀ᵐ ω ∂P, B 0 ω = 0) :
    IsFiltrationBrownianVec 𝓕 P B ↔ IsLocalMartingale 𝓕 P B ∧
      ∀ i j, IsCovariation 𝓕 P (fun t ω ↦ B t ω i) (fun t ω ↦ B t ω j) fun t _ ↦ if i = j then (t : ℝ) else 0 := by
  exact Kallenberg.Internal.BrownianCalculus.isFiltrationBrownianVec_iff_isCovariation h𝓕 hcont h0

end Levy

/-! ### 19.4: time-change reduction -/

section TimeChange

/-- [kallenberg2021], Theorem 19.4 (Doeblin, Dambis, Dubins, Schwarz): let `M` be an isotropic
continuous local martingale in `ℝ^d`, `d ≥ 1`, with `M 0 = 0` and rate `C = [M^1]`, and let
`τ_s = inf {t ≥ 0 ; C_t > s}` and `𝓖 s = 𝓕_{τ_s}`. The times `τ_s` are optional. On a standard
extension `(Ω', 𝓖')` of `(Ω, 𝓖)`, there is a `𝓖'`-Brownian motion `B` in `ℝ^d` with, almost surely,
`B_s = M_{τ_s}` for all `s < C_∞` and `M_t = B_{C_t}` for all `t`. The filtration `𝓖'` is
right-continuous and complete. -/
theorem exists_brownian_timeChange {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} [NeZero d]
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → ℝ} (hM : IsIsotropicWithRate 𝓕 P M C)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) :
    ∃ (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate C s)) (Ω' : Type u) (m' : MeasurableSpace Ω') (P' : Measure Ω')
      (𝓖' : Filtration ℝ≥0 m') (π : Ω' → Ω) (B : ℝ≥0 → Ω' → EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure P' ∧
        IsStandardExtensionBy (inverseRateFiltration 𝓕 C hτ) P 𝓖' P' π ∧ IsFiltrationBrownianVec 𝓖' P' B ∧
          ∀ᵐ ω ∂P', (∀ s t : ℝ≥0, (s : ℝ≥0∞) < terminalValue C (π ω) → inverseRate C s (π ω) = t → B s ω = M t (π ω)) ∧
            ∀ t, M t (π ω) = B (C t (π ω)).toNNReal ω := by
  exact Kallenberg.Internal.BrownianCalculus.exists_brownian_timeChange h𝓕 hM hM0

/-- [kallenberg2021], Theorem 19.4 when `[M^1]_∞ = ∞` almost surely: no extension is needed. The
process `B_s = M_{τ_s}` is a Brownian motion for the filtration `𝓖 s = 𝓕_{τ_s}` itself, and
`M_t = B_{C_t}`. -/
theorem exists_brownian_timeChange_of_terminalValue_eq_top {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m} [𝓕.IsRightContinuous] (h𝓕 : 𝓕.IsCompleteFor P) {d : ℕ} [NeZero d]
    {M : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {C : ℝ≥0 → Ω → ℝ} (hM : IsIsotropicWithRate 𝓕 P M C)
    (hM0 : ∀ᵐ ω ∂P, M 0 ω = 0) (hC : ∀ᵐ ω ∂P, terminalValue C ω = ∞) :
    ∃ (hτ : ∀ s : ℝ≥0, IsStoppingTime 𝓕 (inverseRate C s)) (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsFiltrationBrownianVec (inverseRateFiltration 𝓕 C hτ) P B ∧
        ∀ᵐ ω ∂P, (∀ s : ℝ≥0, ∃ t : ℝ≥0, inverseRate C s ω = t ∧ B s ω = M t ω) ∧ ∀ t, M t ω = B (C t ω).toNNReal ω := by
  exact Kallenberg.Internal.BrownianCalculus.exists_brownian_timeChange_of_terminalValue_eq_top h𝓕 hM hM0 hC

end TimeChange

end Kallenberg

