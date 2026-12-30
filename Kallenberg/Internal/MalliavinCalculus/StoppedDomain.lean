/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.MalliavinCalculus.ChaosDuality
public import Kallenberg.MalliavinCalculus.AdaptedDerivatives
public import Kallenberg.MalliavinCalculus.BrownianIntegration
public import Kallenberg.Internal.BrownianCalculus.Completion
public import Kallenberg.Internal.BrownianCalculus.IdentityPath
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.MalliavinCalculus.AdaptedVersion
public import Kallenberg.Internal.MalliavinCalculus.CoordinateVersions
import all Kallenberg.Internal.MalliavinCalculus.CoordinateVersions -- private `isLpProcessVersion_iff`
public import Kallenberg.Internal.MalliavinCalculus.IntegralRows
public import Kallenberg.Internal.MalliavinCalculus.RawTerminal
public import Kallenberg.Internal.MalliavinCalculus.TensorSections
import all Kallenberg.Internal.MalliavinCalculus.TensorSections -- private `isLpProcessVersion_congr_ae`, `ae_ae_of_ae_prod_swap`
public import Kallenberg.Internal.MalliavinCalculus.TerminalDomain
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.Internal.StochasticCalculus.StochasticIntegralAlgebra
public import Kallenberg.StochasticCalculus.MartingaleIntegral

/-! # Auxiliary results: Completed filtration and unit terminal criterion

Lemmas for the proofs of the statements of `Kallenberg.MalliavinCalculus.StochasticGradients`.

On the unit interval, the stochastic integral is taken for the completed filtration and measure. Two
integrands that agree almost everywhere on `[0,1] × Ω` have the same integral, since the bracket of
the integrator is `min t 1`. So the integrand may be replaced by a version that is progressive for
the filtration without completion, whose integral at time one is its divergence. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal TensorProduct Topology

universe u

namespace Kallenberg.Internal.MalliavinCalculus

section UnitInterval

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Lebesgue measure on the unit interval, as a measure on the half-line. -/
local notation "ν₁" => (lebesgueNNReal.restrict (Set.Iic (1 : ℝ≥0)))

/-- A process with a stochastic integral for the completed filtration of `B` is adapted, up to null
sets, to the filtration of `B` without completion. -/
theorem StoppedDomain.adapted {B X J : ℝ≥0 → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (hJ : IsStochasticIntegral ((Filtration.induced B hBm).completed P) P.completion B X J) (t : ℝ≥0) :
    AEStronglyMeasurable[Filtration.induced B hBm t] (X t) P := by
  have ht : Measurable[((Filtration.induced B hBm).completed P) t] (X t) :=
    (hJ.integrand.isStronglyProgressive.stronglyAdapted t).measurable
  obtain ⟨g, hg, hXg⟩ :=
    (Measure.measurable_completionWithin_iff _ ((Filtration.induced B hBm).le t) P (X t)).1 ht
  exact ⟨g, hg.stronglyMeasurable, hXg⟩

/-- Let the isonormal process `ζ` on `L²([0,1])` generate `B`. If two integrands agree almost
everywhere on `[0,1]`, almost surely, then their stochastic integrals with respect to `B` agree
almost surely at all times together. -/
theorem StoppedDomain.unique {ζ : Lp ℝ 2 ν₁ → Ω → ℝ} (hζ : IsIsonormal ζ P) {B X V J I : ℝ≥0 → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t))
    (hBζ : ∀ t, ∃ ht : ν₁ (Set.Ioc 0 t) ≠ ∞, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    (hJ : IsStochasticIntegral ((Filtration.induced B hBm).completed P) P.completion B X J)
    (hI : IsStochasticIntegral ((Filtration.induced B hBm).completed P) P.completion B V I)
    (h : ∀ᵐ ω ∂P, ∀ᵐ s ∂ν₁, X s ω = V s ω) : ∀ᵐ ω ∂P, ∀ t, J t ω = I t ω := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure P.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion P
  obtain ⟨hc, hrc, hB, hcov⟩ := AdaptedVersion.usual hζ hBm hBζ
    (Kallenberg.Internal.BrownianCalculus.ae_completion_iff.1 hJ.integrator.continuous)
  have hpath := (Kallenberg.isCovariation_covariation hc hB hB).2 _ hcov
  have hXV : ∀ᵐ ω ∂P.completion, ∀ᵐ s ∂pathMeasure (fun t ↦
      covariation ((Filtration.induced B hBm).completed P) P.completion B B t ω), X s ω = V s ω := by
    filter_upwards [hpath, Kallenberg.Internal.BrownianCalculus.ae_completion_iff.2 h] with ω h1 h2
    rw [← funext h1, Kallenberg.Internal.BrownianCalculus.pathMeasure_min_one]
    exact h2
  exact Kallenberg.Internal.BrownianCalculus.ae_completion_iff.1 (Kallenberg.isStochasticIntegral_unique hc
    ((Kallenberg.Internal.StochasticCalculus.isStochasticIntegral_congr_ae hc hJ.integrand hI.integrand hXV).1 hJ) hI)

/-- Let the isonormal process `ζ` on `L²([0,1])` generate `B`. A stochastic integral with respect to
`B` is almost surely constant after time one. The integrand is not assumed square integrable. -/
theorem StoppedDomain.constant {ζ : Lp ℝ 2 ν₁ → Ω → ℝ} (hζ : IsIsonormal ζ P) {B X J : ℝ≥0 → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t))
    (hBζ : ∀ t, ∃ ht : ν₁ (Set.Ioc 0 t) ≠ ∞, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    (hJ : IsStochasticIntegral ((Filtration.induced B hBm).completed P) P.completion B X J) :
    ∀ᵐ ω ∂P, ∀ t, J (min t 1) ω = J t ω := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure P.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion P
  obtain ⟨hc, hrc, -, -⟩ := AdaptedVersion.usual hζ hBm hBζ
    (Kallenberg.Internal.BrownianCalculus.ae_completion_iff.1 hJ.integrator.continuous)
  refine StoppedDomain.unique hζ hBm hBζ (IntegralRows.stop hc hJ 1) hJ (.of_forall fun ω ↦ ?_)
  filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
  exact ite_eq_left hs

/-- Let the isonormal process `ζ` on `L²([0,1])` generate `B`, and let `X` be square integrable on
`[0,1] × Ω`, with stochastic integral `J` with respect to `B`, for the completed filtration and
measure. Then `X` is a version of a random element of `L²([0,1])` with divergence `J 1`, and the
norm of `J 1` is at most that of `X`. The coordinates of `ζ` are not assumed measurable. -/
theorem StoppedDomain.terminal {ζ : Lp ℝ 2 ν₁ → Ω → ℝ} (hζ : IsIsonormal ζ P) {B X J : ℝ≥0 → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t))
    (hBζ : ∀ t, ∃ ht : ν₁ (Set.Ioc 0 t) ≠ ∞, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    (hX : MemLp (Function.uncurry X) 2 (Measure.prod ν₁ P))
    (hJ : IsStochasticIntegral ((Filtration.induced B hBm).completed P) P.completion B X J) :
    ∃ Y : Ω → Lp ℝ 2 ν₁, IsLpProcessVersion ζ P X Y ∧ HasDivergence ζ P Y (J 1) ∧
      eLpNorm (J 1) 2 P ≤ eLpNorm (Function.uncurry X) 2 (Measure.prod ν₁ P) := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have : SigmaFinite lebesgueNNReal := Kallenberg.Internal.JumpProcess.sigmaFinite_lebesgueNNReal
  have hBc : ∀ᵐ ω ∂P, Continuous (B · ω) :=
    Kallenberg.Internal.BrownianCalculus.ae_completion_iff.1 hJ.integrator.continuous
  obtain ⟨hc, hrc, hB, hcov⟩ := AdaptedVersion.usual hζ hBm hBζ hBc
  obtain ⟨V, hVp, hVX, hV, hVn, hV0⟩ :=
    AdaptedVersion.raw hBm hBc hX (.of_forall (StoppedDomain.adapted hBm hJ))
  obtain ⟨Z, hZ, hZm, e⟩ := CoordinateVersions.exists_measurable_version hζ
  have hBZ (t : ℝ≥0) : ∃ ht : ν₁ (Set.Ioc 0 t) ≠ ∞,
      B t =ᵐ[P] Z (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)) := by
    obtain ⟨ht, h⟩ := hBζ t
    exact ⟨ht, h.trans (e _)⟩
  obtain ⟨Y, I, hY, hdiv, hI, -, hbound⟩ :=
    RawTerminal.stopped hZ hZm hBZ hBm rfl hV hVp hV0 hrc hc hB hcov
  have hJI := StoppedDomain.unique hζ hBm hBζ hI hJ (ae_ae_of_ae_prod_swap hVX)
  have h1 : I 1 =ᵐ[P] J 1 := hJI.mono fun ω hω ↦ hω 1
  refine ⟨Y, isLpProcessVersion_congr_ae ((isLpProcessVersion_iff e).2 hY) hVX,
    ((CoordinateVersions.divergence e).2 hdiv).congr (ae_eq_refl _) h1, ?_⟩
  rw [← eLpNorm_congr_ae h1, ← hVn]
  exact hbound

/-- Let the isonormal process `ζ` on `L²([0,1])` generate `B`, and let `X` be square integrable on
`[0,1] × Ω`, with stochastic integral `J` with respect to `B`. For every time `c`, also after time
one, the process `X` cut off after time `c` is a version of a random element of `L²([0,1])` with
divergence `J c`, and the norm of `J c` is at most that of the cut off process. -/
theorem StoppedDomain.cutoff {ζ : Lp ℝ 2 ν₁ → Ω → ℝ} (hζ : IsIsonormal ζ P) {B X J : ℝ≥0 → Ω → ℝ}
    (hBm : ∀ t, Measurable (B t))
    (hBζ : ∀ t, ∃ ht : ν₁ (Set.Ioc 0 t) ≠ ∞, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    (hX : MemLp (Function.uncurry X) 2 (Measure.prod ν₁ P))
    (hJ : IsStochasticIntegral ((Filtration.induced B hBm).completed P) P.completion B X J) (c : ℝ≥0) :
    ∃ Y : Ω → Lp ℝ 2 ν₁, IsLpProcessVersion ζ P (fun r ω ↦ if r ≤ c then X r ω else 0) Y ∧
      HasDivergence ζ P Y (J c) ∧
      eLpNorm (J c) 2 P ≤
        eLpNorm (Function.uncurry fun r ω ↦ if r ≤ c then X r ω else 0) 2 (Measure.prod ν₁ P) := by
  have : IsProbabilityMeasure P := hζ.isGaussianProcess.isProbabilityMeasure
  have : IsProbabilityMeasure P.completion := Kallenberg.Internal.BrownianCalculus.isProbabilityMeasure_completion P
  obtain ⟨hc, hrc, -, -⟩ := AdaptedVersion.usual hζ hBm hBζ
    (Kallenberg.Internal.BrownianCalculus.ae_completion_iff.1 hJ.integrator.continuous)
  have hcut : MemLp (Function.uncurry fun r ω ↦ if r ≤ c then X r ω else 0) 2 (Measure.prod ν₁ P) := by
    have hs : MeasurableSet {p : ℝ≥0 × Ω | p.1 ≤ c} := measurable_fst measurableSet_Iic
    exact hX.indicator hs.nullMeasurableSet
  obtain ⟨Y, hY, hdiv, hn⟩ := StoppedDomain.terminal hζ hBm hBζ hcut (IntegralRows.stop hc hJ c)
  have h1 : J (min 1 c) =ᵐ[P] J c := by
    filter_upwards [StoppedDomain.constant hζ hBm hBζ hJ] with ω hω
    rw [min_comm]
    exact hω c
  exact ⟨Y, hY, hdiv.congr (ae_eq_refl _) h1, (eLpNorm_congr_ae h1).symm.trans_le hn⟩

/-- [kallenberg2021], Theorem 21.29 (i). Let `ζ` be an isonormal process on `L²([0,1])` which
generates the Brownian motion `B` on `[0,1]`, extended by its value at time one. Let `X` be square
integrable on `[0,1] × Ω` and progressive for the completed filtration of `B`, with stochastic
integral `J`. Then `X` is in the Sobolev class of processes if and only if `J 1` has an `L²`
Malliavin derivative. That `B` is almost surely continuous and that `X` is progressive are parts of
the hypothesis `hJ`. The probability space need not be complete: the integral is that of the
library, for the completed measure. -/
theorem exists_memMalliavinSobolevProcess_iff_exists_hasMalliavinDerivative_integral
    {ζ : Lp ℝ 2 ν₁ → Ω → ℝ} (hζ : IsIsonormal ζ P) {B X J : ℝ≥0 → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (hBζ : ∀ t, ∃ ht : ν₁ (Set.Ioc 0 t) ≠ ∞, B t =ᵐ[P] ζ (indicatorConstLp 2 measurableSet_Ioc ht (1 : ℝ)))
    (hX : MemLp (Function.uncurry X) 2 (Measure.prod ν₁ P))
    (hJ : IsStochasticIntegral ((Filtration.induced B hBm).completed P) P.completion B X J) :
    (∃ Y W, MemMalliavinSobolevProcess ζ P X Y W) ↔ ∃ U, HasMalliavinDerivative ζ P 2 (J 1) U := by
  obtain ⟨Y, hY, hdiv, -⟩ := StoppedDomain.terminal hζ hBm hBζ hX hJ
  rw [← TerminalDomain.criterion Measure.restrict_le_self hζ hBm hBζ
    (.of_forall (StoppedDomain.adapted hBm hJ)) hY hdiv]
  -- the choice of the random element of `L²` does not matter: only the version condition contains it
  exact ⟨fun ⟨_, W, hW⟩ ↦ ⟨W, hY, hW.2⟩, fun ⟨W, hW⟩ ↦ ⟨Y, W, hW⟩⟩

end UnitInterval

end Kallenberg.Internal.MalliavinCalculus
