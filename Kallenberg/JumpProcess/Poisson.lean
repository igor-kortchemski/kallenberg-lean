/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.Internal.JumpProcess.Points
public import Kallenberg.Internal.JumpProcess.Bateman
public import Kallenberg.Internal.JumpProcess.PseudoPoisson
public import Kallenberg.Internal.JumpProcess.CompoundPoisson

/-! # Poisson, pseudo-Poisson and compound Poisson processes

[kallenberg2021], 13.6 to 13.8. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

/-! ### Definitions: the laws `P_x`, rate kernels, embedded chains -/

namespace Kallenberg

/-! ### 13.6: stationary Poisson processes -/

section PoissonProcess

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ξ : Ω → Measure ℝ≥0}

/-- Check of `lebesgueNNReal`: the measure of `[s, t)` is its length. -/
theorem lebesgueNNReal_Ico (s t : ℝ≥0) : lebesgueNNReal (Set.Ico s t) = t - s := by
  exact Kallenberg.Internal.JumpProcess.lebesgueNNReal_Ico s t

/-- [kallenberg2021], before Theorem 13.6: the book's definition of a stationary Poisson process of
rate `c > 0` agrees with that of Chapter 7, with intensity `c` times Lebesgue measure. The first is
a simple point process with stationary, independent increments, such that `ξ [0, t)` is Poisson
distributed with mean `c t`. -/
theorem isPoissonProcess_iff_increments (hξ : Measurable ξ) {c : ℝ≥0} (hc : 0 < c) :
    IsPoissonProcess ξ (c • lebesgueNNReal) P ↔
      (∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) ∧ HasStationaryIndepMasses ξ P ∧
        ∀ t : ℝ≥0, HasLaw (fun ω ↦ ξ ω (Set.Ico 0 t))
          ((poissonMeasure (c * t)).map fun n : ℕ ↦ (n : ℝ≥0∞)) P := by
  exact Kallenberg.Internal.JumpProcess.isPoissonProcess_iff_increments hξ hc

/-- Check of `pointTime`: a simple point measure on `ℝ≥0` is the sum of the Dirac masses at its
points `τ_n`, `n ≥ 1`, which are strictly increasing while finite. -/
theorem pointTime_spec {η : Measure ℝ≥0} (hη : η.IsSimplePointMeasure) :
    (η = Measure.sum fun n : {n : ℕ // pointTime η (n + 1) ≠ ⊤} ↦
      Measure.dirac ((pointTime η (n.1 + 1)).untopD 0)) ∧
      ∀ n, 1 ≤ n → pointTime η n ≠ ⊤ → pointTime η n < pointTime η (n + 1) := by
  exact Kallenberg.Internal.JumpProcess.pointTime_spec hη

/-- [kallenberg2021], Theorem 13.6 (Bateman): let `ξ` be a simple point process on `ℝ≥0` with
infinitely many points `τ_1 < τ_2 < ⋯`, and `τ_0 = 0`. Equivalent are: (i) `ξ` is a stationary
Poisson process, of some rate `c > 0`; (ii) `ξ` has stationary, independent increments; (iii) the
spacings `τ_n - τ_{n-1}` are i.i.d., exponentially distributed. -/
theorem stationaryPoisson_tfae (hξ : Measurable ξ) (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure)
    (hinf : ∀ᵐ ω ∂P, ξ ω Set.univ = ∞) :
    [∃ c : ℝ≥0, 0 < c ∧ IsPoissonProcess ξ (c • lebesgueNNReal) P,
      HasStationaryIndepMasses ξ P,
      ∃ c : ℝ, 0 < c ∧ (∀ n, HasLaw (fun ω ↦ pointSpacing (ξ ω) n) (expMeasure c) P) ∧
        iIndepFun (fun n ω ↦ pointSpacing (ξ ω) n) P].TFAE := by
  exact Kallenberg.Internal.JumpProcess.stationaryPoisson_tfae hξ hs hinf

/-- [kallenberg2021], Theorem 13.6 (Bateman), without assuming that there are infinitely many
points. In (ii) one must then exclude the process without points, which has stationary, independent
increments. That there are infinitely many points is a consequence of each condition; it is written
in (iii), where the spacings only make sense for finite points. -/
theorem stationaryPoisson_tfae_of_ne_zero (hξ : Measurable ξ)
    (hs : ∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) :
    [∃ c : ℝ≥0, 0 < c ∧ IsPoissonProcess ξ (c • lebesgueNNReal) P,
      HasStationaryIndepMasses ξ P ∧ ¬ ∀ᵐ ω ∂P, ξ ω = 0,
      (∀ᵐ ω ∂P, ∀ n, pointTime (ξ ω) n ≠ ⊤) ∧
        ∃ c : ℝ, 0 < c ∧ (∀ n, HasLaw (fun ω ↦ pointSpacing (ξ ω) n) (expMeasure c) P) ∧
          iIndepFun (fun n ω ↦ pointSpacing (ξ ω) n) P].TFAE := by
  exact Kallenberg.Internal.JumpProcess.stationaryPoisson_tfae_of_ne_zero hξ hs

/-- [kallenberg2021], Theorem 13.6, last assertion: the rate of a stationary Poisson process is
`c = (E τ_1)⁻¹`. -/
theorem rate_eq_inv_lintegral_pointTime {c : ℝ≥0} (hc : 0 < c) (hξ : IsPoissonProcess ξ (c • lebesgueNNReal) P) :
    (c : ℝ≥0∞) = (∫⁻ ω, timeToENNReal (pointTime (ξ ω) 1) ∂P)⁻¹ := by
  exact Kallenberg.Internal.JumpProcess.rate_eq_inv_lintegral_pointTime hc hξ

/-- Check of `IsPoissonCounting`: a process is a homogeneous Poisson process of rate `c` iff it
counts the points in `[0, t]` of a Poisson process, in the sense of Chapter 7, with intensity `c`
times Lebesgue measure. -/
theorem isPoissonCounting_iff {N : ℝ≥0 → Ω → ℕ} (hN : ∀ t, Measurable (N t)) {c : ℝ≥0} :
    IsPoissonCounting N c P ↔ ∃ ξ : Ω → Measure ℝ≥0, IsPoissonProcess ξ (c • lebesgueNNReal) P ∧
      ∀ᵐ ω ∂P, ∀ t, (N t ω : ℝ≥0∞) = ξ ω (Set.Iic t) := by
  exact Kallenberg.Internal.JumpProcess.isPoissonCounting_iff hN

end PoissonProcess

/-! ### 13.7: pseudo-Poisson processes -/

section PseudoPoisson

variable {Ω : Type u} {S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] {X : ℝ≥0 → Ω → S}

/-- [kallenberg2021], Proposition 13.7 (Feller), (i) ⇒ (ii), with formula (5): if `X = Y ∘ N` almost
surely, for a chain `Y` with transition kernel `κ` and an independent Poisson process `N` of rate
`c > 0`, then `X` is a pure jump-type Markov process, and its rate kernel is
`α(x, B) = c κ(x, B \ {x})`, which is bounded by `c`. -/
theorem hasRateKernel_of_isPseudoPoisson (hXm : ∀ t, Measurable (X t)) {Y : ℕ → Ω → S}
    {N : ℝ≥0 → Ω → ℕ} {κ : Kernel S S} {c : ℝ≥0} (h : IsPseudoPoisson X Y N κ c P) :
    (∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω) ∧
      ∃ (μ : ℝ≥0 → Kernel S S) (α : Kernel S S), HasRateKernel μ α ∧
        (∀ x B, MeasurableSet B → α x B = c * κ x (B \ {x})) ∧ (∀ x, α x Set.univ ≤ c) ∧
        HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ μ (t - s)) P := by
  exact Kallenberg.Internal.JumpProcess.hasRateKernel_of_isPseudoPoisson hXm h

/-- [kallenberg2021], Proposition 13.7 (Feller), (ii) ⇒ (i), with formula (5): let `X` be a pure
jump-type Markov process with bounded rate kernel `α`. For every `c > 0` with `α(x, S) ≤ c` for all
`x`, there is a kernel `κ` with `α(x, B) = c κ(x, B \ {x})` such that, on an extension of the
probability space, `X = Y ∘ N` almost surely, for a chain `Y` with transition kernel `κ` and an
independent Poisson process `N` of rate `c`. The rate `c` must be positive even if `α = 0`. -/
theorem exists_isPseudoPoisson {𝓕 : Filtration ℝ≥0 m} {μ : ℝ≥0 → Kernel S S} {α : Kernel S S}
    (hα : HasRateKernel μ α) (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω) {c : ℝ≥0} (hc : 0 < c)
    (hbdd : ∀ x, α x Set.univ ≤ c) :
    ∃ κ : Kernel S S, (∀ x B, MeasurableSet B → α x B = c * κ x (B \ {x})) ∧
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → S)
        (N : ℝ≥0 → Ω' → ℕ), IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧
          Function.Surjective π ∧ IsPseudoPoisson (fun t ↦ X t ∘ π) Y N κ c P' := by
  exact Kallenberg.Internal.JumpProcess.exists_isPseudoPoisson hα hX hj hc hbdd

/-- [kallenberg2021], Proposition 13.7 (Feller), the equivalence, for a process `X` with almost
surely paths of pure jump type: `X` is pseudo-Poisson, on an extension of the probability space, iff
it is Markov with a bounded rate kernel. -/
theorem isPseudoPoisson_iff_bounded (hXm : ∀ t, Measurable (X t))
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω) :
    (∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → S)
        (N : ℝ≥0 → Ω' → ℕ) (κ : Kernel S S) (c : ℝ≥0), IsProbabilityMeasure P' ∧
          MeasurePreserving π P' P ∧ Function.Surjective π ∧
            IsPseudoPoisson (fun t ↦ X t ∘ π) Y N κ c P') ↔
      ∃ (μ : ℝ≥0 → Kernel S S) (α : Kernel S S) (c : ℝ≥0), HasRateKernel μ α ∧
        (∀ x, α x Set.univ ≤ c) ∧
        HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ μ (t - s)) P := by
  exact Kallenberg.Internal.JumpProcess.isPseudoPoisson_iff_bounded hXm hj

end PseudoPoisson

/-! ### 13.8: compound Poisson processes -/

section CompoundPoisson

variable {Ω : Type u} {S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [AddCommGroup S] [MeasurableSpace S] [MeasurableAdd₂ S] [MeasurableNeg S] {X : ℝ≥0 → Ω → S}

/-- [kallenberg2021], Corollary 13.8, for a measurable Abelian group that is a standard Borel space:
for a pure jump-type process `X` in it, equivalent are: (i) `X` is Markov with an invariant rate
kernel, `α(x, B) = α(0, B - x)`; (ii) `X` has stationary increments, and `X_t - X_s` is independent
of `{X_r ; r ≤ s}` for `s ≤ t`; (iii) `X` is compound Poisson, on an extension of the probability
space. -/
theorem compoundPoissonProcess_tfae [StandardBorelSpace S] (hXm : ∀ t, Measurable (X t))
    (hj : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ X t ω) :
    [∃ (μ : ℝ≥0 → Kernel S S) (α : Kernel S S), HasRateKernel μ α ∧
        (∀ x B, MeasurableSet B → α x B = α 0 {y | y + x ∈ B}) ∧
        HasTransitionKernels X (Filtration.induced X hXm) (fun s t ↦ μ (t - s)) P,
      HasStationaryIncrements X P ∧ ∀ s t, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance)
          (Filtration.induced X hXm s) P,
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Y : ℕ → Ω' → S)
        (N : ℝ≥0 → Ω' → ℕ) (q : Measure S) (c : ℝ≥0), IsProbabilityMeasure P' ∧
          MeasurePreserving π P' P ∧ Function.Surjective π ∧ IsProbabilityMeasure q ∧
            IsCompoundPoisson (fun t ↦ X t ∘ π) Y N q c P'].TFAE := by
  exact Kallenberg.Internal.JumpProcess.compoundPoisson_tfae hXm hj

/-- [kallenberg2021], before Corollary 13.8: for a compound Poisson process, `X - X_0` and `X_0` are
independent. -/
theorem _root_.ProbabilityTheory.IsCompoundPoisson.indepFun_sub_zero (hXm : ∀ t, Measurable (X t)) {Y : ℕ → Ω → S}
    {N : ℝ≥0 → Ω → ℕ} {q : Measure S} [IsProbabilityMeasure q] {c : ℝ≥0}
    (h : IsCompoundPoisson X Y N q c P) : IndepFun (fun ω t ↦ X t ω - X 0 ω) (X 0) P := by
  exact Kallenberg.Internal.JumpProcess.IsCompoundPoisson_indepFun_sub_zero hXm h

/-- [kallenberg2021], before Corollary 13.8: the law of `X - X_0`, for a compound Poisson process,
is determined by the characteristic measure `ν = c q`. Only the values of `ν` outside `0` matter,
since a step equal to `0` is not a jump. -/
theorem _root_.ProbabilityTheory.IsCompoundPoisson.identDistrib_sub_zero (hXm : ∀ t, Measurable (X t)) {Y : ℕ → Ω → S}
    {N : ℝ≥0 → Ω → ℕ} {q : Measure S} [IsProbabilityMeasure q] {c : ℝ≥0}
    (h : IsCompoundPoisson X Y N q c P) {Ω₁ : Type*} {m₁ : MeasurableSpace Ω₁} {P₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁] {X₁ : ℝ≥0 → Ω₁ → S} (hXm₁ : ∀ t, Measurable (X₁ t)) {Y₁ : ℕ → Ω₁ → S}
    {N₁ : ℝ≥0 → Ω₁ → ℕ} {q₁ : Measure S} [IsProbabilityMeasure q₁] {c₁ : ℝ≥0}
    (h₁ : IsCompoundPoisson X₁ Y₁ N₁ q₁ c₁ P₁)
    (hν : ∀ B, MeasurableSet B → (0 : S) ∉ B → c * q B = c₁ * q₁ B) :
    IdentDistrib (fun ω t ↦ X t ω - X 0 ω) (fun ω t ↦ X₁ t ω - X₁ 0 ω) P P₁ := by
  exact Kallenberg.Internal.JumpProcess.IsCompoundPoisson_identDistrib_sub_zero hXm h hXm₁ h₁ hν

end CompoundPoisson

end Kallenberg

