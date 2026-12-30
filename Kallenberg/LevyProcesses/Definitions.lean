/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Kallenberg.InfinitelyDivisible.CountableDefinitions
public import Kallenberg.Brownian.IncrementDefinitions
public import Kallenberg.JumpProcess.Definitions
public import Kallenberg.PointProcesses.MarkedDefinitions
public import Kallenberg.Feller.DefinitionsGenerator
public import Kallenberg.Feller.DefinitionsProcess
public import Kallenberg.StochasticCalculus.DefinitionsCovariation
public import Kallenberg.StochasticCalculus.DefinitionsIntegral
public import Kallenberg.Semimartingales.DefinitionsIntegral

/-! # Definitions for Lévy processes and jump measures

[kallenberg2021], Chapters 10, 15, 16 and 20.

Time is nonnegative, and path properties are required almost surely for all times together. Jumps
are nonzero vectors, with bounded sets defined as those that keep away from zero. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-! ### Definitions: random clocks -/

namespace MeasureTheory

section Clocks

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Theorem 10.17 and Corollary 15.16: the random measure `η` on `(0, ∞)`
is a compensator of the random measure `ξ` on `(0, ∞)`: the process `η (0, t]` is a compensator of
`ξ (0, t]`. -/
structure IsTimeCompensator (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (ξ η : Ω → Measure ℝ≥0) : Prop where
  source : IsTimeRandomMeasure ξ
  isTimeRandomMeasure : IsTimeRandomMeasure η
  isCompensator : IsCompensator 𝓕 P (massProcess ξ) (massProcess η)

/-- [kallenberg2021], Corollary 15.16: the clock `t ↦ μ (0, t]` of a measure on `(0, ∞)` that is
finite on bounded sets. -/
noncomputable def Measure.clock (μ : Measure ℝ≥0) (t : ℝ≥0) : ℝ≥0 := (μ (Set.Ioc 0 t)).toNNReal

/-- [kallenberg2021], Corollary 15.16: the inverse clock `inf {s > 0 ; μ (0, s] > t}`. It is meant
for a measure of infinite total mass; otherwise the value is `0` for `t` at least the total mass. -/
noncomputable def Measure.inverseClock (μ : Measure ℝ≥0) (t : ℝ≥0) : ℝ≥0 := sInf {s | 0 < s ∧ (t : ℝ≥0∞) < μ (Set.Ioc 0 s)}

/-- [kallenberg2021], Theorem 15.18: the variables `ρ_t = 1 - ∑_j ϑ_j 1 {t = τ_j}`. For distinct
times `τ_j` the sum has at most one term. -/
noncomputable def clockWeight (τ : ℕ → ℝ≥0) (ϑ : ℕ → unitInterval) (t : ℝ≥0) : ℝ :=
  1 - ∑' j, ({τ j} : Set ℝ≥0).indicator (fun _ ↦ (ϑ j : ℝ)) t

/-- [kallenberg2021], Theorem 15.18: the randomized clock
`Y_t = μ^c (0, t] - ∑_{s ≤ t} log (1 - ρ_s μ {s})`, in `[0, ∞]`, where `μ^c` is the diffuse part of
`μ`. The sum is over all `s ∈ (0, t]`; the terms with `μ {s} = 0` are `0`, and a term is `∞` if
`ρ_s μ {s} ≥ 1`. -/
noncomputable def Measure.randomizedClock (μ : Measure ℝ≥0) (ρ : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  μ (Set.Ioc 0 t \ μ.atoms) + ∑' s : Set.Ioc (0 : ℝ≥0) t, ENNReal.negLog (1 - ρ s * (μ {(s : ℝ≥0)}).toReal)

end Clocks

/-! ### Definitions: the space of jumps -/

/-- [kallenberg2021], before Theorem 16.3, and decision P3: the space `E \ {0}` of the jumps of a
process in `E`. It is a type of its own because of its bounded sets, which are the sets that keep
away from `0`, see `JumpVector.isBounded_iff`. All large jumps together form a bounded set. -/
def JumpVector (E : Type*) [Zero E] : Type _ := {x : E // x ≠ 0}

namespace JumpVector

variable {E : Type*}

/-- The jump, as a vector. -/
def val [Zero E] (x : JumpVector E) : E := x.1

instance [Zero E] [MeasurableSpace E] : MeasurableSpace (JumpVector E) := inferInstanceAs (MeasurableSpace {x : E // x ≠ 0})

theorem measurable_val [Zero E] [MeasurableSpace E] : Measurable (val : JumpVector E → E) := measurable_subtype_coe

instance [Zero E] [MeasurableSpace E] [StandardBorelSpace E] : StandardBorelSpace (JumpVector E) :=
  (measurableSet_singleton (0 : E)).compl.standardBorel

/-- A set of jumps is bounded if the set of the inverses of the norms is bounded, that is, if the
jumps keep away from `0`. -/
noncomputable instance [NormedAddCommGroup E] : Bornology (JumpVector E) := Bornology.induced fun x : JumpVector E ↦ ‖x.val‖₊⁻¹

instance [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] : LocalizedSpace (JumpVector E) where
  exists_seq := by
    refine ⟨fun n ↦ {x | ‖x.val‖₊⁻¹ ≤ n}, ?_, ?_, ?_, ?_⟩
    · intro m n hmn x hx
      have h : (m : ℝ≥0) ≤ n := Nat.cast_le.2 hmn
      exact (show ‖x.val‖₊⁻¹ ≤ (m : ℝ≥0) from hx).trans h
    · exact fun n ↦ measurableSet_le (measurable_nnnorm.comp measurable_val).inv measurable_const
    · intro n
      rw [Bornology.isBounded_induced]
      refine (Metric.isBounded_Icc (0 : ℝ≥0) n).subset ?_
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨zero_le, hx⟩
    · intro B hB
      rw [Bornology.isBounded_induced] at hB
      obtain ⟨r, hr⟩ := hB.bddAbove
      exact ⟨⌈r⌉₊, fun x hx ↦ (hr ⟨x, hx, rfl⟩).trans (Nat.le_ceil r)⟩

end JumpVector

section Jumps

variable {Ω E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- [kallenberg2021], formula (1) of Chapter 16: the jump point measure `∑_{t > 0} δ_{(t, Δx_t)}` of
a path `x`, where the sum is over the times `t > 0` with `Δx_t ≠ 0`. It is meant for a
right-continuous path with left limits, which has countably many jumps. -/
noncomputable def jumpPointMeasure (x : ℝ≥0 → E) : Measure (ℝ≥0 × JumpVector E) :=
  Measure.sum fun t : {t : ℝ≥0 // 0 < t ∧ pathJump x t ≠ 0} ↦
    Measure.dirac ((t : ℝ≥0), (⟨pathJump x t, t.2.2⟩ : JumpVector E))

/-- [kallenberg2021], formula (1) of Chapter 16: the jump point process of a process `X`, for each
`ω`. -/
noncomputable def jumpMeasure (X : ℝ≥0 → Ω → E) (ω : Ω) : Measure (ℝ≥0 × JumpVector E) := jumpPointMeasure fun t ↦ X t ω

/-- [kallenberg2021], Theorem 16.2: the measure `λ ⊗ ν` on `ℝ₊ × (E \ {0})`, for a measure `ν` on
`E`. A mass of `ν` at `0` is not seen. -/
noncomputable def levyIntensity (ν : Measure E) : Measure (ℝ≥0 × JumpVector E) := lebesgueNNReal.prod (ν.comap JumpVector.val)

variable [NormedSpace ℝ E]

/-- The set of the points `(s, x)` with `s ∈ (0, t]` and `|x| ≤ 1`: the small jumps up to time `t`.
-/
def smallJumps (E : Type*) [NormedAddCommGroup E] (t : ℝ≥0) : Set (ℝ≥0 × JumpVector E) :=
  {p | p.1 ∈ Set.Ioc 0 t ∧ ‖p.2.val‖ ≤ 1}

/-- The set of the points `(s, x)` with `s ∈ (0, t]` and `|x| > 1`: the large jumps up to time `t`.
-/
def largeJumps (E : Type*) [NormedAddCommGroup E] (t : ℝ≥0) : Set (ℝ≥0 × JumpVector E) :=
  {p | p.1 ∈ Set.Ioc 0 t ∧ 1 < ‖p.2.val‖}

/-- [kallenberg2021], before Propositions 16.4 and 16.5: the elementary process
`∫_{(s, x) ∈ A, s ≤ t, |x| ≤ 1} x (η - μ)(ds dx) + ∫_{s ≤ t, |x| > 1} x η(ds dx)`. Only the small
jumps in the set `A` are kept, and they are centered by the measure `μ`, which is meant to be `E η`.
The set `A` is meant to be such that the integrals over it exist. -/
noncomputable def compensatedJumpSum (η : Measure (ℝ≥0 × JumpVector E)) (μ : Measure (ℝ≥0 × JumpVector E))
    (A : Set (ℝ≥0 × JumpVector E)) (t : ℝ≥0) : E :=
  (∫ p in A ∩ smallJumps E t, p.2.val ∂η) - (∫ p in A ∩ smallJumps E t, p.2.val ∂μ) + ∫ p in largeJumps E t, p.2.val ∂η

/-- The set of the points `(s, x)` with `|x| > r`. For it, `compensatedJumpSum` is the process `Y^r`
before Proposition 16.4 of [kallenberg2021]. -/
def jumpsAbove (E : Type*) [NormedAddCommGroup E] (r : ℝ) : Set (ℝ≥0 × JumpVector E) := {p | r < ‖p.2.val‖}

/-- The jumps kept in an approximation of the integral of Theorem 16.3 of [kallenberg2021]: at the
times of `D`, meant to be the fixed sites, all the jumps at the finitely many times in `F`; at the
other times, the jumps with `|x| > r`. -/
def approximatingJumps (E : Type*) [NormedAddCommGroup E] (D : Set ℝ≥0) (F : Finset ℝ≥0) (r : ℝ) : Set (ℝ≥0 × JumpVector E) :=
  {p | p.1 ∈ D ∧ p.1 ∈ F ∨ p.1 ∉ D ∧ r < ‖p.2.val‖}

/-- The truncated mean `E (ξ_s ; |ξ_s| ≤ 1) = ∫_{|x| ≤ 1} x μ({s} × dx)` of the jump `ξ_s` at the
time `s`, for the intensity `μ` of a point process of jumps. -/
noncomputable def Measure.siteMean (μ : Measure (ℝ≥0 × JumpVector E)) (s : ℝ≥0) : E :=
  ∫ x in {x : JumpVector E | ‖x.val‖ ≤ 1}, x.val ∂μ.marksOver {s}

/-- [kallenberg2021], Proposition 16.5 (ii): the number `Var (ξ_s ; |ξ_s| ≤ 1) + P(|ξ_s| > 1)`, for
the jump `ξ_s` at the time `s`, written with the intensity `μ` of the point process of jumps. The
law of `ξ_s` off `0` is `κ = μ({s} × ·)`, of mass at most `1`, and `P(ξ_s = 0) = 1 - κ 1`. With
`m = E (ξ_s ; |ξ_s| ≤ 1)`, the variance is `∫_{|x| ≤ 1} |x - m|² κ(dx) + (1 - κ {|x| ≤ 1}) |m|²`. -/
noncomputable def Measure.siteSpread (μ : Measure (ℝ≥0 × JumpVector E)) (s : ℝ≥0) : ℝ≥0∞ :=
  (∫⁻ x in {x : JumpVector E | ‖x.val‖ ≤ 1}, ‖x.val - μ.siteMean s‖ₑ ^ 2 ∂μ.marksOver {s}) +
    (1 - μ.marksOver {s} {x | ‖x.val‖ ≤ 1}) * ‖μ.siteMean s‖ₑ ^ 2 + μ.marksOver {s} {x | 1 < ‖x.val‖}

/-- [kallenberg2021], formula (3) of Chapter 16, made explicit: the condition on the intensity `μ`
of the jumps of a process with independent increments. Off the fixed sites,
`∫_0^t ∫ (|x|² ∧ 1) μ(ds dx) < ∞`. At the fixed sites,
`∑_{s ≤ t} (Var (ξ_s ; |ξ_s| ≤ 1) + P(|ξ_s| > 1)) < ∞`. This is the condition on `E η'` in the book;
the two parts are the conditions (ii) of Propositions 16.4 and 16.5. There is no mass at time `0`.
-/
structure Measure.IsJumpIntensity (μ : Measure (ℝ≥0 × JumpVector E)) : Prop where
  measure_zero : μ ({0} ×ˢ Set.univ) = 0
  lintegral_lt_top : ∀ t : ℝ≥0, ∫⁻ p in (Set.Ioc 0 t \ μ.fixedSites) ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ < ∞
  tsum_lt_top : ∀ t : ℝ≥0, ∑' s : ↥(μ.fixedSites ∩ Set.Ioc 0 t), μ.siteSpread s < ∞

end Jumps

end MeasureTheory

/-! ### Definitions: processes with independent increments -/

namespace ProbabilityTheory

section Regularity

variable {Ω E : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], start of Chapter 16: a process is continuous in probability if `X_s → X_t` in
probability as `s → t`, for every `t`. The time set is any topological space: later chapters use
intervals and `ℝ`. -/
def IsContinuousInProbability {T : Type*} [TopologicalSpace T] [EDist E] (X : T → Ω → E) (P : Measure Ω) : Prop :=
  ∀ t, TendstoInMeasure P X (𝓝 t) (X t)

/-- [kallenberg2021], Theorem 16.3: a process is right-continuous with left limits (rcll) in
probability: at every `t`, `X_s → X_t` in probability as `s ↓ t`, and `X_s` converges in probability
to some random variable as `s ↑ t`, `s < t`. At `t = 0` the second condition is empty. -/
structure IsCadlagInProbability [EDist E] [MeasurableSpace E] (X : ℝ≥0 → Ω → E) (P : Measure Ω) : Prop where
  tendsto_right : ∀ t, TendstoInMeasure P X (𝓝[>] t) (X t)
  exists_tendsto_left : ∀ t, ∃ Z : Ω → E, AEMeasurable Z P ∧ TendstoInMeasure P X (𝓝[<] t) Z

end Regularity

section JumpIntegrals

variable {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- [kallenberg2021], Theorems 16.2 and 16.3: the process `Z` is the integral
`Z_t = ∫_0^t ∫_{|x| ≤ 1} x (η - E η)(ds dx) + ∫_0^t ∫_{|x| > 1} x η(ds dx)`. Its paths are almost
surely right-continuous with left limits. For each `t`, `Z_t` is the limit in probability of the
elementary integrals, where one keeps the small jumps at finitely many fixed sites, and the jumps
with `|x| > r` at the other times; the finite set of sites increases, and `r → 0`. If there are no
fixed sites, this is the limit as `r → 0` of the processes `Y^r` of Proposition 16.4. At the fixed
sites a truncation `|x| > r` would not be enough. -/
structure IsCompensatedJumpIntegral (Z : ℝ≥0 → Ω → E) (η : Ω → Measure (ℝ≥0 × JumpVector E)) (P : Measure Ω) : Prop where
  isCadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ Z t ω
  tendstoInMeasure : ∀ t, TendstoInMeasure P
    (fun (q : Finset ℝ≥0 × ℝ) ω ↦
      compensatedJumpSum (η ω) (P.bind η) (approximatingJumps E (P.bind η).fixedSites q.1 q.2) t)
    (atTop ×ˢ 𝓝[>] 0) (Z t)

end JumpIntegrals

section Decompositions

variable {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}

/-- [kallenberg2021], Theorem 16.3 and Proposition 16.9: a continuous, centered Gaussian process
with independent increments, `0` at time `0`. The paths are continuous almost surely. -/
structure IsContinuousGaussianAdditive (G : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) : Prop where
  isGaussianProcess : IsGaussianProcess G P
  integral_eq_zero : ∀ t, ∫ ω, G t ω ∂P = 0
  continuous : ∀ᵐ ω ∂P, Continuous fun t ↦ G t ω
  hasIndepIncrements : HasIndepIncrements G P
  zero : ∀ᵐ ω ∂P, G 0 ω = 0

/-- [kallenberg2021], Theorem 16.2: the Lévy–Itô representation
`X_t = b t + σ B_t + ∫_0^t ∫_{|x| ≤ 1} x (η - E η)(ds dx) + ∫_0^t ∫_{|x| > 1} x η(ds dx)`, almost
surely for all `t`. Here `B` is a Brownian motion in `ℝᵈ`, `ν` is a Lévy measure, and `η` is a
Poisson process with intensity `λ ⊗ ν`, independent of `B`. -/
structure IsLevyItoRepresentation (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (b : EuclideanSpace ℝ (Fin d))
    (σ : Matrix (Fin d) (Fin d) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin d))) (B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d))
    (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (P : Measure Ω) : Prop where
  isLevyMeasure : ν.IsLevyMeasure
  isBrownianVec : IsBrownianVec B P
  isPoissonProcess : IsPoissonProcess η (levyIntensity ν) P
  indepFun : IndepFun (fun ω t ↦ B t ω) η P
  ae_eq : ∃ Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), IsCompensatedJumpIntegral Z η P ∧
    ∀ᵐ ω ∂P, ∀ t, X t ω = (t : ℝ) • b + Matrix.toEuclideanLin σ (B t ω) + Z t ω

/-- [kallenberg2021], Theorem 16.2, for processes in `ℝ₊ᵈ`: the representation
`X_t = a t + ∫_0^t ∫ x η(ds dx)`, almost surely for all `t`, where `(a, ν)` is a characteristic pair
on the orthant and `η` is a Poisson process with intensity `λ ⊗ ν`. The integrals exist. -/
structure IsOrthantLevyRepresentation (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (T : OrthantPair d)
    (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (P : Measure Ω) : Prop where
  isPoissonProcess : IsPoissonProcess η (levyIntensity T.levy) P
  integrable : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun p ↦ p.2.val) (Set.Ioc 0 t ×ˢ Set.univ) (η ω)
  ae_eq : ∀ᵐ ω ∂P, ∀ t, X t ω = (t : ℝ) • T.drift + ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂η ω

/-- [kallenberg2021], Theorem 16.3 (i), formula (2): the decomposition `X_t = b_t + G_t + Z_t` of a
process with independent increments, almost surely for all `t`. Here `b` is a function that is
right-continuous with left limits, `b_0 = 0`; `G` is a continuous, centered Gaussian process with
independent increments, `G_0 = 0`; `η` is an extended Poisson process, independent of `G`, whose
intensity satisfies (3); `Z_t` is the integral
`∫_0^t ∫_{|x| ≤ 1} x (η - E η)(ds dx) + ∫_0^t ∫_{|x| > 1} x η(ds dx)`; and `η` is the jump point
process of `X`. -/
structure IsAdditiveDecomposition (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (b : ℝ≥0 → EuclideanSpace ℝ (Fin d))
    (G Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d))))
    (P : Measure Ω) : Prop where
  isCadlag_drift : IsCadlag b
  drift_zero : b 0 = 0
  isContinuousGaussianAdditive : IsContinuousGaussianAdditive G P
  isExtendedPoissonProcess : IsExtendedPoissonProcess η P
  isJumpIntensity : (P.bind η).IsJumpIntensity
  indepFun : IndepFun (fun ω t ↦ G t ω) η P
  isCompensatedJumpIntegral : IsCompensatedJumpIntegral Z η P
  ae_eq : ∀ᵐ ω ∂P, ∀ t, X t ω = b t + G t ω + Z t ω
  ae_eq_jumpMeasure : ∀ᵐ ω ∂P, η ω = jumpMeasure X ω

/-- [kallenberg2021], Theorem 16.3 (ii): the representation `X_t = a_t + ∫_0^t ∫ x η(ds dx)` of a
non-decreasing process, almost surely for all `t`. Here `a` is a function in `ℝ₊ᵈ`, non-decreasing
in each coordinate and right-continuous with left limits, `a_0 = 0`, and `η` is an extended Poisson
process on `(0, ∞) × (ℝ₊ᵈ \ {0})` with `∫_0^t ∫ (|x| ∧ 1) E η(ds dx) < ∞`. The integrals exist. It
is not part of the definition that `η` is the jump point process of `X`; see
`exists_isMonotoneRepresentation_ne_and_not_ae_eq`. -/
structure IsMonotoneRepresentation (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (a : ℝ≥0 → EuclideanSpace ℝ (Fin d))
    (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))) (P : Measure Ω) : Prop where
  isCadlag_drift : IsCadlag a
  monotone_drift : ∀ s t, s ≤ t → a t - a s ∈ nonnegOrthant d
  drift_zero : a 0 = 0
  isExtendedPoissonProcess : IsExtendedPoissonProcess η P
  measure_zero : P.bind η ({0} ×ˢ Set.univ) = 0
  measure_compl_orthant : P.bind η {p | p.2.val ∉ nonnegOrthant d} = 0
  lintegral_lt_top : ∀ t : ℝ≥0, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min ‖p.2.val‖ₑ 1 ∂P.bind η < ∞
  integrable : ∀ᵐ ω ∂P, ∀ t, IntegrableOn (fun p ↦ p.2.val) (Set.Ioc 0 t ×ˢ Set.univ) (η ω)
  ae_eq : ∀ᵐ ω ∂P, ∀ t, X t ω = a t + ∫ p in Set.Ioc 0 t ×ˢ Set.univ, p.2.val ∂η ω

end Decompositions

section Truncation

variable {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E] {d : ℕ}

/-- [kallenberg2021], Proposition 16.5 (ii): the truncated variance
`Var (ξ ; |ξ| ≤ 1) = E |ξ 1 {|ξ| ≤ 1} - E (ξ ; |ξ| ≤ 1)|²` of a random vector. It is the trace of
the covariance matrix of `ξ 1 {|ξ| ≤ 1}`. The truncated mean `E (ξ ; |ξ| ≤ 1)` is
`truncMeanOf ξ P 1`. -/
noncomputable def unitTruncVariance (ξ : Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) : ℝ≥0∞ :=
  ∫⁻ ω, ‖{ω | ‖ξ ω‖ ≤ 1}.indicator ξ ω - Kallenberg.truncMeanOf ξ P 1‖ₑ ^ 2 ∂P

/-- [kallenberg2021], before Propositions 16.4 and 16.5: the law of a symmetrization `ξ - ξ'`, where
`ξ` and `ξ'` are independent with law `μ`. -/
noncomputable def symmetrizedLaw [MeasurableSpace E] (μ : Measure E) : Measure E := (μ.prod μ).map fun p ↦ p.1 - p.2

end Truncation

/-! ### Definitions: subordinators, stable processes, first passage -/

section Subordinators

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], after Theorem 16.2: a subordinator is a real Lévy process with `X_t ≥ 0`
almost surely, for every `t`. Nothing is assumed on the paths, as for `IsLevyProcess`. -/
structure IsSubordinator (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop extends IsLevyProcess X P where
  nonneg : ∀ t, ∀ᵐ ω ∂P, 0 ≤ X t ω

/-- [kallenberg2021], before Lemma 16.13: `X` is the subordinator `Y` killed at the time `ζ`, with
rate `q`. The paths of `Y` are almost surely non-decreasing and right-continuous, `ζ` is independent
of `Y` with `P(ζ > t) = e^{-q t}`, and almost surely `X_t = Y_t` for `t < ζ` and `X_t = ∞` for
`t ≥ ζ`. The rate `q = 0` is allowed: then `ζ = ∞` almost surely. -/
structure IsKilledSubordinator (X : ℝ≥0 → Ω → ℝ≥0∞) (Y : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (q : ℝ≥0) (P : Measure Ω) : Prop where
  isSubordinator : IsSubordinator Y P
  ae_monotone : ∀ᵐ ω ∂P, Monotone fun t ↦ Y t ω
  ae_isRightContinuous : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Y t ω
  aemeasurable : AEMeasurable ζ P
  measure_lt : ∀ t : ℝ≥0, P {ω | (t : ℝ≥0∞) < ζ ω} = ENNReal.ofReal (Real.exp (-(q * t)))
  indepFun : IndepFun ζ (fun ω t ↦ Y t ω) P
  ae_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ((t : ℝ≥0∞) < ζ ω → X t ω = ENNReal.ofReal (Y t ω)) ∧ (ζ ω ≤ t → X t ω = ∞)

/-- [kallenberg2021], before Lemma 16.13, with killing rate `0` allowed: an extended subordinator is
a subordinator killed at an independent exponential time, possibly infinite. The subordinator and
the time are on the given probability space. -/
def IsExtendedSubordinator (X : ℝ≥0 → Ω → ℝ≥0∞) (P : Measure Ω) : Prop :=
  ∃ (Y : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (q : ℝ≥0), IsKilledSubordinator X Y ζ q P

/-- [kallenberg2021], after Corollary 16.10: a process is self-similar if for every `r > 0` there is
an `s > 0` such that the processes `X_{r t}` and `s X_t` have the same law. -/
def IsSelfSimilar (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ r : ℝ≥0, 0 < r → ∃ s : ℝ, 0 < s ∧ IdentDistrib (fun ω t ↦ X (r * t) ω) (fun ω t ↦ s * X t ω) P P

/-- [kallenberg2021], before Corollary 16.11: a process is strictly `p`-stable if, for every
`r > 0`, the processes `X_{r t}` and `r^{1/p} X_t` have the same law. Meant for a Lévy process and
`p > 0`. -/
def IsStrictlyStable (X : ℝ≥0 → Ω → ℝ) (p : ℝ) (P : Measure Ω) : Prop :=
  ∀ r : ℝ≥0, 0 < r → IdentDistrib (fun ω t ↦ X (r * t) ω) (fun ω t ↦ (r : ℝ) ^ p⁻¹ * X t ω) P P

/-- [kallenberg2021], before Corollary 16.11: a process is weakly `p`-stable if, for every `r > 0`,
there is a `b` such that the processes `X_{r t}` and `r^{1/p} X_t + b t` have the same law. Meant
for a Lévy process and `p > 0`. -/
def IsWeaklyStable (X : ℝ≥0 → Ω → ℝ) (p : ℝ) (P : Measure Ω) : Prop :=
  ∀ r : ℝ≥0, 0 < r → ∃ b : ℝ, IdentDistrib (fun ω t ↦ X (r * t) ω) (fun ω t ↦ (r : ℝ) ^ p⁻¹ * X t ω + b * t) P P

/-- [kallenberg2021], Corollary 16.11 (ii): the measure with density `c₊ x^{-p-1}` on `(0, ∞)` and
`c₋ |x|^{-p-1}` on `(-∞, 0)`. -/
noncomputable def stableLevyMeasure (p : ℝ) (cpos cneg : ℝ≥0) : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal ((if 0 < x then (cpos : ℝ) else cneg) * |x| ^ (-p - 1))

/-- [kallenberg2021], Lemma 16.15: a compound Poisson process in `E` with characteristic measure
`ν`, started at `0`: a Lévy process with almost surely right-continuous paths with left limits, such
that `X_1` has the compound Poisson law of characteristic measure `ν`. Meant for a finite `ν`; a
mass at `0` has no effect. See `isCompoundPoissonProcess_of_isCompoundPoisson`. -/
structure IsCompoundPoissonProcess {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] (X : ℝ≥0 → Ω → E) (ν : Measure E)
    (P : Measure Ω) : Prop extends IsLevyProcess X P where
  isCadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω
  hasLaw_one : HasLaw (X 1) ν.compoundPoisson P

end Subordinators

end ProbabilityTheory
