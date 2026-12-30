/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.Order.Cadlag
public import Kallenberg.BrownianCalculus.DefinitionsBrownian
public import Kallenberg.Martingale.Definitions
public import Kallenberg.Brownian.Definitions
public import Kallenberg.Brownian.BridgeDefinitions
public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Exchangeability.Definitions

/-! # Increments and representations of processes

[kallenberg2021], 27.9, 27.10, 27.15. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-- The time interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

/-! ### Definitions -/

namespace ProbabilityTheory

section Increments

variable {Ω T E : Type*} {m : MeasurableSpace Ω} [PseudoMetricSpace T] [Preorder T]

/-- [kallenberg2021], before Proposition 27.9: the intervals `(s i, t i]` are disjoint and have the
same length `h`. Meant for `T = ℝ≥0` and `T = [0, 1]`, where `dist s t` is the length of `(s, t]`.
-/
structure IsDisjointEqualLength {n : ℕ} (s t : Fin n → T) (h : ℝ) : Prop where
  le : ∀ i, s i ≤ t i
  dist_eq : ∀ i, dist (s i) (t i) = h
  pairwise_disjoint : Pairwise fun i j ↦ Disjoint (Set.Ioc (s i) (t i)) (Set.Ioc (s j) (t j))

/-- [kallenberg2021], before Proposition 27.9: the increments of `X` over disjoint intervals of
equal length are exchangeable. It is stated for finite families of intervals, which is all one can
have in `[0, 1]`; for infinite families in `ℝ≥0` it follows, see `isExchangeable_increments_nat`. -/
def HasExchangeableIncrements [Sub E] [MeasurableSpace E] (X : T → Ω → E) (P : Measure Ω) : Prop :=
  ∀ (n : ℕ) (s t : Fin n → T) (h : ℝ), IsDisjointEqualLength s t h → IsExchangeable (fun i ω ↦ X (t i) ω - X (s i) ω) P

/-- [kallenberg2021], before Proposition 27.9: the increments of `X` over disjoint intervals of
equal length are contractable. The intervals are numbered in the order of time: with every numbering
allowed, one would get the exchangeable increments again, see
`hasExchangeableIncrements_iff_forall_isContractable`. -/
def HasContractableIncrements [Sub E] [MeasurableSpace E] (X : T → Ω → E) (P : Measure Ω) : Prop :=
  ∀ (n : ℕ) (s t : Fin n → T) (h : ℝ), IsDisjointEqualLength s t h → (∀ i j, i < j → t i ≤ s j) →
    IsContractable (fun i ω ↦ X (t i) ω - X (s i) ω) P

/-- [kallenberg2021], before Proposition 27.15: the increments of `X` over disjoint intervals of
equal length are rotatable. The orthogonal matrices act on the numbers of the intervals, not on the
space `E`. -/
def HasRotatableIncrements [AddCommGroup E] [Module ℝ E] [MeasurableSpace E] (X : T → Ω → E) (P : Measure Ω) : Prop :=
  ∀ (n : ℕ) (s t : Fin n → T) (h : ℝ), IsDisjointEqualLength s t h → IsRotatable (fun i ω ↦ X (t i) ω - X (s i) ω) P

variable [Zero T] [NormedAddCommGroup E] [MeasurableSpace E]

/-- [kallenberg2021], before Proposition 27.9: an exchangeable process on `ℝ≥0` or `[0, 1]`: it is
continuous in probability, `X_0 = 0` almost surely, and it has exchangeable increments. -/
structure IsExchangeableProcess (X : T → Ω → E) (P : Measure Ω) : Prop where
  zero : ∀ᵐ ω ∂P, X 0 ω = 0
  isContinuousInProbability : IsContinuousInProbability X P
  hasExchangeableIncrements : HasExchangeableIncrements X P

/-- [kallenberg2021], before Proposition 27.9: a contractable process on `ℝ≥0` or `[0, 1]`: it is
continuous in probability, `X_0 = 0` almost surely, and it has contractable increments. -/
structure IsContractableProcess (X : T → Ω → E) (P : Measure Ω) : Prop where
  zero : ∀ᵐ ω ∂P, X 0 ω = 0
  isContinuousInProbability : IsContinuousInProbability X P
  hasContractableIncrements : HasContractableIncrements X P

/-- [kallenberg2021], before Proposition 27.15: a rotatable process on `ℝ≥0` or `[0, 1]`: it is
continuous in probability, `X_0 = 0` almost surely, and it has rotatable increments. -/
structure IsRotatableProcess [NormedSpace ℝ E] (X : T → Ω → E) (P : Measure Ω) : Prop where
  zero : ∀ᵐ ω ∂P, X 0 ω = 0
  isContinuousInProbability : IsContinuousInProbability X P
  hasRotatableIncrements : HasRotatableIncrements X P

end Increments

section MixedLevy

variable {Ω E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- [kallenberg2021], Proposition 27.9 (iii): `X` is a mixed Lévy process: its law, on the space of
all functions `ℝ≥0 → E` with the product σ-field, is a mixture of laws of Lévy processes. The
mixture is over a probability space `(Λ, Q)`, with a law `κ a` that depends measurably on `a ∈ Λ`
and is the law of a Lévy process for every `a`. One cannot instead ask that `Q`-almost every point
of a measure `Q` on the space of laws be the law of a Lévy process: for `E = ℝᵈ` with `d ≥ 1` the
set of these laws is not measurable. For `E = ℝᵈ` the space `Λ` can be in any universe, see
`isMixedLevyProcess_of_kernel`. The process is required to be almost everywhere measurable, since
`Measure.map` has an arbitrary value otherwise. -/
def IsMixedLevyProcess {m : MeasurableSpace Ω} (X : ℝ≥0 → Ω → E) (P : Measure Ω) : Prop :=
  AEMeasurable (fun ω t ↦ X t ω) P ∧ ∃ (Λ : Type) (_ : MeasurableSpace Λ) (Q : Measure Λ) (κ : Kernel Λ (ℝ≥0 → E)), IsProbabilityMeasure Q ∧
    (∀ a, IsLevyProcess (fun (t : ℝ≥0) (x : ℝ≥0 → E) ↦ x t) (κ a)) ∧ P.map (fun ω t ↦ X t ω) = Q.bind κ

/-- [kallenberg2021], Proposition 27.9 (iv): `X` is conditionally a Lévy process, given the σ-field
`𝓘`: the conditional law of `X` given `𝓘` is the law `κ ω` of a Lévy process. For `E = ℝᵈ` it is the
same to ask for conditionally stationary and independent increments, as the book does, see
`isConditionallyLevyProcess_iff_hasCondStationaryIndepIncrements`. -/
structure IsConditionallyLevyProcess (𝓘 : MeasurableSpace Ω) {m : MeasurableSpace Ω} (X : ℝ≥0 → Ω → E) (P : Measure Ω) : Prop where
  le : 𝓘 ≤ m
  exists_law : ∃ κ : Ω → Measure (ℝ≥0 → E), Measurable[𝓘] κ ∧
    (∀ ω, IsLevyProcess (fun (t : ℝ≥0) (x : ℝ≥0 → E) ↦ x t) (κ ω)) ∧ HasConditionalLaw 𝓘 (fun ω t ↦ X t ω) κ P

/-- [kallenberg2021], before Proposition 27.9: `X` has conditionally stationary and independent
increments, given the σ-field `𝓘`, for every finite collection of successive intervals. The σ-field
`𝓘` is meant to be contained in the ambient one. -/
structure HasCondStationaryIndepIncrements (𝓘 : MeasurableSpace Ω) {m : MeasurableSpace Ω} (X : ℝ≥0 → Ω → E) (P : Measure Ω) :
    Prop where
  iCondIndepField : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), Monotone t →
    iCondIndepField 𝓘 (fun i : Fin n ↦ MeasurableSpace.comap (fun ω ↦ X (t i.succ) ω - X (t i.castSucc) ω) inferInstance) P
  stationary : ∀ (s h : ℝ≥0) (B : Set E), MeasurableSet B →
    P⟦(fun ω ↦ X (s + h) ω - X s ω) ⁻¹' B | 𝓘⟧ =ᵐ[P] P⟦(fun ω ↦ X h ω - X 0 ω) ⁻¹' B | 𝓘⟧

end MixedLevy

section Drivers

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], Theorem 27.10: a Brownian bridge in a Euclidean space: the coordinates are
independent, as processes on `[0, 1]`, and are real Brownian bridges. Compare `IsBrownianVec`. -/
structure IsBrownianBridgeVec {ι : Type*} (B : I → Ω → EuclideanSpace ℝ ι) (P : Measure Ω) : Prop where
  isBrownianBridgeReal : ∀ i, IsBrownianBridgeReal (fun t ω ↦ B t ω i) P
  iIndepFun : iIndepFun (fun i ω (t : I) ↦ B t ω i) P

/-- [kallenberg2021], Proposition 27.15 (ii): a real Brownian motion on the time interval `[0, 1]`:
a centered Gaussian process with covariance `min s t`, almost surely with continuous paths. Compare
`IsBrownianBridgeReal`. -/
structure IsBrownianRealOnUnitInterval (B : I → Ω → ℝ) (P : Measure Ω) : Prop where
  isGaussianProcess : IsGaussianProcess B P
  integral_eval : ∀ t, ∫ ω, B t ω ∂P = 0
  covariance_eval : ∀ s t : I, cov[B s, B t; P] = min (s : ℝ) t
  cont : ∀ᵐ ω ∂P, Continuous (B · ω)

/-- [kallenberg2021], Proposition 27.15 (ii): a Brownian motion in a Euclidean space on the time
interval `[0, 1]`: the coordinates are independent, as processes, and are real Brownian motions on
`[0, 1]`. Compare `IsBrownianVec`. -/
structure IsBrownianVecOnUnitInterval {ι : Type*} (B : I → Ω → EuclideanSpace ℝ ι) (P : Measure Ω) : Prop where
  isBrownianReal : ∀ i, IsBrownianRealOnUnitInterval (fun t ω ↦ B t ω i) P
  iIndepFun : iIndepFun (fun i ω (t : I) ↦ B t ω i) P

/-- [kallenberg2021], Proposition 27.15 (i): the vectors `ζ n` in `ℝᵈ` are such that all the
coordinates `ζ n k`, for all `n` and `k` together, are independent with the law `N(0, 1)`. -/
structure IsStandardGaussianSequence {d : ℕ} (ζ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) : Prop where
  hasLaw : ∀ n k, HasLaw (fun ω ↦ ζ n ω k) (gaussianReal 0 1) P
  iIndepFun : iIndepFun (fun (p : ℕ × Fin d) ω ↦ ζ p.1 ω p.2) P

/-- [kallenberg2021], Proposition 27.15: `X_t = σ G_t` almost surely, for every index `t`, where `σ`
is a random `d × d` matrix that is independent of the whole family `G`. Here `G` is a sequence of
Gaussian vectors, or a Brownian motion. -/
structure IsIndepMatrixTransform {T : Type*} {d : ℕ} (X : T → Ω → EuclideanSpace ℝ (Fin d)) (σ : Ω → Matrix (Fin d) (Fin d) ℝ)
    (G : T → Ω → EuclideanSpace ℝ (Fin d)) (P : Measure Ω) : Prop where
  measurable : Measurable σ
  indepFun : IndepFun σ (fun ω t ↦ G t ω) P
  ae_eq : ∀ t, ∀ᵐ ω ∂P, X t ω = Matrix.toEuclideanLin (σ ω) (G t ω)

end Drivers

section BridgeJump

/-- [kallenberg2021], formula (11) of Chapter 27 and Lemma 27.11: the partial sum
`∑_{j < n} β_j (1 {τ_j ≤ t} - t)`, for jumps `β_j` at the times `τ_j ∈ [0, 1]`, centered for uniform
times. -/
noncomputable def centeredJumpSum {E : Type*} [AddCommGroup E] [Module ℝ E] (β : ℕ → E) (τ : ℕ → I) (n : ℕ) (t : I) : E :=
  ∑ j ∈ Finset.range n, ((Set.Iic t).indicator (fun _ ↦ (1 : ℝ)) (τ j) - t) • β j

/-- [kallenberg2021], formula (12) of Chapter 27: the measure `σ² δ_0 + ∑_j β_j² δ_{β_j}` on `ℝ`. A
term with `β_j = 0` is `0`. -/
noncomputable def bridgeJumpMeasure (σ : ℝ) (β : ℕ → ℝ) : Measure ℝ :=
  ENNReal.ofReal (σ ^ 2) • Measure.dirac 0 + Measure.sum fun j ↦ ENNReal.ofReal (β j ^ 2) • Measure.dirac (β j)

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], Theorem 27.10, for `d = 1`: the random variables in formula (11). `B` is a
Brownian bridge, the times `τ_j` are independent and uniform on `[0, 1]`, and `∑ β_j² < ∞` almost
surely. The bridge `B`, the sequence `τ` and the group `(α, σ, β)` of the coefficients are
independent. Nothing is said of the dependence between the coefficients `α, σ, β_0, β_1, …`, nor of
the sign of `σ`. -/
structure IsBridgeJumpSystem (α σ : Ω → ℝ) (β : ℕ → Ω → ℝ) (B : I → Ω → ℝ) (τ : ℕ → Ω → I) (P : Measure Ω) : Prop where
  measurable_drift : Measurable α
  measurable_diffusion : Measurable σ
  measurable_jump : ∀ j, Measurable (β j)
  isBrownianBridgeReal : IsBrownianBridgeReal B P
  isUniformFamily : IsUniformFamily τ P
  indepFun_bridge_times : IndepFun (fun ω t ↦ B t ω) (fun ω j ↦ τ j ω) P
  indepFun_coefficients : IndepFun (fun ω ↦ (α ω, σ ω, fun j ↦ β j ω)) (fun ω ↦ (fun t ↦ B t ω, fun j ↦ τ j ω)) P
  ae_summable : ∀ᵐ ω ∂P, Summable fun j ↦ β j ω ^ 2

/-- [kallenberg2021], formula (11) of Chapter 27, for `d = 1`:
`X_t = α t + σ B_t + ∑_j β_j (1 {τ_j ≤ t} - t)`, almost surely for all `t ∈ [0, 1]`, where the
series converges uniformly in `t`. -/
structure IsBridgeJumpRepresentation (X : I → Ω → ℝ) (α σ : Ω → ℝ) (β : ℕ → Ω → ℝ) (B : I → Ω → ℝ) (τ : ℕ → Ω → I) (P : Measure Ω) :
    Prop extends IsBridgeJumpSystem α σ β B τ P where
  ae_tendstoUniformly : ∀ᵐ ω ∂P, TendstoUniformly
    (fun n (t : I) ↦ α ω * t + σ ω * B t ω + centeredJumpSum (fun j ↦ β j ω) (fun j ↦ τ j ω) n t) (fun t ↦ X t ω) atTop

/-- [kallenberg2021], Theorem 27.10 in `ℝᵈ`: the random variables in formula (11). The coefficient
`σ` is a random `d × d` matrix, and `B` is a Brownian bridge in `ℝᵈ`; the vectors `β_j` satisfy
`∑ |β_j|² < ∞`. The rest is as in `IsBridgeJumpSystem`. -/
structure IsBridgeJumpSystemVec {d : ℕ} (α : Ω → EuclideanSpace ℝ (Fin d)) (σ : Ω → Matrix (Fin d) (Fin d) ℝ)
    (β : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : I → Ω → EuclideanSpace ℝ (Fin d)) (τ : ℕ → Ω → I) (P : Measure Ω) : Prop where
  measurable_drift : Measurable α
  measurable_diffusion : Measurable σ
  measurable_jump : ∀ j, Measurable (β j)
  isBrownianBridgeVec : IsBrownianBridgeVec B P
  isUniformFamily : IsUniformFamily τ P
  indepFun_bridge_times : IndepFun (fun ω t ↦ B t ω) (fun ω j ↦ τ j ω) P
  indepFun_coefficients : IndepFun (fun ω ↦ (α ω, σ ω, fun j ↦ β j ω)) (fun ω ↦ (fun t ↦ B t ω, fun j ↦ τ j ω)) P
  ae_summable : ∀ᵐ ω ∂P, Summable fun j ↦ ‖β j ω‖ ^ 2

/-- [kallenberg2021], formula (11) of Chapter 27, in `ℝᵈ`:
`X_t = t α + σ B_t + ∑_j (1 {τ_j ≤ t} - t) β_j`, almost surely for all `t ∈ [0, 1]`, with a random
matrix `σ`, where the series converges uniformly in `t`. -/
structure IsBridgeJumpRepresentationVec {d : ℕ} (X : I → Ω → EuclideanSpace ℝ (Fin d)) (α : Ω → EuclideanSpace ℝ (Fin d))
    (σ : Ω → Matrix (Fin d) (Fin d) ℝ) (β : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (B : I → Ω → EuclideanSpace ℝ (Fin d)) (τ : ℕ → Ω → I)
    (P : Measure Ω) : Prop extends IsBridgeJumpSystemVec α σ β B τ P where
  ae_tendstoUniformly : ∀ᵐ ω ∂P, TendstoUniformly
    (fun n (t : I) ↦ (t : ℝ) • α ω + Matrix.toEuclideanLin (σ ω) (B t ω) + centeredJumpSum (fun j ↦ β j ω) (fun j ↦ τ j ω) n t)
    (fun t ↦ X t ω) atTop

end BridgeJump

end ProbabilityTheory
