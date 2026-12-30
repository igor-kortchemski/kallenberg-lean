/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsHarris
public import Kallenberg.LocalTime.DefinitionsAdditiveFunctional
public import Kallenberg.StochasticEquations.Definitions
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Definitions: clocks, diffusions on an interval, scale functions, boundary points and speed measures

[kallenberg2021], 33.1 to 33.19. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology ZeroAtInfty

/-! ### Definitions: singular sets, clocks with values in `[0, ∞]` -/

/-- [kallenberg2021], before Lemma 33.2: the singular set `S_ν = {x ; ν(x-, x+) = ∞}` of a measure
`ν`: the points all of whose neighborhoods have infinite mass. For a real function `σ`, the set
`S_σ` of the book is that of the measure with density `σ⁻²`, see `reciprocalSquareMeasure`. -/
def MeasureTheory.Measure.singularitySet {S : Type*} [TopologicalSpace S] [MeasurableSpace S] (ν : Measure S) : Set S :=
  {x | ∀ U ∈ 𝓝 x, ν U = ∞}

namespace MeasureTheory

/-- [kallenberg2021], before Theorem 33.1: the measure `σ⁻²(y) dy` on `ℝ`. The inverse is that of
`[0, ∞]`: the density is `∞` where `σ = 0`. The set `S_σ` of the book is
`(reciprocalSquareMeasure σ).singularitySet`. Meant for measurable `σ`. -/
noncomputable def reciprocalSquareMeasure (σ : ℝ → ℝ) : Measure ℝ := volume.withDensity fun y ↦ (‖σ y‖ₑ ^ 2)⁻¹

section Clocks

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- [kallenberg2021], before Lemma 33.2 and before Theorem 33.9: `L` is a jointly continuous local
time of the process `X`, for the clock `t`: almost surely it is nonnegative, continuous in the level
and the time together, and `∫_0^t 1_B(X_s) ds = ∫_B L_t^y dy`. The level comes first in `L y t ω`.
For a Brownian motion, with any initial law, this is the local time of Tanaka's formula. It is
`IsOccupationDensityField` for one process, see `Kallenberg.isOccupationDensityField_iff_forall`. -/
structure IsContinuousOccupationDensity (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (L : ℝ → ℝ≥0 → Ω → ℝ) : Prop where
  ae_nonneg : ∀ᵐ ω ∂P, ∀ y t, 0 ≤ L y t ω
  ae_continuous : ∀ᵐ ω ∂P, Continuous fun p : ℝ × ℝ≥0 ↦ L p.1 p.2 ω
  ae_map_eq_withDensity : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    (lebesgueNNReal.restrict (Set.Iic t)).map (fun s ↦ X s ω) = volume.withDensity fun y ↦ ENNReal.ofReal (L y t ω)

/-- [kallenberg2021], formula (4) of Chapter 33: the additive functional `A_s = ∫ L_s^x ν(dx)`, in
`[0, ∞]`, for a local time `L` and a measure `ν` on `ℝ`. It can jump from a finite value to `∞`. -/
noncomputable def levelClock (ν : Measure ℝ) (L : ℝ → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (L y s ω) ∂ν

/-- [kallenberg2021], before Theorem 33.9. The process is `X_t = B_{σ_t}`, where
`σ_t = inf {s ≥ 0 ; A_s > t}` is the right-continuous inverse of the clock `A` with values in
`[0, ∞]`. If `A` never exceeds `t`, then `σ_t = ⊤` and the value is `B 0`. For the local-time clock
of Brownian motion and a measure `ν ≠ 0`, this has probability zero. For a nondecreasing clock,
taking the infimum over `s > 0` gives the same inverse. -/
noncomputable def clockChangedProcess (A : ℝ≥0 → Ω → ℝ≥0∞) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  B ((inverseRate A (t : ℝ≥0∞) ω).untopD 0) ω

end Clocks

/-! ### Definitions: hitting times of paths -/

/-- [kallenberg2021], before Theorem 33.7: the hitting time `τ_y = inf {t ≥ 0 ; x_t = y}` of the
state `y` by the path `x`, equal to `⊤` if there is no such time. -/
noncomputable def firstHitTime {S : Type*} (y : S) (x : ℝ≥0 → S) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | x t = y})

/-- [kallenberg2021], before Theorem 33.7: the time `τ_{a,b} = τ_a ∧ τ_b`. For a continuous path in
the real or the extended line, started in `[a, b]` with `a ≤ b`, it is the exit time of the open
interval. -/
noncomputable def firstHitTimePair {S : Type*} (a b : S) (x : ℝ≥0 → S) : WithTop ℝ≥0 := min (firstHitTime a x) (firstHitTime b x)

/-- The endpoints, in the extended line, of an interval `I` of `ℝ` which is not reduced to a point:
the points of the closure of `I` that are not interior. -/
def intervalEndpoints (I : Set ℝ) : Set EReal := closure ((↑) '' I) \ (↑) '' interior I

end MeasureTheory

/-! ### Definitions: diffusions in an interval, scale functions -/

namespace ProbabilityTheory

/-- [kallenberg2021], before Theorem 33.7: `P`, `x ↦ P_x`, is a diffusion in the interval `I`: a
continuous strong Markov process with values in `I`, which can only terminate at an endpoint outside
`I`. The paths are in the extended line. Under `P_x` the path starts at `x`; for `x ∈ I` it stays in
the closure of `I`; and every `x ∉ I` is absorbing. The strong Markov property is asked at all
optional times of the right-continuous filtration of the paths, for which optional and weakly
optional times are the same. The states outside the closure of `I` play no role. An accessible,
absorbing endpoint can be counted in `I` or not: the laws are the same. -/
structure IsDiffusion (I : Set ℝ) (P : Kernel EReal (ContinuousPath EReal)) : Prop where
  ordConnected : I.OrdConnected
  isMarkovKernel : IsMarkovKernel P
  ae_eval_zero : ∀ x, ∀ᵐ ω ∂P x, ω.1 0 = x
  ae_mem_closure : ∀ x ∈ I, ∀ᵐ ω ∂P (x : EReal), ∀ t, ω.1 t ∈ closure ((↑) '' I : Set EReal)
  ae_eq_of_notMem : ∀ x ∉ ((↑) '' I : Set EReal), ∀ᵐ ω ∂P x, ∀ t, ω.1 t = x
  hasStrongMarkovAt : ∀ (x : EReal) (τ : ContinuousPath EReal → WithTop ℝ≥0) (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ),
    HasStrongMarkovAt (fun t (ω : ContinuousPath EReal) ↦ ω.1 t) (P.map Subtype.val) τ hτ.ambientSpace (P x)

/-- [kallenberg2021], before Theorem 33.7. A diffusion `P` in `I` is regular if `I` has nonempty
interior and `P_x {τ_y < ∞} > 0` for every interior point `x` and every `y ∈ I`. An endpoint in `I`
is then accessible. -/
structure IsRegularDiffusion (I : Set ℝ) (P : Kernel EReal (ContinuousPath EReal)) : Prop extends IsDiffusion I P where
  nonempty_interior : (interior I).Nonempty
  measure_firstHitTime_ne_zero : ∀ x ∈ interior I, ∀ y ∈ I, P (x : EReal) {ω | firstHitTime (y : EReal) ω.1 < ⊤} ≠ 0

/-- [kallenberg2021], Theorem 33.7 (i): the process `p(X^{τ_{a,b}})`, for a real function `p` on
`[a, b]`. The state is projected on `[a, b]`, which changes nothing for a path started in `[a, b]`,
so that the values of `p` outside `[a, b]` play no role. -/
noncomputable def scaledExitProcess (p : ℝ → ℝ) (a b : ℝ) (t : ℝ≥0) (ω : ContinuousPath EReal) : ℝ :=
  p (max a (min b (stoppedProcess (fun s (ω : ContinuousPath EReal) ↦ ω.1 s) (fun ω ↦ firstHitTimePair (a : EReal) b ω.1) t ω).toReal))

/-- [kallenberg2021], Theorem 33.7 (i): `p` is a scale function of the diffusion `P` in `I`: it is
continuous and strictly increasing on `I`, and `p(X^{τ_{a,b}})` is a martingale under `P_x` for all
`a ≤ x ≤ b` with `a, b ∈ I`. The values of `p` outside `I` play no role. -/
structure IsScaleFunction (I : Set ℝ) (P : Kernel EReal (ContinuousPath EReal)) (p : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn p I
  strictMonoOn : StrictMonoOn p I
  martingale : ∀ a ∈ I, ∀ b ∈ I, ∀ x ∈ Set.Icc a b, Martingale (scaledExitProcess p a b) (Filtration.pathRightCont Continuous) (P (x : EReal))

/-- [kallenberg2021], after Theorem 33.7: the diffusion `P` in `I` is on a natural scale: its scale
function can be chosen to be linear, that is, the identity is a scale function. -/
def IsOnNaturalScale (I : Set ℝ) (P : Kernel EReal (ContinuousPath EReal)) : Prop := IsScaleFunction I P id

/-- [kallenberg2021], before Lemma 33.8: the mean exit time `h_{a,b}(x) = E_x τ_{a,b}`, in `[0, ∞]`.
The points `a` and `b` can be endpoints of the interval outside it, also infinite. -/
noncomputable def meanExitTime (P : Kernel EReal (ContinuousPath EReal)) (a b : EReal) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, timeToENNReal (firstHitTimePair a b ω.1) ∂P (x : EReal)

/-! ### Definitions: boundary points -/

/-- [kallenberg2021], after Lemma 33.11: the state `e` is absorbing: `X ≡ e` almost surely under
`P_e`. For a diffusion in `I` every `e ∉ I` is absorbing. -/
def IsAbsorbingPoint (P : Kernel EReal (ContinuousPath EReal)) (e : EReal) : Prop := ∀ᵐ ω ∂P e, ∀ t, ω.1 t = e

/-- [kallenberg2021], after Lemma 33.11: the state `e` is reflecting: almost surely under `P_e`, the
set `{t ; X_t = e}` has no interior point. Meant for an endpoint `e`. -/
def IsReflectingPoint (P : Kernel EReal (ContinuousPath EReal)) (e : EReal) : Prop := ∀ᵐ ω ∂P e, interior {t : ℝ≥0 | ω.1 t = e} = ∅

/-- [kallenberg2021], after Lemma 33.11. A point `e` of the extended line is accessible if it is
reached in finite time with positive probability from some interior point of `I`. An endpoint is
inaccessible if it is not accessible. -/
def IsAccessiblePoint (I : Set ℝ) (P : Kernel EReal (ContinuousPath EReal)) (e : EReal) : Prop :=
  ∃ x ∈ interior I, P (x : EReal) {ω | firstHitTime e ω.1 < ⊤} ≠ 0

/-- [kallenberg2021], formula (20) of Chapter 33: `e` is an entrance boundary of the diffusion `P`
in `I`: an inaccessible endpoint such that, for every interior point `x`, `inf_y P_y {τ_x ≤ r} > 0`
for some `r`, where `y` ranges over the interior points between `x` and `e`. The book writes it for
a right endpoint, as a limit for `r → ∞` of an expression that is nondecreasing in `r`. -/
structure IsEntranceBoundary (I : Set ℝ) (P : Kernel EReal (ContinuousPath EReal)) (e : EReal) : Prop where
  mem_intervalEndpoints : e ∈ intervalEndpoints I
  not_isAccessiblePoint : ¬ IsAccessiblePoint I P e
  exists_iInf_pos : ∀ x ∈ interior I, ∃ r : ℝ≥0,
    0 < ⨅ y ∈ {y ∈ interior I | (y : EReal) ∈ Set.Ioo (min (x : EReal) e) (max (x : EReal) e)},
      P (y : EReal) {ω | firstHitTime (x : EReal) ω.1 ≤ r}

/-- [kallenberg2021], Theorem 33.13: the interval `Ī`, made of `I` and of the entrance boundaries of
the diffusion `P` in `I`, as a set in the extended line. -/
def withEntranceBoundaries (I : Set ℝ) (P : Kernel EReal (ContinuousPath EReal)) : Set EReal := (↑) '' I ∪ {e | IsEntranceBoundary I P e}

/-! ### Definitions: time changes and speed measures -/

/-- [kallenberg2021], Theorem 33.9: the diffusion `P` in `I` is a time-changed Brownian motion based
on the measure `ν` on `ℝ`. The measure is `0` outside the closure of `I`, and `ν [a, b] ∈ (0, ∞)`
for `a < b` in the interior of `I`. For every finite `x` in the closure of `I`, `P_x` is the law of
`B ∘ σ`, for a Brownian motion `B` started at `x`, with local time `L`, and the inverse `σ` of the
clock `A = ∫ L^y ν(dy)`. The equality is one of laws: on the space of `X` itself there may be no
Brownian motion. The family `W` of the laws of Brownian motion exists and is unique, `L` exists and
is almost surely unique. No separate condition is imposed on the mass of an absorbing endpoint, but
the equality of laws can itself force the mass `∞` there; compare `IsSpeedMeasure`. -/
structure IsTimeChangeMeasure (I : Set ℝ) (P : Kernel EReal (ContinuousPath EReal)) (ν : Measure ℝ) : Prop where
  measure_compl_closure : ν (closure I)ᶜ = 0
  measure_Icc : ∀ a ∈ interior I, ∀ b ∈ interior I, a < b → 0 < ν (Set.Icc a b) ∧ ν (Set.Icc a b) < ∞
  map_eq : ∀ (W : Kernel ℝ (ContinuousPath ℝ)) (L : ℝ → ℝ≥0 → ContinuousPath ℝ → ℝ), IsRealBrownianFamily W → IsOccupationDensityField W L →
    ∀ x ∈ closure I, (P (x : EReal)).map Subtype.val =
      (W x).map fun ω t ↦ (clockChangedProcess (levelClock ν L) (fun s ω ↦ ω.1 s) t ω : EReal)

/-- [kallenberg2021], Theorem 33.9. The measure `ν` is a speed measure of `P` in `I` if `P` is a
Brownian time change based on `ν` and `ν {e} = ∞` for every finite absorbing endpoint `e`, whether
or not `e` belongs to `I`. For uniqueness, see `Kallenberg.exists_isTimeChangeMeasure_ne` for an
example in which the time-change law alone leaves the mass at an absorbing endpoint undetermined. -/
structure IsSpeedMeasure (I : Set ℝ) (P : Kernel EReal (ContinuousPath EReal)) (ν : Measure ℝ) : Prop extends IsTimeChangeMeasure I P ν where
  measure_singleton : ∀ e ∈ closure I \ interior I, IsAbsorbingPoint P (e : EReal) → ν {e} = ∞

/-- [kallenberg2021], formula (13) of Chapter 33: the Green function
`g_{a,b}(x, y) = 2 (x ∧ y - a)(b - x ∨ y) / (b - a)` of the interval `(a, b)`, in `[0, ∞]`, and its
limits `2 (b - x ∨ y)` for `a = -∞`, `2 (x ∧ y - a)` for `b = ∞`, and `∞` if both are infinite.
Meant for `x ∈ [a, b]`; it is `0` for `y ∉ [a, b]`. -/
noncomputable def intervalGreenFunction (a b : EReal) (x y : ℝ) : ℝ≥0∞ :=
  if a = ⊥ then if b = ⊤ then ∞ else ENNReal.ofReal (2 * (b.toReal - max x y))
  else if b = ⊤ then ENNReal.ofReal (2 * (min x y - a.toReal))
  else ENNReal.ofReal (2 * (min x y - a.toReal) * (b.toReal - max x y) / (b.toReal - a.toReal))

/-! ### Definitions: recurrence, ergodicity, invariant laws -/

/-- [kallenberg2021], before Theorem 33.14: the diffusion `P` in `I` is recurrent: every state of
`I` is reached almost surely from every state of `I`. The chapter does not write the definition;
this is the property established in the proof of Theorem 33.15. -/
def IsRecurrentDiffusion (I : Set ℝ) (P : Kernel EReal (ContinuousPath EReal)) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ∀ᵐ ω ∂P (x : EReal), firstHitTime (y : EReal) ω.1 < ⊤

/-- [kallenberg2021], before Theorem 33.15. The diffusion `P` in `I` is null-recurrent if it is
recurrent and `P_x {X_t ∈ K} → 0` as `t → ∞` for every compact set `K ⊆ I` and every `x ∈ I`. This
condition is invariant under changes of scale. For a regular, recurrent diffusion on a natural
scale, it is equivalent to `|X_t| → ∞` in probability from every `x ∈ I`, as in [kallenberg2021].
See `Kallenberg.isNullRecurrentDiffusion_iff_tendsto`. -/
structure IsNullRecurrentDiffusion (I : Set ℝ) (P : Kernel EReal (ContinuousPath EReal)) : Prop where
  isRecurrentDiffusion : IsRecurrentDiffusion I P
  tendsto_measure_compact : ∀ x ∈ I, ∀ K ⊆ I, IsCompact K → Tendsto (fun t : ℝ≥0 ↦ P (x : EReal) {ω | ω.1 t ∈ ((↑) '' K : Set EReal)}) atTop (𝓝 0)

/-- [kallenberg2021], before Theorem 33.15: the diffusion `P` in `I` is positive-recurrent: it is
recurrent and not null-recurrent. -/
structure IsPositiveRecurrentDiffusion (I : Set ℝ) (P : Kernel EReal (ContinuousPath EReal)) : Prop where
  isRecurrentDiffusion : IsRecurrentDiffusion I P
  not_isNullRecurrentDiffusion : ¬ IsNullRecurrentDiffusion I P

/-- The notion of `ν`-ergodicity before Theorem 33.15 of [kallenberg2021] is used for diffusions on
a natural scale. The diffusion `P` is `ν`-ergodic in `I` if it is recurrent and, for every `x ∈ I`,
the expectations under `P_x` of bounded continuous functions of the real value of `X_t` converge to
their integrals against `ν / ν I`. If `I` is nonempty and the `P_x` are probability measures, this
forces `0 < ν I < ∞`. -/
structure IsErgodicDiffusion (I : Set ℝ) (P : Kernel EReal (ContinuousPath EReal)) (ν : Measure ℝ) : Prop where
  isRecurrentDiffusion : IsRecurrentDiffusion I P
  tendsto_integral : ∀ x ∈ I, ∀ f : BoundedContinuousFunction ℝ ℝ,
    Tendsto (fun t : ℝ≥0 ↦ ∫ ω, f (ω.1 t).toReal ∂P (x : EReal)) atTop (𝓝 (∫ y, f y ∂((ν I)⁻¹ • ν)))

/-- [kallenberg2021], Lemma 33.18: `π` is an invariant distribution of the diffusion `P` in `I`: a
probability measure carried by `I`, which is invariant for the laws of `X_t`, for every `t`. The
states outside `I`, which are absorbing by convention, are excluded. -/
structure IsInvariantDiffusionLaw (I : Set ℝ) (P : Kernel EReal (ContinuousPath EReal)) (π : Measure ℝ) : Prop where
  measure_compl : π Iᶜ = 0
  isInvariantLaw : IsInvariantLaw (fun t ↦ P.map fun ω ↦ ω.1 t) (π.map fun y : ℝ ↦ (y : EReal))

/-! ### Definitions: independent pairs of Feller processes -/

/-- [kallenberg2021], Lemma 33.16: the pair `(x, y)` of two states of `S ∪ {∞}` and `S' ∪ {∞}`, as a
state of `(S × S') ∪ {∞}`. It is `∞` as soon as `x` or `y` is. -/
def _root_.OnePoint.prodMk {S S' : Type*} (x : OnePoint S) (y : OnePoint S') : OnePoint (S × S') :=
  x.elim OnePoint.infty fun a ↦ y.elim OnePoint.infty fun b ↦ ((a, b) : S × S')

/-- [kallenberg2021], Lemma 33.16: `T` is the product of the semigroups `T₁` on `C₀(S)` and `T₂` on
`C₀(S')`: `T_t (f ⊗ g) = T₁_t f ⊗ T₂_t g`. The function `f ⊗ g` is given as an element `h` of
`C₀(S × S')`. -/
def IsProductSemigroup {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S'] (T₁ : ℝ≥0 → C₀(S, ℝ) →L[ℝ] C₀(S, ℝ))
    (T₂ : ℝ≥0 → C₀(S', ℝ) →L[ℝ] C₀(S', ℝ)) (T : ℝ≥0 → C₀(S × S', ℝ) →L[ℝ] C₀(S × S', ℝ)) : Prop :=
  ∀ t (f : C₀(S, ℝ)) (g : C₀(S', ℝ)) (h : C₀(S × S', ℝ)), (∀ p, h p = f p.1 * g p.2) → ∀ p, T t h p = T₁ t f p.1 * T₂ t g p.2

end ProbabilityTheory
