/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProductMeasure
public import Kallenberg.Measure.LocallyFinite
public import Kallenberg.InfinitelyDivisible.Definitions
public import Kallenberg.Martingale.Definitions
public import Kallenberg.Markov.Definitions
public import Kallenberg.Markov.PathSpaceDefinitions
public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.Brownian.Definitions

/-! # Pure jump-type processes and rate kernels: definitions

[kallenberg2021], 13.1 to 13.16. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u

/-! ### Definitions: paths of pure jump type, jump times -/

namespace MeasureTheory

section Paths

variable {S : Type*}

/-- [kallenberg2021], start of Chapter 13: a path is of pure jump type if it is right-continuous,
and constant apart from isolated jumps. Here: just after every time `t` it keeps the value `x t`,
and just before every time `t` it is constant. No topology on `S` is used. Jumps cannot accumulate
at a finite time. At `t = 0` the second condition is empty. -/
structure IsPureJumpPath (x : ℝ≥0 → S) : Prop where
  eventually_right : ∀ t, ∀ᶠ s in 𝓝[>] t, x s = x t
  eventually_left : ∀ t, ∃ a, ∀ᶠ s in 𝓝[<] t, x s = a

/-- Constant paths are of pure jump type. -/
example (a : S) : IsPureJumpPath fun _ : ℝ≥0 ↦ a :=
  ⟨fun _ ↦ .of_forall fun _ ↦ rfl, fun _ ↦ ⟨a, .of_forall fun _ ↦ rfl⟩⟩

/-- The first time after `s` at which the path `x` differs from `x s`, as an infimum, equal to `⊤`
if there is none. -/
noncomputable def nextJump (x : ℝ≥0 → S) (s : ℝ≥0) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | s < t ∧ x t ≠ x s})

/-- [kallenberg2021], start of Chapter 13: the jump times `τ_n` of a path, with `τ_0 = 0`, and
`τ_n = ⊤` if there are fewer than `n` jumps. Meant for paths of pure jump type. -/
noncomputable def jumpTime (x : ℝ≥0 → S) : ℕ → WithTop ℝ≥0
  | 0 => 0
  | n + 1 => WithTop.recTopCoe (C := fun _ ↦ WithTop ℝ≥0) ⊤ (nextJump x) (jumpTime x n)

/-- A time in `WithTop ℝ≥0`, read as an element of `[0, ∞]`, for sums and expectations. -/
noncomputable def timeToENNReal : WithTop ℝ≥0 → ℝ≥0∞ :=
  WithTop.recTopCoe (C := fun _ ↦ ℝ≥0∞) ∞ fun t ↦ (t : ℝ≥0∞)

example : timeToENNReal ⊤ = ∞ := rfl

example (t : ℝ≥0) : timeToENNReal t = t := rfl

/-- [kallenberg2021], before Theorem 13.13: the first exit time `γ_j = inf {t > 0 ; x t ≠ j}`. -/
noncomputable def exitTime (j : S) (x : ℝ≥0 → S) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | 0 < t ∧ x t ≠ j})

/-- [kallenberg2021], before Theorem 13.13: the recurrence time `τ_j = inf {t > γ_j ; x t = j}`,
equal to `⊤` if there is no such time, in particular if `γ_j = ⊤`. For a path of pure jump type
started outside `j`, `γ_j = 0` and `τ_j` is the first time of a visit to `j`. -/
noncomputable def returnTime (j : S) (x : ℝ≥0 → S) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | exitTime j x < t ∧ x t = j})

variable (S) in
/-- [kallenberg2021], start of Chapter 13: the canonical path space `Ω`, made of all paths of pure
jump type. For a measurable space `S`, its σ-field is the trace of the product σ-field of `ℝ≥0 → S`.
-/
abbrev PureJumpPath : Type _ := {x : ℝ≥0 → S // IsPureJumpPath x}

end Paths

end MeasureTheory

/-! ### Definitions: the laws `P_x`, rate kernels, embedded chains -/

namespace ProbabilityTheory

/-- The exponential law with mean `1` is a probability measure. -/
instance isProbabilityMeasure_expMeasure_one : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos

section RateKernels

variable {S : Type*} [MeasurableSpace S]

/-- [kallenberg2021], start of Chapter 13: `Q` is the family of laws `P_x` of a (time-homogeneous)
pure jump-type Markov process with transition semigroup `μ`. Each `P_x` is a measure on the space of
paths of pure jump type, under which the coordinate process starts from `x` and has the transition
kernels `μ (t - s)`. See `exists_isPureJumpFamily` for the existence from given processes. -/
structure IsPureJumpFamily (μ : ℝ≥0 → Kernel S S) (Q : Kernel S (PureJumpPath S)) : Prop where
  isTransitionSemigroup : Kernel.IsTransitionSemigroup μ
  isPathLaw : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) ((Q x).map Subtype.val)

/-- [kallenberg2021], before Lemma 13.2: the state `x` is absorbing if `P_x (X ≡ x) = 1`. Here `Px`
is the law `P_x`. -/
def IsAbsorbing (Px : Measure (PureJumpPath S)) (x : S) : Prop := ∀ᵐ y ∂Px, ∀ t, y.1 t = x

/-- [kallenberg2021], after Lemma 13.2: the rate `c(x) = (E_x τ_1)⁻¹`, in `[0, ∞]`, for the law
`Px = P_x`. It is `0` when `E_x τ_1 = ∞`, in particular for an absorbing state. The diagonal of
`S × S` is measurable (as in every standard Borel space), so that `τ_1` is measurable. -/
noncomputable def holdingRate [MeasurableEq S] (Px : Measure (PureJumpPath S)) : ℝ≥0∞ :=
  (∫⁻ y, timeToENNReal (jumpTime y.1 1) ∂Px)⁻¹

/-- [kallenberg2021], after Lemma 13.2: `α` is the rate kernel of the pure jump-type Markov
processes with transition semigroup `μ`, that is `α(x, B) = c(x) P_x(X_{τ_1} ∈ B)`, where
`c(x) = (E_x τ_1)⁻¹`. The event contains the condition `τ_1 < ∞`; for an absorbing state `c(x) = 0`,
and `α(x, ·) = 0`. In particular such processes exist from every state. The diagonal of `S × S` is
measurable, so that `τ_1` and `X_{τ_1}` are measurable. -/
def HasRateKernel [MeasurableEq S] (μ : ℝ≥0 → Kernel S S) (α : Kernel S S) : Prop :=
  ∃ Q : Kernel S (PureJumpPath S), IsPureJumpFamily μ Q ∧ ∀ x B, MeasurableSet B →
    α x B = holdingRate (Q x) * Q x {y | ∃ t : ℝ≥0, jumpTime y.1 1 = t ∧ y.1 t ∈ B}

open scoped Classical in
/-- [kallenberg2021], after Lemma 13.2: the jump transition kernel `μ` recovered from a rate kernel
`α = c μ`, with `c(x) = α(x, S)`. It is `α(x, ·) / c(x)`, and the Dirac mass at `x` when `c(x) = 0`.
When `c(x) = ∞`, which is excluded for rate kernels, it is also the Dirac mass at `x`, so that it is
always a probability kernel. -/
noncomputable def Kernel.jumpKernel (α : Kernel S S) : Kernel S S where
  toFun x := if α x Set.univ = 0 ∨ α x Set.univ = ∞ then Measure.dirac x
    else (α x Set.univ)⁻¹ • α x
  measurable' := by
    have h := α.measurable_coe MeasurableSet.univ
    refine Measurable.ite ((h (measurableSet_singleton 0)).union (h (measurableSet_singleton ∞)))
      Measure.measurable_dirac ?_
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    simp only [Measure.smul_apply, smul_eq_mul]
    exact h.inv.mul (α.measurable_coe hB)

instance (α : Kernel S S) : IsMarkovKernel α.jumpKernel where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure (if _ then _ else _)
    split_ifs with h
    · infer_instance
    · rw [not_or] at h
      exact ⟨by simp [ENNReal.inv_mul_cancel h.1 h.2]⟩

/-- [kallenberg2021], Theorem 13.3: `Y` is a Markov chain on `ℕ` with transition kernel `κ`, for its
induced filtration, and `γ 0, γ 1, …` are i.i.d., exponential with mean `1`, and independent of `Y`.
The initial distribution is arbitrary. The book's `γ_n` is `γ (n - 1)`. -/
structure IsChainWithClocks {Ω : Type*} {m : MeasurableSpace Ω} (κ : Kernel S S) (Y : ℕ → Ω → S)
    (γ : ℕ → Ω → ℝ) (P : Measure Ω) : Prop where
  measurable_chain : ∀ n, Measurable (Y n)
  measurable_clock : ∀ n, Measurable (γ n)
  chain : HasTransitionKernels Y (Filtration.induced Y measurable_chain) (fun k n ↦ κ ^ (n - k)) P
  hasLaw_clock : ∀ n, HasLaw (γ n) (expMeasure 1) P
  iIndepFun_clock : iIndepFun γ P
  indepFun : IndepFun (fun ω n ↦ γ n ω) (fun ω n ↦ Y n ω) P

/-- [kallenberg2021], Theorem 13.3 (ii): the sums `τ_n = ∑_{k ≤ n} γ_k / c(Y_{k-1})`, in `[0, ∞]`,
where `c(x) = α(x, S)`. The book's `γ_k` is `g (k - 1)`. For `g k > 0`, a term with rate `0` is `∞`.
-/
noncomputable def holdingSum (α : Kernel S S) (y : ℕ → S) (g : ℕ → ℝ) (n : ℕ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range n, ENNReal.ofReal (g k) / α (y k) Set.univ

/-- [kallenberg2021], proof of Theorem 13.4: the path built from the sequences `y` and `g`, with
`X_t = y n` for `τ_n ≤ t < τ_{n+1}`, where `τ_n` is `holdingSum α y g n`. If `τ_n ≤ t` for all `n`,
that is after an explosion, the value is `y 0`. -/
noncomputable def clockPath (α : Kernel S S) (y : ℕ → S) (g : ℕ → ℝ) (t : ℝ≥0) : S :=
  y (sSup {n | holdingSum α y g n ≤ t})

/-- [kallenberg2021], Theorem 13.3: the relation between a pure jump-type process `X`, its embedded
chain `Y` and the normalized holding times `γ`. The pair `(Y, γ)` is as in `IsChainWithClocks`, for
the jump kernel of `α`, and almost surely, for all `n`, (i) `X_t = Y_n` for `τ_n ≤ t < τ_{n+1}`, and
(ii) `τ_n = ∑_{k ≤ n} γ_k / c(Y_{k-1})`, where the `τ_n` are the jump times of `X`. -/
structure IsEmbeddedChain {Ω : Type*} {m : MeasurableSpace Ω} (X : ℝ≥0 → Ω → S) (α : Kernel S S)
    (Y : ℕ → Ω → S) (γ : ℕ → Ω → ℝ) (P : Measure Ω) : Prop where
  isChainWithClocks : IsChainWithClocks α.jumpKernel Y γ P
  eq_chain : ∀ᵐ ω ∂P, ∀ (n : ℕ) (t : ℝ≥0), jumpTime (fun s ↦ X s ω) n ≤ t →
    t < jumpTime (fun s ↦ X s ω) (n + 1) → X t ω = Y n ω
  jumpTime_eq : ∀ᵐ ω ∂P, ∀ n, timeToENNReal (jumpTime (fun s ↦ X s ω) n) =
    holdingSum α (fun k ↦ Y k ω) (fun k ↦ γ k ω) n

/-- [kallenberg2021], Theorem 13.4: the joint law of a Markov chain `Y` with the jump kernel of `α`
and initial distribution `ν`, and of an independent sequence of i.i.d. exponential variables with
mean `1`. -/
noncomputable def chainClockLaw (α : Kernel S S) (ν : Measure S) : Measure ((ℕ → S) × (ℕ → ℝ)) :=
  (ν.bind α.jumpKernel.pathKernel).prod (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)

/-- [kallenberg2021], after Lemma 13.11: a continuous-time chain is irreducible if `p^t_{ij} > 0`
for all states `i`, `j` and all `t > 0`. The sets `{j}` are measurable. -/
def IsIrreducibleSemigroup [MeasurableSingletonClass S] (μ : ℝ≥0 → Kernel S S) : Prop := ∀ i j t, 0 < t → 0 < μ t i {j}

/-- [kallenberg2021], Proposition 13.10 and Theorem 13.12: `ν` is an invariant distribution of the
semigroup `μ`, a probability measure with `ν μ_t = ν` for every `t`. -/
structure IsInvariantLaw (μ : ℝ≥0 → Kernel S S) (ν : Measure S) : Prop where
  isProbabilityMeasure : IsProbabilityMeasure ν
  invariant : ∀ t, (μ t).Invariant ν

end RateKernels

/-! ### Definitions: Poisson processes on the half-line, pseudo-Poisson processes -/

section Poisson

variable {Ω : Type*} {m : MeasurableSpace Ω}

/-- Lebesgue measure on `ℝ≥0`, the trace of Lebesgue measure on `ℝ`. Mathlib has no such instance.
-/
noncomputable def lebesgueNNReal : Measure ℝ≥0 := (volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)

/-- [kallenberg2021], before Theorem 13.6: a random measure `ξ` on `ℝ≥0` has stationary, independent
increments. The law of `ξ [s, s + h)` does not depend on `s`, and the masses of finitely many
successive intervals `[s, t)` are independent. The intervals contain their left end, as in the
book's `ξ [0, t)`, so that a mass at `0` is not forgotten. -/
structure HasStationaryIndepMasses (ξ : Ω → Measure ℝ≥0) (P : Measure Ω) : Prop where
  stationary : ∀ s h, IdentDistrib (fun ω ↦ ξ ω (Set.Ico s (s + h))) (fun ω ↦ ξ ω (Set.Ico 0 h)) P P
  indep : ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0), Monotone t →
    iIndepFun (fun (i : Fin n) ω ↦ ξ ω (Set.Ico (t i.castSucc) (t i.succ))) P

/-- [kallenberg2021], Theorem 13.6: the `n`-th point `τ_n` of a measure on `ℝ≥0`, the first `t` with
`η [0, t] ≥ n`, equal to `⊤` if there is none; `τ_0 = 0`. Meant for simple, locally finite point
measures. -/
noncomputable def pointTime (η : Measure ℝ≥0) (n : ℕ) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | (n : ℝ≥0∞) ≤ η (Set.Iic t)})

/-- [kallenberg2021], Theorem 13.6 (iii): the spacing `τ_{n+1} - τ_n` between successive points, as
a real number. A time `⊤` is replaced by `0`; the statements ask that the times be almost surely
finite. -/
noncomputable def pointSpacing (η : Measure ℝ≥0) (n : ℕ) : ℝ :=
  (((pointTime η (n + 1)).untopD 0 : ℝ≥0) : ℝ) - (((pointTime η n).untopD 0 : ℝ≥0) : ℝ)

/-- [kallenberg2021], before Proposition 13.7: a homogeneous Poisson process of rate `c`, as a
counting process `N_t = ξ [0, t]`. It starts at `0`, its paths are almost surely non-decreasing and
of pure jump type, its increments are independent, and `N_{s+h} - N_s` is Poisson with mean `c h`.
See `isPoissonCounting_iff` for the relation with `IsPoissonProcess`. -/
structure IsPoissonCounting (N : ℝ≥0 → Ω → ℕ) (c : ℝ≥0) (P : Measure Ω) : Prop where
  measurable : ∀ t, Measurable (N t)
  zero_ae : ∀ᵐ ω ∂P, N 0 ω = 0
  monotone_ae : ∀ᵐ ω ∂P, Monotone fun t ↦ N t ω
  pureJump_ae : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ N t ω
  hasLaw_increment : ∀ s h, HasLaw (fun ω ↦ N (s + h) ω - N s ω) (poissonMeasure (c * h)) P
  hasIndepIncrements : HasIndepIncrements N P

/-- [kallenberg2021], before Proposition 13.7: `X = Y ∘ N` almost surely, for a Markov chain `Y` on
`ℕ` with transition kernel `κ`, and an independent homogeneous Poisson process `N` of rate `c > 0`.
Then `X` is a pseudo-Poisson process. -/
structure IsPseudoPoisson {S : Type*} [MeasurableSpace S] (X : ℝ≥0 → Ω → S) (Y : ℕ → Ω → S)
    (N : ℝ≥0 → Ω → ℕ) (κ : Kernel S S) (c : ℝ≥0) (P : Measure Ω) : Prop where
  isMarkovKernel : IsMarkovKernel κ
  measurable_chain : ∀ n, Measurable (Y n)
  chain : HasTransitionKernels Y (Filtration.induced Y measurable_chain) (fun k n ↦ κ ^ (n - k)) P
  rate_pos : 0 < c
  isPoissonCounting : IsPoissonCounting N c P
  indepFun : IndepFun (fun ω n ↦ Y n ω) (fun ω t ↦ N t ω) P
  ae_eq : ∀ᵐ ω ∂P, ∀ t, X t ω = Y (N t ω) ω

/-- [kallenberg2021], before Corollary 13.8: `X = Y ∘ N` is a compound Poisson process, with jump
distribution `q` and rate `c`: a pseudo-Poisson process where `Y` is a random walk with step law
`q`, started from an arbitrary `Y 0`. As a chain, `Y` goes from `x` to `y + x`, with `y` of law `q`.
The characteristic measure is `c q`. -/
def IsCompoundPoisson {S : Type*} [MeasurableSpace S] [Add S] (X : ℝ≥0 → Ω → S) (Y : ℕ → Ω → S)
    (N : ℝ≥0 → Ω → ℕ) (q : Measure S) (c : ℝ≥0) (P : Measure Ω) : Prop :=
  ∃ κ : Kernel S S, (∀ x, κ x = q.map fun y ↦ y + x) ∧ IsPseudoPoisson X Y N κ c P

end Poisson

/-! ### Definitions: binary splitting and its genealogy -/

section Splitting

/-- [kallenberg2021], before Theorem 13.16: the rate kernel on `ℕ` of the birth and death process
with rates `n a` (from `n` to `n + 1`) and `n b` (from `n` to `n - 1`). The critical, unit rate
binary splitting process is the case `a = b = 1`, and the Yule process of rate `1` is the case
`a = 1`, `b = 0`. The state `0` is absorbing. -/
noncomputable def splittingRate (a b : ℝ≥0) : Kernel ℕ ℕ where
  toFun n := ((n : ℝ≥0∞) * a) • Measure.dirac (n + 1) + ((n : ℝ≥0∞) * b) • Measure.dirac (n - 1)
  measurable' := measurable_of_countable _

/-- The birth time of the individual `u` in a binary tree with life lengths `l`: the sum of the life
lengths of its strict ancestors. Individuals are labelled by finite words: `[]` is the first one,
and the children of `u` are `u ++ [false]` and `u ++ [true]`. -/
def birthTime (l : List Bool → ℝ) (u : List Bool) : ℝ := ∑ k ∈ Finset.range u.length, l (u.take k)

/-- The set of individuals alive at time `t`, when `u` lives during
`[birthTime l u, birthTime l u + l u)`, and at its death has two children if `d u = true`, and none
otherwise. An individual is born iff all its strict ancestors had children. -/
def aliveAt (l : List Bool → ℝ) (d : List Bool → Bool) (t : ℝ≥0) : Set (List Bool) :=
  {u | (∀ k < u.length, d (u.take k) = true) ∧ birthTime l u ≤ t ∧ (t : ℝ) < birthTime l u + l u}

/-- [kallenberg2021], Theorem 13.16 (iii): the ancestors at time `s` of the population at time `t`,
that is the individuals alive at time `s` with a descendant alive at time `t`. An individual is a
descendant of itself. -/
def ancestorsAt (l : List Bool → ℝ) (d : List Bool → Bool) (s t : ℝ≥0) : Set (List Bool) :=
  {u ∈ aliveAt l d s | ∃ v ∈ aliveAt l d t, u <+: v}

/-- At equal times, the ancestors of the population are the population. -/
example (l : List Bool → ℝ) (d : List Bool → Bool) (t : ℝ≥0) : ancestorsAt l d t t = aliveAt l d t :=
  Set.ext fun u ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, u, h, List.prefix_refl u⟩⟩

/-- [kallenberg2021], before Theorem 13.16: the variables of a critical, unit rate binary splitting
process started from one individual. The life lengths are exponential with rate `2 = 1 + 1`, each
individual has two children or none with probability `1/2` each, and all these variables are
independent. -/
structure IsCriticalSplitting {Ω : Type*} {m : MeasurableSpace Ω} (L : List Bool → Ω → ℝ)
    (D : List Bool → Ω → Bool) (P : Measure Ω) : Prop where
  measurable_life : ∀ u, Measurable (L u)
  measurable_split : ∀ u, Measurable (D u)
  hasLaw_life : ∀ u, HasLaw (L u) (expMeasure 2) P
  measure_split : ∀ u, P {ω | D u ω = true} = 1 / 2
  iIndepFun_life : iIndepFun L P
  iIndepFun_split : iIndepFun D P
  indepFun : IndepFun (fun ω u ↦ L u ω) (fun ω u ↦ D u ω) P

variable {Ω : Type*}

/-- [kallenberg2021], before Theorem 13.16: the number `X_t` of individuals alive at time `t`. The
value is `0` if there are infinitely many, which has probability `0`. -/
noncomputable def population (L : List Bool → Ω → ℝ) (D : List Bool → Ω → Bool) (t : ℝ≥0) (ω : Ω) : ℕ :=
  (aliveAt (fun u ↦ L u ω) (fun u ↦ D u ω) t).ncard

/-- [kallenberg2021], Theorem 13.16 (iii): the number `Z_s^t` of ancestors at time `s` of the
population at time `t`. -/
noncomputable def ancestorCount (L : List Bool → Ω → ℝ) (D : List Bool → Ω → Bool) (t s : ℝ≥0) (ω : Ω) :
    ℕ :=
  (ancestorsAt (fun u ↦ L u ω) (fun u ↦ D u ω) s t).ncard

end Splitting

end ProbabilityTheory
