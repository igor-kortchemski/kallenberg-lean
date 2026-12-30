/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.ChainDefinitions
public import Kallenberg.Internal.Markov.Visits
public import Kallenberg.Internal.Markov.PathKernel
public import Kallenberg.Internal.Markov.Recurrence

/-! # Visits, recurrence and transience

[kallenberg2021], 11.16 and 11.17.

The module begins with checks of the definitions. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

universe u

/-! ### Definitions: visits of a sequence to a state -/

namespace MeasureTheory

section Visits

variable {S : Type*}

/-- The hitting time is the infimum of the `n ≥ 1` with `x n = y`. -/
theorem hitTime_eq_iInf (y : S) (x : ℕ → S) :
    hitTime y x = ⨅ n : ℕ, ⨅ _ : 1 ≤ n ∧ x n = y, (n : ℕ∞) := by
  exact Kallenberg.Internal.Markov.hitTime_eq_iInf y x

/-- The recursion for `τ_y^k`, in the two cases, and `τ_y^1 = τ_y`. -/
theorem hitTimeIter_succ (y : S) (k : ℕ) (x : ℕ → S) :
    (hitTimeIter y k x = ⊤ → hitTimeIter y (k + 1) x = ⊤) ∧
      (∀ t : ℕ, hitTimeIter y k x = t →
        hitTimeIter y (k + 1) x = t + hitTime y (shiftPath t x)) ∧
      hitTimeIter y 1 x = hitTime y x := by
  exact Kallenberg.Internal.Markov.hitTimeIter_succ y k x

/-- [kallenberg2021], before Lemma 11.16: the two formulas for the occupation time,
`κ_y = sup {k ; τ_y^k < ∞} = ∑_{n ≥ 1} 1{x n = y}`. -/
theorem occupation_eq (y : S) (x : ℕ → S) :
    occupation y x = (⨆ k : ℕ, ⨆ _ : hitTimeIter y k x < ⊤, (k : ℕ∞)) ∧
      occupation y x = ∑' n : ℕ, ({n : ℕ | x (n + 1) = y}.indicator 1 n : ℕ∞) := by
  exact Kallenberg.Internal.Markov.occupation_eq y x

/-- [kallenberg2021], in the proof of Lemma 11.16: there are at least `k` visits iff the `k`-th one
occurs at a finite time. -/
theorem le_occupation_iff (y : S) (k : ℕ) (x : ℕ → S) :
    (k : ℕ∞) ≤ occupation y x ↔ hitTimeIter y k x < ⊤ := by
  exact Kallenberg.Internal.Markov.le_occupation_iff y k x

/-- The stopped path follows `x` up to the hitting time and equals `y` afterwards. It has the same
hitting time. -/
theorem firstExcursion_apply (y : S) (x : ℕ → S) :
    (∀ n : ℕ, (n : ℕ∞) ≤ hitTime y x → firstExcursion y x n = x n) ∧
      (∀ n : ℕ, hitTime y x < n → firstExcursion y x n = y) ∧
      hitTime y (firstExcursion y x) = hitTime y x := by
  exact Kallenberg.Internal.Markov.firstExcursion_apply y x

/-- The intervals `[τ_n, τ_{n+1})` of formula (17) partition the times, so that (16) and (17)
determine a path. -/
theorem existsUnique_excursionStart (y : S) (Y : ℕ → ℕ → S) (t : ℕ) :
    ∃! n : ℕ, excursionStart y Y n ≤ t ∧ (t : ℕ∞) < excursionStart y Y (n + 1) := by
  exact Kallenberg.Internal.Markov.existsUnique_excursionStart y Y t

/-- [kallenberg2021], before Lemma 11.19: a path `x` is recovered by (16) and (17) from its
excursions `Y n = X^{τ_y} ∘ θ_{τ_y^n}`, whatever the paths `Y n` are when `τ_y^n = ∞`. -/
theorem hitTimeIter_eq_excursionStart (y : S) (x : ℕ → S) (Y : ℕ → ℕ → S)
    (hY : ∀ n s : ℕ, hitTimeIter y n x = s → Y n = firstExcursion y (shiftPath s x)) :
    (∀ n, hitTimeIter y n x = excursionStart y Y n) ∧
      ∀ n s t : ℕ, excursionStart y Y n = s → s ≤ t → (t : ℕ∞) < excursionStart y Y (n + 1) →
        x t = Y n (t - s) := by
  exact Kallenberg.Internal.Markov.hitTimeIter_eq_excursionStart y x Y hY

/-- The hitting time of `y` and its iterates are optional times for the filtration induced by the
coordinates. -/
theorem isStoppingTime_hitTimeIter [MeasurableSpace S] {y : S} (hy : MeasurableSet {y}) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) (hitTime y) ∧
      ∀ k, IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) (hitTimeIter y k) := by
  exact Kallenberg.Internal.Markov.isStoppingTime_hitTimeIter hy

end Visits

/-- [kallenberg2021], before Theorem 11.22: for probability measures, Mathlib's total variation
distance is the norm of the difference, twice the supremum of `|P A - Q A|` over all measurable sets
`A`. So convergence in this distance is uniform convergence over the measurable sets. -/
theorem etvDist_eq_two_mul_iSup {E : Type*} [MeasurableSpace E] (P Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    etvDist P Q = 2 * ⨆ A : Set E, ⨆ _ : MeasurableSet A, ENNReal.ofReal |P.real A - Q.real A| := by
  exact Kallenberg.Internal.Markov.etvDist_eq_two_mul_iSup P Q

end MeasureTheory

/-! ### Definitions: path laws, recurrence, period, irreducibility, invariant distributions -/

namespace ProbabilityTheory.Kernel

section Chain

variable {S : Type*} [MeasurableSpace S]

/-- The powers of a one-step kernel form a transition semigroup. -/
theorem isTransitionSemigroup_pow (κ : Kernel S S) [IsMarkovKernel κ] :
    IsTransitionSemigroup fun n : ℕ ↦ κ ^ n := by
  exact Kallenberg.Internal.Markov.isTransitionSemigroup_pow κ

variable (κ : Kernel S S) [IsMarkovKernel κ]

/-- For every initial distribution `ν`, the mixture `ν.bind κ.pathKernel` is the path law `P_ν` for
the transition kernels `κ ^ (t - s)`, and the only one. -/
theorem isPathLaw_iff_eq_bind_pathKernel (ν : Measure S) [IsProbabilityMeasure ν]
    (Q : Measure (ℕ → S)) :
    IsPathLaw (fun s t ↦ κ ^ (t - s)) ν Q ↔ Q = ν.bind κ.pathKernel := by
  exact Kallenberg.Internal.Markov.isPathLaw_iff_eq_bind_pathKernel κ ν Q

/-- The path law `P_x` is the path law for the initial distribution `δ_x`. -/
theorem isPathLaw_pathKernel (x : S) :
    IsPathLaw (fun s t ↦ κ ^ (t - s)) (Measure.dirac x) (κ.pathKernel x) := by
  exact Kallenberg.Internal.Markov.isPathLaw_pathKernel κ x

/-- [kallenberg2021], before Lemma 11.17: `p^n_{xy} = P_x(X n = y)`, and more generally `(κ ^ n) x`
is the law of `X n` under `P_x`. -/
theorem map_eval_pathKernel (n : ℕ) (x : S) :
    (κ.pathKernel x).map (fun w ↦ w n) = (κ ^ n) x := by
  exact Kallenberg.Internal.Markov.map_eval_pathKernel κ n x

/-- [kallenberg2021], before Lemma 11.16: `r_{xy} = P_x(κ_y > 0)`. -/
theorem hitProb_eq_occupation_pos (x y : S) :
    κ.hitProb x y = κ.pathKernel x {w | 0 < occupation y w} := by
  exact Kallenberg.Internal.Markov.hitProb_eq_occupation_pos κ x y

/-- The state `y` can be reached from `x` iff `p^n_{xy} > 0` for some `n ≥ 1`. -/
theorem hitProb_pos_iff (x : S) {y : S} (hy : MeasurableSet {y}) :
    0 < κ.hitProb x y ↔ ∃ n, 1 ≤ n ∧ 0 < (κ ^ n) x {y} := by
  exact Kallenberg.Internal.Markov.hitProb_pos_iff κ x hy

/-- [kallenberg2021], after Lemma 11.16: every state is recurrent or transient, and not both. -/
theorem not_isRecurrentState_iff (x : S) : ¬ κ.IsRecurrentState x ↔ κ.IsTransientState x := by
  exact Kallenberg.Internal.Markov.not_isRecurrentState_iff κ x

/-- [kallenberg2021], after Lemma 11.16: a state `x` is recurrent iff `P_x`-almost surely it is
visited infinitely often. -/
theorem isRecurrentState_iff_ae {x : S} (hx : MeasurableSet {x}) :
    κ.IsRecurrentState x ↔ ∀ᵐ w ∂κ.pathKernel x, occupation x w = ⊤ := by
  exact Kallenberg.Internal.Markov.isRecurrentState_iff_ae κ hx

/-- [kallenberg2021], after Lemma 11.16: a state `x` is transient iff `P_x`-almost surely it is
visited finitely often. The mean of the number of visits, with time `0` counted, is then
`(1 - r_{xx})⁻¹ < ∞`. -/
theorem isTransientState_iff_ae {x : S} (hx : MeasurableSet {x}) :
    (κ.IsTransientState x ↔ ∀ᵐ w ∂κ.pathKernel x, occupation x w ≠ ⊤) ∧
      (κ.IsTransientState x →
        (∫⁻ w, (occupation x w : ℝ≥0∞) ∂κ.pathKernel x) + 1 = (1 - κ.hitProb x x)⁻¹ ∧
          (1 - κ.hitProb x x)⁻¹ < ∞) := by
  exact Kallenberg.Internal.Markov.isTransientState_iff_ae κ hx

omit [IsMarkovKernel κ] in
/-- Invariance for one step gives invariance for every number of steps. -/
theorem isInvariantDistribution_iff_pow (ν : Measure S) :
    κ.IsInvariantDistribution ν ↔ IsProbabilityMeasure ν ∧ ∀ n, (κ ^ n).Invariant ν := by
  exact Kallenberg.Internal.Markov.isInvariantDistribution_iff_pow κ ν

omit [IsMarkovKernel κ] in
/-- On a countable space, `ν` is invariant iff `ν_j = ∑_i ν_i p_{ij}` for every `j`. -/
theorem invariant_iff_tsum [Countable S] [MeasurableSingletonClass S] (ν : Measure S) :
    κ.Invariant ν ↔ ∀ j, ν {j} = ∑' i, ν {i} * κ i {j} := by
  exact Kallenberg.Internal.Markov.invariant_iff_tsum κ ν

/-- The mean recurrence time is at least `1`, and it is infinite for a transient state. -/
theorem one_le_meanReturnTime {j : S} (hj : MeasurableSet {j}) :
    1 ≤ κ.meanReturnTime j ∧ (κ.IsTransientState j → κ.meanReturnTime j = ∞) := by
  exact Kallenberg.Internal.Markov.one_le_meanReturnTime κ hj

end Chain

end ProbabilityTheory.Kernel

namespace Kallenberg

/-! ### Processes and the kernel of path laws -/

section Processes

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] {X : ℕ → Ω → S} {𝓕 : Filtration ℕ m}

/-- A process on `ℕ` is a time-homogeneous Markov process with one-step kernel `κ` iff it is adapted
and `P(X (n + 1) ∈ B | 𝓕 n) = κ (X n, B)` a.s. -/
theorem hasTransitionKernels_pow_iff (κ : Kernel S S) [IsMarkovKernel κ] :
    HasTransitionKernels X 𝓕 (fun s t ↦ κ ^ (t - s)) P ↔
      Adapted 𝓕 X ∧ ∀ n B, MeasurableSet B →
        P⟦X (n + 1) ⁻¹' B | 𝓕 n⟧ =ᵐ[P] fun ω ↦ (κ (X n ω)).real B := by
  exact Kallenberg.Internal.Markov.hasTransitionKernels_pow_iff κ

/-- The law of a time-homogeneous Markov process on `ℕ` is `P_ν`, for its initial distribution `ν`.
-/
theorem map_path_eq_bind_pathKernel {κ : Kernel S S} [IsMarkovKernel κ]
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ κ ^ (t - s)) P) :
    P.map (fun ω n ↦ X n ω) = (P.map (X 0)).bind κ.pathKernel := by
  exact Kallenberg.Internal.Markov.map_path_eq_bind_pathKernel hX

end Processes

/-! ### 11.16 to 11.18 -/

section States

variable {S : Type*} [MeasurableSpace S] {κ : Kernel S S} [IsMarkovKernel κ]

/-- [kallenberg2021], Lemma 11.16 (i): for `k ≥ 1`,
`P_x(κ_y ≥ k) = P_x(τ_y^k < ∞) = r_{xy} r_{yy}^{k-1}`, where `κ_y` is the number of visits to `y`
after time `0`. The space `S` is any measurable space; only the set `{y}` has to be measurable. -/
theorem measure_le_occupation (x : S) {y : S} (hy : MeasurableSet {y}) {k : ℕ} (hk : 1 ≤ k) :
    κ.pathKernel x {w | (k : ℕ∞) ≤ occupation y w} = κ.pathKernel x {w | hitTimeIter y k w < ⊤} ∧
      κ.pathKernel x {w | hitTimeIter y k w < ⊤} = κ.hitProb x y * κ.hitProb y y ^ (k - 1) := by
  exact Kallenberg.Internal.Markov.measure_le_occupation x hy hk

/-- [kallenberg2021], Lemma 11.16 (ii): `E_x κ_y = r_{xy} / (1 - r_{yy})` in `[0, ∞]`. If `y` cannot
be reached from `x`, the mean is `0`, also when `r_{yy} = 1`: the quotient `0 / 0` is read as `0`.
If `y` is recurrent and can be reached from `x`, the mean is `∞`. -/
theorem lintegral_occupation_eq (x : S) {y : S} (hy : MeasurableSet {y}) :
    (κ.hitProb x y = 0 → ∫⁻ w, (occupation y w : ℝ≥0∞) ∂κ.pathKernel x = 0) ∧
      (κ.hitProb x y ≠ 0 → κ.hitProb y y = 1 →
        ∫⁻ w, (occupation y w : ℝ≥0∞) ∂κ.pathKernel x = ∞) ∧
      ∫⁻ w, (occupation y w : ℝ≥0∞) ∂κ.pathKernel x = κ.hitProb x y / (1 - κ.hitProb y y) := by
  exact Kallenberg.Internal.Markov.lintegral_occupation_eq x hy

/-- [kallenberg2021], Lemma 11.17: if `ν` is an invariant distribution, every state `x` with
`ν {x} > 0` is recurrent. The space `S` is any measurable space; only the set `{x}` has to be
measurable. -/
theorem isRecurrentState_of_invariant {ν : Measure S} (hν : κ.IsInvariantDistribution ν) {x : S}
    (hx : MeasurableSet {x}) (hpos : 0 < ν {x}) : κ.IsRecurrentState x := by
  exact Kallenberg.Internal.Markov.isRecurrentState_of_invariant hν hx hpos

end States

end Kallenberg

