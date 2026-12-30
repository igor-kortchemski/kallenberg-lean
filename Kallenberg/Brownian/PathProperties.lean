/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.Definitions
public import Kallenberg.Internal.Brownian.BrownianMotion
public import Kallenberg.Internal.Brownian.BrownianTimeInversion
public import Kallenberg.Internal.Brownian.BrownianPathProperties

/-! # Brownian motion and its path properties

[kallenberg2021], 14.5, 14.6, 14.8 to 14.10. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics ENNReal NNReal Topology unitInterval

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], after Theorem 14.5: Mathlib's `IsBrownianReal` is the book's notion of
Brownian motion, a process with the properties of Theorem 14.5. The value at `0` is `0` almost
surely, and one null set serves all the orders `p < 1/2`. -/
theorem isBrownianReal_iff {B : ℝ≥0 → Ω → ℝ} :
    IsBrownianReal B P ↔
      (∀ᵐ ω ∂P, B 0 ω = 0) ∧ HasStationaryIncrements B P ∧ HasIndepIncrements B P ∧
        (∀ t, HasLaw (B t) (gaussianReal 0 t) P) ∧
        ∀ᵐ ω ∂P, ∀ p : ℝ≥0, 0 < p → p < 1 / 2 →
          ∀ A : Set ℝ≥0, Bornology.IsBounded A → ∃ K, HolderOnWith K p (fun t ↦ B t ω) A := by
  exact Kallenberg.Internal.Brownian.isBrownianReal_iff

/-- Check of `IsBrownianVec`: a process in `ℝᵈ` is a Brownian motion iff it has independent
increments, `B t` has law `N(0, t I)` for every `t`, and almost every path is continuous. -/
theorem isBrownianVec_iff {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} :
    IsBrownianVec B P ↔
      HasIndepIncrements B P ∧
        (∀ t : ℝ≥0, HasLaw (B t)
          (multivariateGaussian 0 ((t : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) P) ∧
        ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω := by
  exact Kallenberg.Internal.Brownian.isBrownianVec_iff

/-- [kallenberg2021], after Theorem 14.5: a Brownian motion in `ℝᵈ` is transformed into a Brownian
motion by every linear isometry. -/
theorem isBrownianVec_linearIsometryEquiv {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hB : IsBrownianVec B P) (f : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsBrownianVec (fun t ω ↦ f (B t ω)) P := by
  exact Kallenberg.Internal.Brownian.isBrownianVec_linearIsometryEquiv hB f

end Checks

/-! ### 14.5: existence of Brownian motion -/

/-- [kallenberg2021], Theorem 14.5 (Thiele, Bachelier, Wiener): there is a process `B` on `ℝ≥0` with
`B 0 = 0` that has stationary independent increments (i), such that `B t` has law `N(0, t)` for
every `t` (ii), and that is almost surely Hölder continuous of every order `p ∈ (0, 1/2)` on every
bounded set (iii). One null set serves all orders. -/
theorem exists_brownianMotion :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ (∀ t, Measurable (B t)) ∧ (∀ ω, B 0 ω = 0) ∧
        HasStationaryIncrements B P ∧ HasIndepIncrements B P ∧
        (∀ t, HasLaw (B t) (gaussianReal 0 t) P) ∧
        ∀ᵐ ω ∂P, ∀ p : ℝ≥0, 0 < p → p < 1 / 2 →
          ∀ A : Set ℝ≥0, Bornology.IsBounded A → ∃ K, HolderOnWith K p (fun t ↦ B t ω) A := by
  exact Kallenberg.Internal.Brownian.exists_brownianMotion

/-! ### 14.6: scaling and inversion -/

section Inversion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Lemma 14.6 (i), first assertion: if `B` is a Brownian motion, then so is
`t B (1 / t)`, with value `0` at `t = 0`. -/
theorem isBrownianReal_inversion {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    IsBrownianReal (fun t ω ↦ t * B (1 / t) ω) P := by
  exact Kallenberg.Internal.Brownian.isBrownianReal_inversion hB

end Inversion

/-! ### 14.8 to 14.10: path properties -/

section Paths

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], Lemma 14.8, for a Brownian motion: for each level `u`, almost surely, the set
of times `t ≥ 0` with `B t = u` has Lebesgue measure `0`. The null set may depend on `u`. -/
theorem ae_volume_levelSet_eq_zero {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (u : ℝ) :
    ∀ᵐ ω ∂P, volume ((fun t : ℝ≥0 ↦ (t : ℝ)) '' {t | B t ω = u}) = 0 := by
  exact Kallenberg.Internal.Brownian.ae_volume_levelSet_eq_zero hB u

/-- [kallenberg2021], Theorem 14.9 (Lévy), formula (3): for partitions
`0 = t n 0 < t n 1 < ⋯ < t n (k n) = T` of a fixed interval `[0, T]` with mesh tending to `0`, the
sums of the squared increments of a Brownian motion tend to `T` in `L²`. Continuity of paths is not
needed. -/
theorem tendsto_eLpNorm_sum_sq_sub {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {T : ℝ≥0}
    {k : ℕ → ℕ} {t : (n : ℕ) → Fin (k n + 1) → ℝ≥0} (hmono : ∀ n, StrictMono (t n))
    (hfirst : ∀ n, t n 0 = 0) (hlast : ∀ n, t n (Fin.last (k n)) = T)
    (hmesh : Tendsto (fun n ↦ Finset.univ.sup fun j : Fin (k n) ↦ t n j.succ - t n j.castSucc)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm
      (fun ω ↦ (∑ j : Fin (k n), (B (t n j.succ) ω - B (t n j.castSucc) ω) ^ 2) - (T : ℝ)) 2 P)
      atTop (𝓝 0) := by
  exact Kallenberg.Internal.Brownian.tendsto_eLpNorm_sum_sq_sub hB hmono hfirst hlast hmesh

/-- [kallenberg2021], Theorem 14.9 (Lévy), last assertion: if moreover the partitions are nested,
that is if each contains the points of the previous one, then the convergence holds almost surely.
The null set may depend on `T` and on the sequence of partitions. -/
theorem ae_tendsto_sum_sq_sub_of_nested {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) {T : ℝ≥0}
    {k : ℕ → ℕ} {t : (n : ℕ) → Fin (k n + 1) → ℝ≥0} (hmono : ∀ n, StrictMono (t n))
    (hfirst : ∀ n, t n 0 = 0) (hlast : ∀ n, t n (Fin.last (k n)) = T)
    (hmesh : Tendsto (fun n ↦ Finset.univ.sup fun j : Fin (k n) ↦ t n j.succ - t n j.castSucc)
      atTop (𝓝 0))
    (hnested : ∀ n, Set.range (t n) ⊆ Set.range (t (n + 1))) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ ∑ j : Fin (k n), (B (t n j.succ) ω - B (t n j.castSucc) ω) ^ 2) atTop (𝓝 (T : ℝ)) := by
  exact Kallenberg.Internal.Brownian.ae_tendsto_sum_sq_sub_of_nested hB hmono hfirst hlast hmesh hnested

/-- [kallenberg2021], Proposition 14.10 (i) (Paley, Wiener, Zygmund): for a fixed `p > 1/2`, almost
surely, there is no time `t ≥ 0` at which the path is Hölder continuous of order `p`, that is
`|B s - B t| = O(|s - t| ^ p)` as `s → t`. The null set may depend on `p`, not on `t`. -/
theorem ae_forall_not_isBigO_rpow {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {p : ℝ}
    (hp : 1 / 2 < p) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ¬ (fun s : ℝ≥0 ↦ B s ω - B t ω) =O[𝓝 t] fun s : ℝ≥0 ↦ |(s : ℝ) - t| ^ p := by
  exact Kallenberg.Internal.Brownian.ae_forall_not_isBigO_rpow hB hp

/-- [kallenberg2021], Proposition 14.10 (ii) (Paley, Wiener, Zygmund): almost surely, there is no
time `t ≥ 0` at which the path is differentiable. The path is seen as a function on `[0, ∞)`, so
that the derivative at `0` is one-sided. -/
theorem ae_forall_not_differentiableWithinAt {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ¬ DifferentiableWithinAt ℝ (fun s : ℝ ↦ B s.toNNReal ω) (Set.Ici 0) (t : ℝ) := by
  exact Kallenberg.Internal.Brownian.ae_forall_not_differentiableWithinAt hB

end Paths

end Kallenberg

