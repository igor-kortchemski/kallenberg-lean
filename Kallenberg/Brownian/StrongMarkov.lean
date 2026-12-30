/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Brownian.IncrementDefinitions
public import Kallenberg.Internal.Brownian.FutureIncrements
public import Kallenberg.Internal.Brownian.StrongMarkov
public import Kallenberg.Internal.Brownian.Reflection

/-! # Strong Markov property, Bessel processes and reflection

[kallenberg2021], 14.11 to 14.14. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions -/

namespace Kallenberg

/-! ### Checks of the definitions -/

section Checks

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- [kallenberg2021], after Proposition 14.10, as a check of `HasIndepFutureIncrements`: it is
enough that each single increment `X t - X s`, `s ≤ t`, be independent of `𝓕 s`. -/
theorem hasIndepFutureIncrements_iff_forall_le {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    [MeasurableAdd₂ E] [MeasurableNeg E] {X : ℝ≥0 → Ω → E} {𝓕 : Filtration ℝ≥0 m} :
    HasIndepFutureIncrements X 𝓕 P ↔
      Adapted 𝓕 X ∧ ∀ s t, s ≤ t →
        Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓕 s) P := by
  exact Kallenberg.Internal.Brownian.hasIndepFutureIncrements_iff_forall_le

/-- [kallenberg2021], after Proposition 14.10, as a check of `HasIndepFutureIncrements`: a Brownian
motion in `ℝᵈ` is a Brownian motion for its induced filtration. -/
theorem hasIndepFutureIncrements_induced {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hBm : ∀ t, Measurable (B t)) (hB : IsBrownianVec B P) :
    HasIndepFutureIncrements B (Filtration.induced B hBm) P := by
  exact Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced hBm hB

/-- The same check for a real Brownian motion. -/
theorem hasIndepFutureIncrements_induced_real {B : ℝ≥0 → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (hB : IsBrownianReal B P) : HasIndepFutureIncrements B (Filtration.induced B hBm) P := by
  exact Kallenberg.Internal.Brownian.hasIndepFutureIncrements_induced_real hBm hB

/-- Check of `HasStrongMarkovAt` for processes whose paths are continuous only almost surely: the
shifted process `θ_τ X` is almost everywhere equal to a measurable map into the path space. So the
events of the definition have well-defined conditional probabilities. Nothing better holds: `X τ`
itself need not be measurable. -/
theorem aemeasurable_shiftPath_of_ae_continuous {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] {X : ℝ≥0 → Ω → S} (hX : ∀ t, Measurable (X t))
    (hcont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    AEMeasurable (fun ω ↦ shiftPath (τ ω) fun t ↦ X t ω) P := by
  exact Kallenberg.Internal.Brownian.aemeasurable_shiftPath_of_ae_continuous hX hcont hτ

/-- Check of `translateKernel`: the measure at `x` is the law of `x + X`. -/
theorem translateKernel_apply {ι E : Type*} [Add E] [MeasurableSpace E] [MeasurableAdd₂ E]
    {X : ι → Ω → E} (hX : ∀ t, Measurable (X t)) (x : E) :
    translateKernel X P x = P.map fun ω t ↦ x + X t ω := by
  exact Kallenberg.Internal.Brownian.translateKernel_apply hX x

/-- Check of `translateKernel`: for a Brownian motion `B` in `ℝᵈ`, the law at time `t` under `P_x`
is `N(x, t I)`, and `P_x` is the path law, in the sense of Chapter 11, started from `x` with these
transition kernels. -/
theorem isPathLaw_translateKernel {d : ℕ} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hBm : ∀ t, Measurable (B t)) (hB : IsBrownianVec B P) (x : EuclideanSpace ℝ (Fin d)) :
    (∀ t : ℝ≥0, ((translateKernel B P).map fun y ↦ y t) x =
        multivariateGaussian x ((t : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ))) ∧
      IsPathLaw (fun s t ↦ (translateKernel B P).map fun y ↦ y (t - s)) (Measure.dirac x)
        (translateKernel B P x) := by
  exact Kallenberg.Internal.Brownian.isPathLaw_translateKernel hBm hB x

/-- Check of `maxProcess`: for a continuous path, `M t` is the largest value of the path on
`[0, t]`. -/
theorem isGreatest_maxProcess {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (hX : Continuous fun t ↦ X t ω) (t : ℝ≥0) :
    IsGreatest ((fun s ↦ X s ω) '' Set.Iic t) (maxProcess X t ω) := by
  exact Kallenberg.Internal.Brownian.isGreatest_maxProcess hX t

/-- Check of `reflectedProcess`: it is `X t` for `t ≤ τ`, and `2 X_τ - X t` after the time `τ`. -/
theorem reflectedProcess_eq (X : ℝ≥0 → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    ((t : WithTop ℝ≥0) ≤ τ ω → reflectedProcess X τ t ω = X t ω) ∧
      ∀ s : ℝ≥0, τ ω = s → s ≤ t → reflectedProcess X τ t ω = 2 * X s ω - X t ω := by
  exact Kallenberg.Internal.Brownian.reflectedProcess_eq X τ t ω

end Checks

/-! ### 14.11: the strong Markov property -/

section StrongMarkov

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}
  {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}

/-- [kallenberg2021], Theorem 14.11 (Hunt): let `B` be an `𝓕`-Brownian motion in `ℝᵈ` and `τ` a
finite `𝓕⁺`-optional time, with σ-field `𝓕⁺_τ`. Then (i) `B` has the strong Markov property at `τ`
for `𝓕⁺_τ`, where `P_x` is the law of `x + B`, and (ii) the process `B (τ + t) - B τ`, `t ≥ 0`, has
the law of `B` and is independent of `𝓕⁺_τ`. The equivalence of (i) and (ii) is
`hasStrongMarkovAt_iff_identDistrib_and_indep`. -/
theorem hasStrongMarkovAt_and_identDistrib_and_indep {𝓕 : Filtration ℝ≥0 m} (hB : IsBrownianVec B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) {τ : Ω → ℝ≥0}
    (hτ : IsWeaklyOptional 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)) :
    HasStrongMarkovAt B (translateKernel B P) (fun ω ↦ (τ ω : WithTop ℝ≥0)) hτ.rightSpace P ∧
      IdentDistrib (fun ω (t : ℝ≥0) ↦ B t ω) (fun ω (t : ℝ≥0) ↦ B (τ ω + t) ω - B (τ ω) ω) P P ∧
      Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ B (τ ω + t) ω - B (τ ω) ω) inferInstance)
        hτ.rightSpace P := by
  exact Kallenberg.Internal.Brownian.hasStrongMarkovAt_and_identDistrib_and_indep hB hB𝓕 hτ

/-- [kallenberg2021], Theorem 14.11 (i), for an `𝓕⁺`-optional time that may be infinite: the strong
Markov property holds on `{τ < ∞}`. The book states it for `τ < ∞`. -/
theorem hasStrongMarkovAt_of_isWeaklyOptional {𝓕 : Filtration ℝ≥0 m} (hB : IsBrownianVec B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) {τ : Ω → WithTop ℝ≥0} (hτ : IsWeaklyOptional 𝓕 τ) :
    HasStrongMarkovAt B (translateKernel B P) τ hτ.rightSpace P := by
  exact Kallenberg.Internal.Brownian.hasStrongMarkovAt_of_isWeaklyOptional hB hB𝓕 hτ

/-- [kallenberg2021], Theorem 14.11, the equivalence of (i) and (ii), for any finite random time `τ`
and any σ-field `𝓖` such that `B τ` is almost surely equal to a `𝓖`-measurable variable. Neither
property is assumed, and nothing is assumed about the independence of `B` and `𝓖`. -/
theorem hasStrongMarkovAt_iff_identDistrib_and_indep (hBm : ∀ t, Measurable (B t))
    (hB : IsBrownianVec B P) {τ : Ω → ℝ≥0} (hτ : Measurable τ) {𝓖 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m)
    (hBτ : AEStronglyMeasurable[𝓖] (fun ω ↦ B (τ ω) ω) P) :
    HasStrongMarkovAt B (translateKernel B P) (fun ω ↦ (τ ω : WithTop ℝ≥0)) 𝓖 P ↔
      @IdentDistrib _ _ _ m m _ (fun ω (t : ℝ≥0) ↦ B t ω)
          (fun ω (t : ℝ≥0) ↦ B (τ ω + t) ω - B (τ ω) ω) P P ∧
        Indep (MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ B (τ ω + t) ω - B (τ ω) ω) inferInstance)
          𝓖 P := by
  exact Kallenberg.Internal.Brownian.hasStrongMarkovAt_iff_identDistrib_and_indep hBm hB hτ h𝓖 hBτ

/-- The equivalence `hasStrongMarkovAt_iff_identDistrib_and_indep` applies in the situation of
Theorem 14.11: there `B τ` is almost surely equal to an `𝓕⁺_τ`-measurable variable. The paths are
continuous only almost surely, so `B τ` itself need not be measurable. -/
theorem aestronglyMeasurable_rightSpace_eval {𝓕 : Filtration ℝ≥0 m} (hB : IsBrownianVec B P)
    (hB𝓕 : Adapted 𝓕 B) {τ : Ω → ℝ≥0} (hτ : IsWeaklyOptional 𝓕 fun ω ↦ (τ ω : WithTop ℝ≥0)) :
    AEStronglyMeasurable[hτ.rightSpace] (fun ω ↦ B (τ ω) ω) P := by
  exact Kallenberg.Internal.Brownian.aestronglyMeasurable_rightSpace_eval hB hB𝓕 hτ

/-! ### 14.12: Bessel processes -/

/-- [kallenberg2021], Corollary 14.12: for an `𝓕`-Brownian motion `B` in `ℝᵈ`, the process `|B|` is
a strong `𝓕⁺`-Markov process, with state space `[0, ∞)`. There is a kernel `r ↦ Q_r` on the path
space such that `Q_{|x|}` is the law of `|x + B|` for every `x`; the `Q_r` are the path laws, in the
sense of Chapter 11, of one family of transition kernels; and `|B|` has the strong Markov property
for them at every `𝓕⁺`-optional time, on the event where it is finite. For `d ≥ 1` the first
property determines `Q`. For `d = 0` it only determines `Q_0`. -/
theorem exists_kernel_isPathLaw_and_hasStrongMarkovAt_nnnorm {𝓕 : Filtration ℝ≥0 m}
    (hB : IsBrownianVec B P) (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) :
    ∃ Q : Kernel ℝ≥0 (ℝ≥0 → ℝ≥0),
      (∀ x : EuclideanSpace ℝ (Fin d), Q ‖x‖₊ = P.map fun ω t ↦ ‖x + B t ω‖₊) ∧
      (∀ r, IsPathLaw (fun s t ↦ Q.map fun y ↦ y (t - s)) (Measure.dirac r) (Q r)) ∧
      ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsWeaklyOptional 𝓕 τ),
        HasStrongMarkovAt (fun t ω ↦ ‖B t ω‖₊) Q τ hτ.rightSpace P := by
  exact Kallenberg.Internal.Brownian.exists_kernel_isPathLaw_and_hasStrongMarkovAt_nnnorm hB hB𝓕

end StrongMarkov

/-! ### 14.13 and 14.14: the maximum process and the reflection principle -/

section Maximum

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], Proposition 14.13 (Bachelier): for a Brownian motion `B` with maximum process
`M t = sup_{s ≤ t} B s`, and for each fixed `t ≥ 0`, the variables `M t`, `M t - B t` and `|B t|`
have the same law. -/
theorem identDistrib_maxProcess (hB : IsBrownianReal B P) (t : ℝ≥0) :
    IdentDistrib (maxProcess B t) (fun ω ↦ maxProcess B t ω - B t ω) P P ∧
      IdentDistrib (fun ω ↦ maxProcess B t ω - B t ω) (fun ω ↦ |B t ω|) P P := by
  exact Kallenberg.Internal.Brownian.identDistrib_maxProcess hB t

/-- [kallenberg2021], Lemma 14.14 (reflection principle): let `B` be an `𝓕`-Brownian motion and `τ`
an `𝓕⁺`-optional time, possibly infinite. Then the process reflected at `τ`,
`B_{t ∧ τ} - (B t - B_{t ∧ τ})`, has the law of `B` on the path space. The optional times of `𝓕`,
and those of the filtration induced by `B`, are covered. -/
theorem identDistrib_reflectedProcess {𝓕 : Filtration ℝ≥0 m} (hB : IsBrownianReal B P)
    (hB𝓕 : HasIndepFutureIncrements B 𝓕 P) {τ : Ω → WithTop ℝ≥0} (hτ : IsWeaklyOptional 𝓕 τ) :
    IdentDistrib (fun ω (t : ℝ≥0) ↦ B t ω) (fun ω (t : ℝ≥0) ↦ reflectedProcess B τ t ω) P P := by
  exact Kallenberg.Internal.Brownian.identDistrib_reflectedProcess hB hB𝓕 hτ

end Maximum

end Kallenberg

