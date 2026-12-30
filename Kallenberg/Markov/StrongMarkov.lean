/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Markov.PathSpaceDefinitions
public import Kallenberg.Internal.Markov.Shift
public import Kallenberg.Internal.Markov.StrongMarkov
public import Kallenberg.Internal.Markov.MaximalInequality

/-! # Optional times on path spaces, the strong Markov property and a maximum inequality

[kallenberg2021], 11.8 to 11.10, 11.12 and 11.13. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### Definitions: spaces of paths, iterated optional times -/

namespace MeasureTheory

/-- The events of `Filtration.pathRightCont` at time `t` are the traces on the set of paths of
events which, for every `u > t`, depend only on the path up to time `u`. -/
theorem Filtration.measurableSet_pathRightCont_iff {S : Type*} [MeasurableSpace S]
    (C : (ℝ≥0 → S) → Prop) (t : ℝ≥0) (A : Set {x : ℝ≥0 → S // C x}) :
    MeasurableSet[Filtration.pathRightCont C t] A ↔
      ∀ u > t, ∃ B : Set (ℝ≥0 → S), MeasurableSet[Filtration.piLE (X := fun _ : ℝ≥0 ↦ S) u] B ∧
        A = Subtype.val ⁻¹' B := by
  exact Kallenberg.Internal.Markov.Filtration_measurableSet_pathRightCont_iff C t A

/-- Where `σ = ⊤`, the iterated time is `⊤`. -/
theorem iteratedTime_of_eq_top {E ι : Type*} [Add ι] (θ : ι → E → E) {σ : E → WithTop ι}
    (τ : E → WithTop ι) {x : E} (h : σ x = ⊤) : iteratedTime θ σ τ x = ⊤ := by
  exact Kallenberg.Internal.Markov.iteratedTime_of_eq_top θ τ h

/-- Where `σ` has the finite value `t`, the iterated time is `t + τ (θ_t x)`, finite or not. -/
theorem iteratedTime_of_eq_coe {E ι : Type*} [Add ι] (θ : ι → E → E) {σ : E → WithTop ι}
    (τ : E → WithTop ι) {x : E} {t : ι} (h : σ x = t) :
    iteratedTime θ σ τ x = t + τ (θ t x) := by
  exact Kallenberg.Internal.Markov.iteratedTime_of_eq_coe θ τ h

end MeasureTheory

/-! ### Definitions: the strong Markov property -/

namespace ProbabilityTheory

/-- At a fixed time `t`, `HasStrongMarkovAt` is the Markov property `P(θ_t X ∈ A | 𝓖) = P_{X_t}(A)`
a.s. -/
theorem hasStrongMarkovAt_const_iff {Ω ι S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S] [Add ι]
    {X : ι → Ω → S} {Q : Kernel S (ι → S)} {P : Measure Ω} {𝓖 : MeasurableSpace Ω} (t : ι) :
    HasStrongMarkovAt X Q (fun _ ↦ (t : WithTop ι)) 𝓖 P ↔
      ∀ A, MeasurableSet A →
        P⟦(fun ω ↦ shiftPath t fun s ↦ X s ω) ⁻¹' A | 𝓖⟧ =ᵐ[P] fun ω ↦ (Q (X t ω)).real A := by
  exact Kallenberg.Internal.Markov.hasStrongMarkovAt_const_iff t

/-- [kallenberg2021], Proposition 11.9: the strong Markov property for events gives it for functions
of the shifted path, bounded or with values in `[0, ∞]`: `E(ξ(θ_τ X) | 𝓖) = E_{X_τ} ξ` a.s. on
`{τ < ∞}`. The events `{θ_τ X ∈ A, τ < ∞}` are assumed measurable. -/
theorem HasStrongMarkovAt.condExp_ae_eq {Ω ι S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]
    [Add ι] {X : ι → Ω → S} {Q : Kernel S (ι → S)} [IsMarkovKernel Q] {τ : Ω → WithTop ι}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝓖 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m)
    (hX : HasStrongMarkovAt X Q τ 𝓖 P) {σ : Ω → ι} (hσ : ∀ ω, τ ω ≠ ⊤ → τ ω = σ ω)
    (hθ : ∀ A, MeasurableSet A →
      MeasurableSet[m] {ω | shiftPath (σ ω) (fun t ↦ X t ω) ∈ A ∧ τ ω ≠ ⊤}) :
    (∀ ξ : (ι → S) → ℝ, Measurable ξ → (∃ C, ∀ x, |ξ x| ≤ C) → ∀ᵐ ω ∂P, τ ω ≠ ⊤ →
      (P[{ω | τ ω ≠ ⊤}.indicator fun ω ↦ ξ (shiftPath (σ ω) fun t ↦ X t ω) | 𝓖]) ω =
        ∫ y, ξ y ∂Q (X (σ ω) ω)) ∧
    ∀ ξ : (ι → S) → ℝ≥0∞, Measurable ξ → ∀ᵐ ω ∂P, τ ω ≠ ⊤ →
      (P⁻[{ω | τ ω ≠ ⊤}.indicator fun ω ↦ ξ (shiftPath (σ ω) fun t ↦ X t ω) | 𝓖]) ω =
        ∫⁻ y, ξ y ∂Q (X (σ ω) ω) := by
  exact Kallenberg.Internal.Markov.HasStrongMarkovAt_condExp_ae_eq h𝓖 hX hσ hθ

end ProbabilityTheory

namespace Kallenberg

/-! ### Measurability of the shifted process -/

section Shift

variable {Ω S : Type*} {m : MeasurableSpace Ω} [MeasurableSpace S]

/-- The shifted process `θ_τ X` is measurable on `{τ < ∞}` when `τ` is measurable with countably
many values. -/
theorem measurableSet_shiftPath_of_countable_range {ι : Type*} [Add ι] {X : ι → Ω → S}
    (hX : ∀ t, Measurable (X t)) {τ : Ω → WithTop ι} (hτ : ∀ t : ι, MeasurableSet {ω | τ ω = t})
    (hcount : (Set.range τ).Countable) {σ : Ω → ι} (hσ : ∀ ω, τ ω ≠ ⊤ → τ ω = σ ω)
    {A : Set (ι → S)} (hA : MeasurableSet A) :
    MeasurableSet {ω | shiftPath (σ ω) (fun t ↦ X t ω) ∈ A ∧ τ ω ≠ ⊤} := by
  exact Kallenberg.Internal.Markov.measurableSet_shiftPath_of_countable_range hX hτ hcount hσ hA

/-- The shifted process `θ_τ X` is measurable when `X` has right-continuous paths in a metric space
and `τ` is a finite random time. -/
theorem measurable_shiftPath_of_isRightContinuous {S : Type*} [MetricSpace S] [MeasurableSpace S]
    [BorelSpace S] {X : ℝ≥0 → Ω → S} (hX : ∀ t, Measurable (X t))
    (hrc : ∀ ω, IsRightContinuous fun t ↦ X t ω) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Measurable fun ω ↦ shiftPath (τ ω) fun t ↦ X t ω := by
  exact Kallenberg.Internal.Markov.measurable_shiftPath_of_isRightContinuous hX hrc hτ

end Shift

/-! ### 11.8 -/

section IteratedTimes

/-- [kallenberg2021], Proposition 11.8, for sequences: if `σ` and `τ` are optional times on the
space `ℕ → S` with the filtration induced by the coordinates, then so is `γ = σ + τ ∘ θ_σ`, equal to
`∞` where `σ = ∞`. In discrete time this filtration is right-continuous. Here `S` is any measurable
space. -/
theorem isStoppingTime_iteratedTime_nat {S : Type*} [MeasurableSpace S] {σ τ : (ℕ → S) → WithTop ℕ}
    (hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) σ)
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) (iteratedTime shiftPath σ τ) := by
  exact Kallenberg.Internal.Markov.isStoppingTime_iteratedTime_nat hσ hτ

variable {S : Type*} [MetricSpace S] [MeasurableSpace S] [BorelSpace S]

/-- [kallenberg2021], Proposition 11.8, for continuous paths: if `σ` and `τ` are optional times on
`C_S`, for the right-continuous filtration induced by the coordinates, then so is `γ = σ + τ ∘ θ_σ`,
equal to `∞` where `σ = ∞`. The metric space `S` need not be separable. -/
theorem isStoppingTime_iteratedTime_continuousPath {σ τ : ContinuousPath S → WithTop ℝ≥0}
    (hσ : IsStoppingTime (Filtration.pathRightCont Continuous) σ)
    (hτ : IsStoppingTime (Filtration.pathRightCont Continuous) τ) :
    IsStoppingTime (Filtration.pathRightCont Continuous)
      (iteratedTime ContinuousPath.shift σ τ) := by
  exact Kallenberg.Internal.Markov.isStoppingTime_iteratedTime_continuousPath hσ hτ

/-- [kallenberg2021], Proposition 11.8, for right-continuous paths with left limits: if `σ` and `τ`
are optional times on `D_S`, for the right-continuous filtration induced by the coordinates, then so
is `γ = σ + τ ∘ θ_σ`, equal to `∞` where `σ = ∞`. The metric space `S` need not be separable. -/
theorem isStoppingTime_iteratedTime_cadlagPath {σ τ : CadlagPath S → WithTop ℝ≥0}
    (hσ : IsStoppingTime (Filtration.pathRightCont IsCadlag) σ)
    (hτ : IsStoppingTime (Filtration.pathRightCont IsCadlag) τ) :
    IsStoppingTime (Filtration.pathRightCont IsCadlag) (iteratedTime CadlagPath.shift σ τ) := by
  exact Kallenberg.Internal.Markov.isStoppingTime_iteratedTime_cadlagPath hσ hτ

end IteratedTimes

/-! ### 11.9 -/

/-- [kallenberg2021], after Proposition 11.9: for an optional time `τ` with countably many values,
the event `{τ < ∞}` belongs to `𝓕_τ`, and two integrable variables equal on `{τ < ∞}` have the same
conditional expectation given `𝓕_τ` there. So the values chosen where `τ = ∞` play no role in 11.9.
-/
theorem condExp_ambientSpace_ae_eq_of_eq_on_ne_top {Ω ι : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [LinearOrder ι] {𝓕 : Filtration ι m} {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓕 τ) (hcount : (Set.range τ).Countable) :
    MeasurableSet[hτ.ambientSpace] {ω | τ ω ≠ ⊤} ∧
      ∀ ξ η : Ω → ℝ, Integrable ξ P → Integrable η P → (∀ᵐ ω ∂P, τ ω ≠ ⊤ → ξ ω = η ω) →
        ∀ᵐ ω ∂P, τ ω ≠ ⊤ → (P[ξ | hτ.ambientSpace]) ω = (P[η | hτ.ambientSpace]) ω := by
  exact Kallenberg.Internal.Markov.condExp_ambientSpace_ae_eq_of_eq_on_ne_top hτ hcount

section StrongMarkov

variable {ι S : Type*} [AddCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι]
  [CanonicallyOrderedAdd ι] [OrderBot ι] [Sub ι] [OrderedSub ι] [MeasurableSpace S]
  {μ : ι → Kernel S S} {Q : Kernel S (ι → S)}

/-- [kallenberg2021], Proposition 11.9 (i), strong Markov property: let `X` be a time-homogeneous
Markov process with transition kernels `μ t`, and let `Q x` be the path law `P_x` started from `x`.
At an optional time `τ` with countably many values, possibly infinite,
`P(θ_τ X ∈ A | 𝓕_τ) = P_{X_τ}(A)` a.s. on `{τ < ∞}`, for every measurable set `A` of paths. The time
sets `ℕ` and `ℝ≥0` are covered. -/
theorem hasStrongMarkovAt_of_countable_range {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → S} {𝓕 : Filtration ι m}
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) {τ : Ω → WithTop ι}
    (hτ : IsStoppingTime 𝓕 τ) (hcount : (Set.range τ).Countable) :
    HasStrongMarkovAt X Q τ hτ.ambientSpace P := by
  exact Kallenberg.Internal.Markov.hasStrongMarkovAt_of_countable_range hX hQ hτ hcount

/-- [kallenberg2021], Proposition 11.9 (ii), bounded variables: on the path space `ι → S` with its
induced filtration and the law `P_ν`, `E_ν(ξ ∘ θ_τ | 𝓕_τ) = E_{X_τ} ξ` a.s. on `{τ < ∞}`, for an
optional time `τ` with countably many values and a bounded random variable `ξ`. The function `σ`
names the finite values of `τ`, and `ξ ∘ θ_τ` is replaced by `0` where `τ = ∞`. -/
theorem condExp_comp_shiftPath_ae_eq
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) {ν : Measure S}
    {Pν : Measure (ι → S)} (hPν : IsPathLaw (fun s t ↦ μ (t - s)) ν Pν) {τ : (ι → S) → WithTop ι}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ι ↦ S)) τ) (hcount : (Set.range τ).Countable)
    {σ : (ι → S) → ι} (hσ : ∀ x, τ x ≠ ⊤ → τ x = σ x) {ξ : (ι → S) → ℝ} (hξ : Measurable ξ)
    (hbdd : ∃ C, ∀ x, |ξ x| ≤ C) :
    ∀ᵐ x ∂Pν, τ x ≠ ⊤ →
      (Pν[{x | τ x ≠ ⊤}.indicator fun x ↦ ξ (shiftPath (σ x) x) | hτ.ambientSpace]) x =
        ∫ y, ξ y ∂Q (x (σ x)) := by
  exact Kallenberg.Internal.Markov.condExp_comp_shiftPath_ae_eq hQ hPν hτ hcount hσ hξ hbdd

/-- [kallenberg2021], Proposition 11.9 (ii), non-negative variables: the same formula for a random
variable `ξ` with values in `[0, ∞]`, with the conditional expectation of such variables. Both sides
may be infinite. -/
theorem condLExp_comp_shiftPath_ae_eq
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) {ν : Measure S}
    {Pν : Measure (ι → S)} (hPν : IsPathLaw (fun s t ↦ μ (t - s)) ν Pν) {τ : (ι → S) → WithTop ι}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ι ↦ S)) τ) (hcount : (Set.range τ).Countable)
    {σ : (ι → S) → ι} (hσ : ∀ x, τ x ≠ ⊤ → τ x = σ x) {ξ : (ι → S) → ℝ≥0∞} (hξ : Measurable ξ) :
    ∀ᵐ x ∂Pν, τ x ≠ ⊤ →
      (Pν⁻[{x | τ x ≠ ⊤}.indicator fun x ↦ ξ (shiftPath (σ x) x) | hτ.ambientSpace]) x =
        ∫⁻ y, ξ y ∂Q (x (σ x)) := by
  exact Kallenberg.Internal.Markov.condLExp_comp_shiftPath_ae_eq hQ hPν hτ hcount hσ hξ

end StrongMarkov

/-- In discrete time every optional time has countably many values. -/
example {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace S] {X : ℕ → Ω → S} {𝓕 : Filtration ℕ m} {μ : ℕ → Kernel S S}
    {Q : Kernel S (ℕ → S)} (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) {τ : Ω → WithTop ℕ}
    (hτ : IsStoppingTime 𝓕 τ) : HasStrongMarkovAt X Q τ hτ.ambientSpace P :=
  hasStrongMarkovAt_of_countable_range hX hQ hτ (Set.to_countable _)

/-- The time set `ℝ≥0` is covered. -/
example {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace S] {X : ℝ≥0 → Ω → S} {𝓕 : Filtration ℝ≥0 m} {μ : ℝ≥0 → Kernel S S}
    {Q : Kernel S (ℝ≥0 → S)} (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime 𝓕 τ) (hcount : (Set.range τ).Countable) :
    HasStrongMarkovAt X Q τ hτ.ambientSpace P :=
  hasStrongMarkovAt_of_countable_range hX hQ hτ hcount

/-! ### 11.10 -/

section Homogeneous

variable {ι S : Type*} [AddCommMonoid ι] [LinearOrder ι] [IsOrderedCancelAddMonoid ι]
  [CanonicallyOrderedAdd ι] [OrderBot ι] [Sub ι] [OrderedSub ι] [AddCommGroup S] [MeasurableSpace S]
  [MeasurableAdd₂ S] [MeasurableNeg S] {μ : ι → Kernel S S} {Q : Kernel S (ι → S)}

/-- [kallenberg2021], Theorem 11.10 (i): for transition kernels `μ t` on a measurable Abelian group
which are invariant, `μ t (x, B) = μ t (0, B - x)`, the path laws satisfy `P_x(A) = P_0(A - x)`.
Here `A - x` is the set of the paths `y` such that `y + x`, translated by `x` at all times, belongs
to `A`. -/
theorem pathLaw_apply_eq_translate
    (hμ : ∀ t x B, MeasurableSet B → μ t x B = μ t 0 {y | y + x ∈ B})
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) (x : S) {A : Set (ι → S)}
    (hA : MeasurableSet A) : Q x A = Q 0 {y | (fun t ↦ y t + x) ∈ A} := by
  exact Kallenberg.Internal.Markov.pathLaw_apply_eq_translate hμ hQ x hA

/-- [kallenberg2021], Theorem 11.10 (ii): for a Markov process `X` in a measurable Abelian group,
homogeneous in space and in time, the strong Markov property holds at a finite optional time `τ` iff
`X_τ` is almost surely `𝓕_τ`-measurable, that is, measurable for `𝓕_τ` completed by the null sets,
and `θ_τ X - X_τ` has the law of `X - X_0` and is independent of `𝓕_τ`. The process `θ_τ X` is
assumed measurable: this is automatic for countable time sets, and for right-continuous paths in a
metric space. -/
theorem hasStrongMarkovAt_iff_indep_increments {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ι → Ω → S} {𝓕 : Filtration ι m}
    (hX : HasTransitionKernels X 𝓕 (fun s t ↦ μ (t - s)) P)
    (hμ : ∀ t x B, MeasurableSet B → μ t x B = μ t 0 {y | y + x ∈ B})
    (hQ : ∀ x, IsPathLaw (fun s t ↦ μ (t - s)) (Measure.dirac x) (Q x)) {τ : Ω → ι}
    (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ι))
    (hθ : Measurable fun ω ↦ shiftPath (τ ω) fun t ↦ X t ω) :
    HasStrongMarkovAt X Q (fun ω ↦ (τ ω : WithTop ι)) hτ.ambientSpace P ↔
      Measurable[P.completionWithin hτ.ambientSpace fun _ hA ↦ hA.1] (fun ω ↦ X (τ ω) ω) ∧
        IdentDistrib (fun ω t ↦ X t ω - X 0 ω)
          (fun ω t ↦ shiftPath (τ ω) (fun s ↦ X s ω) t - X (τ ω) ω) P P ∧
        Indep (MeasurableSpace.comap
          (fun ω t ↦ shiftPath (τ ω) (fun s ↦ X s ω) t - X (τ ω) ω) inferInstance)
          hτ.ambientSpace P := by
  exact Kallenberg.Internal.Markov.hasStrongMarkovAt_iff_indep_increments hX hμ hQ hτ hθ

end Homogeneous

/-! ### 11.12 -/

/-- [kallenberg2021], Proposition 11.12 (Ottaviani): let `ξ 0, ξ 1, …` be i.i.d. with mean `0` and
second moment `1`, `X k` the sum of the first `k` of them, and `X*_n` the maximum of `|X k|`,
`k ≤ n`. Then `P(X*_n ≥ 2r√n) ≤ P(|X n| ≥ r√n) / (1 - r⁻²)` for `r > 1`. The case `n = 0`, trivial,
is included. The book's `ξ_i` is `ξ (i - 1)` here. -/
theorem ottaviani_maximal_inequality {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) (hmean : ∫ ω, ξ 0 ω ∂P = 0)
    (hvar : ∫ ω, ξ 0 ω ^ 2 ∂P = 1) {r : ℝ} (hr : 1 < r) (n : ℕ) :
    P.real {ω | 2 * r * √n ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        fun k ↦ |∑ i ∈ Finset.range k, ξ i ω|} ≤
      P.real {ω | r * √n ≤ |∑ i ∈ Finset.range n, ξ i ω|} / (1 - (r ^ 2)⁻¹) := by
  exact Kallenberg.Internal.Markov.ottaviani_maximal_inequality hindep hident hmean hvar hr n

/-! ### 11.13 -/

section UniformConvergence

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- [kallenberg2021], Corollary 11.13: let `X r`, for `r` in a countable ordered set such as the
nonnegative rationals, be processes in `ℝ^d` with almost surely right-continuous paths with left
limits. Suppose that the increments in `r` are independent, as random processes on `ℝ≥0`, and that
`sup_{u ≤ t} |X r u - X s u|` tends to `0` in probability as `r, s → ∞`, for every `t > 0`. Then
there is a process `Y`, all of whose paths are right-continuous with left limits, such that almost
surely, for all `t` together, `sup_{u ≤ t} |X r u - Y u|` tends to `0` as `r → ∞`. The suprema are
taken in `[0, ∞]`. -/
theorem exists_isCadlag_tendsto_iSup_of_indep_increments {κ : Type*} [LinearOrder κ] [Countable κ]
    [Nonempty κ] {X : κ → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ r t, Measurable (X r t))
    (hcadlag : ∀ r, ∀ᵐ ω ∂P, IsCadlag fun t ↦ X r t ω)
    (hindep : HasIndepIncrements (fun (r : κ) (ω : Ω) (t : ℝ≥0) ↦ X r t ω) P)
    (hcauchy : ∀ t : ℝ≥0, 0 < t → ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun p : κ × κ ↦ P {ω | ε < ⨆ u ≤ t, ‖X p.1 u ω - X p.2 u ω‖ₑ})
        (atTop ×ˢ atTop) (𝓝 0)) :
    ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), (∀ t, Measurable (Y t)) ∧
      (∀ ω, IsCadlag fun t ↦ Y t ω) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Tendsto (fun r ↦ ⨆ u ≤ t, ‖X r u ω - Y u ω‖ₑ) atTop (𝓝 0) := by
  exact Kallenberg.Internal.Markov.exists_isCadlag_tendsto_iSup_of_indep_increments hX hcadlag hindep hcauchy

/-- Corollary 11.13, with `r` in the nonnegative rationals and `t > 0` fixed before the null set. -/
example {X : ℚ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ r t, Measurable (X r t))
    (hcadlag : ∀ r, ∀ᵐ ω ∂P, IsCadlag fun t ↦ X r t ω)
    (hindep : HasIndepIncrements (fun (r : ℚ≥0) (ω : Ω) (t : ℝ≥0) ↦ X r t ω) P)
    (hcauchy : ∀ t : ℝ≥0, 0 < t → ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun p : ℚ≥0 × ℚ≥0 ↦ P {ω | ε < ⨆ u ≤ t, ‖X p.1 u ω - X p.2 u ω‖ₑ})
        (atTop ×ˢ atTop) (𝓝 0)) :
    ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), (∀ t, Measurable (Y t)) ∧
      (∀ ω, IsCadlag fun t ↦ Y t ω) ∧
      ∀ t : ℝ≥0, 0 < t →
        ∀ᵐ ω ∂P, Tendsto (fun r ↦ ⨆ u ≤ t, ‖X r u ω - Y u ω‖ₑ) atTop (𝓝 0) := by
  obtain ⟨Y, h1, h2, h3⟩ := exists_isCadlag_tendsto_iSup_of_indep_increments hX hcadlag hindep hcauchy
  exact ⟨Y, h1, h2, fun t _ ↦ h3.mono fun ω hω ↦ hω t⟩

end UniformConvergence

end Kallenberg

