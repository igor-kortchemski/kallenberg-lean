/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.LevyProcesses.Definitions
public import Kallenberg.Internal.LevyProcesses.CadlagRegularization
public import Kallenberg.Internal.LevyProcesses.ConvergenceFromCharacters
public import Kallenberg.Internal.LevyProcesses.CompensatedSmallJumps
public import Kallenberg.Internal.LevyProcesses.FixedTimeJumpSums
public import Kallenberg.Internal.LevyProcesses.NoCommonJumpIndependence
public import Kallenberg.Internal.LevyProcesses.OrthogonalJumpCounterexamples
public import Kallenberg.Internal.LevyProcesses.DeterministicJumpsGaussian
public import Kallenberg.Internal.LevyProcesses.FixedSiteJumpIntegrals
public import Kallenberg.Internal.LevyProcesses.DecompositionUniqueness
public import Kallenberg.Internal.LevyProcesses.CompensatedJumpIncrements
public import Kallenberg.Internal.LevyProcesses.JumpSquareSummability
public import Kallenberg.Internal.LevyProcesses.JumpSizePoissonProcess
public import Kallenberg.Internal.LevyProcesses.MonotoneJumpRepresentation

/-! # Processes with independent increments

[kallenberg2021], 16.3 to 16.9. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg

/-! ### 16.3: representation of processes with independent increments -/

section IndependentIncrements

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- [kallenberg2021], Theorem 16.3 (i) (Lévy, Itô, Jacod): a process `X` in `ℝᵈ`, right-continuous
with left limits in probability, with independent increments and `X_0 = 0`, has a version `Y` with
almost surely right-continuous paths with left limits and with the decomposition of
`IsAdditiveDecomposition`. All the terms are on the given probability space, and `η` is the jump
point process of `Y`. -/
theorem exists_isAdditiveDecomposition {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, AEMeasurable (X t) P)
    (hX : IsCadlagInProbability X P) (hindep : HasIndepIncrements X P) (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) :
    ∃ (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (b : ℝ≥0 → EuclideanSpace ℝ (Fin d))
      (G Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))),
      IsVersion P X Y ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) ∧ IsAdditiveDecomposition Y b G Z η P := by
  exact Kallenberg.Internal.LevyProcesses.exists_isAdditiveDecomposition hXm hX hindep hzero

/-- [kallenberg2021], Theorem 16.3 (i), uniqueness: two decompositions of two versions of the same
process have the same function `b`, and, almost surely, the same Gaussian part at all times, the
same point process and the same integral part at all times. -/
theorem isAdditiveDecomposition_unique {X X' G G' Z Z' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {b b' : ℝ≥0 → EuclideanSpace ℝ (Fin d)} {η η' : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (hversion : IsVersion P X X') (h : IsAdditiveDecomposition X b G Z η P) (h' : IsAdditiveDecomposition X' b' G' Z' η' P) :
    b = b' ∧ (∀ᵐ ω ∂P, ∀ t, G t ω = G' t ω) ∧ (∀ᵐ ω ∂P, ∀ t, Z t ω = Z' t ω) ∧ ∀ᵐ ω ∂P, η ω = η' ω := by
  exact Kallenberg.Internal.LevyProcesses.isAdditiveDecomposition_unique hversion h h'

/-- [kallenberg2021], Theorem 16.3 (i), converse: a process with the decomposition of
`IsAdditiveDecomposition` starts at `0`, has almost surely right-continuous paths with left limits,
and has independent increments. The jumps of the function `b` are determined by `η`: the jump of `b`
at `s` is the truncated mean `E (ξ_s ; |ξ_s| ≤ 1)` of the jump `ξ_s` of `X` at `s`. -/
theorem hasIndepIncrements_of_isAdditiveDecomposition {X G Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d)} {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (h : IsAdditiveDecomposition X b G Z η P) :
    (∀ᵐ ω ∂P, X 0 ω = 0) ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) ∧ (∀ t, AEMeasurable (X t) P) ∧ HasIndepIncrements X P ∧
      ∀ s, 0 < s → pathJump b s = (P.bind η).siteMean s := by
  exact Kallenberg.Internal.LevyProcesses.hasIndepIncrements_of_isAdditiveDecomposition h

/-- [kallenberg2021], Theorem 16.3 (i), any choice may occur: let `G` be a continuous, centered
Gaussian process with independent increments, `G_0 = 0`, and let `η` be an extended Poisson process
on `(0, ∞) × (ℝᵈ \ {0})`, independent of `G`, whose intensity satisfies (3). There are functions
`b`, right-continuous with left limits, with `b_0 = 0` and with the jumps `E (ξ_s ; |ξ_s| ≤ 1)`. For
each of them there is a process with the decomposition given by `b`, `G` and `η`. -/
theorem exists_isAdditiveDecomposition_of_indepFun {G : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hG : IsContinuousGaussianAdditive G P)
    (hη : IsExtendedPoissonProcess η P) (hint : (P.bind η).IsJumpIntensity) (hindep : IndepFun (fun ω t ↦ G t ω) η P) :
    (∃ b : ℝ≥0 → EuclideanSpace ℝ (Fin d), IsCadlag b ∧ b 0 = 0 ∧ ∀ s, 0 < s → pathJump b s = (P.bind η).siteMean s) ∧
      ∀ b : ℝ≥0 → EuclideanSpace ℝ (Fin d), IsCadlag b → b 0 = 0 → (∀ s, 0 < s → pathJump b s = (P.bind η).siteMean s) →
        ∃ X Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), IsAdditiveDecomposition X b G Z η P := by
  exact Kallenberg.Internal.LevyProcesses.exists_isAdditiveDecomposition_of_indepFun hG hη hint hindep

/-- [kallenberg2021], Theorem 16.3 (ii): let `X` be as in (i), and non-decreasing: `X_t - X_s ∈ ℝ₊ᵈ`
almost surely for `s ≤ t`. Then `X` has a version `Y` with the representation
`a_t + ∫_0^t ∫ x η(ds dx)` of `IsMonotoneRepresentation`, where `η` is the jump point process of
`Y`. The function `a` is then continuous. -/
theorem exists_isMonotoneRepresentation {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, AEMeasurable (X t) P)
    (hX : IsCadlagInProbability X P) (hindep : HasIndepIncrements X P) (hzero : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hmono : ∀ s t, s ≤ t → ∀ᵐ ω ∂P, X t ω - X s ω ∈ nonnegOrthant d) :
    ∃ (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (a : ℝ≥0 → EuclideanSpace ℝ (Fin d))
      (η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))), IsVersion P X Y ∧
        (∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) ∧ IsMonotoneRepresentation Y a η P ∧ (∀ᵐ ω ∂P, η ω = jumpMeasure Y ω) ∧
          Continuous a := by
  exact Kallenberg.Internal.LevyProcesses.exists_isMonotoneRepresentation hXm hX hindep hzero hmono

/-- [kallenberg2021], Theorem 16.3 (ii), uniqueness, made precise: two representations of two
versions of a non-decreasing process, where the point processes are the jump point processes, have
the same function `a` and, almost surely, the same point process. -/
theorem isMonotoneRepresentation_unique {X X' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {a a' : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    {η η' : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hversion : IsVersion P X X')
    (h : IsMonotoneRepresentation X a η P) (hjump : ∀ᵐ ω ∂P, η ω = jumpMeasure X ω)
    (h' : IsMonotoneRepresentation X' a' η' P) (hjump' : ∀ᵐ ω ∂P, η' ω = jumpMeasure X' ω) :
    a = a' ∧ ∀ᵐ ω ∂P, η ω = η' ω := by
  exact Kallenberg.Internal.LevyProcesses.isMonotoneRepresentation_unique hversion h hjump h' hjump'

/-- [kallenberg2021], Theorem 16.3 (ii): the representation is not unique if one does not ask that
`η` is the jump point process of `X`. For `X_t = 1 {t ≥ 1}`, one can take `a = 0` and
`η = δ_{(1, 1)}`, or `a = X` and `η = 0`. -/
theorem exists_isMonotoneRepresentation_ne_and_not_ae_eq :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1))
      (a a' : ℝ≥0 → EuclideanSpace ℝ (Fin 1)) (η η' : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin 1)))),
      IsProbabilityMeasure P ∧ IsMonotoneRepresentation X a η P ∧ IsMonotoneRepresentation X a' η' P ∧ a ≠ a' ∧
        ¬ ∀ᵐ ω ∂P, η ω = η' ω := by
  exact Kallenberg.Internal.LevyProcesses.exists_isMonotoneRepresentation_ne_and_not_ae_eq

/-- [kallenberg2021], Theorem 16.3 (ii), converse: a process with the representation of
`IsMonotoneRepresentation` starts at `0`, has almost surely right-continuous paths with left limits,
which are non-decreasing in each coordinate, and has independent increments. The process `η` is the
jump point process of `X` iff `a` is continuous. -/
theorem hasIndepIncrements_of_isMonotoneRepresentation {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {a : ℝ≥0 → EuclideanSpace ℝ (Fin d)} {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    (h : IsMonotoneRepresentation X a η P) :
    (∀ᵐ ω ∂P, X 0 ω = 0) ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) ∧ (∀ t, AEMeasurable (X t) P) ∧ HasIndepIncrements X P ∧
      (∀ᵐ ω ∂P, ∀ s t, s ≤ t → X t ω - X s ω ∈ nonnegOrthant d) ∧ ((∀ᵐ ω ∂P, η ω = jumpMeasure X ω) ↔ Continuous a) := by
  exact Kallenberg.Internal.LevyProcesses.hasIndepIncrements_of_isMonotoneRepresentation h

omit [IsProbabilityMeasure P] in
/-- [kallenberg2021], Theorem 16.3 (ii), any choice may occur: for every function `a` and every
extended Poisson process `η` with the properties in `IsMonotoneRepresentation`, there is a process
with this representation. In particular the integrals `∫_0^t ∫ x η(ds dx)` exist almost surely. -/
theorem exists_isMonotoneRepresentation_of_isExtendedPoissonProcess {a : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (ha : IsCadlag a)
    (hmono : ∀ s t, s ≤ t → a t - a s ∈ nonnegOrthant d) (hzero : a 0 = 0)
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hη : IsExtendedPoissonProcess η P)
    (hη0 : P.bind η ({0} ×ˢ Set.univ) = 0) (horth : P.bind η {p | p.2.val ∉ nonnegOrthant d} = 0)
    (hint : ∀ t : ℝ≥0, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min ‖p.2.val‖ₑ 1 ∂P.bind η < ∞) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), IsMonotoneRepresentation X a η P := by
  exact Kallenberg.Internal.LevyProcesses.exists_isMonotoneRepresentation_of_isExtendedPoissonProcess ha hmono hzero hη hη0 horth hint

end IndependentIncrements

/-! ### 16.4 and 16.5: the Poisson component and the fixed discontinuities -/

section JumpComponents

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

omit [IsProbabilityMeasure P] in
/-- [kallenberg2021], Proposition 16.4: let `η` be a Poisson process on `ℝ₊ × (ℝᵈ \ {0})` whose
intensity `μ` is finite on bounded sets, with fixed sites or not, and let
`Y^r_t = ∫_0^t ∫_{r < |x| ≤ 1} x (η - μ)(ds dx) + ∫_0^t ∫_{|x| > 1} x η(ds dx)`. There is
equivalence between: for every `t`, the laws of the symmetrizations of the `Y^r_t`, `r > 0`, are
tight; `∫_0^t ∫ (|x|² ∧ 1) μ(ds dx) < ∞` for every `t`; there is a process `Y`, with almost surely
right-continuous paths with left limits, such that almost surely `sup_{s ≤ t} |Y^r_s - Y_s| → 0` as
`r → 0`, for all `t`. -/
theorem isTightMeasureSet_symmetrizedLaw_compensatedJumpSum_tfae {μ : Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))}
    {η : Ω → Measure (ℝ≥0 × JumpVector (EuclideanSpace ℝ (Fin d)))} (hη : IsPoissonProcess η μ P)
    (hμ : μ.IsBoundedlyFinite) :
    [∀ t, IsTightMeasureSet
        ((fun r : ℝ ↦ symmetrizedLaw (P.map fun ω ↦ compensatedJumpSum (η ω) μ (jumpsAbove _ r) t)) '' Set.Ioi 0),
      ∀ t : ℝ≥0, ∫⁻ p in Set.Ioc 0 t ×ˢ Set.univ, min (‖p.2.val‖ₑ ^ 2) 1 ∂μ < ∞,
      ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), (∀ t, AEMeasurable (Y t) P) ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) ∧
        ∀ᵐ ω ∂P, ∀ t, Tendsto (fun r : ℝ ↦ ⨆ s ≤ t, ‖compensatedJumpSum (η ω) μ (jumpsAbove _ r) s - Y s ω‖ₑ)
          (𝓝[>] 0) (𝓝 0)].TFAE := by
  exact Kallenberg.Internal.LevyProcesses.isTightMeasureSet_symmetrizedLaw_compensatedJumpSum_tfae hη hμ

/-- [kallenberg2021], Proposition 16.5: let `ξ_s`, `s ∈ D`, be independent random vectors, where
`D ⊆ (0, ∞)` is countable, such that almost surely, for all `t`, there are finitely many `s ≤ t`
with `|ξ_s| > 1`. Let `D_n` be finite sets increasing to `D`, and let
`Y^n_t = ∑_{s ∈ D_n, s ≤ t} (ξ_s - E (ξ_s ; |ξ_s| ≤ 1))`. There is equivalence between: for every
`t`, the laws of the symmetrizations of the `Y^n_t` are tight;
`∑_{s ∈ D, s ≤ t} (Var (ξ_s ; |ξ_s| ≤ 1) + P(|ξ_s| > 1)) < ∞` for every `t`; there is a process `Y`,
with almost surely right-continuous paths with left limits, such that `Y^n_t → Y_t` almost surely,
for every `t`. The condition (ii) does not depend on the sets `D_n`. -/
theorem isTightMeasureSet_symmetrizedLaw_sum_tfae {D : Set ℝ≥0} (hD : D.Countable) (hD0 : 0 ∉ D) {ξ : D → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ : ∀ s, Measurable (ξ s)) (hindep : iIndepFun ξ P)
    (hlarge : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, {s : D | (s : ℝ≥0) ≤ t ∧ 1 < ‖ξ s ω‖}.Finite) {Dn : ℕ → Finset D} (hmono : Monotone Dn)
    (hDn : ∀ s, ∃ n, s ∈ Dn n) :
    [∀ t : ℝ≥0, IsTightMeasureSet (Set.range fun n ↦ symmetrizedLaw
        (P.map fun ω ↦ ∑ s ∈ (Dn n).filter fun s : D ↦ (s : ℝ≥0) ≤ t, (ξ s ω - truncMeanOf (ξ s) P 1))),
      ∀ t : ℝ≥0, ∑' s : {s : D // (s : ℝ≥0) ≤ t}, (unitTruncVariance (ξ s) P + P {ω | 1 < ‖ξ s ω‖}) < ∞,
      ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), (∀ t, AEMeasurable (Y t) P) ∧ (∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω) ∧
        ∀ t : ℝ≥0, ∀ᵐ ω ∂P, Tendsto
          (fun n ↦ ∑ s ∈ (Dn n).filter fun s : D ↦ (s : ℝ≥0) ≤ t, (ξ s ω - truncMeanOf (ξ s) P 1)) atTop (𝓝 (Y t ω))].TFAE := by
  exact Kallenberg.Internal.LevyProcesses.isTightMeasureSet_symmetrizedLaw_sum_tfae hD hD0 hξ hindep hlarge hmono hDn

end JumpComponents

/-! ### 16.6 and 16.7: regularization, complex exponentials -/

section Regularization

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ}

/-- [kallenberg2021], Proposition 16.6: a process `X` in `ℝᵈ` with independent increments is
right-continuous with left limits in probability iff it has a version whose paths are all
right-continuous with left limits, iff it has a version whose paths are almost surely so. Nothing is
assumed on `X_0`, which need not be independent of the increments. -/
theorem isCadlagInProbability_tfae {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, AEMeasurable (X t) P)
    (hindep : HasIndepIncrements X P) :
    [IsCadlagInProbability X P,
      ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), (∀ t, Measurable (Y t)) ∧ IsVersion P X Y ∧ ∀ ω, IsCadlag fun t ↦ Y t ω,
      ∃ Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d), IsVersion P X Y ∧ ∀ᵐ ω ∂P, IsCadlag fun t ↦ Y t ω].TFAE := by
  exact Kallenberg.Internal.LevyProcesses.isCadlagInProbability_tfae hXm hindep

/-- [kallenberg2021], Lemma 16.7: a sequence `x_n` in `ℝᵈ` converges iff, for Lebesgue-almost every
`u ∈ ℝᵈ`, the sequence `exp (i ⟨u, x_n⟩)` converges in `ℂ`. The limits are not named: the limit in
`ℂ` may depend on `u`. -/
theorem exists_tendsto_iff_ae_exists_tendsto_cexp (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    (∃ l, Tendsto x atTop (𝓝 l)) ↔ ∀ᵐ u : EuclideanSpace ℝ (Fin d), ∃ z : ℂ,
      Tendsto (fun n ↦ Complex.exp (Complex.I * (inner ℝ u (x n) : ℝ))) atTop (𝓝 z) := by
  exact Kallenberg.Internal.LevyProcesses.exists_tendsto_iff_ae_exists_tendsto_cexp x

end Regularization

/-! ### 16.8 and 16.9: orthogonality and independence, Gaussian processes -/

section Orthogonality

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {d d' : ℕ}

/-- [kallenberg2021], Lemma 16.8: let `(X, Y)` be a process with independent increments, with almost
surely right-continuous paths with left limits, and with `X_0 = 0` and `Y_0 = 0`, such that the
paths of `Y` are almost surely of pure jump type. Suppose that almost surely `X` and `Y` have no
common jump time. Then `X` and `Y` are independent processes iff, at each fixed time `t`, one of
them almost surely does not jump. Without this condition the independence can fail, see
`exists_pathJump_eq_zero_or_and_not_indepFun`. The condition holds if one of the two processes is
continuous in probability. -/
theorem indepFun_iff_of_pathJump_eq_zero_or {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d')}
    (hX : ∀ t, AEMeasurable (X t) P) (hY : ∀ t, AEMeasurable (Y t) P) (hindep : HasIndepIncrements (fun t ω ↦ (X t ω, Y t ω)) P)
    (hXcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) (hYjump : ∀ᵐ ω ∂P, IsPureJumpPath fun t ↦ Y t ω)
    (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) (hY0 : ∀ᵐ ω ∂P, Y 0 ω = 0)
    (hcommon : ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ X s ω) t = 0 ∨ pathJump (fun s ↦ Y s ω) t = 0) :
    IndepFun (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P ↔
      ∀ t, (∀ᵐ ω ∂P, pathJump (fun s ↦ X s ω) t = 0) ∨ ∀ᵐ ω ∂P, pathJump (fun s ↦ Y s ω) t = 0 := by
  exact Kallenberg.Internal.LevyProcesses.indepFun_iff_of_pathJump_eq_zero_or hX hY hindep hXcadlag hYjump hX0 hY0 hcommon

/-- [kallenberg2021], Lemma 16.8, the reading without a condition at the fixed times does not hold:
two processes with jointly independent increments, of pure jump type, that never jump together, need
not be independent. For `H` with `P(H = 0) = P(H = 1) = 1/2`, take `X_t = H 1 {t ≥ 1}` and
`Y_t = (1 - H) 1 {t ≥ 1}`. -/
theorem exists_pathJump_eq_zero_or_and_not_indepFun :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)), IsProbabilityMeasure P ∧
      (∀ t, Measurable (X t)) ∧ (∀ t, Measurable (Y t)) ∧ HasIndepIncrements (fun t ω ↦ (X t ω, Y t ω)) P ∧
        (∀ ω, IsCadlag fun t ↦ X t ω) ∧ (∀ ω, IsPureJumpPath fun t ↦ Y t ω) ∧ (∀ ω, X 0 ω = 0) ∧ (∀ ω, Y 0 ω = 0) ∧
          (∀ ω t, pathJump (fun s ↦ X s ω) t = 0 ∨ pathJump (fun s ↦ Y s ω) t = 0) ∧
            ¬ IndepFun (fun ω t ↦ X t ω) (fun ω t ↦ Y t ω) P := by
  exact Kallenberg.Internal.LevyProcesses.exists_pathJump_eq_zero_or_and_not_indepFun

/-- [kallenberg2021], Proposition 16.9: let `X` be a process in `ℝᵈ` with independent increments,
almost surely right-continuous with left limits, with `X_0 = 0`. The jumps of `X` are non-random,
that is, almost surely `ΔX_t = j_t` for all `t`, for some function `j`, iff `X` is Gaussian and
almost surely `X_t = b_t + G_t` for all `t`, where `G` is a continuous, centered Gaussian process
with independent increments, `G_0 = 0`, and `b` is a function that is right-continuous with left
limits, `b_0 = 0`. -/
theorem exists_pathJump_ae_eq_iff_isGaussianProcess {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hXm : ∀ t, AEMeasurable (X t) P)
    (hindep : HasIndepIncrements X P) (hcadlag : ∀ᵐ ω ∂P, IsCadlag fun t ↦ X t ω) (hzero : ∀ᵐ ω ∂P, X 0 ω = 0) :
    (∃ j : ℝ≥0 → EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P, ∀ t, pathJump (fun s ↦ X s ω) t = j t) ↔
      IsGaussianProcess X P ∧ ∃ (b : ℝ≥0 → EuclideanSpace ℝ (Fin d)) (G : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
        IsCadlag b ∧ b 0 = 0 ∧ IsContinuousGaussianAdditive G P ∧ ∀ᵐ ω ∂P, ∀ t, X t ω = b t + G t ω := by
  exact Kallenberg.Internal.LevyProcesses.exists_pathJump_ae_eq_iff_isGaussianProcess hXm hindep hcadlag hzero

end Orthogonality

end Kallenberg

