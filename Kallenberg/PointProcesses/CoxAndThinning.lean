/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PointProcesses.Definitions
public import Kallenberg.Internal.PointProcesses.MixedPoissonCharacterization
public import Kallenberg.Internal.PointProcesses.CoxProcessExtensions
public import Kallenberg.Internal.PointProcesses.KernelTransformExistence
public import Kallenberg.Internal.PointProcesses.CoxProcessIntegrability
public import Kallenberg.Internal.PointProcesses.CoxThinningUniqueness

/-! # Mixed processes, Cox processes and thinnings

[kallenberg2021], 15.4 to 15.7. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v w

/-! ### Definitions -/

namespace Kallenberg

/-! ### 15.4: mixed Poisson and binomial processes -/

section Mixed

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S]

/-- [kallenberg2021], Theorem 15.4, (i) ⇔ (ii): a point process is a mixed Poisson process or a
mixed binomial process iff its restrictions to the bounded measurable sets are mixed binomial
processes. It is enough to consider the sets of one localizing sequence `K n`. The base measure and
the mixing variable of the restriction to `B` may depend on `B`. The space is not empty, because a
mixed binomial process is based on a probability measure on `S`. -/
theorem isMixed_tfae [StandardBorelSpace S] [Nonempty S] [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
    (hξ : IsPointProcess ξ P) {K : ℕ → Set S} (hK : Monotone K) (hKm : ∀ n, MeasurableSet (K n))
    (hKb : ∀ n, Bornology.IsBounded (K n)) (hKc : ∀ B, Bornology.IsBounded B → ∃ n, B ⊆ K n) :
    List.TFAE [
      (∃ (μ : Measure S) (α : Ω → ℝ≥0), IsMixedPoissonProcess ξ μ α P) ∨
        ∃ (μ : Measure S) (κ : Ω → ℕ), IsMixedBinomialProcess ξ μ κ P,
      ∀ B, MeasurableSet B → Bornology.IsBounded B →
        ∃ (μ : Measure S) (κ : Ω → ℕ), IsMixedBinomialProcess (fun ω ↦ (ξ ω).restrict B) μ κ P,
      ∀ n, ∃ (μ : Measure S) (κ : Ω → ℕ), IsMixedBinomialProcess (fun ω ↦ (ξ ω).restrict (K n)) μ κ P] := by
  exact Kallenberg.Internal.PointProcesses.isMixed_tfae hξ hK hKm hKb hKc

/-- [kallenberg2021], Theorem 15.4 (iii): for a mixed Poisson or mixed binomial process `ξ` and a
bounded measurable set `B`, the restrictions of `ξ` to `B` and to `Bᶜ` are conditionally independent
given `ξ B`. -/
theorem condIndepField_restrict_of_isMixed [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S}
    (hξ : (∃ (μ : Measure S) (α : Ω → ℝ≥0), IsMixedPoissonProcess ξ μ α P) ∨
      ∃ (μ : Measure S) (κ : Ω → ℕ), IsMixedBinomialProcess ξ μ κ P)
    {B : Set S} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    CondIndepField (MeasurableSpace.comap (fun ω ↦ ξ ω B) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict B) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (ξ ω).restrict Bᶜ) inferInstance) P := by
  exact Kallenberg.Internal.PointProcesses.condIndepField_restrict_of_isMixed hξ hB hBb

/-- [kallenberg2021], proof of Theorem 15.4: the base measure of a mixed binomial process is unique,
unless the process is almost surely zero. The mixing variable is always unique up to a null set, see
`ae_apply_univ_of_isMixedBinomialProcess`. -/
theorem eq_of_isMixedBinomialProcess {ξ : Ω → Measure S} {μ μ' : Measure S} {κ κ' : Ω → ℕ}
    (hξ : IsMixedBinomialProcess ξ μ κ P) (hξ' : IsMixedBinomialProcess ξ μ' κ' P) (h0 : ¬ ∀ᵐ ω ∂P, ξ ω = 0) :
    μ = μ' := by
  exact Kallenberg.Internal.PointProcesses.eq_of_isMixedBinomialProcess hξ hξ' h0

/-- [kallenberg2021], proof of Theorem 15.4: the base measure of a mixed Poisson process is unique
up to a factor, unless the process is almost surely zero. The law of the mixing variable is then
unique up to the inverse factor. If the base measure is infinite, the mixing variable itself is so,
almost surely. -/
theorem exists_eq_smul_of_isMixedPoissonProcess [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} {μ μ' : Measure S}
    {α α' : Ω → ℝ≥0} (hξ : IsMixedPoissonProcess ξ μ α P) (hξ' : IsMixedPoissonProcess ξ μ' α' P)
    (h0 : ¬ ∀ᵐ ω ∂P, ξ ω = 0) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ μ' = (c : ℝ≥0∞) • μ ∧ IdentDistrib α (fun ω ↦ c * α' ω) P P ∧
      (μ Set.univ = ∞ → ∀ᵐ ω ∂P, α ω = c * α' ω) := by
  exact Kallenberg.Internal.PointProcesses.exists_eq_smul_of_isMixedPoissonProcess hξ hξ' h0

/-- [kallenberg2021], Theorem 15.4: the zero process is a mixed binomial process based on every
probability measure, and a mixed Poisson process based on every measure that is finite on bounded
sets. Its base measure is not unique. -/
theorem isMixed_of_ae_eq_zero [Bornology S] [LocalizedSpace S] {ξ : Ω → Measure S} (hξ : Measurable ξ)
    (h0 : ∀ᵐ ω ∂P, ξ ω = 0) :
    (∀ μ : Measure S, IsProbabilityMeasure μ → IsMixedBinomialProcess ξ μ (fun _ ↦ 0) P) ∧
      ∀ μ : Measure S, μ.IsBoundedlyFinite → IsMixedPoissonProcess ξ μ (fun _ ↦ 0) P := by
  exact Kallenberg.Internal.PointProcesses.isMixed_of_ae_eq_zero hξ h0

end Mixed

/-! ### 15.5: existence of Cox processes and transforms -/

section Existence

variable {Ω : Type u} {S : Type v} {T : Type w} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  [MeasurableSpace S] [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] [MeasurableSpace T] [StandardBorelSpace T]
  [Bornology T] [LocalizedSpace T]

/-- [kallenberg2021], Theorem 15.5 (i): for every random measure `η` on `S` there is a Cox process
directed by `η`, on an extension of the probability space. Its values can be taken to be point
measures, finite on bounded sets, for every `ω`. -/
theorem exists_extension_isCoxProcess {η : Ω → Measure S} (hη : IsRandomMeasure η P) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ξ : Ω' → Measure S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        (∀ ω, (ξ ω).IsBoundedlyFinite ∧ (ξ ω).IsPointMeasure) ∧ IsCoxProcess ξ (fun ω ↦ η (π ω)) P' := by
  exact Kallenberg.Internal.PointProcesses.exists_extension_isCoxProcess hη

/-- [kallenberg2021], Theorem 15.5 (i), as a law: for every law `Q` of a random measure, the
coordinates of the law `Q (dμ) poissonKernel (μ, dξ)` are a directing measure with law `Q` and a Cox
process directed by it. -/
theorem isCoxProcess_snd_fst (Q : Measure (Measure S)) [IsProbabilityMeasure Q] (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite) :
    HasLaw Prod.fst Q (Q ⊗ₘ poissonKernel S) ∧
      IsCoxProcess (Prod.snd : Measure S × Measure S → Measure S) Prod.fst (Q ⊗ₘ poissonKernel S) := by
  exact Kallenberg.Internal.PointProcesses.isCoxProcess_snd_fst Q hQ

/-- [kallenberg2021], Theorem 15.5 (ii): a point process `ξ` has a `ν`-transform, on an extension of
the probability space, iff the measure `ξ ν` is almost surely finite on bounded sets. -/
theorem exists_extension_isKernelTransform_iff {ξ : Ω → Measure S} (hξ : IsPointProcess ξ P) (ν : Kernel S T)
    [IsMarkovKernel ν] :
    (∃ (Ω' : Type (max u w)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ζ : Ω' → Measure T),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        (∀ ω, (ζ ω).IsBoundedlyFinite ∧ (ζ ω).IsPointMeasure) ∧ IsKernelTransform ζ (fun ω ↦ ξ (π ω)) ν P') ↔
      ∀ᵐ ω ∂P, ((ξ ω).bind ν).IsBoundedlyFinite := by
  exact Kallenberg.Internal.PointProcesses.exists_extension_isKernelTransform_iff hξ ν

/-- [kallenberg2021], Theorem 15.5 (ii): if `ξ` has a `ν`-transform on the same probability space,
then `ξ ν` is almost surely finite on bounded sets. -/
theorem ae_isBoundedlyFinite_bind_of_isKernelTransform {ξ : Ω → Measure S} {ν : Kernel S T} [IsMarkovKernel ν]
    {ζ : Ω → Measure T} (hζ : IsKernelTransform ζ ξ ν P) : ∀ᵐ ω ∂P, ((ξ ω).bind ν).IsBoundedlyFinite := by
  exact Kallenberg.Internal.PointProcesses.ae_isBoundedlyFinite_bind_of_isKernelTransform hζ

/-- [kallenberg2021], Theorem 15.5 (ii), as a law: for every law `Q` of a point process such that
`μ ν` is finite on bounded sets for `Q`-almost every `μ`, the coordinates of the law
`Q (dμ) transformKernel ν (μ, dζ)` are a point process with law `Q` and a `ν`-transform of it. -/
theorem isKernelTransform_snd_fst (Q : Measure (Measure S)) [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ μ ∂Q, μ.IsBoundedlyFinite ∧ μ.IsPointMeasure) (ν : Kernel S T) [IsMarkovKernel ν]
    (hν : ∀ᵐ μ ∂Q, (μ.bind ν).IsBoundedlyFinite) :
    HasLaw Prod.fst Q (Q ⊗ₘ transformKernel ν) ∧
      IsKernelTransform (Prod.snd : Measure S × Measure T → Measure T) Prod.fst ν (Q ⊗ₘ transformKernel ν) := by
  exact Kallenberg.Internal.PointProcesses.isKernelTransform_snd_fst Q hQ ν hν

/-- [kallenberg2021], Theorem 15.5 (ii): the statement does not hold without a condition on `ξ ν`.
The points `0, 1, 2, …` of `ℕ`, where the bounded sets are the finite sets, are all sent to the
point `0`. No transform exists, on any probability space. -/
theorem not_exists_isKernelTransform_count :
    IsPointProcess (fun _ : Unit ↦ (Measure.count : Measure ℕ)) (Measure.dirac ()) ∧
      ∀ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (ζ : Ω' → Measure ℕ), IsProbabilityMeasure P' →
        ¬ IsKernelTransform ζ (fun _ ↦ Measure.count) (Kernel.const ℕ (Measure.dirac 0)) P' := by
  exact Kallenberg.Internal.PointProcesses.not_exists_isKernelTransform_count

/-- [kallenberg2021], before Theorem 15.5: every point process has a `ρ`-randomization, on an
extension of the probability space. No condition is needed, since a bounded set of `S × T` has a
bounded projection on `S`. -/
theorem exists_extension_isRandomization {ξ : Ω → Measure S} (hξ : IsPointProcess ξ P) (ρ : Kernel S T) [IsMarkovKernel ρ] :
    ∃ (Ω' : Type (max u v w)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ζ : Ω' → Measure (S × T)),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        IsRandomization ζ (fun ω ↦ ξ (π ω)) ρ P' := by
  exact Kallenberg.Internal.PointProcesses.exists_extension_isRandomization hξ ρ

/-- [kallenberg2021], after Theorem 15.5: every point process has a `p`-thinning, on an extension of
the probability space. -/
theorem exists_extension_isThinning {ξ : Ω → Measure S} (hξ : IsPointProcess ξ P) {p : S → I} (hp : Measurable p) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ζ : Ω' → Measure S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        IsThinning ζ (fun ω ↦ ξ (π ω)) p P' := by
  exact Kallenberg.Internal.PointProcesses.exists_extension_isThinning hξ hp

omit [StandardBorelSpace S] [Bornology S] [LocalizedSpace S] in
/-- [kallenberg2021], before Theorem 15.5: for every probability measure `μ` on `S` and every random
variable `κ` in `ℤ₊` there is a mixed binomial process based on `μ` and `κ`, on an extension of the
probability space. -/
theorem exists_extension_isMixedBinomialProcess (μ : Measure S) [IsProbabilityMeasure μ] {κ : Ω → ℕ} (hκ : Measurable κ) :
    ∃ (Ω' : Type (max u v)) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ξ : Ω' → Measure S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
        IsMixedBinomialProcess ξ μ (fun ω ↦ κ (π ω)) P' := by
  exact Kallenberg.Internal.PointProcesses.exists_extension_isMixedBinomialProcess μ hκ

end Existence

/-! ### 15.6: simplicity and integrability of Cox processes -/

section Integrability

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] [MeasurableSpace S] [Bornology S]
  [LocalizedSpace S]

/-- [kallenberg2021], Lemma 15.6 (i): a Cox process is almost surely simple iff its directing
measure is almost surely diffuse. -/
theorem ae_isSimplePointMeasure_iff_of_isCoxProcess [StandardBorelSpace S] {ξ η : Ω → Measure S} (hξ : IsCoxProcess ξ η P) :
    (∀ᵐ ω ∂P, (ξ ω).IsSimplePointMeasure) ↔ ∀ᵐ ω ∂P, NullSingletonClass (η ω) := by
  exact Kallenberg.Internal.PointProcesses.ae_isSimplePointMeasure_iff_of_isCoxProcess hξ

/-- [kallenberg2021], Lemma 15.6 (ii): for a Cox process directed by `η` and a measurable function
`f ≥ 0`, almost surely `ξ f < ∞` iff `η (f ∧ 1) < ∞`. The function `f` has finite values, as in the
book; its support need not be bounded. -/
theorem ae_lintegral_lt_top_iff_of_isCoxProcess {ξ η : Ω → Measure S} (hξ : IsCoxProcess ξ η P) {f : S → ℝ≥0}
    (hf : Measurable f) :
    ∀ᵐ ω ∂P, ∫⁻ s, f s ∂ξ ω < ∞ ↔ ∫⁻ s, min (f s : ℝ≥0∞) 1 ∂η ω < ∞ := by
  exact Kallenberg.Internal.PointProcesses.ae_lintegral_lt_top_iff_of_isCoxProcess hξ hf

end Integrability

/-! ### 15.7: uniqueness for Cox processes and thinnings -/

section CoxUniqueness

variable {Ω Ω' S : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω} [IsProbabilityMeasure P]
  {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace S] [Bornology S] [LocalizedSpace S]

/-- [kallenberg2021], Lemma 15.7, for Cox processes: two Cox processes have the same law iff their
directing measures have the same law. The two processes may be defined on different probability
spaces. -/
theorem identDistrib_iff_of_isCoxProcess {ξ η : Ω → Measure S} {ξ' η' : Ω' → Measure S} (hξ : IsCoxProcess ξ η P)
    (hξ' : IsCoxProcess ξ' η' P') : IdentDistrib ξ ξ' P P' ↔ IdentDistrib η η' P P' := by
  exact Kallenberg.Internal.PointProcesses.identDistrib_iff_of_isCoxProcess hξ hξ'

/-- [kallenberg2021], Lemma 15.7, for thinnings: for a fixed `p` with values in `(0, 1]`, two
`p`-thinnings have the same law iff the original point processes have the same law. The book takes
`p` constant; here `p` is a measurable function. -/
theorem identDistrib_iff_of_isThinning [StandardBorelSpace S] {ξ η : Ω → Measure S} {ξ' η' : Ω' → Measure S} {p : S → I}
    (hp : ∀ s, 0 < p s) (hξ : IsThinning ξ η p P) (hξ' : IsThinning ξ' η' p P') :
    IdentDistrib ξ ξ' P P' ↔ IdentDistrib η η' P P' := by
  exact Kallenberg.Internal.PointProcesses.identDistrib_iff_of_isThinning hp hξ hξ'

end CoxUniqueness

end Kallenberg

