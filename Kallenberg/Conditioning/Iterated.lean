/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Conditioning.IteratedDefinitions
public import Kallenberg.Internal.Conditioning.Iterated

/-! # Iterated conditioning

[kallenberg2021], 8.15.

The statements concern conditional laws given as kernels on the value spaces, not random measures on
`Ω`; a corollary treats each event. -/

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory

namespace Kallenberg

variable {Ω S T U : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S] [MeasurableSpace T]
  [MeasurableSpace U] {P : Measure Ω} [IsProbabilityMeasure P]
  [StandardBorelSpace S] [Nonempty S] [StandardBorelSpace T] [Nonempty T] [StandardBorelSpace U]
  [Nonempty U] {ξ : Ω → S} {η : Ω → T} {ζ : Ω → U}

/-- [kallenberg2021], before Theorem 8.15: the iterated conditional law exists. -/
theorem exists_isIteratedCondDistrib (hξ : Measurable ξ) (hη : Measurable η) (hζ : Measurable ζ) :
    ∃ (ν : Kernel (S × T) U) (_ : IsMarkovKernel ν), IsIteratedCondDistrib ν ξ η ζ P := by
  exact Internal.Conditioning.Iterated.exists_isIteratedCondDistrib hξ hη hζ

/-- [kallenberg2021], Theorem 8.15(i), on the value spaces: iterating in either order gives the
conditional law of `ζ` given `(ξ, η)`. -/
theorem _root_.ProbabilityTheory.IsIteratedCondDistrib.ae_eq_condDistrib (hξ : Measurable ξ) (hη : Measurable η)
    (hζ : Measurable ζ) {ν : Kernel (S × T) U} {ν' : Kernel (T × S) U} [IsMarkovKernel ν]
    [IsMarkovKernel ν'] (hν : IsIteratedCondDistrib ν ξ η ζ P)
    (hν' : IsIteratedCondDistrib ν' η ξ ζ P) :
    (∀ᵐ ω ∂P, ν (ξ ω, η ω) = condDistrib ζ (fun ω ↦ (ξ ω, η ω)) P (ξ ω, η ω)) ∧
      ∀ᵐ ω ∂P, ν' (η ω, ξ ω) = condDistrib ζ (fun ω ↦ (ξ ω, η ω)) P (ξ ω, η ω) := by
  exact Internal.Conditioning.Iterated.IsIteratedCondDistrib.ae_eq_condDistrib hξ hη hζ hν hν'

/-- [kallenberg2021], Theorem 8.15(ii), on the value spaces. -/
theorem _root_.ProbabilityTheory.IsIteratedCondDistrib.condDistrib_ae_eq_snd_compProd (hξ : Measurable ξ)
    (hη : Measurable η) (hζ : Measurable ζ) {ν : Kernel (S × T) U} [IsMarkovKernel ν]
    (hν : IsIteratedCondDistrib ν ξ η ζ P) :
    condDistrib ζ ξ P =ᵐ[P.map ξ] (condDistrib η ξ P ⊗ₖ ν).snd := by
  exact Internal.Conditioning.Iterated.IsIteratedCondDistrib.condDistrib_ae_eq_snd_compProd hξ hη hζ hν

/-- [kallenberg2021], Theorem 8.15, for each event `H = ζ⁻¹ B`: with `𝓕 = σ(ξ)` and `𝓖 = σ(η)`,
iterating the conditioning in either order gives `P(H | 𝓕 ∨ 𝓖)` almost surely, and taking the
conditional expectation given `𝓕` of either iterated version gives `P(H | 𝓕)` almost surely. The
exceptional null sets may depend on `B`. -/
theorem _root_.ProbabilityTheory.IsIteratedCondDistrib.ae_eq_condProb (hξ : Measurable ξ) (hη : Measurable η)
    (hζ : Measurable ζ) {ν : Kernel (S × T) U} {ν' : Kernel (T × S) U} [IsMarkovKernel ν]
    [IsMarkovKernel ν'] (hν : IsIteratedCondDistrib ν ξ η ζ P)
    (hν' : IsIteratedCondDistrib ν' η ξ ζ P) {B : Set U} (hB : MeasurableSet B) :
    ((fun ω ↦ (ν (ξ ω, η ω)).real B) =ᵐ[P]
        P⟦ζ ⁻¹' B | MeasurableSpace.comap ξ inferInstance ⊔ MeasurableSpace.comap η inferInstance⟧) ∧
      ((fun ω ↦ (ν' (η ω, ξ ω)).real B) =ᵐ[P]
        P⟦ζ ⁻¹' B | MeasurableSpace.comap ξ inferInstance ⊔ MeasurableSpace.comap η inferInstance⟧) ∧
      (P[fun ω ↦ (ν (ξ ω, η ω)).real B | MeasurableSpace.comap ξ inferInstance] =ᵐ[P]
        P⟦ζ ⁻¹' B | MeasurableSpace.comap ξ inferInstance⟧) ∧
      (P[fun ω ↦ (ν' (η ω, ξ ω)).real B | MeasurableSpace.comap ξ inferInstance] =ᵐ[P]
        P⟦ζ ⁻¹' B | MeasurableSpace.comap ξ inferInstance⟧) := by
  exact Internal.Conditioning.Iterated.IsIteratedCondDistrib.ae_eq_condProb hξ hη hζ hν hν' hB

end Kallenberg
