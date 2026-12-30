/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.ErgodicTheory.DefinitionsSmoothing
public import Kallenberg.PalmMeasures.Definitions
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Probability.HasLaw

/-! # Definitions: modified Palm distributions and averaged laws

[kallenberg2021], 31.6 to 31.8. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

/-! ### Definitions -/

namespace MeasureTheory

/-- [kallenberg2021], proof of Lemma 31.7: the invariant σ-field of pairs of a measure and a mark:
the measurable sets `I` of pairs with `θ_x⁻¹ I = I` for every `x` in `G`, where
`θ_x (μ, t) = (θ_x μ, x + t)`. The σ-field `𝓘_{ξ,η}` on the sample space is its inverse image under
`(ξ, η)`. -/
@[instance_reducible]
noncomputable def Measure.vaddPairInvariants (G S T : Type*) [MeasurableSpace S] [MeasurableSpace T] [VAdd G S] [VAdd G T] :
    MeasurableSpace (Measure S × T) :=
  MeasurableSpace.jointInvariants (Measure.vaddPair : G → Measure S × T → Measure S × T)

end MeasureTheory

namespace ProbabilityTheory

variable {Ω Ω' T : Type*} {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} [MeasurableSpace T] {d : ℕ} [AddAction (EuclideanSpace ℝ (Fin d)) T]

/-- [kallenberg2021], before Theorem 31.6: the modified Palm distribution of the pair `(ξ, η)`, that
is the measure `E ξ̄⁻¹ ∫_{[0,1)^d} 1{θ_{-x} (ξ, η) ∈ ·} ξ(dx)`, where `ξ̄` is the sample intensity.
That of `η` alone is the image under `Prod.snd`. The book defines it when `0 < ξ̄ < ∞` almost
surely. Under the hypotheses of `modifiedPalmDistribution_univ`, including finiteness of `P`, the
events `{ξ̄ = 0}` and `{ξ̄ = ∞}` do not contribute, and the mass is `P {0 < ξ̄ < ∞}`. -/
noncomputable def modifiedPalmDistribution (ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))) (η : Ω → T) (P : Measure Ω) :
    Measure (Measure (EuclideanSpace ℝ (Fin d)) × T) :=
  P.bind fun ω ↦ (sampleIntensity ξ P ω)⁻¹ •
    ((ξ ω).restrict (Kallenberg.euclideanCube 1)).map fun x ↦ Measure.vaddPair (-x) (ξ ω, η ω)

/-- [kallenberg2021], before Theorem 31.6: the pair `(ξ', η')` is a modified Palm version of
`(ξ, η)`: its law is the modified Palm distribution of `(ξ, η)`. The two pairs can be defined on
different spaces. -/
def IsModifiedPalmVersion (ξ' : Ω' → Measure (EuclideanSpace ℝ (Fin d))) (η' : Ω' → T) (P' : Measure Ω')
    (ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))) (η : Ω → T) (P : Measure Ω) : Prop :=
  HasLaw (fun ω ↦ (ξ' ω, η' ω)) (modifiedPalmDistribution ξ η P) P'

/-- [kallenberg2021], before Theorem 31.8: the averaged law `f ↦ E ‖μ‖⁻¹ ∫ f(θ_x (ξ, η)) μ(dx)` of
the pair `(ξ, η)`, for a measure `μ` on `ℝ^d`. Meant for `μ` finite and not `0`. -/
noncomputable def shiftAveragedLaw (μ : Measure (EuclideanSpace ℝ (Fin d))) (ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))) (η : Ω → T)
    (P : Measure Ω) : Measure (Measure (EuclideanSpace ℝ (Fin d)) × T) :=
  P.bind fun ω ↦ (μ Set.univ)⁻¹ • μ.map fun x ↦ Measure.vaddPair x (ξ ω, η ω)

/-- In the setting before Theorem 31.8 of [kallenberg2021], the averaged law of the pair `(ξ, η)` is
given by `f ↦ E (ξ p)⁻¹ ∫ f(θ_{-x} (ξ, η)) p(x) ξ(dx)`. It describes the pair seen from the points
of `ξ` chosen with the weight `p`. The events `{ξ p = 0}` and `{ξ p = ∞}` do not contribute, so the
mass can be less than `1`, see `pointAveragedLaw_univ`. -/
noncomputable def pointAveragedLaw (p : EuclideanSpace ℝ (Fin d) → ℝ≥0) (ξ : Ω → Measure (EuclideanSpace ℝ (Fin d))) (η : Ω → T)
    (P : Measure Ω) : Measure (Measure (EuclideanSpace ℝ (Fin d)) × T) :=
  P.bind fun ω ↦ (∫⁻ x, p x ∂ξ ω)⁻¹ •
    ((ξ ω).withDensity fun x ↦ (p x : ℝ≥0∞)).map fun x ↦ Measure.vaddPair (-x) (ξ ω, η ω)

end ProbabilityTheory
