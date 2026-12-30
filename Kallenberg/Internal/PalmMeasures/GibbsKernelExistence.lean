/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.StandardBorelMeasureSpace
public import Kallenberg.Internal.PalmMeasures.CompoundCampbellSigmaFiniteness

/-! # Existence of Gibbs kernels and of reduced Palm kernels

Proof of the existence and uniqueness statements of [kallenberg2021] before Theorem 31.14 and before
Theorem 31.19, stated in `Kallenberg.PalmMeasures.CompoundCampbell`. The compound Campbell measure
is σ-finite, so it has a maximal partial disintegration with respect to the law of the point
process, and a disintegration with respect to its first marginal. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

/-! ### Maximal partial disintegrations -/

/-- Two maximal partial disintegrations of the same measure `ρ` with respect to the same measure
`ν` agree almost everywhere. -/
theorem isMaximalPartialDisintegration_ae_eq {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    {κ κ' : Kernel S T} {ν : Measure S} {ρ : Measure (S × T)}
    (hκ : κ.IsMaximalPartialDisintegration ν ρ) (hκ' : κ'.IsMaximalPartialDisintegration ν ρ) :
    ∀ᵐ s ∂ν, κ s = κ' s := by
  filter_upwards [hκ.ae_le_of_compProd_le κ' hκ'.isSFiniteKernel hκ'.compProd_le,
    hκ'.ae_le_of_compProd_le κ hκ.isSFiniteKernel hκ.compProd_le] with s h1 h2
  exact le_antisymm h2 h1

/-! ### Existence and uniqueness of Gibbs kernels -/

/-- [kallenberg2021], before Theorem 31.14: a Gibbs kernel exists, and it is unique up to a null set
for the law of `ξ`. -/
theorem exists_isGibbsKernel_and_ae_eq {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : Ω → Measure S} [StandardBorelSpace S] [IsProbabilityMeasure P]
    (hξ : IsPointProcess ξ P) :
    (∃ G, IsGibbsKernel G ξ P) ∧
      ∀ G G', IsGibbsKernel G ξ P → IsGibbsKernel G' ξ P →
        ∀ᵐ ω ∂P, G (ξ ω).boundedlyFiniteVersion = G' (ξ ω).boundedlyFiniteVersion := by
  have : StandardBorelSpace (BoundedlyFiniteMeasure S) :=
    standardBorelSpace_boundedlyFiniteMeasure
  have hf : Measurable (fun ω ↦ (ξ ω).boundedlyFiniteVersion) :=
    Kallenberg.Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable
  have : SigmaFinite (compoundCampbellMeasure ξ P) := sigmaFinite_compoundCampbellMeasure hξ
  have : SigmaFinite ((compoundCampbellMeasure ξ P).map Prod.swap) :=
    MeasurableEquiv.sigmaFinite_map (μ := compoundCampbellMeasure ξ P)
      (MeasurableEquiv.prodComm (α := BoundedlyFiniteMeasure S)
        (β := BoundedlyFiniteMeasure S))
  have hmax := Measure.exists_maximal_kernel_compProd_le
    (P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion)
    ((compoundCampbellMeasure ξ P).map Prod.swap)
  dsimp only at hmax
  obtain ⟨G, -, hGmax, -⟩ := hmax
  refine ⟨⟨G, ⟨inferInstance, hGmax.1, hGmax.2.1, hGmax.2.2⟩⟩, ?_⟩
  intro G G' hG hG'
  have huniq : ∀ᵐ s ∂(P.map fun ω ↦ (ξ ω).boundedlyFiniteVersion), G s = G' s :=
    isMaximalPartialDisintegration_ae_eq hG hG'
  exact ae_of_ae_map hf.aemeasurable huniq

/-! ### Existence of reduced Palm kernels -/

/-- [kallenberg2021], before Theorem 31.19: reduced, compound Palm kernels exist, for a supporting
measure `ν` with the null sets of the first marginal of the compound Campbell measure. -/
theorem exists_isReducedPalmKernel {S : Type*} [MeasurableSpace S] [Bornology S]
    [LocalizedSpace S] {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : Ω → Measure S} [StandardBorelSpace S] [IsProbabilityMeasure P]
    (hξ : IsPointProcess ξ P) :
    ∃ ν Q, IsReducedPalmKernel Q ν ξ P ∧ ν ≪ (compoundCampbellMeasure ξ P).fst ∧
      (compoundCampbellMeasure ξ P).fst ≪ ν := by
  have : StandardBorelSpace (BoundedlyFiniteMeasure S) :=
    standardBorelSpace_boundedlyFiniteMeasure
  have : SigmaFinite (compoundCampbellMeasure ξ P) := sigmaFinite_compoundCampbellMeasure hξ
  obtain ⟨ν, Q, hνσ, hac, hQs, hQj, hC⟩ :=
    Measure.exists_isJointlySigmaFinite_eq_compProd (compoundCampbellMeasure ξ P)
  exact ⟨ν, Q, ⟨hνσ, hQs, hQj, hC⟩, hac.1, hac.2⟩

end Kallenberg.Internal.PalmMeasures
