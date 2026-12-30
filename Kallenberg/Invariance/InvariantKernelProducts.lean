/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Invariance.Disintegration
public import Kallenberg.Kernel.DefinitionsSectionProduct
public import Kallenberg.Internal.MeasuresAndKernels.EquivariantRows
public import Kallenberg.Internal.MeasuresAndKernels.InvariantExample

/-! # Invariant products with kernels that are not s-finite

[kallenberg2021], 3.13. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MeasureTheory.Measure ProbabilityTheory.Kernel
open scoped ENNReal

namespace Kallenberg

/-! ### Lemma 3.13: invariant kernels and jointly invariant measures -/

section InvariantKernels

/-- For (ii) implies (i) in [kallenberg2021], Lemma 3.13, let `ν` be invariant on `S` and let `P` be
the product of `ν` and `κ` in the sense of `IsSectionProduct`. If for every `r` in `G` the equality
`κ_{rs} = (κ_s).map θ_r` holds for `ν`-almost every `s`, then `P` is jointly invariant on `S × T`.
Here `θ_r` is the action of `r` on `T`. The exceptional null set may depend on `r`. The actions of
each `r` on `S` and `T` must be measurable. It is not needed that `G` be a group, that `S` or `T` be
standard Borel, that `ν` be σ-finite, or that `κ` be s-finite. The existence of `P` is a hypothesis,
since a section product need not exist for a general kernel. For the equivalence with `compProd` for
s-finite kernels, see `MeasureTheory.Measure.smulInvariantMeasure_compProd_iff`. -/
theorem smulInvariantMeasure_of_isSectionProduct_of_ae_equivariant {G S T : Type*} [SMul G S] [SMul G T]
    [MeasurableSpace S] [MeasurableSpace T] [MeasurableConstSMul G S] [MeasurableConstSMul G T]
    {ν : Measure S} [SMulInvariantMeasure G S ν] {κ : Kernel S T} {P : Measure (S × T)} (hP : IsSectionProduct ν κ P)
    (hκ : ∀ r : G, ∀ᵐ s ∂ν, κ (r • s) = (κ s).map (r • ·)) :
    SMulInvariantMeasure G (S × T) P := by
  exact Kallenberg.Internal.MeasuresAndKernels.smulInvariantMeasure_of_isSectionProduct_of_ae_equivariant hP hκ

/-- A counterexample for the reading of [kallenberg2021], Lemma 3.13, in which (i) implies (ii) for
arbitrary kernels with a section product. There are a measurable group `G` with two elements acting
measurably on standard Borel spaces `S` and `T`, an invariant probability measure `ν` on `S`, and a
kernel `κ` from `S` to `T` with a jointly invariant section product `P`. For some `r` in `G`, the
equality `κ_{rs} = κ_s ∘ θ_r⁻¹` does not hold for `ν`-almost every `s`. In fact, if it holds almost
everywhere on a measurable set `A`, then `ν A = 0`. The set where the equality fails is not asserted
to be measurable or to have a null complement. The kernel `κ` is not s-finite. For the equivalence
for s-finite kernels, see `MeasureTheory.Measure.smulInvariantMeasure_compProd_iff`. In the example
`G` acts trivially on `S` and exchanges the two halves of `T = S × Y × {0, 1}`. The points `y` of
`Y` are codes for countable intersections of open subsets of `S`. A set `D ⊂ S` has a well-order
with null initial segments and has full outer measure under `ν`. For `s ∈ D`, let `u_s` be the code
of a null set containing the initial segment of `s`. The measure `β_s` assigns `0` to `B` if all
points of `B` have first coordinate `s` and the union of the sets coded by their second coordinates
is null. It assigns `∞` otherwise. This measure is unchanged by exchanging the two halves of `T`.
The measure `κ_s` is `β_s` plus a unit mass at `(s, u_s, 0)` when `s ∈ D`. For every measurable
`C ⊂ S × T`, Fubini's theorem gives `κ_s (C_s) = β_s (C_s)` for almost every `s`, so the added mass
does not change `P`. -/
theorem exists_isSectionProduct_smulInvariantMeasure_not_ae_equivariant :
    ∃ (G S T : Type) (_ : Group G) (_ : MeasurableSpace G) (_ : MeasurableSpace S) (_ : MeasurableSpace T)
      (_ : MulAction G S) (_ : MulAction G T) (ν : Measure S) (κ : Kernel S T) (P : Measure (S × T)),
      Nat.card G = 2 ∧ MeasurableMul₂ G ∧ MeasurableInv G ∧ StandardBorelSpace S ∧ StandardBorelSpace T ∧
      MeasurableSMul₂ G S ∧ MeasurableSMul₂ G T ∧
      IsProbabilityMeasure ν ∧ SMulInvariantMeasure G S ν ∧
      IsSectionProduct ν κ P ∧ SMulInvariantMeasure G (S × T) P ∧
      ¬ IsSFiniteKernel κ ∧
      ∃ r : G, (¬ ∀ᵐ s ∂ν, κ (r • s) = (κ s).map (r • ·)) ∧
        ∀ A : Set S, MeasurableSet A → (∀ᵐ s ∂ν.restrict A, κ (r • s) = (κ s).map (r • ·)) → ν A = 0 := by
  exact Kallenberg.Internal.MeasuresAndKernels.exists_isSectionProduct_smulInvariantMeasure_not_ae_equivariant

/-- For [kallenberg2021], Lemma 3.13, let `G` act on `S` and `T` with a measurable action map for
each `r ∈ G`. Suppose `T` has a countably generated σ-field, `ν` is invariant, and the section
product `P` of `ν` and `κ` is σ-finite. Then `P` is jointly invariant if and only if, for every
`r ∈ G`, `κ_{rs} = κ_s ∘ θ_r⁻¹` for `ν`-almost every `s`. This is the case needed for invariant
disintegration of a σ-finite measure. It is not needed that `ν` be σ-finite or that `κ` be s-finite.
For a counterexample without σ-finiteness of `P`, see
`exists_isSectionProduct_smulInvariantMeasure_not_ae_equivariant`. -/
theorem smulInvariantMeasure_iff_ae_equivariant_of_isSectionProduct {G S T : Type*} [Group G] [MulAction G S] [MulAction G T]
    [MeasurableSpace S] [MeasurableSpace T] [MeasurableSpace.CountablyGenerated T] [MeasurableConstSMul G S] [MeasurableConstSMul G T]
    {ν : Measure S} [SMulInvariantMeasure G S ν] {κ : Kernel S T} {P : Measure (S × T)} [SigmaFinite P]
    (hP : IsSectionProduct ν κ P) :
    SMulInvariantMeasure G (S × T) P ↔ ∀ r : G, ∀ᵐ s ∂ν, κ (r • s) = (κ s).map (r • ·) := by
  exact Kallenberg.Internal.MeasuresAndKernels.smulInvariantMeasure_iff_ae_equivariant_of_isSectionProduct hP

end InvariantKernels

end Kallenberg
