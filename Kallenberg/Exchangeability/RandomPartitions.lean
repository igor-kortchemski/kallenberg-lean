/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.PartitionLeadElements
public import Kallenberg.Internal.Exchangeability.SymmetricMarkedPartitions
public import Kallenberg.Internal.Exchangeability.ExchangeablePartitions

/-! # Symmetry and representations of marked partitions

[kallenberg2021], 28.23 to 28.25. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v w

/-- The unit interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg

/-! ### Theorem 28.23, Corollary 28.24 and Lemma 28.25: symmetric partitions -/

section SymmetricPartitions

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type v} [MeasurableSpace S]

/-- [kallenberg2021], Theorem 28.23 (Kingman, Kallenberg): let `F` be a class of maps on a countable
set `ι`, and let `(r, κ)` be a random partition of `ι` with marks in a Borel space `S`. The
partition is `F`-symmetric iff, on an extension of the probability space, there are a measurable
function `b : ℝ → S` and an `F`-symmetric family `ξ` of real random variables such that almost
surely `i ∼ j` iff `ξ_i = ξ_j`, and the mark of `i` is `b (ξ_i)`. This is formula (46) of the book,
for the partition and its marks instead of the array `κ_i 1{i ∼ j}`. The book also assumes that the
maps of `F` are injective; it is not needed. The family `ξ` is indexed by `ι`, which may be finite.
`S` is supposed nonempty because of the case `ι = ∅`. -/
theorem isSymmetricMarkedPartition_iff_exists_extension [StandardBorelSpace S] [Nonempty S] {ι : Type*} [Countable ι] {F : Set (ι → ι)}
    {r : Ω → Setoid ι} {κ : ι → Ω → S} (hr : IsMarkedPartition r κ) :
    IsSymmetricMarkedPartition F r κ P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (b : ℝ → S) (ξ : ι → Ω' → ℝ),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable b ∧ (∀ i, Measurable (ξ i)) ∧
          IsInvariantInLaw ξ (insert id F) P' ∧
            ∀ᵐ ω ∂P', (∀ i j, (r (π ω)).r i j ↔ ξ i ω = ξ j ω) ∧ ∀ i, κ i (π ω) = b (ξ i ω) := by
  exact Kallenberg.Internal.Exchangeability.isSymmetricMarkedPartition_iff_exists_extension hr

/-- [kallenberg2021], Corollary 28.24: a random partition of `ℕ` with marks is exchangeable iff it
is contractable: its law is invariant under the permutations of `ℕ` iff it is invariant under the
increasing maps `ℕ → ℕ`. The space of the marks is any measurable space. -/
theorem isSymmetricMarkedPartition_bijective_iff_strictMono {r : Ω → Setoid ℕ} {κ : ℕ → Ω → S} (hr : IsMarkedPartition r κ) :
    IsSymmetricMarkedPartition {p : ℕ → ℕ | Function.Bijective p} r κ P ↔ IsSymmetricMarkedPartition {p : ℕ → ℕ | StrictMono p} r κ P := by
  exact Kallenberg.Internal.Exchangeability.isSymmetricMarkedPartition_bijective_iff_strictMono hr

/-- [kallenberg2021], before Corollary 28.24: the equivalence fails for the partitions of `ℕ²`. The
non-random partition of `ℕ²` by the value of `max i j` is invariant when an increasing map is
applied to both coordinates, and not when a permutation is. All the marks are equal. -/
theorem isSymmetricMarkedPartition_ker_max_strictMono_and_not_bijective :
    let r : Ω → Setoid (ℕ × ℕ) := fun _ ↦ Setoid.ker fun t : ℕ × ℕ ↦ max t.1 t.2
    let κ : ℕ × ℕ → Ω → Unit := fun _ _ ↦ ()
    IsMarkedPartition r κ ∧ IsSymmetricMarkedPartition ((fun p : ℕ → ℕ ↦ Prod.map p p) '' {p | StrictMono p}) r κ P ∧
      ¬ IsSymmetricMarkedPartition ((fun p : ℕ → ℕ ↦ Prod.map p p) '' {p | Function.Bijective p}) r κ P := by
  exact Kallenberg.Internal.Exchangeability.isSymmetricMarkedPartition_ker_max_strictMono_and_not_bijective

/-- [kallenberg2021], Lemma 28.25: for the relation `r` of a partition of `ℕ` and an injective map
`p` of `ℕ`, there is an injective map `q` of `ℕ`, depending measurably on `r` and `p`, with
`q (m_j (r ∘ p)) = m_{p j} (r)` for every `j`. Here `(r ∘ p)_{ij} = r_{p i, p j}`, and `m_j` is the
lead element. The indicator array of the partition is written as a relation. -/
theorem exists_measurable_injective_leadElement_comp :
    ∃ q : (ℕ → ℕ → Prop) × (ℕ → ℕ) → ℕ → ℕ, Measurable q ∧ ∀ (r : ℕ → ℕ → Prop) (p : ℕ → ℕ), Equivalence r → Function.Injective p →
      Function.Injective (q (r, p)) ∧ ∀ j, q (r, p) (leadElement (fun i j ↦ r (p i) (p j)) j) = leadElement r (p j) := by
  exact Kallenberg.Internal.Exchangeability.exists_measurable_injective_leadElement_comp

end SymmetricPartitions

end Kallenberg

