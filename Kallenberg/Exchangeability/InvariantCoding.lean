/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.DefinitionsArray
public import Kallenberg.Internal.Exchangeability.FreeActionSelectors
public import Kallenberg.Internal.Exchangeability.ConditionalPairCoding
public import Kallenberg.Internal.Exchangeability.SymmetricArrayCoding
public import Kallenberg.Internal.Exchangeability.EquivariantRandomization

/-! # Symmetric coding functions and finite group actions

[kallenberg2021], 28.10, 28.11. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v w

namespace Kallenberg

/-! ### Lemma 28.10 and the hypothesis of Proposition 28.9 -/

section Coding

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S T : Type*} [MeasurableSpace S]
  [MeasurableSpace T]

variable {G : Type*} [Group G]

omit [MeasurableSpace T] in
/-- [kallenberg2021], Proposition 28.9, the hypothesis in the literal reading is never satisfied:
the identity of `G` moves no point. -/
theorem not_forall_ae_smul_ne [MulAction G T] (η : Ω → T) : ¬ ∀ r : G, ∀ᵐ ω ∂P, r • η ω ≠ η ω := by
  exact Kallenberg.Internal.Exchangeability.not_forall_ae_smul_ne η

/-- [kallenberg2021], Lemma 28.10 (i): a finite group `G` acts measurably on a Borel space `S`, and
no `r ≠ 1` in `G` has a fixed point. Then there is a measurable function `h : S → G` with
`h (r s) r = h (s)`. The σ-field on `G` is the class of all subsets. If no `r ∈ G` at all had a
fixed point, then `S` would be empty, see `isEmpty_of_forall_smul_ne`. -/
theorem exists_measurable_smul_mul_eq [Finite G] [MulAction G S] [MeasurableConstSMul G S] [StandardBorelSpace S]
    (hfree : ∀ r : G, r ≠ 1 → ∀ s : S, r • s ≠ s) :
    ∃ h : S → G, Measurable[_, ⊤] h ∧ ∀ (r : G) (s : S), h (r • s) * r = h s := by
  exact Kallenberg.Internal.Exchangeability.exists_measurable_smul_mul_eq hfree

/-- [kallenberg2021], Lemma 28.10 (ii): if `h (r s) r = h (s)`, then for every map `b` the function
`f (s) = h (s)⁻¹ b (h (s) s)` satisfies `f (r s) = r f (s)`. This holds for every such `h`, and `b`
may take its values in another space on which `G` acts; the book has `b : S → S`. -/
theorem inv_smul_apply_smul_smul {α β : Type*} [MulAction G α] [MulAction G β] {h : α → G}
    (hh : ∀ (r : G) (s : α), h (r • s) * r = h s) (b : α → β) (r : G) (s : α) :
    (h (r • s))⁻¹ • b (h (r • s) • r • s) = r • (h s)⁻¹ • b (h s • s) := by
  exact Kallenberg.Internal.Exchangeability.inv_smul_apply_smul_smul hh b r s

/-- [kallenberg2021], Lemma 28.10, the hypothesis in the literal reading is satisfied only by the
empty space: the identity of `G` fixes every point. -/
theorem isEmpty_of_forall_smul_ne {α : Type*} [MulAction G α] (h : ∀ (r : G) (s : α), r • s ≠ s) : IsEmpty α := by
  exact Kallenberg.Internal.Exchangeability.isEmpty_of_forall_smul_ne h

end Coding

/-! ### Lemma 28.11 -/

section SymmetricFunctions

variable {T E F S : Type*} {d : ℕ∞}

/-- [kallenberg2021], Lemma 28.11 (i): if `y_J = f (x̂_J)` for every `J` in `T̃^d`, then
`ŷ_J = f̂ (x̂_J)` for every `J`. The statement is on arrays that are not random; for random arrays
it is applied for each `ω`. -/
theorem arrayHat_toTupleIndex_eq_hat [LinearOrder T] {f : CodingFamily E S} {x : SetIndex T d → E} {y : SetIndex T d → S}
    (h : ∀ J, y J = f J.toTupleIndex.length (arrayHat x J.toTupleIndex)) (J : SetIndex T d) :
    arrayHat y J.toTupleIndex = f.hat J.toTupleIndex.length (arrayHat x J.toTupleIndex) := by
  exact Kallenberg.Internal.Exchangeability.arrayHat_toTupleIndex_eq_hat h J

/-- [kallenberg2021], Lemma 28.11 (ii): if `f` is symmetric and `y_k = f (x̂_k)` for every sequence
`k` in `T̂^(d)`, then `y_k` depends only on the set `k̃`, so that `y` is an array on `T̃^d` and
`ŷ_k` has a meaning, and `ŷ_k = f̂ (x̂_k)` for every `k`. -/
theorem arrayHat_eq_hat_of_isSymmetric [LinearOrder T] {f : CodingFamily E S} (hf : f.IsSymmetric) {x : SetIndex T d → E}
    {y : TupleIndex T d → S} (h : ∀ k, y k = f k.length (arrayHat x k)) :
    (∀ k, y k = y k.toSetIndex.toTupleIndex) ∧
      ∀ k, arrayHat (fun J ↦ y J.toTupleIndex) k = f.hat k.length (arrayHat x k) := by
  exact Kallenberg.Internal.Exchangeability.arrayHat_eq_hat_of_isSymmetric hf h

/-- [kallenberg2021], Lemma 28.11 (iii): if the coding functions `f` and `g` are symmetric, so is
`f ∘ ĝ`. -/
theorem codingFamily_isSymmetric_comp {f : CodingFamily F S} {g : CodingFamily E F} (hf : f.IsSymmetric) (hg : g.IsSymmetric) :
    (f.comp g).IsSymmetric := by
  exact Kallenberg.Internal.Exchangeability.codingFamily_isSymmetric_comp hf hg

/-- [kallenberg2021], Lemma 28.11 (iv): if the array `ξ` on `T̃^d` is exchangeable and `f` is
symmetric, then the array `η_J = f (ξ̂_J)` is exchangeable, even together with `ξ`; the second part
is the case of the sets `J` with exactly `n` elements. The book says "symmetric" for "exchangeable".
-/
theorem isExchangeableOnSets_coding_of_isSymmetric [LinearOrder T] [MeasurableSpace E] [MeasurableSpace S] {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} {f : CodingFamily E S} (hfm : ∀ n, Measurable (f n)) (hf : f.IsSymmetric)
    {ξ : SetIndex T d → Ω → E} (hξ : IsExchangeableOnSets ξ P) :
    IsExchangeableOnSets (fun J ω ↦ (ξ J ω, f J.toTupleIndex.length (arrayHat (fun K ↦ ξ K ω) J.toTupleIndex))) P ∧
      ∀ (n : ℕ) (hn : (n : ℕ∞) ≤ d), IsInvariantInLaw
        (fun (J : {J : Finset T // J.card = n}) ω ↦
          f _ (arrayHat (fun K ↦ ξ K ω) (SetIndex.toTupleIndex (⟨J.1, J.2.symm ▸ hn⟩ : SetIndex T d))))
        (Set.range fun (p : Equiv.Perm T) (J : {J : Finset T // J.card = n}) ↦
          ⟨J.1.map p.toEmbedding, (Finset.card_map _).trans J.2⟩) P := by
  exact Kallenberg.Internal.Exchangeability.isExchangeableOnSets_coding_of_isSymmetric hfm hf hξ

end SymmetricFunctions

end Kallenberg

