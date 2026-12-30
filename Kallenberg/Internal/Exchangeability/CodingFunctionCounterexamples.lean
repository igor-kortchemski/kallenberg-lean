/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.CodingCounterexamples

/-! # Auxiliary results: Two counterexamples on equivalent coding functions

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ContractableArrays`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

namespace Kallenberg.Internal.Exchangeability

/-- The injection of `Option ℕ` into the subsets of `ℕ` of size at most two,
`none ↦ ∅` and `some i ↦ {i}`. -/
private def optionSetIndex : Option ℕ → SetIndex ℕ (2 : ℕ)
  | none => SetIndex.empty
  | some i => SetIndex.single i

private lemma optionSetIndex_injective : Function.Injective optionSetIndex := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some j =>
      have hv : (∅ : Finset ℕ) = {j} := congrArg Subtype.val h
      exact (Finset.empty_ne_singleton j hv).elim
  | some i =>
    cases b with
    | none =>
      have hv : ({i} : Finset ℕ) = ∅ := congrArg Subtype.val h
      exact (Finset.singleton_ne_empty i hv).elim
    | some j =>
      congr
      exact Finset.singleton_inj.mp (congrArg Subtype.val h)

/-- The family `(ξ_∅, ξ_{i})` of a uniform family on subsets of size at most two is a
uniform family indexed by `Option ℕ`. -/
private lemma isUniformFamily_optionSetIndex {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {ξ : SetIndex ℕ (2 : ℕ) → Ω → I} (hU : IsUniformFamily ξ P) :
    IsUniformFamily (fun o : Option ℕ ↦ ξ (optionSetIndex o)) P :=
  ⟨fun o ↦ hU.measurable (optionSetIndex o),
    fun o ↦ hU.hasLaw (optionSetIndex o),
    hU.iIndepFun.precomp (g := optionSetIndex) optionSetIndex_injective⟩

/-- Restriction of a sequence indexed by `ℕ` to the pairs `(i, j)` with `i ≠ j`, by taking
the coordinate `i`. -/
private lemma measurable_precompOffDiag {S : Type*} [MeasurableSpace S] :
    Measurable (fun (x : ℕ → S) (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ x t.1.1) := by
  rw [measurable_pi_iff]
  intro t
  exact measurable_pi_apply t.1.1

/-- [kallenberg2021], footnote to Theorem 28.3: the array counterexample for the
measure-preserving functions of the single variables. -/
theorem exists_identDistrib_offDiag_not_exists_measurePreserving {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : SetIndex ℕ (2 : ℕ) → Ω → I} (hU : IsUniformFamily ξ P) :
    ∃ f g : I × I × I × I → I × I, Measurable f ∧ Measurable g ∧
      IdentDistrib
        (fun ω (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ f (ξ .empty ω, ξ (.single t.1.1) ω, ξ (.single t.1.2) ω, ξ (.pair t.1.1 t.1.2) ω))
        (fun ω (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ g (ξ .empty ω, ξ (.single t.1.1) ω, ξ (.single t.1.2) ω, ξ (.pair t.1.1 t.1.2) ω)) P P ∧
        ¬ ∃ T T' U U' V V' : I → I, MeasurePreserving T volume volume ∧ MeasurePreserving T' volume volume ∧
          MeasurePreserving U volume volume ∧ MeasurePreserving U' volume volume ∧ MeasurePreserving V volume volume ∧
            MeasurePreserving V' volume volume ∧ ∀ i j, i ≠ j → ∀ᵐ ω ∂P,
              f (T (ξ .empty ω), U (ξ (.single i) ω), U (ξ (.single j) ω), V (ξ (.pair i j) ω)) =
                g (T' (ξ .empty ω), U' (ξ (.single i) ω), U' (ξ (.single j) ω), V' (ξ (.pair i j) ω)) := by
  let α : Ω → I := ξ .empty
  let ζ : ℕ → Ω → I := fun i ↦ ξ (.single i)
  have hUseq : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ζ) P := by
    have hfun : (fun o : Option ℕ ↦ o.elim α ζ) = fun o ↦ ξ (optionSetIndex o) := by
      funext o
      cases o <;> rfl
    rw [hfun]
    exact isUniformFamily_optionSetIndex hU
  obtain ⟨f₀, g₀, hf₀, hg₀, hIdent₀, hNo₀⟩ :=
    exists_identDistrib_not_exists_measurePreserving (P := P) (α := α) (ξ := ζ) hUseq
  let f : I × I × I × I → I × I := fun p ↦ f₀ (p.1, p.2.1)
  let g : I × I × I × I → I × I := fun p ↦ g₀ (p.1, p.2.1)
  have hf : Measurable f :=
    hf₀.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hg : Measurable g :=
    hg₀.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hIdent : IdentDistrib
      (fun ω (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ f (ξ .empty ω, ξ (.single t.1.1) ω, ξ (.single t.1.2) ω, ξ (.pair t.1.1 t.1.2) ω))
      (fun ω (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ g (ξ .empty ω, ξ (.single t.1.1) ω, ξ (.single t.1.2) ω, ξ (.pair t.1.1 t.1.2) ω)) P P := by
    have hPre := hIdent₀.comp
      (u := fun (x : ℕ → I × I) (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ x t.1.1)
      (measurable_precompOffDiag (S := I × I))
    simpa [f, g, α, ζ, Function.comp_def] using hPre
  refine ⟨f, g, hf, hg, hIdent, ?_⟩
  rintro ⟨T, T', U, U', V, V', hT, hT', hUmp, hU'mp, _hV, _hV', hEq⟩
  apply hNo₀
  refine ⟨T, T', U, U', hT, hT', hUmp, hU'mp, ?_⟩
  intro i
  have hi := hEq i (i + 1) (Nat.ne_of_lt (Nat.lt_succ_self i))
  filter_upwards [hi] with ω hω
  simpa [f, g, α, ζ] using hω

/-- [kallenberg2021], footnote to Theorem 28.3: the array counterexample for the
fiberwise measure-preserving functions. -/
theorem exists_identDistrib_offDiag_not_exists_isFiberwiseMeasurePreserving {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {ξ : SetIndex ℕ (2 : ℕ) → Ω → I} (hU : IsUniformFamily ξ P) :
    ∃ f g : I × I × I × I → I × I, Measurable f ∧ Measurable g ∧
      IdentDistrib
        (fun ω (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ f (ξ .empty ω, ξ (.single t.1.1) ω, ξ (.single t.1.2) ω, ξ (.pair t.1.1 t.1.2) ω))
        (fun ω (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ g (ξ .empty ω, ξ (.single t.1.1) ω, ξ (.single t.1.2) ω, ξ (.pair t.1.1 t.1.2) ω)) P P ∧
        ¬ ∃ (T : I → I) (U : I × I → I) (V : (I × I × I) × I → I), MeasurePreserving T volume volume ∧
          IsFiberwiseMeasurePreserving U volume volume ∧ IsFiberwiseMeasurePreserving V volume volume ∧
            (∀ a x y z, V ((a, x, y), z) = V ((a, y, x), z)) ∧ ∀ i j, i ≠ j → ∀ᵐ ω ∂P,
              f (ξ .empty ω, ξ (.single i) ω, ξ (.single j) ω, ξ (.pair i j) ω) =
                g (T (ξ .empty ω), U (ξ .empty ω, ξ (.single i) ω), U (ξ .empty ω, ξ (.single j) ω),
                  V ((ξ .empty ω, ξ (.single i) ω, ξ (.single j) ω), ξ (.pair i j) ω)) := by
  let α : Ω → I := ξ .empty
  let ζ : ℕ → Ω → I := fun i ↦ ξ (.single i)
  have hUseq : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ζ) P := by
    have hfun : (fun o : Option ℕ ↦ o.elim α ζ) = fun o ↦ ξ (optionSetIndex o) := by
      funext o
      cases o <;> rfl
    rw [hfun]
    exact isUniformFamily_optionSetIndex hU
  obtain ⟨f₀, g₀, hf₀, hg₀, hIdent₀, hNo₀⟩ :=
    exists_identDistrib_not_exists_measurePreserving_isFiberwiseMeasurePreserving (P := P) (α := α) (ξ := ζ) hUseq
  let f : I × I × I × I → I × I := fun p ↦ f₀ (p.1, p.2.1)
  let g : I × I × I × I → I × I := fun p ↦ g₀ (p.1, p.2.1)
  have hf : Measurable f :=
    hf₀.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hg : Measurable g :=
    hg₀.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hIdent : IdentDistrib
      (fun ω (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ f (ξ .empty ω, ξ (.single t.1.1) ω, ξ (.single t.1.2) ω, ξ (.pair t.1.1 t.1.2) ω))
      (fun ω (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ g (ξ .empty ω, ξ (.single t.1.1) ω, ξ (.single t.1.2) ω, ξ (.pair t.1.1 t.1.2) ω)) P P := by
    have hPre := hIdent₀.comp
      (u := fun (x : ℕ → I × I) (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦ x t.1.1)
      (measurable_precompOffDiag (S := I × I))
    simpa [f, g, α, ζ, Function.comp_def] using hPre
  refine ⟨f, g, hf, hg, hIdent, ?_⟩
  rintro ⟨T, U, V, hT, hUfib, _hVfib, _hVsym, hEq⟩
  apply hNo₀
  refine ⟨T, U, hT, hUfib, ?_⟩
  intro i
  have hi := hEq i (i + 1) (Nat.ne_of_lt (Nat.lt_succ_self i))
  filter_upwards [hi] with ω hω
  simpa [f, g, α, ζ] using hω

end Kallenberg.Internal.Exchangeability
