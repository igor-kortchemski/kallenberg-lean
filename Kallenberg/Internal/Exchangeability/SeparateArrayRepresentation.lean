/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.ArrayUniform
public import Kallenberg.Internal.Exchangeability.ArrayHatIndexing
public import Kallenberg.Internal.Exchangeability.ArrayRepresentationInLaw
public import Kallenberg.Internal.Exchangeability.ExchangeabilityChecks
public import Kallenberg.Internal.Exchangeability.JointArrayRepresentation
public import Mathlib.Data.Nat.Pairing

/-! # Auxiliary results: representation of separately exchangeable arrays; the case of matrices

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ArrayRepresentation`.

A separately exchangeable array on `ℕ^d` has the law of its restriction to a product of `d` disjoint
infinite sets of indices, here the sets `{Nat.pair i n ; n ∈ ℕ}` for `i < d`. This restriction is a
part of a jointly exchangeable array, which has a uniform coding, and a finite set of the tagged
indices `Nat.pair i n` keeps the memory of the coordinates.

* `isSeparatelyExchangeable_iff_exists_map_eq`: the representation in law.
* `isSeparatelyExchangeable_iff_exists_measurePreserving_isUniformFamily`: the almost sure
  representation on an extension.
* `isInvariantInLaw_prod_iff_exists_measurePreserving_isUniformFamily`: the case of matrices. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v

namespace Kallenberg
namespace Internal.Exchangeability

/-! ### Tagged indices -/

section Tagged

variable {d : ℕ}

/-- The sequence of the tagged indices `Nat.pair i (k i)`, which are distinct for distinct
coordinates `i`. -/
private def taggedTuple (k : Fin d → ℕ) : TupleIndex ℕ d :=
  ⟨d, le_rfl, ⟨fun i ↦ Nat.pair i (k i), fun _ _ hij ↦ Fin.ext (Nat.pair_eq_pair.1 hij).1⟩⟩

/-- The set of the tagged indices `Nat.pair i n` for the coordinates `i` that are present in `h`,
with `h i = some n`. -/
private def taggedSet (h : Fin d → Option ℕ) : SetIndex ℕ d :=
  ⟨(Finset.univ.filter fun i : Fin d ↦ (h i).isSome).image fun i : Fin d ↦ Nat.pair i ((h i).getD 0),
    Nat.cast_le.2 (Finset.card_image_le.trans ((Finset.card_le_univ _).trans (Fintype.card_fin d).le))⟩

private lemma mem_taggedSet {h : Fin d → Option ℕ} {a : ℕ} :
    a ∈ (taggedSet h).1 ↔ ∃ (i : Fin d) (n : ℕ), h i = some n ∧ Nat.pair i n = a := by
  simp only [taggedSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hi
    exact ⟨i, n, hn, by simp [hn]⟩
  · rintro ⟨i, n, hn, rfl⟩
    exact ⟨i, by simp [hn], by simp [hn]⟩

private lemma pair_mem_taggedSet {h : Fin d → Option ℕ} {i : Fin d} {n : ℕ} :
    Nat.pair i n ∈ (taggedSet h).1 ↔ h i = some n := by
  rw [mem_taggedSet]
  constructor
  · rintro ⟨j, l, hl, hjl⟩
    obtain ⟨hj, rfl⟩ := Nat.pair_eq_pair.1 hjl
    obtain rfl := Fin.ext hj
    exact hl
  · exact fun hn ↦ ⟨i, n, hn, rfl⟩

private lemma taggedSet_injective : Function.Injective (taggedSet (d := d)) := by
  intro h h' hh
  funext i
  refine Option.ext fun n ↦ ?_
  rw [← pair_mem_taggedSet, ← pair_mem_taggedSet, hh]

private lemma mem_taggedSet_ite (A : Finset (Fin d)) (k : Fin d → ℕ) {a : ℕ} :
    a ∈ (taggedSet fun i ↦ if i ∈ A then some (k i) else none).1 ↔ ∃ i ∈ A, Nat.pair i (k i) = a := by
  rw [mem_taggedSet]
  constructor
  · rintro ⟨i, n, hn, rfl⟩
    by_cases hi : i ∈ A
    · simp only [hi, ite_true, Option.some.injEq] at hn
      exact ⟨i, hi, by rw [hn]⟩
    · simp [hi] at hn
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, k i, by simp [hi], rfl⟩

/-- The hat of an array at a tagged sequence is the separate hat of the array read on the tagged
sets. -/
private lemma arrayHat_taggedTuple {E : Type*} (x : SetIndex ℕ d → E) (k : Fin d → ℕ) :
    arrayHat x (taggedTuple k) = separateHat (fun h ↦ x (taggedSet h)) fun i ↦ some (k i) := by
  refine funext fun (A : Finset (Fin d)) ↦ congrArg x (Subtype.ext (Finset.ext fun a ↦ ?_))
  exact Finset.mem_map.trans (mem_taggedSet_ite A k).symm

end Tagged

/-! ### Separately exchangeable arrays -/

section Representation

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type v} [MeasurableSpace S]

/-- The array on the sequences of at most `d` distinct indices equal to `y` on the sequences of
length `d` and to `s₀` on the others. -/
private def extendTuple {d : ℕ} (s₀ : S) (y : (Fin d → ℕ) → S) (k : TupleIndex ℕ d) : S :=
  if h : k.length = d then y fun i ↦ k.toEmbedding (Fin.cast h.symm i) else s₀

omit [MeasurableSpace S] in
private lemma extendTuple_taggedTuple {d : ℕ} (s₀ : S) (y : (Fin d → ℕ) → S) (k : Fin d → ℕ) :
    extendTuple s₀ y (taggedTuple k) = y fun i ↦ Nat.pair i (k i) :=
  dite_eq_left (rfl : (taggedTuple k).length = d)

private lemma measurable_extendTuple {d : ℕ} (s₀ : S) :
    Measurable (extendTuple (d := d) s₀) := by
  refine measurable_pi_iff.2 fun k ↦ ?_
  by_cases h : k.length = d
  · simp only [extendTuple, dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [extendTuple, dite_eq_right h]
    exact measurable_const

omit [IsProbabilityMeasure P] in
private lemma isJointlyExchangeable_extendTuple {d : ℕ} (s₀ : S) {X : (Fin d → ℕ) → Ω → S} (hX : IsSeparatelyExchangeable X P) :
    IsJointlyExchangeable (fun k ω ↦ extendTuple s₀ (fun l ↦ X l ω) k) P := by
  rw [isJointlyExchangeable_iff_forall_perm]
  intro p
  exact (hX _ ⟨fun _ ↦ p, rfl⟩ _ ⟨fun _ ↦ Equiv.refl ℕ, rfl⟩).comp (measurable_extendTuple s₀)

/-- The form in law of [kallenberg2021], Corollary 28.2: an array `X` on `ℕ^d` with values in a
Borel space is separately exchangeable iff it has the law of the array `(f (x̂_k))_k` for some
measurable function `f`, where the entries of `x`, indexed by the vectors with some coordinates
absent, are i.i.d. uniform. -/
theorem isSeparatelyExchangeable_iff_exists_map_eq [StandardBorelSpace S] {d : ℕ} {X : (Fin d → ℕ) → Ω → S}
    (hX : ∀ k, Measurable (X k)) :
    IsSeparatelyExchangeable X P ↔
      ∃ f : (Finset (Fin d) → I) → S, Measurable f ∧
        P.map (fun ω k ↦ X k ω) =
          (Measure.infinitePi fun _ : Fin d → Option ℕ ↦ (volume : Measure I)).map
            fun x k ↦ f (separateHat x fun i ↦ some (k i)) := by
  have hXm : Measurable fun ω k ↦ X k ω := measurable_pi_iff.2 hX
  constructor
  · intro hexch
    obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    let s₀ : S := X (fun _ ↦ 0) ω₀
    have hZ : ∀ k : TupleIndex ℕ d, Measurable fun ω ↦ extendTuple s₀ (fun l ↦ X l ω) k :=
      fun k ↦ (measurable_pi_apply k).comp ((measurable_extendTuple s₀).comp hXm)
    obtain ⟨-, g, hg, hmap⟩ := hasUniformCoding_of_isJointlyExchangeable hZ (isJointlyExchangeable_extendTuple s₀ hexch)
    refine ⟨g d, hg d, ?_⟩
    -- the restriction to the tagged indices has the law of `X`
    let ρ : Fin d → (ℕ ↪ ℕ) := fun i ↦ ⟨fun n ↦ Nat.pair i n, fun _ _ h ↦ (Nat.pair_eq_pair.1 h).2⟩
    have hρ := (identDistrib_map_of_isSeparatelyExchangeable hX hexch ρ fun _ ↦ Function.Embedding.refl ℕ).map_eq
    let R : (TupleIndex ℕ d → S) → ((Fin d → ℕ) → S) := fun z k ↦ z (taggedTuple k)
    have hR : Measurable R := measurable_pi_iff.2 fun k ↦ measurable_pi_apply _
    have hG : Measurable fun (x : SetIndex ℕ d → I) (k : TupleIndex ℕ d) ↦ g k.length (arrayHat x k) :=
      measurable_pi_iff.2 fun k ↦ (hg k.length).comp (measurable_arrayHat k)
    have hF : Measurable fun (x : (Fin d → Option ℕ) → I) (k : Fin d → ℕ) ↦ g d (separateHat x fun i ↦ some (k i)) :=
      measurable_pi_iff.2 fun k ↦ (hg d).comp (measurable_separateHat _)
    let r : (SetIndex ℕ d → I) → ((Fin d → Option ℕ) → I) := fun x h ↦ x (taggedSet h)
    have hr : Measurable r := measurable_pi_iff.2 fun h ↦ measurable_pi_apply _
    have hrmap : (Measure.infinitePi fun _ : SetIndex ℕ d ↦ (volume : Measure I)).map r =
        Measure.infinitePi fun _ : Fin d → Option ℕ ↦ (volume : Measure I) :=
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : SetIndex ℕ d ↦ (volume : Measure I)) taggedSet_injective
    have h := congrArg (Measure.map R) hmap
    rw [Measure.map_map hR (measurable_pi_iff.2 hZ), Measure.map_map hR hG] at h
    have hleft : (R ∘ fun ω k ↦ extendTuple s₀ (fun l ↦ X l ω) k) = fun ω (k : Fin d → ℕ) ↦ X (fun i ↦ ρ i (k i)) ω := by
      funext ω k
      exact extendTuple_taggedTuple s₀ (fun l ↦ X l ω) k
    have hright : (R ∘ fun (x : SetIndex ℕ d → I) (k : TupleIndex ℕ d) ↦ g k.length (arrayHat x k)) =
        (fun (x : (Fin d → Option ℕ) → I) (k : Fin d → ℕ) ↦ g d (separateHat x fun i ↦ some (k i))) ∘ r := by
      funext x k
      exact congrArg (g d) (arrayHat_taggedTuple x k)
    rw [← hrmap, Measure.map_map hF hr, ← hright, ← h, hleft]
    exact hρ.symm
  · rintro ⟨f, hf, hmap⟩
    let F : ((Fin d → Option ℕ) → I) → ((Fin d → ℕ) → S) := fun x k ↦ f (separateHat x fun i ↦ some (k i))
    have hF : Measurable F := measurable_pi_iff.2 fun k ↦ hf.comp (measurable_separateHat _)
    have key : ∀ p : Fin d → Equiv.Perm ℕ,
        IdentDistrib (fun ω (k : Fin d → ℕ) ↦ X (fun i ↦ p i (k i)) ω) (fun ω k ↦ X k ω) P P := by
      intro p
      let τ : ((Fin d → ℕ) → S) → ((Fin d → ℕ) → S) := fun y k ↦ y fun i ↦ p i (k i)
      have hτ : Measurable τ := measurable_pi_iff.2 fun k ↦ measurable_pi_apply _
      let q : (Fin d → Option ℕ) → (Fin d → Option ℕ) := fun h i ↦ (h i).map (p i)
      have hq : Function.Injective q := fun h h' hh ↦
        funext fun i ↦ Option.map_injective (p i).injective (congrFun hh i)
      let φ : ((Fin d → Option ℕ) → I) → ((Fin d → Option ℕ) → I) := fun x h ↦ x (q h)
      have hφ : Measurable φ := measurable_pi_iff.2 fun h ↦ measurable_pi_apply _
      have hφmap : (Measure.infinitePi fun _ : Fin d → Option ℕ ↦ (volume : Measure I)).map φ =
          Measure.infinitePi fun _ : Fin d → Option ℕ ↦ (volume : Measure I) :=
        Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Fin d → Option ℕ ↦ (volume : Measure I)) hq
      have hcomp : τ ∘ F = F ∘ φ := by
        funext x k
        refine congrArg f (funext fun A ↦ congrArg x (funext fun i ↦ ?_))
        by_cases hi : i ∈ A <;> simp [q, hi]
      refine ⟨(hτ.comp hXm).aemeasurable, hXm.aemeasurable, ?_⟩
      calc P.map (τ ∘ fun ω k ↦ X k ω) = (P.map fun ω k ↦ X k ω).map τ := (Measure.map_map hτ hXm).symm
        _ = ((Measure.infinitePi fun _ : Fin d → Option ℕ ↦ (volume : Measure I)).map F).map τ := by rw [hmap]
        _ = (Measure.infinitePi fun _ : Fin d → Option ℕ ↦ (volume : Measure I)).map (F ∘ φ) := by
          rw [Measure.map_map hτ hF, hcomp]
        _ = P.map fun ω k ↦ X k ω := by rw [← Measure.map_map hF hφ, hφmap, hmap]
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    exact (key p).trans (key q).symm

/-- [kallenberg2021], Corollary 28.2: an array `X` on `ℕ^d` with values in a Borel space is
separately exchangeable iff there are a measurable function `f` and a U-array `ξ`, on an extension
of the probability space, such that `X_k = f (ξ̂_k)` almost surely for every `k`. The variables of
`ξ` are indexed by the vectors with some coordinates absent, so that a row and a column with the
same number have different variables. -/
theorem isSeparatelyExchangeable_iff_exists_measurePreserving_isUniformFamily [StandardBorelSpace S] {d : ℕ} {X : (Fin d → ℕ) → Ω → S}
    (hX : ∀ k, Measurable (X k)) :
    IsSeparatelyExchangeable X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : (Finset (Fin d) → I) → S)
        (ξ : (Fin d → Option ℕ) → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable f ∧ IsUniformFamily ξ P' ∧
          ∀ k, ∀ᵐ ω ∂P', X k (π ω) = f (separateHat (fun h ↦ ξ h ω) fun i ↦ some (k i)) := by
  rw [isSeparatelyExchangeable_iff_exists_map_eq hX]
  constructor
  · rintro ⟨f, hf, hmap⟩
    obtain ⟨Ω', mΩ', P', π, ξ, hP', hπ, hsurj, hξ, hae⟩ :=
      (exists_extension_uniform_iff hX fun k ↦ hf.comp (measurable_separateHat fun i ↦ some (k i))).1 hmap
    exact ⟨Ω', mΩ', P', π, f, ξ, hP', hπ, hsurj, hf, hξ, hae⟩
  · rintro ⟨Ω', mΩ', P', π, f, ξ, hP', hπ, hsurj, hf, hξ, hae⟩
    exact ⟨f, hf, (exists_extension_uniform_iff hX fun k ↦ hf.comp (measurable_separateHat fun i ↦ some (k i))).2
      ⟨Ω', mΩ', P', π, ξ, hP', hπ, hsurj, hξ, hae⟩⟩

/-- [kallenberg2021], formula (4) of Chapter 28, the case of an array `(X_{ij})` on `ℕ²`: it is
separately exchangeable iff `X_{ij} = f (α, ξ_i, η_j, ζ_{ij})` almost surely, where `α`, the `ξ_i`,
the `η_j` and the `ζ_{ij}` are i.i.d. uniform. The four kinds of variables are written as one family
`ξ`, at `(none, none)`, `(some i, none)`, `(none, some j)` and `(some i, some j)`. -/
theorem isInvariantInLaw_prod_iff_exists_measurePreserving_isUniformFamily [StandardBorelSpace S] {X : ℕ → ℕ → Ω → S}
    (hX : ∀ i j, Measurable (X i j)) :
    IsInvariantInLaw (fun t : ℕ × ℕ ↦ X t.1 t.2)
        (Set.range fun (p : Equiv.Perm ℕ × Equiv.Perm ℕ) (t : ℕ × ℕ) ↦ (p.1 t.1, p.2 t.2)) P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : I × I × I × I → S)
        (ξ : Option ℕ × Option ℕ → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable f ∧ IsUniformFamily ξ P' ∧
          ∀ i j, ∀ᵐ ω ∂P', X i j (π ω) = f (ξ (none, none) ω, ξ (some i, none) ω, ξ (none, some j) ω, ξ (some i, some j) ω) := by
  rw [← isSeparatelyExchangeable_fin_two_iff_isInvariantInLaw,
    isSeparatelyExchangeable_iff_exists_measurePreserving_isUniformFamily fun k : Fin 2 → ℕ ↦ hX (k 0) (k 1)]
  constructor
  · rintro ⟨Ω', mΩ', P', π, f, ξ, hP', hπ, hsurj, hf, hξ, hae⟩
    let c : I × I × I × I → Finset (Fin 2) → I := fun u A ↦
      if 0 ∈ A then (if 1 ∈ A then u.2.2.2 else u.2.1) else (if 1 ∈ A then u.2.2.1 else u.1)
    have hc : Measurable c := by
      refine measurable_pi_iff.2 fun A ↦ ?_
      by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A <;> simp only [c, h0, h1, ite_true, ite_false] <;> fun_prop
    have hinj : Function.Injective fun (t : Option ℕ × Option ℕ) ↦ (![t.1, t.2] : Fin 2 → Option ℕ) := fun s t hst ↦
      Prod.ext (congrFun hst 0) (congrFun hst 1)
    refine ⟨Ω', mΩ', P', π, f ∘ c, fun t ↦ ξ ![t.1, t.2], hP', hπ, hsurj, hf.comp hc,
      isUniformFamily_comp_of_injective hξ hinj, fun i j ↦ ?_⟩
    filter_upwards [hae ![i, j]] with ω hω
    refine Eq.trans hω (congrArg f (funext fun A ↦ ?_))
    by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A <;> simp only [c, separateHat, h0, h1, ite_true, ite_false] <;>
      refine congrArg (fun h ↦ ξ h ω) (funext fun t ↦ ?_) <;> fin_cases t <;> simp [h0, h1]
  · rintro ⟨Ω', mΩ', P', π, f, ξ, hP', hπ, hsurj, hf, hξ, hae⟩
    have hinj : Function.Injective fun (h : Fin 2 → Option ℕ) ↦ (h 0, h 1) := fun h h' hh ↦ by
      funext t
      fin_cases t
      · exact congrArg Prod.fst hh
      · exact congrArg Prod.snd hh
    refine ⟨Ω', mΩ', P', π, fun u ↦ f (u ∅, u {0}, u {1}, u {0, 1}), fun h ↦ ξ (h 0, h 1), hP', hπ, hsurj, hf.comp (by fun_prop),
      isUniformFamily_comp_of_injective hξ hinj, fun k ↦ ?_⟩
    filter_upwards [hae (k 0) (k 1)] with ω hω
    refine hω.trans ?_
    simp [separateHat]

end Representation

end Internal.Exchangeability
end Kallenberg
