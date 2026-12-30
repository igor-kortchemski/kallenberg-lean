/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.SeparateArrayRepresentation
public import Kallenberg.Internal.Exchangeability.ExchangeabilityChecks
public import Kallenberg.Conditioning.Disintegration
public import Mathlib.Logic.Equiv.Nat

/-! # Auxiliary results: Coding of separately exchangeable arrays on ℕ², and their extension to ℤ²

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ShellFields`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v w

namespace Kallenberg.Internal.Exchangeability

/-! ### Uniform families and separate codings -/

section UniformReindexing

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Reindexing the variables of an independent uniform family by an equivalence preserves the
property. -/
theorem isUniformFamily_comp_equiv {ι κ : Type*} {ξ : ι → Ω → I} (e : κ ≃ ι) :
    IsUniformFamily (ξ ∘ e) P ↔ IsUniformFamily ξ P := by
  constructor
  · intro h
    have h' : IsUniformFamily ((ξ ∘ e) ∘ e.symm) P :=
      isUniformFamily_comp_of_injective h e.symm.injective
    have heq : (ξ ∘ e) ∘ e.symm = ξ := by
      funext x
      simp
    rwa [heq] at h'
  · intro h
    exact isUniformFamily_comp_of_injective h e.injective

/-- The index equivalence between the four kinds of variables of a separate coding and the product
`Option ℕ × Option ℕ` of the matrix coding. -/
def optionProdSeparateEquiv : Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ) ≃ Option ℕ × Option ℕ where
  toFun o := match o with
    | none => (none, none)
    | some (Sum.inl i) => (some i, none)
    | some (Sum.inr (Sum.inl j)) => (none, some j)
    | some (Sum.inr (Sum.inr (i, j))) => (some i, some j)
  invFun t := match t with
    | (none, none) => none
    | (some i, none) => some (Sum.inl i)
    | (none, some j) => some (Sum.inr (Sum.inl j))
    | (some i, some j) => some (Sum.inr (Sum.inr (i, j)))
  left_inv := by
    intro o
    cases o with
    | none => rfl
    | some x =>
      cases x with
      | inl i => rfl
      | inr y =>
        cases y with
        | inl j => rfl
        | inr p =>
          cases p with
          | mk i j => rfl
  right_inv := by
    intro t
    cases t with
    | mk a b =>
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some j => rfl
      | some i =>
        cases b with
        | none => rfl
        | some j => rfl

/-- The four kinds of variables `α`, `ξ`, `η`, `ζ` of a separate coding as one family on
`Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ)`. -/
def separateFamily (α : Ω → I) (ξ η : ℕ → Ω → I) (ζ : ℕ → ℕ → Ω → I) :
    Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ) → Ω → I :=
  fun o ↦ o.elim α (Sum.elim ξ (Sum.elim η fun t : ℕ × ℕ ↦ ζ t.1 t.2))

end UniformReindexing

/-! ### Separate coding on an extension -/

section SeparateCoding

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type v} [MeasurableSpace S]

/-- [kallenberg2021], formula (4) of Chapter 28: an array `(X_{ij})` on `ℕ²` with values in a Borel
space is separately exchangeable iff it has a separate coding on an extension of the probability
space. -/
theorem isSeparatelyExchangeable_iff_exists_isSeparateCoding [IsProbabilityMeasure P] [StandardBorelSpace S]
    {X : ℕ → ℕ → Ω → S} (hX : ∀ i j, Measurable (X i j)) :
    IsSeparatelyExchangeable (finTwoArray X) P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : I × I × I × I → S)
        (α : Ω' → I) (ξ η : ℕ → Ω' → I) (ζ : ℕ → ℕ → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
          IsSeparateCoding (fun i j ω ↦ X i j (π ω)) f α ξ η ζ P' := by
  have hfin : IsSeparatelyExchangeable (finTwoArray X) P ↔
      IsInvariantInLaw (fun t : ℕ × ℕ ↦ X t.1 t.2)
        (Set.range fun (p : Equiv.Perm ℕ × Equiv.Perm ℕ) (t : ℕ × ℕ) ↦ (p.1 t.1, p.2 t.2)) P :=
    isSeparatelyExchangeable_fin_two_iff_isInvariantInLaw (X := fun t : ℕ × ℕ ↦ X t.1 t.2) (P := P)
  rw [hfin, isInvariantInLaw_prod_iff_exists_measurePreserving_isUniformFamily hX]
  constructor
  · rintro ⟨Ω', mΩ', P', π, f, ξ, hP', hπ, hsurj, hf, hξ, hae⟩
    let α : Ω' → I := fun ω ↦ ξ (none, none) ω
    let ξ' : ℕ → Ω' → I := fun i ω ↦ ξ (some i, none) ω
    let η' : ℕ → Ω' → I := fun j ω ↦ ξ (none, some j) ω
    let ζ' : ℕ → ℕ → Ω' → I := fun i j ω ↦ ξ (some i, some j) ω
    have hunif : IsUniformFamily (separateFamily α ξ' η' ζ') P' := by
      have hcomp : separateFamily α ξ' η' ζ' = ξ ∘ optionProdSeparateEquiv := by
        funext o ω
        cases o with
        | none => rfl
        | some x =>
          cases x with
          | inl i => rfl
          | inr y =>
            cases y with
            | inl j => rfl
            | inr p =>
              cases p with
              | mk i j => rfl
      rw [hcomp]
      exact isUniformFamily_comp_of_injective hξ optionProdSeparateEquiv.injective
    exact ⟨Ω', mΩ', P', π, f, α, ξ', η', ζ', hP', hπ, hsurj, hf, hunif, fun i j ↦ hae i j⟩
  · rintro ⟨Ω', mΩ', P', π, f, α, ξ', η', ζ', hP', hπ, hsurj, hcode⟩
    let ξ : Option ℕ × Option ℕ → Ω' → I :=
      fun t ω ↦ separateFamily α ξ' η' ζ' (optionProdSeparateEquiv.symm t) ω
    have hξ : IsUniformFamily ξ P' :=
      isUniformFamily_comp_of_injective hcode.isUniformFamily optionProdSeparateEquiv.symm.injective
    refine ⟨Ω', mΩ', P', π, f, ξ, hP', hπ, hsurj, hcode.measurable, hξ, fun i j ↦ ?_⟩
    filter_upwards [hcode.ae_eq i j] with ω hω
    simpa [ξ, separateFamily, optionProdSeparateEquiv] using hω

end SeparateCoding

/-! ### Almost surely equal families -/

section AEEqual

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [MeasurableSpace S]

/-- Two families indexed by a countable type that are almost surely equal entrywise have the same
law. -/
theorem identDistrib_of_ae_eq_entries {κ : Type*} [Countable κ] {X Y : κ → Ω → S}
    (hX : ∀ k, Measurable (X k)) (h : ∀ k, X k =ᵐ[P] Y k) :
    IdentDistrib (fun ω k ↦ X k ω) (fun ω k ↦ Y k ω) P P := by
  refine IdentDistrib.of_ae_eq (measurable_pi_iff.2 hX).aemeasurable ?_
  filter_upwards [ae_all_iff.2 h] with ω hω
  funext k
  exact hω k

/-- Two families indexed by a countable type that are almost surely equal entrywise have the same
invariance in law under any class of index maps on a countable pattern type. -/
theorem isInvariantInLaw_of_ae_eq_entries {κ ι : Type*} [Countable κ] {X Y : ι → Ω → S}
    (hX : ∀ i, Measurable (X i)) (h : ∀ i, X i =ᵐ[P] Y i) {F : Set (κ → ι)}
    (hY : IsInvariantInLaw Y F P) :
    IsInvariantInLaw X F P := by
  intro f hf g hg
  have hXf : IdentDistrib (fun ω k ↦ X (f k) ω) (fun ω k ↦ Y (f k) ω) P P :=
    identDistrib_of_ae_eq_entries (fun k ↦ hX (f k)) (fun k ↦ h (f k))
  have hXg : IdentDistrib (fun ω k ↦ X (g k) ω) (fun ω k ↦ Y (g k) ω) P P :=
    identDistrib_of_ae_eq_entries (fun k ↦ hX (g k)) (fun k ↦ h (g k))
  exact hXf.trans ((hY f hf g hg).trans hXg.symm)

end AEEqual

/-! ### Extension of separately exchangeable arrays from `ℕ²` to `ℤ²` -/

section ExtensionInt

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type v} [MeasurableSpace S]

/-- Reindexing a separately exchangeable array on `ℕ²` along a bijection `ℤ ≃ ℕ` gives a separately
exchangeable array on `ℤ²`. -/
private theorem isSeparatelyExchangeable_int_comp_equiv {X : ℕ → ℕ → Ω → S}
    (hX : IsSeparatelyExchangeable (finTwoArray X) P) (e : ℤ ≃ ℕ) :
    IsSeparatelyExchangeable (finTwoArray fun (i j : ℤ) ω ↦ X (e i) (e j) ω) P := by
  let Y : ℤ → ℤ → Ω → S := fun i j ω ↦ X (e i) (e j) ω
  change IsSeparatelyExchangeable (finTwoArray Y) P
  unfold IsSeparatelyExchangeable IsInvariantInLaw at hX ⊢
  rintro f ⟨p, rfl⟩ g ⟨q, rfl⟩
  let p' : Fin 2 → Equiv.Perm ℕ := fun i ↦ e.symm.trans ((p i).trans e)
  let q' : Fin 2 → Equiv.Perm ℕ := fun i ↦ e.symm.trans ((q i).trans e)
  have hid : (id : (Fin 2 → ℕ) → (Fin 2 → ℕ)) ∈
      Set.range fun (r : Fin 2 → Equiv.Perm ℕ) (k : Fin 2 → ℕ) (i : Fin 2) ↦ r i (k i) := by
    refine ⟨fun _ ↦ Equiv.refl ℕ, ?_⟩
    funext k i
    rfl
  have hXp := hX (fun k i ↦ p' i (k i)) ⟨p', rfl⟩ id hid
  have hXq := hX (fun k i ↦ q' i (k i)) ⟨q', rfl⟩ id hid
  let u : ((Fin 2 → ℕ) → S) → ((Fin 2 → ℤ) → S) := fun x k ↦ x (fun i ↦ e (k i))
  have hu : Measurable u := measurable_pi_iff.2 fun k ↦ measurable_pi_apply _
  have hp'eq : ∀ (i : Fin 2) (n : ℤ), p' i (e n) = e (p i n) := by
    intro i n
    simp [p', Equiv.trans_apply]
  have hq'eq : ∀ (i : Fin 2) (n : ℤ), q' i (e n) = e (q i n) := by
    intro i n
    simp [q', Equiv.trans_apply]
  have hleftp : (u ∘ fun ω (k : Fin 2 → ℕ) ↦ finTwoArray X (fun i ↦ p' i (k i)) ω) =
      (fun ω (k : Fin 2 → ℤ) ↦ finTwoArray Y (fun i ↦ p i (k i)) ω) := by
    funext ω k
    simp only [Function.comp_apply, u, finTwoArray, Y]
    rw [hp'eq 0 (k 0), hp'eq 1 (k 1)]
  have hleftq : (u ∘ fun ω (k : Fin 2 → ℕ) ↦ finTwoArray X (fun i ↦ q' i (k i)) ω) =
      (fun ω (k : Fin 2 → ℤ) ↦ finTwoArray Y (fun i ↦ q i (k i)) ω) := by
    funext ω k
    simp only [Function.comp_apply, u, finTwoArray, Y]
    rw [hq'eq 0 (k 0), hq'eq 1 (k 1)]
  have hmid : (u ∘ fun ω (k : Fin 2 → ℕ) ↦ finTwoArray X (id k) ω) =
      (fun ω (k : Fin 2 → ℤ) ↦ finTwoArray Y k ω) := by
    funext ω k
    simp [u, finTwoArray, Y]
  have hXp' : IdentDistrib (fun ω (k : Fin 2 → ℤ) ↦ finTwoArray Y (fun i ↦ p i (k i)) ω)
      (fun ω (k : Fin 2 → ℤ) ↦ finTwoArray Y k ω) P P := by
    have h := hXp.comp hu
    rwa [hleftp, hmid] at h
  have hXq' : IdentDistrib (fun ω (k : Fin 2 → ℤ) ↦ finTwoArray Y (fun i ↦ q i (k i)) ω)
      (fun ω (k : Fin 2 → ℤ) ↦ finTwoArray Y k ω) P P := by
    have h := hXq.comp hu
    rwa [hleftq, hmid] at h
  exact hXp'.trans hXq'.symm

/-- The index map `Fin 2 → ℤ` with values `i` at `0` and `j` at `1`. -/
private def pairIndex {α : Type*} (i j : α) : Fin 2 → α := fun l ↦ if l = 0 then i else j

private lemma pairIndex_apply_fun {α : Type*} (k : Fin 2 → α) : pairIndex (k 0) (k 1) = k := by
  funext l
  fin_cases l <;> simp [pairIndex]

/-- [kallenberg2021], before Theorem 28.17, the exchangeable extension used there: a separately
exchangeable array on `ℕ²` with values in a Borel space extends, on an extension of the probability
space, to a separately exchangeable array on `ℤ²`. -/
theorem exists_extension_int_of_isSeparatelyExchangeable [IsProbabilityMeasure P] [StandardBorelSpace S]
    {X : ℕ → ℕ → Ω → S} (hX : ∀ i j, Measurable (X i j))
    (hexch : IsSeparatelyExchangeable (finTwoArray X) P) :
    ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (Z : ℤ → ℤ → Ω' → S),
      IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ i j, Measurable (Z i j)) ∧
        IsSeparatelyExchangeable (finTwoArray Z) P' ∧ ∀ (i j : ℕ) (ω : Ω'), Z i j ω = X i j (π ω) := by
  let e : ℤ ≃ ℕ := Equiv.intEquivNat
  let Y : ℤ → ℤ → Ω → S := fun i j ω ↦ X (e i) (e j) ω
  have hYmeas : ∀ i j, Measurable (Y i j) := fun i j ↦ hX (e i) (e j)
  have hYexch : IsSeparatelyExchangeable (finTwoArray Y) P :=
    isSeparatelyExchangeable_int_comp_equiv hexch e
  let ξ' : Ω → (Fin 2 → ℕ) → S := fun ω k ↦ finTwoArray X k ω
  let ξ : Ω → (Fin 2 → ℕ) → S := fun ω k ↦ Y (k 0 : ℤ) (k 1 : ℤ) ω
  let η : Ω → (Fin 2 → ℤ) → S := fun ω k ↦ finTwoArray Y k ω
  have hξ'm : Measurable ξ' := measurable_pi_iff.2 fun k ↦ hX (k 0) (k 1)
  have hξm : Measurable ξ := measurable_pi_iff.2 fun k ↦ hYmeas (k 0) (k 1)
  have hηm : Measurable η := measurable_pi_iff.2 fun k ↦ hYmeas (k 0) (k 1)
  have hξξ' : IdentDistrib ξ ξ' P P := by
    let p : Fin 2 → (ℕ ↪ ℕ) := fun _ ↦
      ⟨fun n ↦ e (n : ℤ), fun a b h ↦ Nat.cast_injective (e.injective h)⟩
    let q : Fin 2 → (ℕ ↪ ℕ) := fun _ ↦ Function.Embedding.refl ℕ
    have h := identDistrib_map_of_isSeparatelyExchangeable
      (fun k : Fin 2 → ℕ ↦ hX (k 0) (k 1)) hexch p q
    have hp : ∀ (i : Fin 2) (n : ℕ), p i n = e (n : ℤ) := fun i n ↦ rfl
    have hq : ∀ (i : Fin 2) (n : ℕ), q i n = n := fun i n ↦ rfl
    have h' : IdentDistrib (fun ω (k : Fin 2 → ℕ) ↦ X (e (k 0 : ℤ)) (e (k 1 : ℤ)) ω)
        (fun ω (k : Fin 2 → ℕ) ↦ X (k 0) (k 1) ω) P P := by
      simpa only [finTwoArray, hp, hq] using h
    simpa [ξ, ξ', Y, finTwoArray] using h'
  obtain ⟨Ω', mΩ', P', π, η', hP', hπ, hsurj, hη'm, hdist, _⟩ :=
    exists_extension_transfer (P := P) (P₀ := P) (T := (Fin 2 → ℤ) → S) (U := Unit)
      (ξ := ξ) (η := η) (ξ' := ξ') (ζ := fun _ ↦ ())
      hξm hηm hξ'm measurable_const hξξ'.symm
  let W : ℤ → ℤ → Ω' → S := fun i j ω ↦ η' ω (pairIndex i j)
  have hdist_snd : IdentDistrib η' η P' P := hdist.comp measurable_snd
  have hη'E : ∀ r : Fin 2 → Equiv.Perm ℤ,
      IdentDistrib (fun ω (k : Fin 2 → ℤ) ↦ η' ω (fun i ↦ r i (k i)))
        (fun ω (k : Fin 2 → ℤ) ↦ η' ω k) P' P' := by
    intro r
    have hYr : IdentDistrib (fun ω (k : Fin 2 → ℤ) ↦ η ω (fun i ↦ r i (k i)))
        (fun ω (k : Fin 2 → ℤ) ↦ η ω k) P P := by
      have hf : (fun (k : Fin 2 → ℤ) (i : Fin 2) ↦ r i (k i)) ∈
          Set.range fun (p : Fin 2 → Equiv.Perm ℤ) (k : Fin 2 → ℤ) (i : Fin 2) ↦ p i (k i) :=
        ⟨r, rfl⟩
      have hid : (id : (Fin 2 → ℤ) → (Fin 2 → ℤ)) ∈
          Set.range fun (p : Fin 2 → Equiv.Perm ℤ) (k : Fin 2 → ℤ) (i : Fin 2) ↦ p i (k i) := by
        refine ⟨fun _ ↦ Equiv.refl ℤ, ?_⟩
        funext k i
        rfl
      simpa [η, finTwoArray] using hYexch _ hf _ hid
    let u : ((Fin 2 → ℤ) → S) → ((Fin 2 → ℤ) → S) := fun x k ↦ x (fun i ↦ r i (k i))
    have hu : Measurable u := measurable_pi_iff.2 fun k ↦ measurable_pi_apply _
    have hYr' : IdentDistrib (u ∘ η) η P P := by simpa [u, Function.comp_def] using hYr
    have h3 : IdentDistrib (u ∘ η') η' P' P' :=
      ((hdist_snd.comp hu).trans hYr').trans hdist_snd.symm
    simpa [u, Function.comp_def] using h3
  have hWexch : IsSeparatelyExchangeable (finTwoArray W) P' := by
    unfold IsSeparatelyExchangeable IsInvariantInLaw
    rintro f ⟨r, rfl⟩ g ⟨s, rfl⟩
    have hfun : ∀ t : Fin 2 → Equiv.Perm ℤ,
        (fun ω (k : Fin 2 → ℤ) ↦ finTwoArray W (fun i ↦ t i (k i)) ω) =
          (fun ω (k : Fin 2 → ℤ) ↦ η' ω (fun i ↦ t i (k i))) := by
      intro t
      funext ω k
      dsimp [finTwoArray, W]
      congr 1
      exact pairIndex_apply_fun (fun i ↦ t i (k i))
    change IdentDistrib (fun ω (k : Fin 2 → ℤ) ↦ finTwoArray W (fun i ↦ r i (k i)) ω)
      (fun ω (k : Fin 2 → ℤ) ↦ finTwoArray W (fun i ↦ s i (k i)) ω) P' P'
    rw [hfun r, hfun s]
    exact (hη'E r).trans (hη'E s).symm
  let E : Set (((Fin 2 → ℕ) → S) × ((Fin 2 → ℤ) → S)) :=
    {p | ∀ i j : ℕ, p.2 (pairIndex (i : ℤ) (j : ℤ)) = p.1 (pairIndex i j)}
  have hE : MeasurableSet E := by
    have hEeq : E = ⋂ i : ℕ, ⋂ j : ℕ,
        {p : ((Fin 2 → ℕ) → S) × ((Fin 2 → ℤ) → S) |
          p.2 (pairIndex (i : ℤ) (j : ℤ)) = p.1 (pairIndex i j)} := by
      ext p
      simp [E, Set.mem_iInter]
    rw [hEeq]
    exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
      measurableSet_eq_fun
        ((measurable_pi_apply (pairIndex (i : ℤ) (j : ℤ))).comp measurable_snd)
        ((measurable_pi_apply (pairIndex i j)).comp measurable_fst)
  have hBE : ∀ᵐ ω ∂P, (ξ ω, η ω) ∈ E := by
    filter_upwards with ω i j
    simp [ξ, η, finTwoArray, Y, pairIndex]
  have hAE : ∀ᵐ ω ∂P', (ξ' (π ω), η' ω) ∈ E :=
    hdist.symm.ae_mem_snd hE hBE
  have hW_nonneg : ∀ i j : ℕ, W (i : ℤ) (j : ℤ) =ᵐ[P'] fun ω ↦ X i j (π ω) := by
    intro i j
    filter_upwards [hAE] with ω hω
    simpa [W, ξ', finTwoArray, pairIndex] using hω i j
  let Z : ℤ → ℤ → Ω' → S := fun i j ω ↦
    if 0 ≤ i ∧ 0 ≤ j then X i.toNat j.toNat (π ω) else W i j ω
  have hZmeas : ∀ i j : ℤ, Measurable (Z i j) := by
    intro i j
    by_cases hij : 0 ≤ i ∧ 0 ≤ j
    · have hZ : Z i j = fun ω ↦ X i.toNat j.toNat (π ω) := by
        funext ω
        simp [Z, hij]
      rw [hZ]
      exact (hX i.toNat j.toNat).comp hπ.measurable
    · have hZ : Z i j = W i j := by
        funext ω
        simp [Z, hij]
      rw [hZ]
      exact (measurable_pi_apply _).comp hη'm
  have hZW : ∀ i j : ℤ, Z i j =ᵐ[P'] W i j := by
    intro i j
    by_cases hij : 0 ≤ i ∧ 0 ≤ j
    · have hZ : Z i j = fun ω ↦ X i.toNat j.toNat (π ω) := by
        funext ω
        simp [Z, hij]
      rw [hZ]
      have hi : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hij.1
      have hj : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hij.2
      have hWi : W i j = W (i.toNat : ℤ) (j.toNat : ℤ) := by rw [hi, hj]
      rw [hWi]
      exact (hW_nonneg i.toNat j.toNat).symm
    · have hZ : Z i j = W i j := by
        funext ω
        simp [Z, hij]
      rw [hZ]
  have hZexch : IsSeparatelyExchangeable (finTwoArray Z) P' :=
    isInvariantInLaw_of_ae_eq_entries (X := finTwoArray Z) (Y := finTwoArray W)
      (fun k ↦ hZmeas (k 0) (k 1)) (fun k ↦ hZW (k 0) (k 1)) hWexch
  refine ⟨Ω', mΩ', P', π, Z, hP', hπ, hsurj, hZmeas, hZexch, ?_⟩
  intro i j ω
  simp [Z]

end ExtensionInt

end Kallenberg.Internal.Exchangeability
