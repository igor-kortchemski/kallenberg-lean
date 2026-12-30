/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.JointArrayRepresentation
public import Kallenberg.Internal.Exchangeability.ArrayHatIndexing
public import Kallenberg.Internal.Exchangeability.ArrayRepresentationInLaw
public import Kallenberg.Internal.Exchangeability.ExchangeabilityChecks

/-! # Auxiliary results: representation of jointly exchangeable arrays; the case of pairs

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ArrayRepresentation`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v

namespace Kallenberg
namespace Internal.Exchangeability

/-! ### The case of pairs: a coding function of four uniform variables -/

/-- A pair of distinct indices of `ℕ`. -/
private abbrev OffDiagPair : Type := {t : ℕ × ℕ // t.1 ≠ t.2}

/-- The embedding `Fin 2 → ℕ` that sends `0` to the first index and `1` to the second index of a
pair of distinct indices. -/
private def offDiagPairEmb (t : OffDiagPair) : Fin 2 ↪ ℕ where
  toFun a := if a = 0 then t.1.1 else t.1.2
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp at h ⊢
    · exact t.2 h
    · exact t.2 h.symm

/-- The value of `offDiagPairEmb` at `0`. -/
private lemma offDiagPairEmb_zero (t : OffDiagPair) : offDiagPairEmb t 0 = t.1.1 := rfl

/-- The value of `offDiagPairEmb` at `1`. -/
private lemma offDiagPairEmb_one (t : OffDiagPair) : offDiagPairEmb t 1 = t.1.2 := rfl

/-- A pair of distinct indices seen as a sequence of length `2`. -/
private def offDiagTuple (t : OffDiagPair) : TupleIndex ℕ (2 : ℕ∞) :=
  ⟨2, le_rfl, offDiagPairEmb t⟩

/-- The two components of a sequence `k` of length `2` are distinct. -/
private lemma tupleIndex_length_two_ne (k : TupleIndex ℕ (2 : ℕ∞)) (h : k.length = 2) :
    k.toEmbedding (Fin.cast h.symm 0) ≠ k.toEmbedding (Fin.cast h.symm 1) := by
  exact (k.toEmbedding.injective.comp (Fin.cast_injective h.symm)).ne (by decide)

/-- Every finite subset of `Fin 2` is empty, `{0}`, `{1}`, or `{0, 1}`. -/
private lemma fin_two_finset_cases (A : Finset (Fin 2)) :
    A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {0, 1} := by
  revert A
  decide

/-- The hat of a family indexed by the sets of at most two indices, at a pair of distinct indices,
expressed through the four subsets of `Fin 2`. -/
private lemma arrayHat_offDiagTuple {E : Type*} (x : Finset ℕ → E) (t : OffDiagPair) :
    arrayHat (fun J : SetIndex ℕ (2 : ℕ∞) ↦ x J.1) (offDiagTuple t) =
      fun A : Finset (Fin 2) ↦
        if (0 : Fin 2) ∈ A then (if (1 : Fin 2) ∈ A then x {t.1.1, t.1.2} else x {t.1.1})
        else (if (1 : Fin 2) ∈ A then x {t.1.2} else x ∅) := by
  funext A
  rcases fin_two_finset_cases A with rfl | rfl | rfl | rfl <;>
    simp [arrayHat, offDiagTuple, offDiagPairEmb_zero, offDiagPairEmb_one]

/-- The coding of an off-diagonal pair by the four variables indexed by `∅`, `{i}`, `{j}`, and
`{i, j}`. -/
private def offDiagCode {S : Type*} (f : I × I × I × I → S) (t : OffDiagPair) (x : Finset ℕ → I) : S :=
  f (x ∅, x {t.1.1}, x {t.1.2}, x {t.1.1, t.1.2})

/-- The function `offDiagCode f t` is measurable when `f` is. -/
private lemma measurable_offDiagCode {S : Type*} [MeasurableSpace S]
    {f : I × I × I × I → S} (hf : Measurable f) (t : OffDiagPair) :
    Measurable (offDiagCode f t) := by
  unfold offDiagCode
  refine hf.comp ?_
  refine Measurable.prodMk (measurable_pi_apply ∅) ?_
  refine Measurable.prodMk (measurable_pi_apply {t.1.1}) ?_
  refine Measurable.prodMk (measurable_pi_apply {t.1.2}) ?_
  exact measurable_pi_apply {t.1.1, t.1.2}

/-! ### The two theorems -/

/-- [kallenberg2021], Theorem 28.1 (i): an array `X` on `ℕ̂^(d)` with values in a Borel space is
jointly exchangeable if and only if there are a coding function `f` and a U-array `ξ` on `ℕ̃^d`, on
an extension of the probability space, such that `X_k = f (ξ̂_k)` almost surely for every sequence
`k` of at most `d` distinct indices. There is one function `f m` for each length `m`. -/
theorem isJointlyExchangeable_iff_exists_extension_coding {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Type v} [MeasurableSpace S] [StandardBorelSpace S]
    {d : ℕ} {X : TupleIndex ℕ d → Ω → S} (hX : ∀ k, Measurable (X k)) :
    IsJointlyExchangeable X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : CodingFamily I S)
        (ξ : SetIndex ℕ d → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (f n)) ∧
          IsUniformFamily ξ P' ∧ ∀ k, ∀ᵐ ω ∂P', X k (π ω) = f k.length (arrayHat (fun J ↦ ξ J ω) k) := by
  constructor
  · intro h
    exact (hasUniformCoding_iff_exists_extension hX).mp (hasUniformCoding_of_isJointlyExchangeable hX h)
  · intro h
    exact isJointlyExchangeable_of_hasUniformCoding ((hasUniformCoding_iff_exists_extension hX).mpr h)

/-- [kallenberg2021], formula (2) of Chapter 28, the case of an array `(X_{ij})` on the pairs
`i ≠ j`: it is jointly exchangeable iff `X_{ij} = f (α, ξ_i, ξ_j, ζ_{ij})` almost surely, where `α`,
the `ξ_i` and the `ζ_{ij} = ζ_{ji}` are i.i.d. uniform. All these variables are written as one
family `ξ` indexed by the finite sets. -/
theorem isInvariantInLaw_offDiag_iff_exists_measurePreserving_isUniformFamily {Ω : Type u}
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {S : Type v} [MeasurableSpace S]
    [StandardBorelSpace S] {X : ℕ → ℕ → Ω → S} (hX : ∀ i j, Measurable (X i j)) :
    IsInvariantInLaw (fun t : {t : ℕ × ℕ // t.1 ≠ t.2} ↦ X t.1.1 t.1.2)
        (Set.range fun (p : Equiv.Perm ℕ) (t : {t : ℕ × ℕ // t.1 ≠ t.2}) ↦
          ⟨(p t.1.1, p t.1.2), p.injective.ne t.2⟩) P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : I × I × I × I → S)
        (ξ : Finset ℕ → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable f ∧ IsUniformFamily ξ P' ∧
          ∀ i j, i ≠ j → ∀ᵐ ω ∂P', X i j (π ω) = f (ξ ∅ ω, ξ {i} ω, ξ {j} ω, ξ {i, j} ω) := by
  classical
  constructor
  · intro hExch
    have hNonempty : Nonempty S := (nonempty_of_isProbabilityMeasure P).map (X 0 1)
    obtain ⟨s₀⟩ := hNonempty
    let Y : OffDiagPair → Ω → S := fun t ↦ X t.1.1 t.1.2
    let Z : TupleIndex ℕ (2 : ℕ∞) → Ω → S := fun k ↦
      if h : k.length = 2 then
        X (k.toEmbedding (Fin.cast h.symm 0)) (k.toEmbedding (Fin.cast h.symm 1))
      else fun _ ↦ s₀
    have hZmeas : ∀ k : TupleIndex ℕ (2 : ℕ∞), Measurable (Z k) := by
      intro k
      dsimp only [Z]
      split_ifs with h
      · exact hX _ _
      · exact measurable_const
    have hZexch : IsJointlyExchangeable Z P := by
      rw [isJointlyExchangeable_iff_forall_perm]
      intro p
      let q : OffDiagPair → OffDiagPair := fun t ↦ ⟨(p t.1.1, p t.1.2), p.injective.ne t.2⟩
      have hq_mem : q ∈ Set.range (fun (p : Equiv.Perm ℕ) (t : OffDiagPair) ↦
          ⟨(p t.1.1, p t.1.2), p.injective.ne t.2⟩) := ⟨p, rfl⟩
      have hid_mem : (id : OffDiagPair → OffDiagPair) ∈
          Set.range (fun (p : Equiv.Perm ℕ) (t : OffDiagPair) ↦
            ⟨(p t.1.1, p t.1.2), p.injective.ne t.2⟩) := by
        refine ⟨Equiv.refl ℕ, ?_⟩
        funext t
        apply Subtype.ext
        rfl
      have hYdist : IdentDistrib (fun ω (t : OffDiagPair) ↦ Y (q t) ω)
          (fun ω (t : OffDiagPair) ↦ Y t ω) P P := hExch q hq_mem id hid_mem
      let Φ : (OffDiagPair → S) → (TupleIndex ℕ (2 : ℕ∞) → S) := fun y k ↦
        if h : k.length = 2 then
          y ⟨(k.toEmbedding (Fin.cast h.symm 0), k.toEmbedding (Fin.cast h.symm 1)),
            tupleIndex_length_two_ne k h⟩
        else s₀
      have hΦmeas : Measurable Φ := by
        rw [measurable_pi_iff]
        intro k
        dsimp only [Φ]
        split_ifs with h
        · exact measurable_pi_apply _
        · exact measurable_const
      have hcomp := hYdist.comp hΦmeas
      have hperm_left : (fun ω (k : TupleIndex ℕ (2 : ℕ∞)) ↦ Z (k.map p.toEmbedding) ω) =
          Φ ∘ (fun ω (t : OffDiagPair) ↦ Y (q t) ω) := by
        funext ω k
        dsimp only [Function.comp_apply, Φ, Z, Y, q, TupleIndex.map]
        by_cases h : k.length = 2
        · simp only [dite_eq_left h]
          rfl
        · simp only [dite_eq_right h]
      have hperm_right : (fun ω (k : TupleIndex ℕ (2 : ℕ∞)) ↦ Z k ω) =
          Φ ∘ (fun ω (t : OffDiagPair) ↦ Y t ω) := by
        funext ω k
        dsimp only [Function.comp_apply, Φ, Z, Y]
        by_cases h : k.length = 2
        · simp only [dite_eq_left h]
        · simp only [dite_eq_right h]
      rw [hperm_left, hperm_right]
      exact hcomp
    have hZcod : HasUniformCoding Z P :=
      hasUniformCoding_of_isJointlyExchangeable hZmeas hZexch
    rw [HasUniformCoding] at hZcod
    obtain ⟨_, g, hg, hmapZ⟩ := hZcod
    let P₂ : Measure (SetIndex ℕ (2 : ℕ∞) → I) :=
      Measure.infinitePi fun _ : SetIndex ℕ (2 : ℕ∞) ↦ (volume : Measure I)
    let Pbig : Measure (Finset ℕ → I) :=
      Measure.infinitePi fun _ : Finset ℕ ↦ (volume : Measure I)
    let G : (SetIndex ℕ (2 : ℕ∞) → I) → (TupleIndex ℕ (2 : ℕ∞) → S) :=
      fun x k ↦ g k.length (arrayHat x k)
    have hGmeas : Measurable G := by
      rw [measurable_pi_iff]
      intro k
      exact (hg k.length).comp (measurable_arrayHat k)
    let extract : (TupleIndex ℕ (2 : ℕ∞) → S) → (OffDiagPair → S) :=
      fun z t ↦ z (offDiagTuple t)
    have hextract_meas : Measurable extract :=
      measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (offDiagTuple t)
    let restrict : (Finset ℕ → I) → (SetIndex ℕ (2 : ℕ∞) → I) := fun x J ↦ x J.1
    have hrestrict_meas : Measurable restrict :=
      measurable_pi_iff.mpr fun J ↦ measurable_pi_apply J.1
    have hP₂eq : Pbig.map restrict = P₂ := by
      simpa [Pbig, P₂, restrict] using
        (Measure.map_infinitePi_infinitePi_of_inj
          (P := fun _ : Finset ℕ ↦ (volume : Measure I))
          (f := fun J : SetIndex ℕ (2 : ℕ∞) ↦ J.1) Subtype.val_injective)
    let f : I × I × I × I → S := fun p ↦
      g 2 (fun A : Finset (Fin 2) ↦
        if (0 : Fin 2) ∈ A then
          (if (1 : Fin 2) ∈ A then p.2.2.2 else p.2.1)
        else
          (if (1 : Fin 2) ∈ A then p.2.2.1 else p.1))
    have hf : Measurable f := by
      dsimp only [f]
      refine (hg 2).comp ?_
      rw [measurable_pi_iff]
      intro A
      by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A <;>
        simp only [h0, h1, ↓reduceIte]
      all_goals fun_prop
    have hY_extract : (fun ω (t : OffDiagPair) ↦ Y t ω) =
        extract ∘ (fun ω (k : TupleIndex ℕ (2 : ℕ∞)) ↦ Z k ω) := by
      funext ω t
      dsimp only [Function.comp_apply, extract, Y, Z, offDiagTuple, offDiagPairEmb]
      simp
    have hLaw : P.map (fun ω (t : OffDiagPair) ↦ Y t ω) =
        Pbig.map (fun x (t : OffDiagPair) ↦ offDiagCode f t x) := by
      calc
        P.map (fun ω (t : OffDiagPair) ↦ Y t ω)
            = P.map (extract ∘ (fun ω (k : TupleIndex ℕ (2 : ℕ∞)) ↦ Z k ω)) := by rw [hY_extract]
        _ = (P.map (fun ω (k : TupleIndex ℕ (2 : ℕ∞)) ↦ Z k ω)).map extract := by
              rw [Measure.map_map hextract_meas (measurable_pi_iff.mpr hZmeas)]
        _ = (P₂.map G).map extract := by rw [hmapZ]
        _ = P₂.map (extract ∘ G) := by
              rw [Measure.map_map hextract_meas hGmeas]
        _ = (Pbig.map restrict).map (extract ∘ G) := by rw [← hP₂eq]
        _ = Pbig.map ((extract ∘ G) ∘ restrict) := by
              rw [Measure.map_map (hextract_meas.comp hGmeas) hrestrict_meas]
        _ = Pbig.map (fun x (t : OffDiagPair) ↦ offDiagCode f t x) := by
              congr 1
              funext x t
              dsimp only [Function.comp_apply, extract, G, restrict, offDiagCode, f]
              rw [arrayHat_offDiagTuple x t]
              rfl
    have hYmeas : ∀ t : OffDiagPair, Measurable (Y t) := fun t ↦ hX t.1.1 t.1.2
    have hFmeas : ∀ t : OffDiagPair, Measurable (offDiagCode f t) :=
      fun t ↦ measurable_offDiagCode hf t
    have hextend := (exists_extension_uniform_iff (P := P) (X := Y) hYmeas
      (F := offDiagCode f) hFmeas).mp hLaw
    rcases hextend with ⟨Ω', mΩ', P', π, ξ, hP', hπ, hsurj, hξ, hae⟩
    refine ⟨Ω', mΩ', P', π, f, ξ, hP', hπ, hsurj, hf, hξ, ?_⟩
    intro i j hij
    simpa [Y, offDiagCode] using hae ⟨(i, j), hij⟩
  · rintro ⟨Ω', mΩ', P', π, f, ξ, hP', hπ, hsurj, hf, hξ, hae⟩
    let Y : OffDiagPair → Ω → S := fun t ↦ X t.1.1 t.1.2
    let Pbig : Measure (Finset ℕ → I) :=
      Measure.infinitePi fun _ : Finset ℕ ↦ (volume : Measure I)
    let Ψ : (Finset ℕ → I) → (OffDiagPair → S) := fun x t ↦ offDiagCode f t x
    have hYmeas : ∀ t : OffDiagPair, Measurable (Y t) := fun t ↦ hX t.1.1 t.1.2
    have hFmeas : ∀ t : OffDiagPair, Measurable (offDiagCode f t) :=
      fun t ↦ measurable_offDiagCode hf t
    have hΨmeas : Measurable Ψ := measurable_pi_iff.mpr hFmeas
    have hLaw : P.map (fun ω (t : OffDiagPair) ↦ Y t ω) = Pbig.map Ψ := by
      refine (exists_extension_uniform_iff (P := P) (X := Y) hYmeas
        (F := offDiagCode f) hFmeas).mpr ?_
      refine ⟨Ω', mΩ', P', π, ξ, hP', hπ, hsurj, hξ, ?_⟩
      intro t
      simpa [Y, offDiagCode] using hae t.1.1 t.1.2 t.2
    have hperm : ∀ p : Equiv.Perm ℕ,
        IdentDistrib (fun ω (t : OffDiagPair) ↦
            Y ⟨(p t.1.1, p t.1.2), p.injective.ne t.2⟩ ω)
          (fun ω (t : OffDiagPair) ↦ Y t ω) P P := by
      intro p
      let q : OffDiagPair → OffDiagPair := fun t ↦ ⟨(p t.1.1, p t.1.2), p.injective.ne t.2⟩
      let precomp : (OffDiagPair → S) → (OffDiagPair → S) := fun y t ↦ y (q t)
      let φ : (Finset ℕ → I) → (Finset ℕ → I) := fun x J ↦ x (J.map p.toEmbedding)
      have hpremeas : Measurable precomp :=
        measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (q t)
      have hφmeas : Measurable φ :=
        measurable_pi_iff.mpr fun J ↦ measurable_pi_apply (J.map p.toEmbedding)
      have hPbig_inv : Pbig.map φ = Pbig := by
        have hinj : Function.Injective (fun J : Finset ℕ ↦ J.map p.toEmbedding) := Finset.map_injective p.toEmbedding
        simpa [Pbig, φ] using
          (Measure.map_infinitePi_infinitePi_of_inj
            (P := fun _ : Finset ℕ ↦ (volume : Measure I))
            (f := fun J : Finset ℕ ↦ J.map p.toEmbedding) hinj)
      have hpreΨ : precomp ∘ Ψ = Ψ ∘ φ := by
        funext x t
        dsimp only [Function.comp_apply, precomp, Ψ, φ, q, offDiagCode]
        simp
      have hpre_eq : (fun ω (t : OffDiagPair) ↦
            Y ⟨(p t.1.1, p t.1.2), p.injective.ne t.2⟩ ω) =
          precomp ∘ (fun ω (t : OffDiagPair) ↦ Y t ω) := by
        funext ω t
        rfl
      have hYfam_meas : Measurable (fun ω (t : OffDiagPair) ↦ Y t ω) :=
        measurable_pi_iff.mpr hYmeas
      have hYq_meas : Measurable (fun ω (t : OffDiagPair) ↦ Y (q t) ω) :=
        hpremeas.comp hYfam_meas
      have hmapcomp : P.map (precomp ∘ (fun ω (t : OffDiagPair) ↦ Y t ω)) =
          P.map (fun ω (t : OffDiagPair) ↦ Y t ω) := by
        calc
          P.map (precomp ∘ (fun ω (t : OffDiagPair) ↦ Y t ω))
              = (P.map (fun ω (t : OffDiagPair) ↦ Y t ω)).map precomp := by
                  rw [Measure.map_map hpremeas hYfam_meas]
          _ = (Pbig.map Ψ).map precomp := by rw [hLaw]
          _ = Pbig.map (precomp ∘ Ψ) := by
                  rw [Measure.map_map hpremeas hΨmeas]
          _ = Pbig.map (Ψ ∘ φ) := by rw [hpreΨ]
          _ = (Pbig.map φ).map Ψ := by
                  rw [(Measure.map_map hΨmeas hφmeas).symm]
          _ = Pbig.map Ψ := by rw [hPbig_inv]
          _ = P.map (fun ω (t : OffDiagPair) ↦ Y t ω) := by rw [hLaw]
      refine ⟨hYq_meas.aemeasurable, hYfam_meas.aemeasurable, ?_⟩
      rw [hpre_eq]
      exact hmapcomp
    unfold IsInvariantInLaw
    intro g hg h hh
    rcases hg with ⟨p, rfl⟩
    rcases hh with ⟨q, rfl⟩
    exact (hperm p).trans (hperm q).symm

end Internal.Exchangeability
end Kallenberg
