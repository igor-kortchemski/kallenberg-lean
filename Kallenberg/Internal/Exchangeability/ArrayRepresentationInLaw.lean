/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.Exchangeability.UniformFamilyChecks
public import Kallenberg.Internal.Exchangeability.ArrayHatIndexing
public import Kallenberg.Conditioning.Disintegration

/-! # Auxiliary results: representation in law and almost sure representation on an extension

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ArraySymmetry`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

universe u v

namespace Kallenberg
namespace Internal.Exchangeability

/-- The law of a family `(X i)` with values in a standard Borel space is the image of an infinite
product of copies of Lebesgue measure on `[0, 1]` by a measurable function `F` if and only if on an
extension of the probability space there is a U-family `ξ` such that `X i = F i ξ` almost surely for
every `i`. -/
theorem exists_extension_uniform_iff {ι κ : Type*} [Countable ι] [Countable κ]
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Type v} [MeasurableSpace S] [StandardBorelSpace S]
    {X : ι → Ω → S} (hX : ∀ i, Measurable (X i))
    {F : ι → (κ → I) → S} (hF : ∀ i, Measurable (F i)) :
    P.map (fun ω i ↦ X i ω) =
        (Measure.infinitePi fun _ : κ ↦ (volume : Measure I)).map (fun x i ↦ F i x) ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (ξ : κ → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧
          IsUniformFamily ξ P' ∧ ∀ i, ∀ᵐ ω ∂P', X i (π ω) = F i (fun j ↦ ξ j ω) := by
  classical
  let P₀ : Measure (κ → I) := Measure.infinitePi fun _ : κ ↦ (volume : Measure I)
  let G : (κ → I) → (ι → S) := fun x i ↦ F i x
  let Y : Ω → (ι → S) := fun ω i ↦ X i ω
  have hY : Measurable Y := measurable_pi_iff.mpr hX
  have hG : Measurable G := measurable_pi_iff.mpr hF
  constructor
  · intro hmap
    have hdist : IdentDistrib Y (G ∘ id) P P₀ := by
      refine ⟨hY.aemeasurable, (hG.comp measurable_id).aemeasurable, ?_⟩
      simpa [Y, G, P₀, Function.comp_def] using hmap
    obtain ⟨Ω', mΩ', P', π, η', hP', hπ, hsurj, hη', hident, hae⟩ :=
      Kallenberg.exists_extension_eq_comp (P := P) (P₀ := P₀) (S := ι → S) (T := κ → I)
        hY measurable_id hG hdist
    let ξ : κ → Ω' → I := fun j ω ↦ η' ω j
    have hξ_meas : ∀ j, Measurable (ξ j) := fun j ↦ (measurable_pi_apply j).comp hη'
    have hξ_law : HasLaw (fun ω j ↦ ξ j ω) P₀ P' := by
      refine ⟨?_, ?_⟩
      · exact (measurable_pi_iff.mpr hξ_meas).aemeasurable
      · have h := hident.comp (measurable_id : Measurable (id : (κ → I) → (κ → I)))
        simpa [ξ, P₀, Function.comp_def] using h.map_eq
    have hξ_unif : IsUniformFamily ξ P' :=
      (isUniformFamily_iff_hasLaw_infinitePi hξ_meas).mpr hξ_law
    refine ⟨Ω', mΩ', P', π, ξ, hP', hπ, hsurj, hξ_unif, ?_⟩
    intro i
    filter_upwards [hae] with ω hω
    exact congrFun hω i
  · rintro ⟨Ω', mΩ', P', π, ξ, hP', hπ, hsurj, hξ, hae⟩
    have hξ_meas := hξ.measurable
    have hξ_fam_meas : Measurable (fun ω j ↦ ξ j ω) := measurable_pi_iff.mpr hξ_meas
    have hξ_law : HasLaw (fun ω j ↦ ξ j ω) P₀ P' :=
      (isUniformFamily_iff_hasLaw_infinitePi hξ_meas).mp hξ
    have hae_coord : ∀ᵐ ω ∂P', ∀ i, Y (π ω) i = G (fun j ↦ ξ j ω) i := by
      rw [ae_all_iff]
      intro i
      filter_upwards [hae i] with ω hω
      exact hω
    have hae_family : ∀ᵐ ω ∂P', Y (π ω) = G (fun j ↦ ξ j ω) := by
      filter_upwards [hae_coord] with ω hω
      funext i
      exact hω i
    show P.map Y = P₀.map G
    calc
      P.map Y = (P'.map π).map Y := by rw [hπ.map_eq]
      _ = P'.map (Y ∘ π) := Measure.map_map hY hπ.measurable
      _ = P'.map (G ∘ fun ω j ↦ ξ j ω) := Measure.map_congr hae_family
      _ = (P'.map (fun ω j ↦ ξ j ω)).map G := (Measure.map_map hG hξ_fam_meas).symm
      _ = P₀.map G := by rw [hξ_law.map_eq]

/-- An array with a uniform coding is jointly exchangeable. -/
theorem isJointlyExchangeable_of_hasUniformCoding {T : Type*} {d : ℕ∞}
    {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type v} [MeasurableSpace S]
    {X : TupleIndex T d → Ω → S} (hX : HasUniformCoding X P) :
    IsJointlyExchangeable X P := by
  classical
  unfold HasUniformCoding at hX
  rcases hX with ⟨hY, fcode, hfcode, hmap⟩
  let P₀ : Measure (SetIndex T d → I) :=
    Measure.infinitePi fun _ : SetIndex T d ↦ (volume : Measure I)
  let F : (SetIndex T d → I) → (TupleIndex T d → S) :=
    fun x k ↦ fcode k.length (arrayHat x k)
  let Y : Ω → (TupleIndex T d → S) := fun ω k ↦ X k ω
  have hF_meas : Measurable F := by
    rw [measurable_pi_iff]
    intro k
    exact (hfcode k.length).comp (measurable_arrayHat k)
  have hmap' : P.map Y = P₀.map F := hmap
  have hperm : ∀ p : Equiv.Perm T,
      IdentDistrib (fun ω k ↦ X (k.map p.toEmbedding) ω) Y P P := by
    intro p
    let τ : (TupleIndex T d → S) → (TupleIndex T d → S) :=
      fun y k ↦ y (k.map p.toEmbedding)
    let φ : (SetIndex T d → I) → (SetIndex T d → I) :=
      fun x J ↦ x (J.map p.toEmbedding)
    have hτ_meas : Measurable τ := by
      rw [measurable_pi_iff]
      intro k
      exact measurable_pi_apply (k.map p.toEmbedding)
    have hφ_meas : Measurable φ := by
      rw [measurable_pi_iff]
      intro J
      exact measurable_pi_apply (J.map p.toEmbedding)
    have hφ_inj : Function.Injective (fun J : SetIndex T d ↦ J.map p.toEmbedding) := (SetIndex.permEquiv p).injective
    have hP₀_inv : P₀.map φ = P₀ := by
      simpa [P₀, φ] using
        (Measure.map_infinitePi_infinitePi_of_inj
          (P := fun _ : SetIndex T d ↦ (volume : Measure I)) hφ_inj)
    have hcomp : τ ∘ F = F ∘ φ := by
      funext x k
      simp only [Function.comp_apply, τ, F, φ]
      rw [arrayHat_map]
      rfl
    have hmaps : P.map (τ ∘ Y) = P₀.map F := by
      calc
        P.map (τ ∘ Y) = (P.map Y).map τ :=
          (AEMeasurable.map_map_of_aemeasurable hτ_meas.aemeasurable hY).symm
        _ = (P₀.map F).map τ := by rw [hmap']
        _ = P₀.map (τ ∘ F) := Measure.map_map hτ_meas hF_meas
        _ = P₀.map (F ∘ φ) := by rw [hcomp]
        _ = (P₀.map φ).map F := (Measure.map_map hF_meas hφ_meas).symm
        _ = P₀.map F := by rw [hP₀_inv]
    refine ⟨?_, hY, hmaps.trans hmap'.symm⟩
    exact hτ_meas.comp_aemeasurable hY
  unfold IsJointlyExchangeable IsInvariantInLaw
  intro g hg h hh
  rcases hg with ⟨p, rfl⟩
  rcases hh with ⟨q, rfl⟩
  exact (hperm p).trans (hperm q).symm

/-- Check of `HasUniformCoding`: an array with values in a Borel space is representable iff on an
extension of the probability space there are a coding function `f` and a U-array `ξ` with
`X_k = f (ξ̂_k)` almost surely, for every `k`. -/
theorem hasUniformCoding_iff_exists_extension {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {T : Type*} [Countable T] {S : Type v} [MeasurableSpace S]
    [StandardBorelSpace S] {d : ℕ∞} {X : TupleIndex T d → Ω → S} (hX : ∀ k, Measurable (X k)) :
    HasUniformCoding X P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : CodingFamily I S) (ξ : SetIndex T d → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ (∀ n, Measurable (f n)) ∧
          IsUniformFamily ξ P' ∧ ∀ k, ∀ᵐ ω ∂P', X k (π ω) = f k.length (arrayHat (fun J ↦ ξ J ω) k) := by
  classical
  have hcountTuple : Countable (TupleIndex T d) := instCountableTupleIndex
  have hAe : AEMeasurable (fun ω k ↦ X k ω) P := (measurable_pi_iff.mpr hX).aemeasurable
  constructor
  · intro h
    rw [HasUniformCoding] at h
    rcases h with ⟨_, f, hf, hmap⟩
    have hF : ∀ k : TupleIndex T d, Measurable (fun x : SetIndex T d → I ↦ f k.length (arrayHat x k)) :=
      fun k ↦ (hf k.length).comp (measurable_arrayHat k)
    have hiff := exists_extension_uniform_iff (ι := TupleIndex T d) (κ := SetIndex T d) (P := P) (X := X)
      (F := fun k x ↦ f k.length (arrayHat x k)) hX hF
    obtain ⟨Ω', mΩ', P', π, ξ, hP', hπ, hsurj, hξ, hae⟩ := hiff.mp hmap
    exact ⟨Ω', mΩ', P', π, f, ξ, hP', hπ, hsurj, hf, hξ, hae⟩
  · rintro ⟨Ω', mΩ', P', π, f, ξ, hP', hπ, hsurj, hf, hξ, hae⟩
    rw [HasUniformCoding]
    refine ⟨hAe, f, hf, ?_⟩
    have hF : ∀ k : TupleIndex T d, Measurable (fun x : SetIndex T d → I ↦ f k.length (arrayHat x k)) :=
      fun k ↦ (hf k.length).comp (measurable_arrayHat k)
    have hiff := exists_extension_uniform_iff (ι := TupleIndex T d) (κ := SetIndex T d) (P := P) (X := X)
      (F := fun k x ↦ f k.length (arrayHat x k)) hX hF
    exact hiff.mpr ⟨Ω', mΩ', P', π, ξ, hP', hπ, hsurj, hξ, hae⟩

end Internal.Exchangeability
end Kallenberg
