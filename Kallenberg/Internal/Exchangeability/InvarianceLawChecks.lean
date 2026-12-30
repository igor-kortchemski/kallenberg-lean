/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity

/-! # Auxiliary results: Invariance in law: elementary checks

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.SymmetriesInLaw`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace Kallenberg.Internal.Exchangeability

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ι κ S : Type*} [MeasurableSpace S]

/-- Two injective maps from a finite type into `ι` are related by a permutation of `ι`: there is
a permutation `π` with `π ∘ k = k'`. -/
theorem exists_perm_comp_eq_of_injective {ι : Type*} {n : ℕ} {k k' : Fin n → ι}
    (hk : Function.Injective k) (hk' : Function.Injective k') :
    ∃ π : Equiv.Perm ι, π ∘ k = k' := by
  let e₁ : Fin n ↪ ι := ⟨k, hk⟩
  let e₂ : Fin n ↪ ι := ⟨k', hk'⟩
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_smul_eq_embedding e₁ e₂
  refine ⟨π, ?_⟩
  funext i
  have h := congrArg (fun e : Fin n ↪ ι ↦ (e : Fin n → ι) i) hπ
  simpa [e₁, e₂, Function.Embedding.smul_apply] using h

/-- Check of `IsInvariantInLaw`: if the class contains the identity, the invariance says that
`X ∘ f` has the law of `X`. -/
theorem isInvariantInLaw_iff_of_id_mem {X : ι → Ω → S} {F : Set (ι → ι)} (hF : id ∈ F) :
    IsInvariantInLaw X F P ↔ ∀ f ∈ F, IdentDistrib (fun ω i ↦ X (f i) ω) (fun ω i ↦ X i ω) P P := by
  constructor
  · intro h f hf
    simpa using h f hf id hF
  · intro h f hf g hg
    exact (h f hf).trans (h g hg).symm

/-- The invariance in law passes to smaller classes of index maps, and to the maps `f ∘ h` for a
fixed `h`. -/
theorem isInvariantInLaw_image_comp_of_subset {X : ι → Ω → S} {κ' : Type*} {F G : Set (κ → ι)} (hF : IsInvariantInLaw X F P)
    (hGF : G ⊆ F) (h : κ' → κ) : IsInvariantInLaw X ((fun f ↦ f ∘ h) '' G) P := by
  rintro f' ⟨f, hfG, rfl⟩ g' ⟨g, hgG, rfl⟩
  have hdist := hF f (hGF hfG) g (hGF hgG)
  have hu : Measurable (fun x : κ → S ↦ fun k' : κ' ↦ x (h k')) :=
    Measurable.of_eval fun k' ↦ measurable_pi_apply (h k')
  simpa [Function.comp_def] using hdist.comp hu

/-- Check of `IsExchangeable`: the law of `X ∘ π` is that of `X`, for every permutation `π`. -/
theorem isExchangeable_iff_forall_perm {X : ι → Ω → S} :
    IsExchangeable X P ↔ ∀ π : Equiv.Perm ι, IdentDistrib (fun ω i ↦ X (π i) ω) (fun ω i ↦ X i ω) P P := by
  unfold IsExchangeable
  have hmem : id ∈ Set.range fun (π : Equiv.Perm ι) (i : ι) ↦ π i := ⟨1, rfl⟩
  rw [isInvariantInLaw_iff_of_id_mem hmem]
  constructor
  · intro h π
    exact h (fun i ↦ π i) ⟨π, rfl⟩
  · rintro h f ⟨π, rfl⟩
    exact h π

/-- [kallenberg2021], before Theorem 27.2: an exchangeable family is contractable, for every order
of the index set. -/
theorem isContractable_of_isExchangeable [Preorder ι] {X : ι → Ω → S} (hX : IsExchangeable X P) : IsContractable X P := by
  intro n k hk k' hk'
  obtain ⟨π, hπ⟩ := exists_perm_comp_eq_of_injective hk.injective hk'.injective
  have hπi : ∀ i, π (k i) = k' i := fun i ↦ congrFun hπ i
  have hdist := (isExchangeable_iff_forall_perm.mp hX) π
  have hu : Measurable (fun x : ι → S ↦ fun i : Fin n ↦ x (k i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (k i)
  have hcomp := hdist.comp hu
  have hleft : ((fun x : ι → S ↦ fun i : Fin n ↦ x (k i)) ∘ fun ω i ↦ X (π i) ω) =
      (fun ω i ↦ X (k' i) ω) := by
    funext ω i
    change X (π (k i)) ω = X (k' i) ω
    rw [hπi i]
  have hright : ((fun x : ι → S ↦ fun i : Fin n ↦ x (k i)) ∘ fun ω i ↦ X i ω) =
      (fun ω i ↦ X (k i) ω) := rfl
  rw [hleft, hright] at hcomp
  exact hcomp.symm

/-- Comparison of `IsExchangeable`, for finite sequences, with `Measure.SymmetricOnTuples`. -/
theorem isExchangeable_iff_symmetricOnTuples {n : ℕ} {X : Fin n → Ω → S} (hX : ∀ i, AEMeasurable (X i) P) :
    IsExchangeable X P ↔ (P.map fun ω i ↦ X i ω).SymmetricOnTuples := by
  have hXall : AEMeasurable (fun ω i ↦ X i ω) P := AEMeasurable.of_eval hX
  rw [isExchangeable_iff_forall_perm]
  change (∀ π : Equiv.Perm (Fin n), IdentDistrib (fun ω i ↦ X (π i) ω) (fun ω i ↦ X i ω) P P) ↔
    ∀ π : Equiv.Perm (Fin n), (P.map fun ω i ↦ X i ω).map (fun x ↦ x ∘ π) = P.map fun ω i ↦ X i ω
  constructor
  · intro h π
    have hπdist := h π
    have hu : Measurable (fun x : Fin n → S ↦ fun i : Fin n ↦ x (π i)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (π i)
    calc
      (P.map (fun ω i ↦ X i ω)).map (fun x : Fin n → S ↦ fun i ↦ x (π i))
          = P.map ((fun x : Fin n → S ↦ fun i ↦ x (π i)) ∘ fun ω i ↦ X i ω) :=
              AEMeasurable.map_map_of_aemeasurable hu.aemeasurable hXall
      _ = P.map (fun ω i ↦ X (π i) ω) := rfl
      _ = P.map (fun ω i ↦ X i ω) := hπdist.map_eq
  · intro h π
    have hu : Measurable (fun x : Fin n → S ↦ fun i : Fin n ↦ x (π i)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (π i)
    have hXπ : AEMeasurable (fun ω i ↦ X (π i) ω) P := by
      simpa [Function.comp_def] using hu.aemeasurable.comp_aemeasurable hXall
    have hmap : P.map (fun ω i ↦ X (π i) ω) = P.map (fun ω i ↦ X i ω) := by
      calc
        P.map (fun ω i ↦ X (π i) ω)
            = P.map ((fun x : Fin n → S ↦ fun i ↦ x (π i)) ∘ fun ω i ↦ X i ω) := rfl
        _ = (P.map (fun ω i ↦ X i ω)).map (fun x : Fin n → S ↦ fun i ↦ x (π i)) :=
              (AEMeasurable.map_map_of_aemeasurable hu.aemeasurable hXall).symm
        _ = P.map (fun ω i ↦ X i ω) := h π
    exact ⟨hXπ, hXall, hmap⟩

/-- Check of `IsInvariantInLaw` on arrays `X (i, j)`: an array whose law is invariant under separate
permutations of the rows and the columns (separately exchangeable) is invariant under the same
permutation of both (jointly exchangeable). -/
theorem isInvariantInLaw_joint_of_separate {X : κ × κ → Ω → S}
    (hX : IsInvariantInLaw X (Set.range fun (π : Equiv.Perm κ × Equiv.Perm κ) (p : κ × κ) ↦ (π.1 p.1, π.2 p.2)) P) :
    IsInvariantInLaw X (Set.range fun (π : Equiv.Perm κ) (p : κ × κ) ↦ (π p.1, π p.2)) P := by
  intro f hf g hg
  obtain ⟨π, rfl⟩ := hf
  obtain ⟨τ, rfl⟩ := hg
  exact hX (fun p ↦ (π p.1, π p.2)) ⟨(π, π), rfl⟩
    (fun p ↦ (τ p.1, τ p.2)) ⟨(τ, τ), rfl⟩

/-- Check of the difference between joint and separate exchangeability: the array `1{i = j}` is
jointly, not separately exchangeable. -/
theorem isInvariantInLaw_joint_and_not_separate_indicator [IsProbabilityMeasure P] :
    IsInvariantInLaw (fun (p : ℕ × ℕ) (_ : Ω) ↦ if p.1 = p.2 then (1 : ℝ) else 0)
        (Set.range fun (π : Equiv.Perm ℕ) (p : ℕ × ℕ) ↦ (π p.1, π p.2)) P ∧
      ¬ IsInvariantInLaw (fun (p : ℕ × ℕ) (_ : Ω) ↦ if p.1 = p.2 then (1 : ℝ) else 0)
        (Set.range fun (π : Equiv.Perm ℕ × Equiv.Perm ℕ) (p : ℕ × ℕ) ↦ (π.1 p.1, π.2 p.2)) P := by
  constructor
  · intro f hf g hg
    obtain ⟨π, rfl⟩ := hf
    obtain ⟨τ, rfl⟩ := hg
    have hdiagπ : ∀ p : ℕ × ℕ, π p.1 = π p.2 ↔ p.1 = p.2 := fun p ↦ π.injective.eq_iff
    have hdiagτ : ∀ p : ℕ × ℕ, τ p.1 = τ p.2 ↔ p.1 = p.2 := fun p ↦ τ.injective.eq_iff
    have hπf : (fun ω : Ω ↦ fun p : ℕ × ℕ ↦
        (if (π p.1) = (π p.2) then (1 : ℝ) else 0)) =
        fun _ p ↦ if p.1 = p.2 then (1 : ℝ) else 0 := by
      funext ω p
      simp [hdiagπ p]
    have hτf : (fun ω : Ω ↦ fun p : ℕ × ℕ ↦
        (if (τ p.1) = (τ p.2) then (1 : ℝ) else 0)) =
        fun _ p ↦ if p.1 = p.2 then (1 : ℝ) else 0 := by
      funext ω p
      simp [hdiagτ p]
    rw [hπf, hτf]
    exact IdentDistrib.refl (by
      exact aemeasurable_const)
  · intro h
    let f : ℕ × ℕ → ℕ × ℕ := fun p ↦ ((1 : Equiv.Perm ℕ) p.1, (1 : Equiv.Perm ℕ) p.2)
    let g : ℕ × ℕ → ℕ × ℕ := fun p ↦ (Equiv.swap 0 1 p.1, (1 : Equiv.Perm ℕ) p.2)
    have hf : f ∈ Set.range fun (π : Equiv.Perm ℕ × Equiv.Perm ℕ) (p : ℕ × ℕ) ↦ (π.1 p.1, π.2 p.2) :=
      ⟨(1, 1), rfl⟩
    have hg : g ∈ Set.range fun (π : Equiv.Perm ℕ × Equiv.Perm ℕ) (p : ℕ × ℕ) ↦ (π.1 p.1, π.2 p.2) :=
      ⟨(Equiv.swap 0 1, 1), rfl⟩
    have hdist := h f hf g hg
    have hcomp := hdist.comp (measurable_pi_apply (0, 0))
    have hm := hcomp.measure_mem_eq (s := {1}) (measurableSet_singleton 1)
    let F : Ω → ℝ := (fun x : ℕ × ℕ → ℝ ↦ x (0, 0)) ∘
      (fun (ω : Ω) (p : ℕ × ℕ) ↦
        (fun (q : ℕ × ℕ) (_ : Ω) ↦ if q.1 = q.2 then (1 : ℝ) else 0) (f p) ω)
    let G : Ω → ℝ := (fun x : ℕ × ℕ → ℝ ↦ x (0, 0)) ∘
      (fun (ω : Ω) (p : ℕ × ℕ) ↦
        (fun (q : ℕ × ℕ) (_ : Ω) ↦ if q.1 = q.2 then (1 : ℝ) else 0) (g p) ω)
    have hF : ∀ ω, F ω = 1 := by
      intro ω
      simp [F, f]
    have hG : ∀ ω, G ω = 0 := by
      intro ω
      simp [G, g]
    have hpreL : F ⁻¹' {1} = Set.univ := by
      rw [Set.eq_univ_iff_forall]
      intro ω
      simp [hF ω]
    have hpreR : G ⁻¹' {1} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro ω
      simp [hG ω]
    change P (F ⁻¹' {1}) = P (G ⁻¹' {1}) at hm
    rw [hpreL, hpreR, measure_univ, measure_empty] at hm
    exact one_ne_zero hm

end Kallenberg.Internal.Exchangeability
