/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Conditioning.ConditionalIndependence
public import Kallenberg.Internal.Exchangeability.ArrayUniform
public import Kallenberg.Internal.Exchangeability.ShellFieldChecks
public import Kallenberg.Internal.Exchangeability.ShellConditionalIndependence
public import Kallenberg.Internal.Exchangeability.ShellFieldProperties
public import Kallenberg.Internal.Exchangeability.RotatableConditionalIndependence
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Kernel.CondDistrib

/-! # Auxiliary results: The shell σ-field of a coded array: inclusion and conditional independence

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.DissociatedArrays`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The unit interval `[0, 1]`. The scoped notations of `unitInterval` are not opened, since they
reserve the letter `σ`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

/-! ### General facts on conditional expectations and conditional independence -/

section General

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- The left injection in a sum of measurable spaces is a measurable embedding. -/
private theorem measurableEmbedding_inl {A E : Type*} [MeasurableSpace A] [MeasurableSpace E] :
    MeasurableEmbedding (Sum.inl : A → A ⊕ E) :=
  ⟨Sum.inl_injective, measurable_inl, fun _ hs ↦ hs.inl_image⟩

/-- The right injection in a sum of measurable spaces is a measurable embedding. -/
private theorem measurableEmbedding_inr {A E : Type*} [MeasurableSpace A] [MeasurableSpace E] :
    MeasurableEmbedding (Sum.inr : E → A ⊕ E) :=
  ⟨Sum.inr_injective, measurable_inr, fun _ hs ↦ measurableSet_inr_image.2 hs⟩

end General

/-! ### The entries of a coded array, given `(α, ξ, η)` -/

section Conditioning

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [MeasurableSpace S] {X : ℕ → ℕ → Ω → S} {f : I × I × I × I → S} {α : Ω → I}
  {ξ η : ℕ → Ω → I} {ζ : ℕ → ℕ → Ω → I}

/-- The entry `f (α, ξ_i, η_j, ζ_{ij})` of a coded array is measurable. -/
theorem measurable_codedEntry (hX : IsSeparateCoding X f α ξ η ζ P) (i j : ℕ) : Measurable fun ω ↦ f (α ω, ξ i ω, η j ω, ζ i j ω) :=
  hX.measurable.comp ((hX.isUniformFamily.measurable none).prodMk ((hX.isUniformFamily.measurable (some (.inl i))).prodMk
    ((hX.isUniformFamily.measurable (some (.inr (.inl j)))).prodMk (hX.isUniformFamily.measurable (some (.inr (.inr (i, j))))))))

/-- The array `f (α, ξ_i, η_j, ζ_{ij})`, defined everywhere, has the same separate coding as `X`. -/
theorem isSeparateCoding_codedEntry (hX : IsSeparateCoding X f α ξ η ζ P) :
    IsSeparateCoding (fun i j ω ↦ f (α ω, ξ i ω, η j ω, ζ i j ω)) f α ξ η ζ P :=
  ⟨hX.measurable, hX.isUniformFamily, fun _ _ ↦ .of_forall fun _ ↦ rfl⟩

/-- For a separate coding, the σ-field `σ(α, ξ, η)` is independent of the array `ζ`. -/
theorem indep_rowColumnField_comap (hX : IsSeparateCoding X f α ξ η ζ P) :
    Indep (rowColumnField α ξ η) (MeasurableSpace.comap (fun ω (t : ℕ × ℕ) ↦ ζ t.1 t.2 ω) inferInstance) P := by
  let U : Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ) → Ω → I := fun o ↦ o.elim α (Sum.elim ξ (Sum.elim η fun t : ℕ × ℕ ↦ ζ t.1 t.2))
  let T : Set (Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ)) := Set.range fun t : ℕ × ℕ ↦ some (.inr (.inr t))
  have h := indep_iSup_of_disjoint (m := fun o ↦ MeasurableSpace.comap (U o) inferInstance)
    (fun o ↦ (hX.isUniformFamily.measurable o).comap_le) hX.isUniformFamily.iIndepFun.iIndep (disjoint_compl_left (a := T))
  have hle (o) (ho : o ∈ Tᶜ) : MeasurableSpace.comap (U o) inferInstance ≤ ⨆ o ∈ Tᶜ, MeasurableSpace.comap (U o) inferInstance :=
    le_iSup₂ (f := fun o (_ : o ∈ Tᶜ) ↦ MeasurableSpace.comap (U o) inferInstance) o ho
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h ?_) ?_
  · rw [MeasurableSpace.comap_process_pi fun t : ℕ × ℕ ↦ ζ t.1 t.2]
    exact iSup_le fun t ↦ le_iSup₂ (f := fun o (_ : o ∈ T) ↦ MeasurableSpace.comap (U o) inferInstance) (some (.inr (.inr t))) ⟨t, rfl⟩
  · exact sup_le (sup_le (hle none (by simp [T])) (iSup_le fun i ↦ hle (some (.inl i)) (by simp [T])))
      (iSup_le fun j ↦ hle (some (.inr (.inl j))) (by simp [T]))

/-- The conditional probability, given `(α, ξ, η)`, that finitely many entries of a coded array are
in given sets, is the product of the integrals over the cell variables. -/
theorem condExp_biInter_preimage_ae_eq_prod_integral (hX : IsSeparateCoding X f α ξ η ζ P) (s : Finset (ℕ × ℕ)) {B : ℕ × ℕ → Set S}
    (hB : ∀ t ∈ s, MeasurableSet (B t)) :
    P⟦⋂ t ∈ s, X t.1 t.2 ⁻¹' B t | rowColumnField α ξ η⟧ =ᵐ[P]
      fun ω ↦ ∏ t ∈ s, ∫ z : I, (B t).indicator (fun _ ↦ (1 : ℝ)) (f (α ω, ξ t.1 ω, η t.2 ω, z)) := by
  classical
  have : IsProbabilityMeasure P := hX.isUniformFamily.iIndepFun.isProbabilityMeasure
  let Z : Ω → I × (ℕ → I) × (ℕ → I) := fun ω ↦ (α ω, fun i ↦ ξ i ω, fun j ↦ η j ω)
  let W : Ω → s → I := fun ω t ↦ ζ t.1.1 t.1.2 ω
  let F : (I × (ℕ → I) × (ℕ → I)) × (s → I) → ℝ := fun x ↦
    ∏ t : s, (B t).indicator (fun _ ↦ (1 : ℝ)) (f (x.1.1, x.1.2.1 t.1.1, x.1.2.2 t.1.2, x.2 t))
  have hU := hX.isUniformFamily
  have hZ : Measurable Z :=
    (hU.measurable none).prodMk ((Measurable.of_eval fun i ↦ hU.measurable (some (.inl i))).prodMk
      (Measurable.of_eval fun j ↦ hU.measurable (some (.inr (.inl j)))))
  have hWu : IsUniformFamily (fun (t : s) ω ↦ W ω t) P :=
    isUniformFamily_comp_of_injective hU (τ := fun t : s ↦ some (.inr (.inr t.1))) fun _ _ h ↦
      Subtype.ext (Sum.inr_injective (Sum.inr_injective (Option.some_injective _ h)))
  have hW : Measurable W := .of_eval hWu.measurable
  have hWlaw : P.map W = Measure.pi fun _ : s ↦ (volume : Measure I) := by
    rw [← Measure.infinitePi_eq_pi]
    exact ((isUniformFamily_iff_hasLaw_infinitePi hWu.measurable).1 hWu).map_eq
  have hind : IndepFun Z W P := by
    rw [IndepFun_iff_Indep, ← rowColumnField_eq_comap]
    refine indep_of_indep_of_le_right (indep_rowColumnField_comap hX) ?_
    have hr : Measurable fun (z : ℕ × ℕ → I) (t : s) ↦ z t.1 := .of_eval fun t ↦ measurable_pi_apply _
    rw [show W = (fun (z : ℕ × ℕ → I) (t : s) ↦ z t.1) ∘ fun ω (t : ℕ × ℕ) ↦ ζ t.1 t.2 ω from rfl, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hr.comap_le
  have hF : Measurable F := by
    refine Finset.measurable_prod _ fun t _ ↦ (measurable_const.indicator (hB t.1 t.2)).comp (hX.measurable.comp ?_)
    fun_prop
  have hF1 (x) : ‖F x‖ ≤ 1 := by
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun t _ ↦ ?_
    by_cases h : f (x.1.1, x.1.2.1 t.1.1, x.1.2.2 t.1.2, x.2 t) ∈ B t <;> simp [h]
  have h1 := condExp_comp_prodMk_ae_eq_of_indepFun hZ hW hind hF hF1
  rw [← rowColumnField_eq_comap] at h1
  have h2 : (⋂ t ∈ s, X t.1 t.2 ⁻¹' B t).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] fun ω ↦ F (Z ω, W ω) := by
    have h3 : ∀ᵐ ω ∂P, ∀ t : ℕ × ℕ, X t.1 t.2 ω = f (α ω, ξ t.1 ω, η t.2 ω, ζ t.1 t.2 ω) := ae_all_iff.2 fun t ↦ hX.ae_eq _ _
    filter_upwards [h3] with ω hω
    have h4 : F (Z ω, W ω) = ∏ t ∈ s, (B t).indicator (fun _ ↦ (1 : ℝ)) (X t.1 t.2 ω) := by
      rw [← Finset.prod_coe_sort s]
      exact Finset.prod_congr rfl fun t _ ↦ by rw [hω]
    rw [h4]
    by_cases h5 : ∀ t ∈ s, X t.1 t.2 ω ∈ B t
    · rw [Set.indicator_of_mem (by simpa using h5), Finset.prod_eq_one fun t ht ↦ Set.indicator_of_mem (h5 t ht) _]
    · rw [Set.indicator_of_notMem (by simpa using h5)]
      push Not at h5
      obtain ⟨t, ht, h6⟩ := h5
      exact (Finset.prod_eq_zero ht (Set.indicator_of_notMem h6 _)).symm
  refine (condExp_congr_ae h2).trans (h1.trans (.of_forall fun ω ↦ ?_))
  simp only [hWlaw, F]
  rw [integral_fintype_prod_eq_prod fun (t : s) z ↦ (B t).indicator (fun _ ↦ (1 : ℝ)) (f (α ω, ξ t.1.1 ω, η t.1.2 ω, z))]
  exact Finset.prod_coe_sort s fun t ↦ ∫ z : I, (B t).indicator (fun _ ↦ (1 : ℝ)) (f (α ω, ξ t.1 ω, η t.2 ω, z))

/-- Step for [kallenberg2021], Theorem 28.17: the entries of a coded array are conditionally
independent, given `(α, ξ, η)`. The array `X` is not supposed measurable; for the array
`f (α, ξ_i, η_j, ζ_{ij})` itself, use `isSeparateCoding_codedEntry`. -/
theorem iCondIndepField_rowColumnField (hX : IsSeparateCoding X f α ξ η ζ P) :
    iCondIndepField (rowColumnField α ξ η) (fun t : ℕ × ℕ ↦ MeasurableSpace.comap (X t.1 t.2) inferInstance) P := by
  classical
  intro s A hA
  have h (t : ℕ × ℕ) : ∃ B : Set S, t ∈ s → MeasurableSet B ∧ X t.1 t.2 ⁻¹' B = A t := by
    by_cases ht : t ∈ s
    · obtain ⟨B, hB⟩ := hA t ht
      exact ⟨B, fun _ ↦ hB⟩
    · exact ⟨∅, fun h ↦ absurd h ht⟩
  choose B hB using h
  have h1 := condExp_biInter_preimage_ae_eq_prod_integral hX s fun t ht ↦ (hB t ht).1
  have h2 (t : ℕ × ℕ) (ht : t ∈ s) := condExp_biInter_preimage_ae_eq_prod_integral hX {t} (B := B) (by simpa using (hB t ht).1)
  rw [Set.iInter₂_congr fun t ht ↦ (hB t ht).2] at h1
  have h3 : ∀ᵐ ω ∂P, ∀ t ∈ s, (P⟦A t | rowColumnField α ξ η⟧) ω =
      ∫ z : I, (B t).indicator (fun _ ↦ (1 : ℝ)) (f (α ω, ξ t.1 ω, η t.2 ω, z)) := by
    refine (Finset.eventually_all s).2 fun t ht ↦ ?_
    have h4 := h2 t ht
    simp only [Finset.mem_singleton, Set.iInter_iInter_eq_left, Finset.prod_singleton, (hB t ht).2] at h4
    exact h4
  filter_upwards [h1, h3] with ω h5 h6
  rw [h5, Finset.prod_apply]
  exact Finset.prod_congr rfl fun t ht ↦ (h6 t ht).symm

/-- [kallenberg2021], Theorem 28.17 (i): for the array `X_{ij} = f (α, ξ_i, η_j, ζ_{ij})`, the shell
σ-field is almost surely contained in `σ(α, ξ, η)`. In all the parts of this theorem the space `S`
is any measurable space. -/
theorem shellField_le_completionWithin_rowColumnField (hX : IsSeparateCoding X f α ξ η ζ P) :
    shellField (finTwoArray X) ≤ P.completionWithin (rowColumnField α ξ η) (rowColumnField_le hX) := by
  have : IsProbabilityMeasure P := hX.isUniformFamily.iIndepFun.isProbabilityMeasure
  let X' : ℕ → ℕ → Ω → S := fun i j ω ↦ f (α ω, ξ i ω, η j ω, ζ i j ω)
  have hX' (k : Fin 2 → ℕ) : Measurable (finTwoArray X' k) := measurable_codedEntry hX (k 0) (k 1)
  have h1 : shellField (finTwoArray X') ≤ P.completionWithin (rowColumnField α ξ η) (rowColumnField_le hX) :=
    shellField_le_completionWithin_of_iCondIndepField _ hX'
      (iCondIndepField_comp_equiv (finTwoArrowEquiv ℕ) (iCondIndepField_rowColumnField (isSeparateCoding_codedEntry hX)))
  intro A hA
  obtain ⟨B, hB, hAB⟩ := shellField_le_completionWithin_shellField_of_ae_eq (X := finTwoArray X) hX' (fun k ↦ hX.ae_eq (k 0) (k 1)) A hA
  obtain ⟨C, hC, hBC⟩ := h1 B hB
  exact ⟨C, hC, hAB.trans hBC⟩

/-! ### The extension of a coded array to `ℤ₊²` -/

/-- The array on `Option ℕ × Option ℕ`, with values in `S ⊕ I`, made of `X` and of the variables
`α`, `ξ_i`, `η_j`. -/
private def borderedArray {Ω' : Type*} (X : ℕ → ℕ → Ω' → S) (α : Ω' → I) (ξ η : ℕ → Ω' → I) : Option ℕ → Option ℕ → Ω' → S ⊕ I
  | some i, some j => fun ω ↦ .inl (X i j ω)
  | some i, none => fun ω ↦ .inr (ξ i ω)
  | none, some j => fun ω ↦ .inr (η j ω)
  | none, none => fun ω ↦ .inr (α ω)

private theorem measurable_borderedArray {Ω' : Type*} [MeasurableSpace Ω'] {X : ℕ → ℕ → Ω' → S} {α : Ω' → I} {ξ η : ℕ → Ω' → I}
    (hX : ∀ i j, Measurable (X i j)) (hα : Measurable α) (hξ : ∀ i, Measurable (ξ i)) (hη : ∀ j, Measurable (η j)) (a b : Option ℕ) :
    Measurable (borderedArray X α ξ η a b) := by
  rcases a with - | i <;> rcases b with - | j
  · exact measurable_inr.comp hα
  · exact measurable_inr.comp (hη j)
  · exact measurable_inr.comp (hξ i)
  · exact measurable_inl.comp (hX i j)

/-- The bordered array of a coded array is separately exchangeable: permuting the rows and the
columns permutes the coding variables. -/
private theorem isSeparatelyExchangeableOnOption_borderedArray (hX : IsSeparateCoding X f α ξ η ζ P) :
    IsSeparatelyExchangeableOnOption (fun k : Fin 2 → Option ℕ ↦ borderedArray X α ξ η (k 0) (k 1)) P := by
  let J : Type := Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ)
  let U : J → Ω → I := fun o ↦ o.elim α (Sum.elim ξ (Sum.elim η fun t : ℕ × ℕ ↦ ζ t.1 t.2))
  let Φ : (J → I) → (Fin 2 → Option ℕ) → S ⊕ I := fun u k ↦
    borderedArray (fun i j u ↦ f (u none, u (some (.inl i)), u (some (.inr (.inl j))), u (some (.inr (.inr (i, j)))))) (fun u : J → I ↦ u none)
      (fun i u ↦ u (some (.inl i))) (fun j u ↦ u (some (.inr (.inl j)))) (k 0) (k 1) u
  have hΦ : Measurable Φ := by
    refine .of_eval fun k ↦ measurable_borderedArray (fun i j ↦ hX.measurable.comp ?_) ?_ (fun i ↦ ?_) (fun j ↦ ?_) (k 0) (k 1)
    all_goals fun_prop
  let σ' : (Fin 2 → Equiv.Perm ℕ) → J → J := fun p ↦ Option.map (Sum.map (p 0) (Sum.map (p 1) (Prod.map (p 0) (p 1))))
  have hσ' (p : Fin 2 → Equiv.Perm ℕ) : Function.Injective (σ' p) :=
    Option.map_injective ((p 0).injective.sumMap ((p 1).injective.sumMap ((p 0).injective.prodMap (p 1).injective)))
  have h1 : ∀ᵐ ω ∂P, ∀ t : ℕ × ℕ, X t.1 t.2 ω = f (α ω, ξ t.1 ω, η t.2 ω, ζ t.1 t.2 ω) := ae_all_iff.2 fun t ↦ hX.ae_eq _ _
  have h2 (p : Fin 2 → Equiv.Perm ℕ) :
      (fun ω (k : Fin 2 → Option ℕ) ↦ borderedArray X α ξ η ((k 0).map (p 0)) ((k 1).map (p 1)) ω) =ᵐ[P]
        fun ω ↦ Φ fun o ↦ (U ∘ σ' p) o ω := by
    filter_upwards [h1] with ω hω
    funext k
    simp only [Φ]
    rcases k 0 with - | i <;> rcases k 1 with - | j
    · rfl
    · rfl
    · rfl
    · exact congrArg Sum.inl (hω (p 0 i, p 1 j))
  have h3 (p : Fin 2 → Equiv.Perm ℕ) : IsUniformFamily (U ∘ σ' p) P := isUniformFamily_comp_of_injective hX.isUniformFamily (hσ' p)
  have h4 (p : Fin 2 → Equiv.Perm ℕ) : AEMeasurable (fun ω ↦ Φ fun o ↦ (U ∘ σ' p) o ω) P :=
    (hΦ.comp (.of_eval (h3 p).measurable)).aemeasurable
  rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
  have h5 := (identDistrib_of_isUniformFamily (h3 p) (h3 q)).comp hΦ
  exact ((IdentDistrib.of_ae_eq ((h4 p).congr (h2 p).symm) (h2 p)).trans h5).trans (IdentDistrib.of_ae_eq (h4 q) (h2 q).symm)

/-- [kallenberg2021], Theorem 28.17 (ii): `X` is conditionally independent of `(α, ξ, η)`, given the
shell σ-field. -/
theorem condIndepField_shellField_rowColumnField (hXm : ∀ i j, Measurable (X i j)) (hX : IsSeparateCoding X f α ξ η ζ P) :
    CondIndepField (shellField (finTwoArray X)) (⨆ t : ℕ × ℕ, MeasurableSpace.comap (X t.1 t.2) inferInstance) (rowColumnField α ξ η) P := by
  have : IsProbabilityMeasure P := hX.isUniformFamily.iIndepFun.isProbabilityMeasure
  let Y : (Fin 2 → Option ℕ) → Ω → S ⊕ I := fun k ↦ borderedArray X α ξ η (k 0) (k 1)
  have hY (k) : Measurable (Y k) := measurable_borderedArray hXm (hX.isUniformFamily.measurable none)
    (fun i ↦ hX.isUniformFamily.measurable (some (.inl i))) (fun j ↦ hX.isUniformFamily.measurable (some (.inr (.inl j)))) (k 0) (k 1)
  have h := condIndepField_shellField_of_isSeparatelyExchangeableOnOption hY (isSeparatelyExchangeableOnOption_borderedArray hX)
  have hl (g : Ω → S) : MeasurableSpace.comap (fun ω ↦ (Sum.inl (g ω) : S ⊕ I)) inferInstance = MeasurableSpace.comap g inferInstance := by
    rw [show (fun ω ↦ (Sum.inl (g ω) : S ⊕ I)) = Sum.inl ∘ g from rfl, ← MeasurableSpace.comap_comp, measurableEmbedding_inl.comap_eq]
  have hr (g : Ω → I) : MeasurableSpace.comap (fun ω ↦ (Sum.inr (g ω) : S ⊕ I)) inferInstance = MeasurableSpace.comap g inferInstance := by
    rw [show (fun ω ↦ (Sum.inr (g ω) : S ⊕ I)) = Sum.inr ∘ g from rfl, ← MeasurableSpace.comap_comp, measurableEmbedding_inr.comap_eq]
  have h1 (k : Fin 2 → ℕ) : MeasurableSpace.comap (Y fun i ↦ some (k i)) inferInstance =
      MeasurableSpace.comap (finTwoArray X k) inferInstance := hl _
  have h2 : shellField (fun k : Fin 2 → ℕ ↦ Y fun i ↦ some (k i)) = shellField (finTwoArray X) := by
    simp only [shellField, h1]
  have hb (k : Fin 2 → Option ℕ) (hk : ∃ i, k i = none) : MeasurableSpace.comap (Y k) inferInstance ≤
      ⨆ (k : Fin 2 → Option ℕ) (_ : ∃ i, k i = none), MeasurableSpace.comap (Y k) inferInstance :=
    le_iSup₂ (f := fun (k : Fin 2 → Option ℕ) (_ : ∃ i, k i = none) ↦ MeasurableSpace.comap (Y k) inferInstance) k hk
  rw [h2] at h
  refine Kallenberg.Internal.Conditioning.condIndepField_mono (iSup_le fun t ↦ ?_) (sup_le (sup_le ?_ (iSup_le fun i ↦ ?_)) (iSup_le fun j ↦ ?_)) h
  · exact (h1 ![t.1, t.2]).ge.trans (le_iSup (fun k : Fin 2 → ℕ ↦ MeasurableSpace.comap (Y fun i ↦ some (k i)) inferInstance) ![t.1, t.2])
  · exact (hr α).ge.trans (hb ![none, none] ⟨0, rfl⟩)
  · exact (hr (ξ i)).ge.trans (hb ![some i, none] ⟨1, rfl⟩)
  · exact (hr (η j)).ge.trans (hb ![none, some j] ⟨0, rfl⟩)

/-- Consequence of [kallenberg2021], Theorem 28.17 (i) and (ii): for an integrable function `g`
measurable for `σ(X)`, the conditional expectations given the shell σ-field and given `(α, ξ, η)`
are almost surely equal. -/
theorem condExp_shellField_ae_eq_condExp_rowColumnField_of_integrable (hXm : ∀ i j, Measurable (X i j)) (hX : IsSeparateCoding X f α ξ η ζ P)
    {g : Ω → ℝ} (hgm : StronglyMeasurable[⨆ t : ℕ × ℕ, MeasurableSpace.comap (X t.1 t.2) inferInstance] g) (hg : Integrable g P) :
    P[g | shellField (finTwoArray X)] =ᵐ[P] P[g | rowColumnField α ξ η] := by
  have : IsProbabilityMeasure P := hX.isUniformFamily.iIndepFun.isProbabilityMeasure
  have h𝓢 : shellField (finTwoArray X) ≤ m := shellField_le fun k ↦ hXm (k 0) (k 1)
  have h𝓡 : rowColumnField α ξ η ≤ m := rowColumnField_le hX
  have h1 := condExp_sup_ae_eq_of_condIndepField h𝓢 h𝓡 (iSup_le fun t : ℕ × ℕ ↦ (hXm t.1 t.2).comap_le)
    (Kallenberg.Internal.Conditioning.condIndepField_comm.1 (condIndepField_shellField_rowColumnField hXm hX)) hgm hg
  exact h1.symm.trans (condExp_ae_eq_of_le_completionWithin h𝓡 (sup_le h𝓡 h𝓢) le_sup_left
    (sup_le (Measure.le_completionWithin _ h𝓡 P) (shellField_le_completionWithin_rowColumnField hX)) hg)

/-- Consequence of [kallenberg2021], Theorem 28.17 (i) and (ii): for an event `A` of `σ(X)`, the
conditional probabilities given the shell σ-field and given `(α, ξ, η)` are almost surely equal. -/
theorem condExp_shellField_ae_eq_condExp_rowColumnField (hXm : ∀ i j, Measurable (X i j)) (hX : IsSeparateCoding X f α ξ η ζ P) {A : Set Ω}
    (hA : MeasurableSet[⨆ t : ℕ × ℕ, MeasurableSpace.comap (X t.1 t.2) inferInstance] A) :
    P⟦A | shellField (finTwoArray X)⟧ =ᵐ[P] P⟦A | rowColumnField α ξ η⟧ := by
  have : IsProbabilityMeasure P := hX.isUniformFamily.iIndepFun.isProbabilityMeasure
  have hle : ⨆ t : ℕ × ℕ, MeasurableSpace.comap (X t.1 t.2) inferInstance ≤ m := iSup_le fun t ↦ (hXm t.1 t.2).comap_le
  exact condExp_shellField_ae_eq_condExp_rowColumnField_of_integrable hXm hX (stronglyMeasurable_const.indicator hA)
    (Kallenberg.Internal.Conditioning.integrable_indicator_one (hle A hA))

/-- [kallenberg2021], Theorem 28.17 (iii): the entries `X_{ij}` are conditionally independent, given
the shell σ-field. -/
theorem iCondIndepField_shellField (hXm : ∀ i j, Measurable (X i j)) (hX : IsSeparateCoding X f α ξ η ζ P) :
    iCondIndepField (shellField (finTwoArray X)) (fun t : ℕ × ℕ ↦ MeasurableSpace.comap (X t.1 t.2) inferInstance) P := by
  intro s A hA
  have hA' (t : ℕ × ℕ) (ht : t ∈ s) : MeasurableSet[⨆ t : ℕ × ℕ, MeasurableSpace.comap (X t.1 t.2) inferInstance] (A t) :=
    le_iSup (fun t : ℕ × ℕ ↦ MeasurableSpace.comap (X t.1 t.2) inferInstance) t (A t) (hA t ht)
  have h1 := condExp_shellField_ae_eq_condExp_rowColumnField hXm hX (Finset.measurableSet_biInter s hA')
  have h2 : ∀ᵐ ω ∂P, ∀ t ∈ s, (P⟦A t | shellField (finTwoArray X)⟧) ω = (P⟦A t | rowColumnField α ξ η⟧) ω :=
    (Finset.eventually_all s).2 fun t ht ↦ condExp_shellField_ae_eq_condExp_rowColumnField hXm hX (hA' t ht)
  filter_upwards [h1, h2, iCondIndepField_rowColumnField hX s A hA] with ω h3 h4 h5
  rw [h3, h5, Finset.prod_apply, Finset.prod_apply]
  exact Finset.prod_congr rfl fun t ht ↦ (h4 t ht).symm

end Conditioning

end Kallenberg.Internal.Exchangeability
