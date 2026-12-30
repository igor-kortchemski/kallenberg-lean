/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.CodedArrayShellIndependence
public import Kallenberg.Internal.Exchangeability.ConditionalIndependenceCalculus
public import Kallenberg.Internal.Exchangeability.NegativeQuadrantConditionalLaws

/-! # Auxiliary results: Arrays with i.i.d. entries and dissociated arrays

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.DissociatedArrays`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-- The unit interval `[0, 1]`. -/
local notation "I" => unitInterval

namespace Kallenberg.Internal.Exchangeability

section General

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}

/-- Adding the conditioning σ-field to both sides preserves conditional independence. -/
private theorem condIndepField_sup_conditioning [IsProbabilityMeasure P]
    {𝓖 𝓕 𝓗 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m) (h𝓕 : 𝓕 ≤ m) (h𝓗 : 𝓗 ≤ m)
    (h : CondIndepField 𝓖 𝓕 𝓗 P) :
    CondIndepField 𝓖 (𝓖 ⊔ 𝓕) (𝓖 ⊔ 𝓗) P := by
  have h1 : CondIndepField 𝓖 𝓕 (𝓖 ⊔ 𝓗) P :=
    (Kallenberg.Internal.Conditioning.condIndepField_iff_sup_right h𝓕 h𝓖 h𝓗).1 h
  have h2 : CondIndepField 𝓖 (𝓖 ⊔ 𝓗) 𝓕 P :=
    Kallenberg.Internal.Conditioning.condIndepField_comm.1 h1
  have h3 : CondIndepField 𝓖 (𝓖 ⊔ 𝓗) (𝓖 ⊔ 𝓕) P :=
    (Kallenberg.Internal.Conditioning.condIndepField_iff_sup_right (sup_le h𝓖 h𝓗) h𝓖 h𝓕).1 h2
  exact Kallenberg.Internal.Conditioning.condIndepField_comm.1 h3

/-- If `𝓧` is independent of `𝓖`, the conditional probability given `𝓖` of an event of `𝓧` is its
measure. -/
private theorem condExp_indep_eq_measureReal [IsProbabilityMeasure P] {𝓧 𝓖 : MeasurableSpace Ω}
    (h𝓧 : 𝓧 ≤ m) (h𝓖 : 𝓖 ≤ m) (hind : Indep 𝓧 𝓖 P) {A : Set Ω} (hA : MeasurableSet[𝓧] A) :
    P⟦A | 𝓖⟧ =ᵐ[P] fun _ => P.real A := by
  refine (condExp_indep_eq h𝓧 h𝓖 (stronglyMeasurable_const.indicator hA) hind).trans ?_
  refine EventuallyEq.of_eq (funext fun _ => integral_indicator_one (h𝓧 A hA))

/-- If `𝓧` is independent of `𝓖`, and `𝓐, 𝓑 ≤ 𝓧` are conditionally independent given `𝓖`, then `𝓐`
and `𝓑` are independent. -/
private theorem indep_of_condIndepField_of_indep [IsProbabilityMeasure P]
    {𝓐 𝓑 𝓖 𝓧 : MeasurableSpace Ω} (h𝓧 : 𝓧 ≤ m) (h𝓖 : 𝓖 ≤ m)
    (h𝓐𝓧 : 𝓐 ≤ 𝓧) (h𝓑𝓧 : 𝓑 ≤ 𝓧) (hind : Indep 𝓧 𝓖 P) (hci : CondIndepField 𝓖 𝓐 𝓑 P) :
    Indep 𝓐 𝓑 P := by
  rw [Indep_iff]
  intro A B hA hB
  have hA𝓧 : MeasurableSet[𝓧] A := h𝓐𝓧 A hA
  have hB𝓧 : MeasurableSet[𝓧] B := h𝓑𝓧 B hB
  have hAB𝓧 : MeasurableSet[𝓧] (A ∩ B) := hA𝓧.inter hB𝓧
  have hAcond : P⟦A | 𝓖⟧ =ᵐ[P] fun _ => P.real A :=
    condExp_indep_eq_measureReal h𝓧 h𝓖 hind hA𝓧
  have hBcond : P⟦B | 𝓖⟧ =ᵐ[P] fun _ => P.real B :=
    condExp_indep_eq_measureReal h𝓧 h𝓖 hind hB𝓧
  have hABcond : P⟦A ∩ B | 𝓖⟧ =ᵐ[P] fun _ => P.real (A ∩ B) :=
    condExp_indep_eq_measureReal h𝓧 h𝓖 hind hAB𝓧
  have hconst : (fun _ : Ω => P.real (A ∩ B)) =ᵐ[P] fun _ => P.real A * P.real B := by
    filter_upwards [hABcond, hci A B hA hB, hAcond, hBcond] with ω h1 h2 h3 h4
    calc
      P.real (A ∩ B) = (P⟦A ∩ B | 𝓖⟧) ω := h1.symm
      _ = (P⟦A | 𝓖⟧ * P⟦B | 𝓖⟧) ω := h2
      _ = (P⟦A | 𝓖⟧) ω * (P⟦B | 𝓖⟧) ω := by rw [Pi.mul_apply]
      _ = P.real A * P.real B := by rw [h3, h4]
  have hreal : P.real (A ∩ B) = P.real A * P.real B := by
    simpa using integral_congr_ae hconst
  have hfin1 : P (A ∩ B) ≠ ⊤ := measure_ne_top P _
  have hfin2 : P A * P B ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top P A) (measure_ne_top P B)
  refine (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp ?_
  rw [ENNReal.toReal_mul]
  simpa only [measureReal_def] using hreal

/-- If a family of σ-fields is conditionally independent given `𝓖`, and its supremum is independent
of `𝓖`, then the family is independent. -/
private theorem iIndep_of_iCondIndepField_of_indep [IsProbabilityMeasure P] {ι : Type*}
    {𝓖 : MeasurableSpace Ω} {𝓗 : ι → MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m) (h𝓗 : ∀ i, 𝓗 i ≤ m)
    (hind : Indep (⨆ i, 𝓗 i) 𝓖 P) (hci : iCondIndepField 𝓖 𝓗 P) : iIndep 𝓗 P := by
  rw [iIndep_iff]
  intro s A hA
  let B : Set Ω := ⋂ i ∈ s, A i
  have h𝓗all : (⨆ i, 𝓗 i) ≤ m := iSup_le h𝓗
  have hB𝓗 : MeasurableSet[⨆ i, 𝓗 i] B := by
    refine Finset.measurableSet_biInter s fun i hi => ?_
    exact le_iSup (fun i => 𝓗 i) i (A i) (hA i hi)
  have hA𝓗 (i : ι) (hi : i ∈ s) : MeasurableSet[⨆ i, 𝓗 i] (A i) :=
    le_iSup (fun i => 𝓗 i) i (A i) (hA i hi)
  have hBcond : P⟦B | 𝓖⟧ =ᵐ[P] fun _ => P.real B :=
    condExp_indep_eq_measureReal h𝓗all h𝓖 hind hB𝓗
  have hAcond (i : ι) (hi : i ∈ s) : P⟦A i | 𝓖⟧ =ᵐ[P] fun _ => P.real (A i) :=
    condExp_indep_eq_measureReal h𝓗all h𝓖 hind (hA𝓗 i hi)
  have hreal : P.real B = ∏ i ∈ s, P.real (A i) := by
    have hci' : P⟦B | 𝓖⟧ =ᵐ[P] ∏ i ∈ s, P⟦A i | 𝓖⟧ := by
      simpa only [B] using hci s A hA
    have hprod : (∏ i ∈ s, P⟦A i | 𝓖⟧) =ᵐ[P] fun _ => ∏ i ∈ s, P.real (A i) := by
      have h := (Finset.eventually_all s).2 fun i hi => hAcond i hi
      filter_upwards [h] with ω hω
      rw [Finset.prod_apply]
      exact Finset.prod_congr rfl fun i hi => hω i hi
    have hconst : (fun _ : Ω => P.real B) =ᵐ[P] fun _ => ∏ i ∈ s, P.real (A i) := by
      filter_upwards [hBcond, hci', hprod] with ω h1 h2 h3
      calc
        P.real B = (P⟦B | 𝓖⟧) ω := h1.symm
        _ = (∏ i ∈ s, P⟦A i | 𝓖⟧) ω := h2
        _ = ∏ i ∈ s, P.real (A i) := h3
    simpa using integral_congr_ae hconst
  have hfin1 : P B ≠ ⊤ := measure_ne_top P _
  have hfin2 : (∏ i ∈ s, P (A i)) ≠ ⊤ := ENNReal.prod_ne_top fun _ _ => measure_ne_top P _
  refine (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp ?_
  rw [ENNReal.toReal_prod]
  simpa only [measureReal_def] using hreal

end General

section Conditioning

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type*} [MeasurableSpace S] {X : ℕ → ℕ → Ω → S} {f : I × I × I × I → S} {α : Ω → I}
  {ξ η : ℕ → Ω → I} {ζ : ℕ → ℕ → Ω → I}

/-- For a separately coded array, the entries have the same law. -/
private theorem identDistrib_of_isSeparateCoding (hXm : ∀ i j, Measurable (X i j))
    (hX : IsSeparateCoding X f α ξ η ζ P) (s t : ℕ × ℕ) :
    IdentDistrib (X s.1 s.2) (X t.1 t.2) P P := by
  let U : Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ) → Ω → I :=
    fun o => o.elim α (Sum.elim ξ (Sum.elim η fun r : ℕ × ℕ => ζ r.1 r.2))
  let τ : ℕ × ℕ → Fin 4 → Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ) :=
    fun r k => ![none, some (.inl r.1), some (.inr (.inl r.2)), some (.inr (.inr r))] k
  have hτ (r : ℕ × ℕ) : Function.Injective (τ r) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [τ] at hab ⊢
  have hUnif (r : ℕ × ℕ) : IsUniformFamily (fun k : Fin 4 => U (τ r k)) P :=
    isUniformFamily_comp_of_injective hX.isUniformFamily (hτ r)
  have hIdFamily : IdentDistrib (fun ω (k : Fin 4) => U (τ s k) ω) (fun ω (k : Fin 4) => U (τ t k) ω) P P :=
    identDistrib_of_isUniformFamily (hUnif s) (hUnif t)
  have hu : Measurable fun v : Fin 4 → I => f (v 0, v 1, v 2, v 3) :=
    hX.measurable.comp (by fun_prop)
  have hcode : IdentDistrib
      (fun ω => f (U (τ s 0) ω, U (τ s 1) ω, U (τ s 2) ω, U (τ s 3) ω))
      (fun ω => f (U (τ t 0) ω, U (τ t 1) ω, U (τ t 2) ω, U (τ t 3) ω)) P P := by
    have h := hIdFamily.comp hu
    simpa [Function.comp_def] using h
  have hcode' : IdentDistrib
      (fun ω => f (α ω, ξ s.1 ω, η s.2 ω, ζ s.1 s.2 ω))
      (fun ω => f (α ω, ξ t.1 ω, η t.2 ω, ζ t.1 t.2 ω)) P P := by
    simpa [U, τ] using hcode
  have hsc : IdentDistrib (X s.1 s.2) (fun ω => f (α ω, ξ s.1 ω, η s.2 ω, ζ s.1 s.2 ω)) P P :=
    IdentDistrib.of_ae_eq (hXm s.1 s.2).aemeasurable (hX.ae_eq s.1 s.2)
  have htc : IdentDistrib (X t.1 t.2) (fun ω => f (α ω, ξ t.1 ω, η t.2 ω, ζ t.1 t.2 ω)) P P :=
    IdentDistrib.of_ae_eq (hXm t.1 t.2).aemeasurable (hX.ae_eq t.1 t.2)
  exact hsc.trans (hcode'.trans htc.symm)

/-- The coded blocks of a separately coded array starting at `(a, b)` and `(a', b')` have the same
law. -/
private theorem identDistrib_codedBlock_of_isSeparateCoding (hX : IsSeparateCoding X f α ξ η ζ P)
    (N a b a' b' : ℕ) :
    IdentDistrib
      (fun ω (t : Fin N × Fin N) ↦ f (α ω, ξ (a + t.1) ω, η (b + t.2) ω, ζ (a + t.1) (b + t.2) ω))
      (fun ω (t : Fin N × Fin N) ↦ f (α ω, ξ (a' + t.1) ω, η (b' + t.2) ω, ζ (a' + t.1) (b' + t.2) ω)) P P := by
  let J := Option (Fin N ⊕ Fin N ⊕ Fin N × Fin N)
  let U : Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ) → Ω → I :=
    fun o => o.elim α (Sum.elim ξ (Sum.elim η fun r : ℕ × ℕ => ζ r.1 r.2))
  let emb (c : ℕ) : Fin N → ℕ := fun i => c + i
  have hemb (c : ℕ) : Function.Injective (emb c) := fun i j h => Fin.ext (Nat.add_left_cancel h)
  let τ (c d : ℕ) : J → Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ) :=
    fun o => o.map (Sum.map (emb c) (Sum.map (emb d) (Prod.map (emb c) (emb d))))
  have hτ (c d : ℕ) : Function.Injective (τ c d) := by
    intro x y hxy
    exact Option.map_injective ((hemb c).sumMap
      ((hemb d).sumMap ((hemb c).prodMap (hemb d)))) hxy
  have hUnif (c d : ℕ) : IsUniformFamily (fun j : J => U (τ c d j)) P :=
    isUniformFamily_comp_of_injective hX.isUniformFamily (hτ c d)
  have hIdFamily : IdentDistrib (fun ω (j : J) => U (τ a b j) ω) (fun ω (j : J) => U (τ a' b' j) ω) P P :=
    identDistrib_of_isUniformFamily (hUnif a b) (hUnif a' b')
  let Φ : (J → I) → (Fin N × Fin N → S) := fun v t =>
    f (v none, v (some (.inl t.1)), v (some (.inr (.inl t.2))), v (some (.inr (.inr t))))
  have hΦ : Measurable Φ := by
    refine Measurable.of_eval fun t : Fin N × Fin N => hX.measurable.comp ?_
    fun_prop
  have hcode := hIdFamily.comp hΦ
  simpa [Function.comp_def, Φ, U, τ, emb, J] using hcode

/-- The blocks of a separately coded array starting at `(a, b)` and `(a', b')` have the same law. -/
private theorem identDistrib_block_of_isSeparateCoding (hXm : ∀ i j, Measurable (X i j))
    (hX : IsSeparateCoding X f α ξ η ζ P) (N a b a' b' : ℕ) :
    IdentDistrib
      (fun ω (t : Fin N × Fin N) ↦ X (a + t.1) (b + t.2) ω)
      (fun ω (t : Fin N × Fin N) ↦ X (a' + t.1) (b' + t.2) ω) P P := by
  have hc := identDistrib_codedBlock_of_isSeparateCoding hX N a b a' b'
  have hleft_ae : (fun ω (t : Fin N × Fin N) ↦ X (a + t.1) (b + t.2) ω) =ᵐ[P]
      (fun ω (t : Fin N × Fin N) ↦ f (α ω, ξ (a + t.1) ω, η (b + t.2) ω, ζ (a + t.1) (b + t.2) ω)) := by
    filter_upwards [ae_all_iff.2 fun t : Fin N × Fin N => hX.ae_eq (a + t.1) (b + t.2)] with ω hω
    funext t
    exact hω t
  have hright_ae : (fun ω (t : Fin N × Fin N) ↦ X (a' + t.1) (b' + t.2) ω) =ᵐ[P]
      (fun ω (t : Fin N × Fin N) ↦ f (α ω, ξ (a' + t.1) ω, η (b' + t.2) ω, ζ (a' + t.1) (b' + t.2) ω)) := by
    filter_upwards [ae_all_iff.2 fun t : Fin N × Fin N => hX.ae_eq (a' + t.1) (b' + t.2)] with ω hω
    funext t
    exact hω t
  have hleft_m : AEMeasurable (fun ω (t : Fin N × Fin N) ↦ X (a + t.1) (b + t.2) ω) P :=
    (Measurable.of_eval fun t : Fin N × Fin N => hXm (a + t.1) (b + t.2)).aemeasurable
  have hright_m : AEMeasurable (fun ω (t : Fin N × Fin N) ↦ X (a' + t.1) (b' + t.2) ω) P :=
    (Measurable.of_eval fun t : Fin N × Fin N => hXm (a' + t.1) (b' + t.2)).aemeasurable
  exact (IdentDistrib.of_ae_eq hleft_m hleft_ae).trans
    (hc.trans (IdentDistrib.of_ae_eq hright_m hright_ae).symm)

/-- If the conditional probability of an event given `𝓖` is almost surely constant, the event is
independent of `𝓖`. -/
private theorem measure_inter_eq_mul_of_condExp_ae_eq_const [IsProbabilityMeasure P]
    {E : Set Ω} (hE : MeasurableSet[m] E) {𝓖 : MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ m)
    {c : ℝ} (hc : P⟦E | 𝓖⟧ =ᵐ[P] fun _ => c) {B : Set Ω} (hB : MeasurableSet[𝓖] B) :
    P (E ∩ B) = P E * P B := by
  have hBm : MeasurableSet[m] B := h𝓖 B hB
  have hUnivint : ∫ ω in (Set.univ : Set Ω), (P⟦E | 𝓖⟧) ω ∂P = c := by
    rw [setIntegral_congr_ae (MeasurableSet.univ : MeasurableSet[m] Set.univ) (hc.mono fun ω hω _ => hω)]
    simp
  have hUnivind : ∫ ω in (Set.univ : Set Ω), E.indicator (fun _ => (1 : ℝ)) ω ∂P = P.real E := by
    rw [setIntegral_univ]
    exact integral_indicator_one hE
  have hint : Integrable (E.indicator (fun _ => (1 : ℝ))) P :=
    Kallenberg.Internal.Conditioning.integrable_indicator_one (P := P) hE
  have hc_eq : c = P.real E := by
    have h := setIntegral_condExp h𝓖 hint
      (show MeasurableSet[𝓖] (Set.univ) from MeasurableSet.univ)
    rw [hUnivint, hUnivind] at h
    exact h
  have hInt : ∫ ω in B, (P⟦E | 𝓖⟧) ω ∂P = ∫ ω in B, E.indicator (fun _ => (1 : ℝ)) ω ∂P :=
    setIntegral_condExp h𝓖 hint hB
  have hConst : ∫ ω in B, (P⟦E | 𝓖⟧) ω ∂P = c * P.real B := by
    rw [setIntegral_congr_ae hBm (hc.mono fun ω hω _ => hω), setIntegral_const, smul_eq_mul, mul_comm]
  have hIndicator : ∫ ω in B, E.indicator (fun _ => (1 : ℝ)) ω ∂P = P.real (E ∩ B) := by
    rw [setIntegral_indicator hE, Set.inter_comm, setIntegral_const, smul_eq_mul, mul_one]
  have hreal : P.real (E ∩ B) = P.real E * P.real B := by
    rw [← hIndicator, ← hInt, hConst, hc_eq]
  have hfin1 : P (E ∩ B) ≠ ⊤ := measure_ne_top P _
  have hfin2 : P E * P B ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top P E) (measure_ne_top P B)
  refine (ENNReal.toReal_eq_toReal_iff' hfin1 hfin2).mp ?_
  rw [ENNReal.toReal_mul]
  simpa only [measureReal_def] using hreal

/-- [kallenberg2021], Theorem 28.17 (iv): the entries `X_{ij}` are i.i.d. iff `X` is independent of
`(α, ξ, η)`. -/
theorem iIndepFun_and_identDistrib_iff_indepFun (hXm : ∀ i j, Measurable (X i j)) (hX : IsSeparateCoding X f α ξ η ζ P) :
    (iIndepFun (fun t : ℕ × ℕ ↦ X t.1 t.2) P ∧ ∀ s t : ℕ × ℕ, IdentDistrib (X s.1 s.2) (X t.1 t.2) P P) ↔
      IndepFun (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) (fun ω ↦ (α ω, fun i ↦ ξ i ω, fun j ↦ η j ω)) P := by
  have : IsProbabilityMeasure P := hX.isUniformFamily.iIndepFun.isProbabilityMeasure
  have h𝓧 : (⨆ t : ℕ × ℕ, MeasurableSpace.comap (X t.1 t.2) inferInstance) ≤ m :=
    iSup_le fun t => (hXm t.1 t.2).comap_le
  have h𝓡 : rowColumnField α ξ η ≤ m := rowColumnField_le hX
  constructor
  · rintro ⟨hii, _⟩
    have hcond_bot : iCondIndepField ⊥ (fun t : ℕ × ℕ ↦ MeasurableSpace.comap (X t.1 t.2) inferInstance) P :=
      iCondIndepField_bot_of_iIndep (fun t => (hXm t.1 t.2).comap_le) hii.iIndep
    have hcond_bot_fin : iCondIndepField ⊥ (fun k : Fin 2 → ℕ ↦ MeasurableSpace.comap (finTwoArray X k) inferInstance) P := by
      have h := iCondIndepField_comp_equiv (𝓗 := fun t : ℕ × ℕ ↦ MeasurableSpace.comap (X t.1 t.2) inferInstance)
        (finTwoArrowEquiv ℕ) hcond_bot
      simpa [finTwoArray] using h
    have hShellTriv : shellField (finTwoArray X) ≤ P.completionWithin ⊥ bot_le :=
      shellField_le_completionWithin_of_iCondIndepField bot_le (fun k : Fin 2 → ℕ => hXm (k 0) (k 1)) hcond_bot_fin
    have h𝓢 : shellField (finTwoArray X) ≤ m := shellField_le fun k => hXm (k 0) (k 1)
    have hCondBot : CondIndepField ⊥ (⨆ t : ℕ × ℕ, MeasurableSpace.comap (X t.1 t.2) inferInstance) (rowColumnField α ξ η) P := by
      intro A B hA hB
      have hAm : MeasurableSet A := h𝓧 A hA
      have hBm : MeasurableSet B := h𝓡 B hB
      have hAeq := condExp_ae_eq_of_le_completionWithin bot_le h𝓢 bot_le hShellTriv
        (Kallenberg.Internal.Conditioning.integrable_indicator_one hAm)
      have hBeq := condExp_ae_eq_of_le_completionWithin bot_le h𝓢 bot_le hShellTriv
        (Kallenberg.Internal.Conditioning.integrable_indicator_one hBm)
      have hABeq := condExp_ae_eq_of_le_completionWithin bot_le h𝓢 bot_le hShellTriv
        (Kallenberg.Internal.Conditioning.integrable_indicator_one (hAm.inter hBm))
      exact hABeq.symm.trans ((condIndepField_shellField_rowColumnField hXm hX A B hA hB).trans (hAeq.mul hBeq))
    have hIndep : Indep (⨆ t : ℕ × ℕ, MeasurableSpace.comap (X t.1 t.2) inferInstance) (rowColumnField α ξ η) P := by
      have h := indep_sup_of_condIndepField h𝓧 bot_le h𝓡 hCondBot (indep_bot_right (m' := rowColumnField α ξ η))
      simpa [bot_sup_eq] using h.symm
    rw [IndepFun_iff_Indep, ← rowColumnField_eq_comap, MeasurableSpace.comap_process_pi]
    exact hIndep
  · intro hind
    rw [IndepFun_iff_Indep, MeasurableSpace.comap_process_pi, ← rowColumnField_eq_comap] at hind
    refine ⟨?_, fun s t => identDistrib_of_isSeparateCoding hXm hX s t⟩
    have hIndep : iIndep (fun t : ℕ × ℕ ↦ MeasurableSpace.comap (X t.1 t.2) inferInstance) P :=
      iIndep_of_iCondIndepField_of_indep h𝓡 (fun t => (hXm t.1 t.2).comap_le) hind
        (iCondIndepField_rowColumnField hX)
    exact (iIndepFun_iff_iIndep _ _ P).2 hIndep

/-- Conditional independence of the entries in a block and in the shifted block, for coded entries,
given `α`. -/
private theorem condIndepField_block_coded
    {f : I × I × I × I → S} {α : Ω → I} {ξ η : ℕ → Ω → I} {ζ : ℕ → ℕ → Ω → I}
    (hX : IsSeparateCoding (fun i j ω => f (α ω, ξ i ω, η j ω, ζ i j ω)) f α ξ η ζ P) (mB nB : ℕ) :
    CondIndepField (MeasurableSpace.comap α inferInstance)
      (⨆ (t : ℕ × ℕ) (_ : t.1 < mB ∧ t.2 < nB),
        MeasurableSpace.comap (fun ω => f (α ω, ξ t.1 ω, η t.2 ω, ζ t.1 t.2 ω)) inferInstance)
      (⨆ (t : ℕ × ℕ) (_ : mB ≤ t.1 ∧ nB ≤ t.2),
        MeasurableSpace.comap (fun ω => f (α ω, ξ t.1 ω, η t.2 ω, ζ t.1 t.2 ω)) inferInstance) P := by
  have : IsProbabilityMeasure P := hX.isUniformFamily.iIndepFun.isProbabilityMeasure
  let J := Option (ℕ ⊕ ℕ ⊕ ℕ × ℕ)
  let U : J → Ω → I := fun o => o.elim α (Sum.elim ξ (Sum.elim η fun r : ℕ × ℕ => ζ r.1 r.2))
  let αField : MeasurableSpace Ω := MeasurableSpace.comap α inferInstance
  let PA : J → Prop := fun o =>
    match o with
    | none => False
    | some (.inl i) => i < mB
    | some (.inr (.inl j)) => j < nB
    | some (.inr (.inr t)) => t.1 < mB ∧ t.2 < nB
  let PB : J → Prop := fun o =>
    match o with
    | none => False
    | some (.inl i) => mB ≤ i
    | some (.inr (.inl j)) => nB ≤ j
    | some (.inr (.inr t)) => mB ≤ t.1 ∧ nB ≤ t.2
  let 𝓕A : MeasurableSpace Ω := ⨆ (o : J) (_ : PA o), MeasurableSpace.comap (U o) inferInstance
  let 𝓕B : MeasurableSpace Ω := ⨆ (o : J) (_ : PB o), MeasurableSpace.comap (U o) inferInstance
  have hUm (o : J) : Measurable[m] (U o) := hX.isUniformFamily.measurable o
  have hαField_le : αField ≤ m := (hUm none).comap_le
  have h𝓕A_le : 𝓕A ≤ m := iSup₂_le fun o _ => (hUm o).comap_le
  have h𝓕B_le : 𝓕B ≤ m := iSup₂_le fun o _ => (hUm o).comap_le
  let IA : Set J := {o | PA o}
  let IB : Set J := {o | PB o}
  let Iα : Set J := {none}
  have hdisj : Disjoint IB (Iα ∪ IA) := by
    refine Set.disjoint_left.mpr ?_
    rintro o hoB (hoα | hoA)
    · simp only [Iα, Set.mem_singleton_iff] at hoα
      subst o
      simp [IB, PB] at hoB
    · rcases o with - | (i | j | t)
      · simp [IA, PA] at hoA
      · simp [IA, PA, IB, PB] at hoA hoB
        omega
      · simp [IA, PA, IB, PB] at hoA hoB
        omega
      · simp [IA, PA, IB, PB] at hoA hoB
        rcases hoA with ⟨h1, h2⟩
        rcases hoB with ⟨h3, h4⟩
        omega
  have hindep : Indep (⨆ o ∈ IB, MeasurableSpace.comap (U o) inferInstance) (αField ⊔ 𝓕A) P := by
    have hbase := indep_iSup_of_disjoint (m := fun o : J => MeasurableSpace.comap (U o) inferInstance)
      (fun o => (hUm o).comap_le) hX.isUniformFamily.iIndepFun.iIndep hdisj
    rw [iSup_union] at hbase
    have hIα : (⨆ o ∈ Iα, MeasurableSpace.comap (U o) inferInstance) = αField := by
      simp [Iα, αField, U]
    simpa [hIα, 𝓕A, IA] using hbase
  have hciAB : CondIndepField αField 𝓕A 𝓕B P :=
    condIndepField_of_indep_sup h𝓕A_le hαField_le h𝓕B_le hindep
  have hciEnlarged : CondIndepField αField (αField ⊔ 𝓕A) (αField ⊔ 𝓕B) P :=
    condIndepField_sup_conditioning hαField_le h𝓕A_le h𝓕B_le hciAB
  let 𝓐block : MeasurableSpace Ω := ⨆ (t : ℕ × ℕ) (_ : t.1 < mB ∧ t.2 < nB),
    MeasurableSpace.comap (fun ω => f (α ω, ξ t.1 ω, η t.2 ω, ζ t.1 t.2 ω)) inferInstance
  let 𝓑block : MeasurableSpace Ω := ⨆ (t : ℕ × ℕ) (_ : mB ≤ t.1 ∧ nB ≤ t.2),
    MeasurableSpace.comap (fun ω => f (α ω, ξ t.1 ω, η t.2 ω, ζ t.1 t.2 ω)) inferInstance
  have hAle : 𝓐block ≤ αField ⊔ 𝓕A := by
    refine iSup₂_le fun t ht => ?_
    have hαm : Measurable[αField ⊔ 𝓕A] α := (comap_measurable α).mono le_sup_left le_rfl
    have hξi : Measurable[αField ⊔ 𝓕A] (ξ t.1) := by
      have hle : MeasurableSpace.comap (ξ t.1) inferInstance ≤ αField ⊔ 𝓕A := by
        have h1 : MeasurableSpace.comap (ξ t.1) inferInstance ≤ 𝓕A := by
          have := le_iSup₂ (f := fun (o : J) (_ : PA o) => MeasurableSpace.comap (U o) inferInstance)
            (some (.inl t.1)) (by simp [PA, ht.1])
          simpa [U] using this
        exact h1.trans le_sup_right
      exact (comap_measurable (ξ t.1)).mono hle le_rfl
    have hηj : Measurable[αField ⊔ 𝓕A] (η t.2) := by
      have hle : MeasurableSpace.comap (η t.2) inferInstance ≤ αField ⊔ 𝓕A := by
        have h1 : MeasurableSpace.comap (η t.2) inferInstance ≤ 𝓕A := by
          have := le_iSup₂ (f := fun (o : J) (_ : PA o) => MeasurableSpace.comap (U o) inferInstance)
            (some (.inr (.inl t.2))) (by simp [PA, ht.2])
          simpa [U] using this
        exact h1.trans le_sup_right
      exact (comap_measurable (η t.2)).mono hle le_rfl
    have hζij : Measurable[αField ⊔ 𝓕A] (ζ t.1 t.2) := by
      have hle : MeasurableSpace.comap (ζ t.1 t.2) inferInstance ≤ αField ⊔ 𝓕A := by
        have h1 : MeasurableSpace.comap (ζ t.1 t.2) inferInstance ≤ 𝓕A := by
          have := le_iSup₂ (f := fun (o : J) (_ : PA o) => MeasurableSpace.comap (U o) inferInstance)
            (some (.inr (.inr t))) (by simp [PA, ht.1, ht.2])
          simpa [U] using this
        exact h1.trans le_sup_right
      exact (comap_measurable (ζ t.1 t.2)).mono hle le_rfl
    have htuple : Measurable[αField ⊔ 𝓕A] fun ω => (α ω, ξ t.1 ω, η t.2 ω, ζ t.1 t.2 ω) :=
      hαm.prodMk (hξi.prodMk (hηj.prodMk hζij))
    exact (hX.measurable.comp htuple).comap_le
  have hBle : 𝓑block ≤ αField ⊔ 𝓕B := by
    refine iSup₂_le fun t ht => ?_
    have hαm : Measurable[αField ⊔ 𝓕B] α := (comap_measurable α).mono le_sup_left le_rfl
    have hξi : Measurable[αField ⊔ 𝓕B] (ξ t.1) := by
      have hle : MeasurableSpace.comap (ξ t.1) inferInstance ≤ αField ⊔ 𝓕B := by
        have h1 : MeasurableSpace.comap (ξ t.1) inferInstance ≤ 𝓕B := by
          have := le_iSup₂ (f := fun (o : J) (_ : PB o) => MeasurableSpace.comap (U o) inferInstance)
            (some (.inl t.1)) (by simp [PB, ht.1])
          simpa [U] using this
        exact h1.trans le_sup_right
      exact (comap_measurable (ξ t.1)).mono hle le_rfl
    have hηj : Measurable[αField ⊔ 𝓕B] (η t.2) := by
      have hle : MeasurableSpace.comap (η t.2) inferInstance ≤ αField ⊔ 𝓕B := by
        have h1 : MeasurableSpace.comap (η t.2) inferInstance ≤ 𝓕B := by
          have := le_iSup₂ (f := fun (o : J) (_ : PB o) => MeasurableSpace.comap (U o) inferInstance)
            (some (.inr (.inl t.2))) (by simp [PB, ht.2])
          simpa [U] using this
        exact h1.trans le_sup_right
      exact (comap_measurable (η t.2)).mono hle le_rfl
    have hζij : Measurable[αField ⊔ 𝓕B] (ζ t.1 t.2) := by
      have hle : MeasurableSpace.comap (ζ t.1 t.2) inferInstance ≤ αField ⊔ 𝓕B := by
        have h1 : MeasurableSpace.comap (ζ t.1 t.2) inferInstance ≤ 𝓕B := by
          have := le_iSup₂ (f := fun (o : J) (_ : PB o) => MeasurableSpace.comap (U o) inferInstance)
            (some (.inr (.inr t))) (by simp [PB, ht.1, ht.2])
          simpa [U] using this
        exact h1.trans le_sup_right
      exact (comap_measurable (ζ t.1 t.2)).mono hle le_rfl
    have htuple : Measurable[αField ⊔ 𝓕B] fun ω => (α ω, ξ t.1 ω, η t.2 ω, ζ t.1 t.2 ω) :=
      hαm.prodMk (hξi.prodMk (hηj.prodMk hζij))
    exact (hX.measurable.comp htuple).comap_le
  simpa only [𝓐block, 𝓑block, αField] using
    Kallenberg.Internal.Conditioning.condIndepField_mono hAle hBle hciEnlarged

/-- For a dissociated separately coded array, each finite block event is independent of `α`. -/
private theorem indep_block_of_isDissociated {Y : ℕ → ℕ → Ω → S}
    (hYm : ∀ i j, Measurable[m] (Y i j))
    (hY : IsSeparateCoding Y f α ξ η ζ P) (hdis : IsDissociated Y P) (n : ℕ)
    {C : Set (Fin (n + 1) × Fin (n + 1) → S)} (hC : MeasurableSet C) :
    ∀ B : Set Ω, MeasurableSet[MeasurableSpace.comap α inferInstance] B →
      P ((fun ω (t : Fin (n + 1) × Fin (n + 1)) ↦ Y t.1 t.2 ω) ⁻¹' C ∩ B) =
        P ((fun ω (t : Fin (n + 1) × Fin (n + 1)) ↦ Y t.1 t.2 ω) ⁻¹' C) * P B := by
  intro B hB
  have : IsProbabilityMeasure P := hY.isUniformFamily.iIndepFun.isProbabilityMeasure
  have hα_le : MeasurableSpace.comap α inferInstance ≤ m :=
    (hY.isUniformFamily.measurable none).comap_le
  have : SigmaFinite (P.trim hα_le) := by
    have : IsFiniteMeasure (P.trim hα_le) := isFiniteMeasure_trim hα_le
    infer_instance
  let N := n + 1
  let block0 : Ω → (Fin N × Fin N → S) := fun ω t => Y t.1 t.2 ω
  let block1 : Ω → (Fin N × Fin N → S) := fun ω t => Y (N + t.1) (N + t.2) ω
  have hblock0 : Measurable[m] block0 := .of_eval fun t => hYm _ _
  have hblock1 : Measurable[m] block1 := .of_eval fun t => hYm _ _
  let E0 : Set Ω := block0 ⁻¹' C
  let E1 : Set Ω := block1 ⁻¹' C
  have hE0 : MeasurableSet E0 := hblock0 hC
  have hE1 : MeasurableSet E1 := hblock1 hC
  have hIdBlocks : IdentDistrib block0 block1 P P := by
    have h := identDistrib_block_of_isSeparateCoding hYm hY N 0 0 N N
    simpa [block0, block1, Nat.zero_add] using h
  have hE0E1 : P E1 = P E0 := by
    simpa [E0, E1] using (hIdBlocks.measure_mem_eq hC).symm
  let 𝓐 : MeasurableSpace Ω := ⨆ (t : ℕ × ℕ) (_ : t.1 < N ∧ t.2 < N),
    MeasurableSpace.comap (Y t.1 t.2) inferInstance
  let 𝓑 : MeasurableSpace Ω := ⨆ (t : ℕ × ℕ) (_ : N ≤ t.1 ∧ N ≤ t.2),
    MeasurableSpace.comap (Y t.1 t.2) inferInstance
  have hblock0_eq : MeasurableSpace.comap block0 inferInstance = 𝓐 := by
    change MeasurableSpace.comap (fun ω (t : Fin N × Fin N) => block0 ω t) inferInstance = 𝓐
    rw [MeasurableSpace.comap_process_pi (fun (t : Fin N × Fin N) (ω : Ω) => block0 ω t)]
    apply le_antisymm
    · refine iSup_le fun s => ?_
      have h := le_iSup₂ (f := fun (t : ℕ × ℕ) (_ : t.1 < N ∧ t.2 < N) =>
        MeasurableSpace.comap (Y t.1 t.2) inferInstance) ((s.1 : ℕ), (s.2 : ℕ)) ⟨s.1.isLt, s.2.isLt⟩
      simpa [block0] using h
    · refine iSup₂_le fun t ht => ?_
      have h := le_iSup (fun s : Fin N × Fin N => MeasurableSpace.comap (fun ω => block0 ω s) inferInstance)
        ((⟨t.1, ht.1⟩, ⟨t.2, ht.2⟩) : Fin N × Fin N)
      simpa [block0] using h
  have hblock1_le : MeasurableSpace.comap block1 inferInstance ≤ 𝓑 := by
    change MeasurableSpace.comap (fun ω (t : Fin N × Fin N) => block1 ω t) inferInstance ≤ 𝓑
    rw [MeasurableSpace.comap_process_pi (fun (t : Fin N × Fin N) (ω : Ω) => block1 ω t)]
    refine iSup_le fun s => ?_
    have h := le_iSup₂ (f := fun (t : ℕ × ℕ) (_ : N ≤ t.1 ∧ N ≤ t.2) =>
      MeasurableSpace.comap (Y t.1 t.2) inferInstance) (N + (s.1 : ℕ), N + (s.2 : ℕ))
      ⟨Nat.le_add_right N _, Nat.le_add_right N _⟩
    simpa [block1] using h
  have hE0𝓐 : MeasurableSet[𝓐] E0 := by
    rw [← hblock0_eq]
    exact ⟨C, hC, rfl⟩
  have hE1𝓑 : MeasurableSet[𝓑] E1 := hblock1_le E1 ⟨C, hC, rfl⟩
  have hInd01 : P (E0 ∩ E1) = P E0 * P E1 := by
    have h : Indep 𝓐 𝓑 P := by simpa only [𝓐, 𝓑] using hdis N N
    exact (Indep_iff 𝓐 𝓑 P).1 h E0 E1 hE0𝓐 hE1𝓑
  let V : ℕ → Ω → ℝ := fun k ω => C.indicator (fun _ => (1 : ℝ)) fun t : Fin (n + 1) × Fin (n + 1) =>
    Y (k * (n + 1) + t.1) (k * (n + 1) + t.2) ω
  obtain ⟨q, hq2, hq, hVq, hVV⟩ := exists_condExp_diagonalBlock_of_isSeparateCoding hY n hC
  have hVq' : ∀ k, ∫ ω, V k ω * q ω ∂P = ∫ ω, q ω * q ω ∂P := fun k => by
    simpa only [V] using hVq k
  have hVV' : ∀ k l, k ≠ l → ∫ ω, V k ω * V l ω ∂P = ∫ ω, q ω * q ω ∂P := fun k l hkl => by
    simpa only [V] using hVV k l hkl
  have hV0 : V 0 = E0.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    have hfun : (fun t : Fin (n + 1) × Fin (n + 1) =>
        Y (0 * (n + 1) + t.1) (0 * (n + 1) + t.2) ω) = block0 ω := by
      funext t
      simp [block0]
    simp only [V, E0, Set.indicator, Set.mem_preimage]
    rw [hfun]
    rfl
  have hV1 : V 1 = E1.indicator (fun _ => (1 : ℝ)) := by
    funext ω
    have hfun : (fun t : Fin (n + 1) × Fin (n + 1) =>
        Y (1 * (n + 1) + t.1) (1 * (n + 1) + t.2) ω) = block1 ω := by
      funext t
      simp [block1, N]
    simp only [V, E1, Set.indicator, Set.mem_preimage]
    rw [hfun]
    rfl
  have hIntV0 : ∫ ω, V 0 ω ∂P = P.real E0 := by
    rw [hV0]
    exact integral_indicator_one hE0
  have hIntV1 : ∫ ω, V 1 ω ∂P = P.real E1 := by
    rw [hV1]
    exact integral_indicator_one hE1
  have hIntV01 : ∫ ω, V 0 ω * V 1 ω ∂P = P.real (E0 ∩ E1) := by
    have hprod : (fun ω => V 0 ω * V 1 ω) = (E0 ∩ E1).indicator (fun _ => (1 : ℝ)) := by
      funext ω
      rw [hV0, hV1]
      by_cases h0 : ω ∈ E0 <;> by_cases h1 : ω ∈ E1 <;> simp [Set.indicator, h0, h1]
    rw [hprod]
    exact integral_indicator_one (hE0.inter hE1)
  have hE0E1_real : P.real E1 = P.real E0 := by
    simp only [measureReal_def]
    rw [hE0E1]
  have hIntV01_real : ∫ ω, V 0 ω * V 1 ω ∂P = P.real E0 * P.real E1 := by
    rw [hIntV01]
    simp only [measureReal_def]
    rw [hInd01, ENNReal.toReal_mul]
  have hq_sq : ∫ ω, q ω ^ 2 ∂P = P.real E0 * P.real E0 := by
    have hI2 : ∫ ω, V 0 ω * V 1 ω ∂P = ∫ ω, q ω * q ω ∂P := hVV' 0 1 zero_ne_one
    have hq2int : ∫ ω, q ω * q ω ∂P = ∫ ω, q ω ^ 2 ∂P := by
      refine integral_congr_ae (.of_forall fun ω => ?_)
      ring
    calc
      ∫ ω, q ω ^ 2 ∂P = ∫ ω, q ω * q ω ∂P := hq2int.symm
      _ = ∫ ω, V 0 ω * V 1 ω ∂P := hI2.symm
      _ = P.real E0 * P.real E1 := hIntV01_real
      _ = P.real E0 * P.real E0 := by rw [hE0E1_real]
  have hq_int : ∫ ω, q ω ∂P = P.real E0 := by
    have hEq : ∫ ω, q ω ∂P = ∫ ω, (P[V 0 | MeasurableSpace.comap α inferInstance]) ω ∂P :=
      integral_congr_ae hq
    have hCond : ∫ ω, (P[V 0 | MeasurableSpace.comap α inferInstance]) ω ∂P = ∫ ω, V 0 ω ∂P :=
      integral_condExp hα_le
    exact hEq.trans (hCond.trans hIntV0)
  have hq_const : q =ᵐ[P] fun _ => P.real E0 := by
    let c : ℝ := P.real E0
    have hq_sq' : ∫ ω, q ω ^ 2 ∂P = c ^ 2 := by
      dsimp only [c]
      rw [hq_sq, sq]
    have hq_intable : Integrable q P := hq2.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hsq_int : Integrable (fun ω => (q ω - c) ^ 2) P := by
      have hmem : MemLp (fun ω => q ω - c) 2 P := hq2.sub (memLp_const c)
      exact hmem.integrable_sq
    have hzero : ∫ ω, (q ω - c) ^ 2 ∂P = 0 := by
      have hfun : (fun ω => (q ω - c) ^ 2) = fun ω => q ω ^ 2 - (2 * c) * q ω + c ^ 2 := by
        funext ω
        ring
      rw [hfun]
      have hint1 : Integrable (fun ω => q ω ^ 2 - (2 * c) * q ω) P :=
        hq2.integrable_sq.sub (hq_intable.const_mul (2 * c))
      rw [integral_add hint1 (integrable_const _),
        integral_sub hq2.integrable_sq (hq_intable.const_mul (2 * c)),
        integral_const_mul, integral_const]
      simp only [probReal_univ, one_smul]
      rw [hq_sq', hq_int]
      ring
    have hzero' : (fun ω => (q ω - c) ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (q ω - c)) hsq_int).1 hzero
    filter_upwards [hzero'] with ω hω
    have hsq : (q ω - c) ^ 2 = 0 := by simpa using hω
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hE0cond : P⟦E0 | MeasurableSpace.comap α inferInstance⟧ =ᵐ[P] fun _ => P.real E0 := by
    have hV0cond : P[V 0 | MeasurableSpace.comap α inferInstance] =ᵐ[P]
        P⟦E0 | MeasurableSpace.comap α inferInstance⟧ := by
      rw [hV0]
    exact hV0cond.symm.trans (hq.symm.trans hq_const)
  simpa only [E0, block0] using
    measure_inter_eq_mul_of_condExp_ae_eq_const hE0 hα_le hE0cond hB

/-- [kallenberg2021], Theorem 28.17 (v): `X` is dissociated iff it is independent of `α`. -/
theorem isDissociated_iff_indepFun (_hXm : ∀ i j, Measurable (X i j)) (hX : IsSeparateCoding X f α ξ η ζ P) :
    IsDissociated X P ↔ IndepFun (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) α P := by
  have : IsProbabilityMeasure P := hX.isUniformFamily.iIndepFun.isProbabilityMeasure
  let Xc : ℕ → ℕ → Ω → S := fun i j ω => f (α ω, ξ i ω, η j ω, ζ i j ω)
  have hXc : IsSeparateCoding Xc f α ξ η ζ P := isSeparateCoding_codedEntry hX
  have hXcm : ∀ i j, Measurable[m] (Xc i j) := fun i j => measurable_codedEntry hX i j
  have hXae : ∀ i j, X i j =ᵐ[P] Xc i j := fun i j => hX.ae_eq i j
  have hXfun_ae : (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) =ᵐ[P]
      (fun ω (t : ℕ × ℕ) ↦ Xc t.1 t.2 ω) := by
    filter_upwards [ae_all_iff.2 fun t : ℕ × ℕ => hXae t.1 t.2] with ω hω
    funext t
    exact hω t
  rw [isDissociated_congr_ae hXae]
  rw [show IndepFun (fun ω (t : ℕ × ℕ) ↦ X t.1 t.2 ω) α P ↔
      IndepFun (fun ω (t : ℕ × ℕ) ↦ Xc t.1 t.2 ω) α P from
    ⟨fun h => h.congr hXfun_ae (EventuallyEq.refl _ _),
     fun h => h.congr hXfun_ae.symm (EventuallyEq.refl _ _)⟩]
  have hα_le : MeasurableSpace.comap α inferInstance ≤ m :=
    (hX.isUniformFamily.measurable none).comap_le
  constructor
  · intro hdis
    rw [IndepFun_iff_Indep, MeasurableSpace.comap_process_pi]
    let 𝓧n : ℕ → MeasurableSpace Ω := fun n =>
      ⨆ (t : ℕ × ℕ) (_ : t.1 ≤ n ∧ t.2 ≤ n),
        MeasurableSpace.comap (Xc t.1 t.2) inferInstance
    have h𝓧n_le : ∀ n, 𝓧n n ≤ m := fun n => iSup₂_le fun t _ => (hXcm t.1 t.2).comap_le
    have hIndepN : ∀ n, Indep (𝓧n n) (MeasurableSpace.comap α inferInstance) P := by
      intro n
      let N := n + 1
      let block0 : Ω → (Fin N × Fin N → S) := fun ω t => Xc t.1 t.2 ω
      have hblock0_eq : MeasurableSpace.comap block0 inferInstance = 𝓧n n := by
        change MeasurableSpace.comap (fun ω (t : Fin N × Fin N) => block0 ω t) inferInstance = 𝓧n n
        rw [MeasurableSpace.comap_process_pi (fun (t : Fin N × Fin N) (ω : Ω) => block0 ω t)]
        apply le_antisymm
        · refine iSup_le fun s => ?_
          have h := le_iSup₂ (f := fun (t : ℕ × ℕ) (_ : t.1 ≤ n ∧ t.2 ≤ n) =>
            MeasurableSpace.comap (Xc t.1 t.2) inferInstance) ((s.1 : ℕ), (s.2 : ℕ))
            ⟨by simpa [N] using Nat.lt_succ_iff.mp s.1.isLt,
              by simpa [N] using Nat.lt_succ_iff.mp s.2.isLt⟩
          simpa [block0] using h
        · refine iSup₂_le fun t ht => ?_
          have h := le_iSup (fun s : Fin N × Fin N =>
            MeasurableSpace.comap (fun ω => block0 ω s) inferInstance)
            ((⟨t.1, by omega⟩, ⟨t.2, by omega⟩) : Fin N × Fin N)
          simpa [block0] using h
      rw [← hblock0_eq, Indep_iff]
      intro A B hA hB
      rw [MeasurableSpace.measurableSet_comap] at hA
      obtain ⟨C, hC, rfl⟩ := hA
      exact indep_block_of_isDissociated hXcm hXc hdis n hC B hB
    have hmono : Monotone 𝓧n := by
      intro a b hab
      refine iSup₂_le fun t ht => le_iSup₂ (f := fun (t : ℕ × ℕ) (_ : t.1 ≤ b ∧ t.2 ≤ b) =>
        MeasurableSpace.comap (Xc t.1 t.2) inferInstance) t ?_
      exact ⟨le_trans ht.1 hab, le_trans ht.2 hab⟩
    have hsup : (⨆ n, 𝓧n n) = (⨆ t : ℕ × ℕ, MeasurableSpace.comap (Xc t.1 t.2) inferInstance) := by
      apply le_antisymm
      · refine iSup_le fun n => iSup₂_le fun t _ => le_iSup (fun t : ℕ × ℕ =>
          MeasurableSpace.comap (Xc t.1 t.2) inferInstance) t
      · refine iSup_le fun t => ?_
        obtain ⟨n, hn⟩ : ∃ n : ℕ, t.1 ≤ n ∧ t.2 ≤ n :=
          ⟨max t.1 t.2, le_max_left _ _, le_max_right _ _⟩
        exact (le_iSup₂ (f := fun (t : ℕ × ℕ) (_ : t.1 ≤ n ∧ t.2 ≤ n) =>
          MeasurableSpace.comap (Xc t.1 t.2) inferInstance) t hn).trans (le_iSup 𝓧n n)
    have hIndepSup : Indep (⨆ n, 𝓧n n) (MeasurableSpace.comap α inferInstance) P :=
      indep_iSup_of_monotone hIndepN h𝓧n_le hα_le hmono
    simpa [hsup] using hIndepSup
  · intro hind
    rw [IndepFun_iff_Indep, MeasurableSpace.comap_process_pi] at hind
    intro p q
    let 𝓧 : MeasurableSpace Ω := ⨆ t : ℕ × ℕ, MeasurableSpace.comap (Xc t.1 t.2) inferInstance
    let 𝓐 : MeasurableSpace Ω := ⨆ (t : ℕ × ℕ) (_ : t.1 < p ∧ t.2 < q),
      MeasurableSpace.comap (Xc t.1 t.2) inferInstance
    let 𝓑 : MeasurableSpace Ω := ⨆ (t : ℕ × ℕ) (_ : p ≤ t.1 ∧ q ≤ t.2),
      MeasurableSpace.comap (Xc t.1 t.2) inferInstance
    have h𝓧_le : 𝓧 ≤ m := iSup_le fun t => (hXcm t.1 t.2).comap_le
    have h𝓐𝓧 : 𝓐 ≤ 𝓧 := iSup₂_le fun t _ => le_iSup (fun t : ℕ × ℕ =>
      MeasurableSpace.comap (Xc t.1 t.2) inferInstance) t
    have h𝓑𝓧 : 𝓑 ≤ 𝓧 := iSup₂_le fun t _ => le_iSup (fun t : ℕ × ℕ =>
      MeasurableSpace.comap (Xc t.1 t.2) inferInstance) t
    have hci : CondIndepField (MeasurableSpace.comap α inferInstance) 𝓐 𝓑 P := by
      have h := condIndepField_block_coded hXc p q
      simpa only [𝓐, 𝓑, Xc] using h
    exact indep_of_condIndepField_of_indep h𝓧_le hα_le h𝓐𝓧 h𝓑𝓧 hind hci

end Conditioning

end Kallenberg.Internal.Exchangeability
