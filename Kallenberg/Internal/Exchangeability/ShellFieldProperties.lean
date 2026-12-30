/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsRotatable
public import Kallenberg.Internal.Exchangeability.RotatableConditionalIndependence
public import Kallenberg.Internal.Conditioning.ConditionalIndependenceProperties
public import Mathlib.MeasureTheory.PiSystem

/-! # Auxiliary results

Tools for the shell σ-field: completion, conditional independence, extension of the space; checks of
dissociated arrays.

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.ShellFields`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology symmDiff

universe u v w

namespace Kallenberg.Internal.Exchangeability

variable {Ω : Type u} {𝓖 : MeasurableSpace Ω} {m : MeasurableSpace Ω} {P : Measure Ω} {S : Type v} [MeasurableSpace S]

/-- Check of `IsShellMeasurable`: the entries are measurable for the completion of the shell σ-field
by the null sets. -/
theorem isShellMeasurable_iff_measurable_completionWithin {X : ℕ → ℕ → Ω → S}
    (hX : ∀ i j, Measurable (X i j)) :
    IsShellMeasurable X P ↔
      ∀ i j, Measurable[P.completionWithin (shellField (finTwoArray X))
        (shellField_le fun k ↦ hX (k 0) (k 1))] (X i j) := by
  rfl

/-- Check of `IsDissociated`: an array with independent entries is dissociated. -/
theorem isDissociated_of_iIndepFun {X : ℕ → ℕ → Ω → S} (hX : ∀ i j, Measurable (X i j))
    (h : iIndepFun (fun t : ℕ × ℕ ↦ X t.1 t.2) P) : IsDissociated X P := by
  intro n k
  have hind : iIndep (fun t : ℕ × ℕ ↦ (inferInstance : MeasurableSpace S).comap (X t.1 t.2)) P :=
    h.iIndep
  have hle : ∀ t : ℕ × ℕ, MeasurableSpace.comap (X t.1 t.2) inferInstance ≤ m :=
    fun t ↦ (hX t.1 t.2).comap_le
  refine indep_iSup_of_disjoint hle hind ?_
  refine Set.disjoint_left.mpr ?_
  rintro t ⟨h1, h2⟩ ⟨h3, h4⟩
  omega

/-- Check of `IsDissociated`: a dissociated array all of whose entries are equal to one variable `Z`
is trivial: `Z` is independent of itself. -/
theorem indepFun_self_of_isDissociated_const {Z : Ω → S} (h : IsDissociated (fun _ _ ↦ Z) P) :
    IndepFun Z Z P := by
  have h1 := h 1 1
  have hconst1 : (⨆ (t : ℕ × ℕ) (_ : t.1 < 1 ∧ t.2 < 1),
      MeasurableSpace.comap Z inferInstance) = MeasurableSpace.comap Z inferInstance := by
    apply le_antisymm
    · refine iSup₂_le fun _ _ ↦ le_rfl
    · exact le_iSup₂_of_le (0, 0) (by decide) le_rfl
  have hconst2 : (⨆ (t : ℕ × ℕ) (_ : 1 ≤ t.1 ∧ 1 ≤ t.2),
      MeasurableSpace.comap Z inferInstance) = MeasurableSpace.comap Z inferInstance := by
    apply le_antisymm
    · refine iSup₂_le fun _ _ ↦ le_rfl
    · exact le_iSup₂_of_le (1, 1) (by decide) le_rfl
  rw [hconst1, hconst2] at h1
  exact h1

section ConditionalIndependence

variable [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
private theorem setIntegral_mul_indicator_one {B C : Set Ω} (hB : MeasurableSet B)
    (hC : MeasurableSet C) (f : Ω → ℝ) :
    ∫ ω in C, (f * B.indicator fun _ ↦ (1 : ℝ)) ω ∂P = ∫ ω in B, C.indicator f ω ∂P := by
  rw [setIntegral_indicator hC, Set.inter_comm, ← setIntegral_indicator hB]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  by_cases hω : ω ∈ B <;> simp [hω]

/-- Conditional independence of an event from a π-system extends to the generated σ-field. -/
private theorem condExp_inter_ae_eq_of_isPiSystem (h𝓖 : 𝓖 ≤ m) {A : Set Ω} (hA : MeasurableSet A)
    {S : Set (Set Ω)} (hS : ∀ B ∈ S, MeasurableSet B) (hpi : IsPiSystem S)
    (h : ∀ B ∈ S, P⟦A ∩ B | 𝓖⟧ =ᵐ[P] P⟦A | 𝓖⟧ * P⟦B | 𝓖⟧) {B : Set Ω}
    (hB : MeasurableSet[MeasurableSpace.generateFrom S] B) :
    P⟦A ∩ B | 𝓖⟧ =ᵐ[P] P⟦A | 𝓖⟧ * P⟦B | 𝓖⟧ := by
  have hle : MeasurableSpace.generateFrom S ≤ m := MeasurableSpace.generateFrom_le hS
  have hiA : Integrable (A.indicator fun _ ↦ (1 : ℝ)) P := Kallenberg.Internal.Conditioning.integrable_indicator_one hA
  have hmul {B : Set Ω} (hB : MeasurableSet B) :
      Integrable (P⟦A | 𝓖⟧ * B.indicator fun _ ↦ (1 : ℝ)) P := by
    rw [mul_comm]
    exact Kallenberg.Internal.Conditioning.integrable_indicator_one_mul hB integrable_condExp
  have hpull {B : Set Ω} (hB : MeasurableSet B) :
      P[P⟦A | 𝓖⟧ * B.indicator (fun _ ↦ (1 : ℝ)) | 𝓖] =ᵐ[P] P⟦A | 𝓖⟧ * P⟦B | 𝓖⟧ :=
    condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp (hmul hB)
      (Kallenberg.Internal.Conditioning.integrable_indicator_one hB)
  have hright {B C : Set Ω} (hB : MeasurableSet B) (hC : MeasurableSet[𝓖] C) :
      ∫ ω in C, (P⟦A | 𝓖⟧ * P⟦B | 𝓖⟧) ω ∂P = ∫ ω in B, C.indicator (P⟦A | 𝓖⟧) ω ∂P := by
    rw [← setIntegral_mul_indicator_one hB (h𝓖 C hC), ← setIntegral_condExp h𝓖 (hmul hB) hC]
    exact setIntegral_congr_ae (h𝓖 C hC) ((hpull hB).mono fun ω hω _ ↦ hω.symm)
  have hleft {B C : Set Ω} (hB : MeasurableSet B) (hC : MeasurableSet[𝓖] C) :
      ∫ ω in C, (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω in B, C.indicator (A.indicator fun _ ↦ (1 : ℝ)) ω ∂P := by
    rw [← setIntegral_mul_indicator_one hB (h𝓖 C hC), Kallenberg.Internal.Conditioning.indicator_inter_one]
  have key (C : Set Ω) (hC : MeasurableSet[𝓖] C) :
      ∫ ω in B, C.indicator (A.indicator fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω in B, C.indicator (P⟦A | 𝓖⟧) ω ∂P := by
    have hi1 : Integrable (C.indicator (A.indicator fun _ ↦ (1 : ℝ))) P :=
      hiA.indicator (h𝓖 C hC)
    have hi2 : Integrable (C.indicator (P⟦A | 𝓖⟧)) P := integrable_condExp.indicator (h𝓖 C hC)
    have huniv : ∫ ω, C.indicator (A.indicator fun _ ↦ (1 : ℝ)) ω ∂P =
        ∫ ω, C.indicator (P⟦A | 𝓖⟧) ω ∂P := by
      rw [integral_indicator (h𝓖 C hC), integral_indicator (h𝓖 C hC), setIntegral_condExp h𝓖 hiA hC]
    induction B, hB using MeasurableSpace.induction_on_inter rfl hpi with
    | empty => simp
    | basic B hB =>
      rw [← hleft (hS B hB) hC, ← hright (hS B hB) hC, ← setIntegral_condExp h𝓖
        (Kallenberg.Internal.Conditioning.integrable_indicator_one (hA.inter (hS B hB))) hC]
      exact setIntegral_congr_ae (h𝓖 C hC) ((h B hB).mono fun ω hω _ ↦ hω)
    | compl B hB ih =>
      rw [setIntegral_compl (hle B hB) hi1, setIntegral_compl (hle B hB) hi2, ih, huniv]
    | iUnion B hd hB ih =>
      rw [integral_iUnion (fun i ↦ hle _ (hB i)) hd hi1.integrableOn,
        integral_iUnion (fun i ↦ hle _ (hB i)) hd hi2.integrableOn]
      exact tsum_congr ih
  refine (ae_eq_condExp_of_forall_setIntegral_eq h𝓖
    (Kallenberg.Internal.Conditioning.integrable_indicator_one (hA.inter (hle B hB))) (fun C _ _ ↦ ?_) (fun C hC _ ↦ ?_)
    (stronglyMeasurable_condExp.mul stronglyMeasurable_condExp).aestronglyMeasurable).symm
  · exact ((integrable_condExp (m := 𝓖)).congr (hpull (hle B hB))).integrableOn
  · rw [hright (hle B hB) hC, hleft (hle B hB) hC, key C hC]

/-- Conditionally independent σ-fields may be grouped along two disjoint sets of indices. -/
theorem condIndepField_iSup_of_disjoint {ι : Type*} {𝓗 : ι → MeasurableSpace Ω}
    (h𝓖 : 𝓖 ≤ m) (h𝓗 : ∀ i, 𝓗 i ≤ m) (hind : iCondIndepField 𝓖 𝓗 P)
    {s t : Set ι} (hst : Disjoint s t) :
    CondIndepField 𝓖 (⨆ i ∈ s, 𝓗 i) (⨆ i ∈ t, 𝓗 i) P := by
  classical
  let π (U : Set ι) : Set (Set Ω) := piiUnionInter (fun i ↦ {u | MeasurableSet[𝓗 i] u}) U
  have hπ (U : Set ι) : IsPiSystem (π U) :=
    isPiSystem_piiUnionInter _ (fun i ↦ (𝓗 i).isPiSystem_measurableSet) U
  have hπm (U : Set ι) : ∀ B ∈ π U, MeasurableSet B := by
    rintro _ ⟨t, -, f, hf, rfl⟩
    exact t.measurableSet_biInter fun i hi ↦ h𝓗 i _ (hf i hi)
  have hgen (U : Set ι) : MeasurableSpace.generateFrom (π U) = ⨆ i ∈ U, 𝓗 i :=
    generateFrom_piiUnionInter_measurableSet 𝓗 U
  have hle (U : Set ι) : ⨆ i ∈ U, 𝓗 i ≤ m := iSup₂_le fun i _ ↦ h𝓗 i
  have hbase : ∀ A ∈ π s, ∀ B ∈ π t, P⟦A ∩ B | 𝓖⟧ =ᵐ[P] P⟦A | 𝓖⟧ * P⟦B | 𝓖⟧ := by
    rintro _ ⟨u, hu, f, hf, rfl⟩ _ ⟨v, hv, g, hg, rfl⟩
    have huv : Disjoint u v := Finset.disjoint_coe.1 (hst.mono hu hv)
    have hnot {i : ι} (hi : i ∈ v) : i ∉ u := fun h ↦ Finset.disjoint_left.1 huv h hi
    let k (i : ι) : Set Ω := if i ∈ u then f i else g i
    have hku : ∀ i ∈ u, k i = f i := fun i hi ↦ ite_eq_left hi
    have hkv : ∀ i ∈ v, k i = g i := fun i hi ↦ ite_eq_right (hnot hi)
    have h1 := hind (u ∪ v) k fun i hi ↦ by
      rcases Finset.mem_union.1 hi with hi | hi
      · rw [hku i hi]; exact hf i hi
      · rw [hkv i hi]; exact hg i hi
    have h2 : ⋂ i ∈ u ∪ v, k i = (⋂ i ∈ u, f i) ∩ ⋂ i ∈ v, g i := by
      rw [← Set.iInter₂_congr hku, ← Set.iInter₂_congr hkv]
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Finset.mem_union, or_imp, forall_and]
    rw [h2, Finset.prod_union huv, Finset.prod_congr rfl fun i hi ↦ by rw [hku i hi],
      Finset.prod_congr (s₁ := v) rfl fun i hi ↦ by rw [hkv i hi]] at h1
    exact h1.trans ((hind u f hf).symm.mul (hind v g hg).symm)
  intro A B hA hB
  have hAm : MeasurableSet A := hle s A hA
  have hBm : MeasurableSet B := hle t B hB
  rw [← hgen] at hA hB
  rw [Set.inter_comm, mul_comm]
  refine condExp_inter_ae_eq_of_isPiSystem h𝓖 hBm (hπm s) (hπ s) (fun A' hA' ↦ ?_) hA
  rw [Set.inter_comm, mul_comm]
  exact condExp_inter_ae_eq_of_isPiSystem h𝓖 (hπm s A' hA') (hπm t) (hπ t) (hbase A' hA') hB

end ConditionalIndependence

section AEEq

/-- Passing to the completed σ-field is monotone. -/
private theorem eventuallyMeasurableSpace_mono {F G : MeasurableSpace Ω} (h : F ≤ G) :
    eventuallyMeasurableSpace F (ae P) ≤ eventuallyMeasurableSpace G (ae P) := by
  rintro s ⟨t, ht, hst⟩
  exact ⟨t, h t ht, hst⟩

/-- Almost-everywhere equal functions generate σ-fields contained in each other's completion. -/
private theorem comap_le_eventuallyMeasurableSpace_of_ae_eq {β : Type*} [MeasurableSpace β]
    {f g : Ω → β} (h : f =ᵐ[P] g) :
    MeasurableSpace.comap g inferInstance ≤
      eventuallyMeasurableSpace (MeasurableSpace.comap f inferInstance) (ae P) := by
  rintro s ⟨B, hB, rfl⟩
  exact ⟨f ⁻¹' B, ⟨B, hB, rfl⟩, (h.preimage B).symm⟩

/-- The shell σ-field of an array is contained in the completion of that of an almost-everywhere
equal array. -/
private theorem eventuallyMeasurableSet_shellField_of_ae_eq {ι : Type*} {X X' : (ι → ℕ) → Ω → S}
    (h : ∀ k, X k =ᵐ[P] X' k) :
    shellField X ≤ eventuallyMeasurableSpace (shellField X') (ae P) := by
  classical
  let SX : ℕ → MeasurableSpace Ω := fun n ↦
    ⨆ (k : ι → ℕ) (_ : ∃ i, n ≤ k i), MeasurableSpace.comap (X k) inferInstance
  let SX' : ℕ → MeasurableSpace Ω := fun n ↦
    ⨆ (k : ι → ℕ) (_ : ∃ i, n ≤ k i), MeasurableSpace.comap (X' k) inferInstance
  have hSX' : Antitone SX' := by
    intro n m hnm
    refine iSup₂_le fun k hk ↦ ?_
    obtain ⟨i, hi⟩ := hk
    exact le_iSup₂ (f := fun (k : ι → ℕ) (_ : ∃ i, n ≤ k i) =>
      MeasurableSpace.comap (X' k) inferInstance) k ⟨i, hnm.trans hi⟩
  have hlevel (n : ℕ) : SX n ≤ eventuallyMeasurableSpace (SX' n) (ae P) := by
    refine iSup₂_le fun k hk ↦ ?_
    exact (comap_le_eventuallyMeasurableSpace_of_ae_eq (h k).symm).trans
      (eventuallyMeasurableSpace_mono
        (le_iSup₂ (f := fun (k : ι → ℕ) (_ : ∃ i, n ≤ k i) =>
          MeasurableSpace.comap (X' k) inferInstance) k hk))
  intro A hA
  change MeasurableSet[shellField X] A at hA
  have hchoose : ∀ n : ℕ, ∃ A_n, MeasurableSet[SX' n] A_n ∧ A =ᵐ[P] A_n := by
    intro n
    have hAn : MeasurableSet[SX n] A := (iInf_le SX n) A hA
    exact hlevel n A hAn
  choose A_n hA_n hAeq using hchoose
  let B : Set Ω := ⋂ N : ℕ, ⋃ n ∈ Set.Ici N, A_n n
  have hB_meas : MeasurableSet[shellField X'] B := by
    change MeasurableSet[⨅ n : ℕ, SX' n] B
    rw [MeasurableSpace.measurableSet_iInf]
    intro N
    have hBeq : B = ⋂ n ∈ Set.Ici N, ⋃ m ∈ Set.Ici n, A_n m := by
      ext ω
      simp only [B, Set.mem_iInter, Set.mem_iUnion, Set.mem_Ici]
      constructor
      · intro hω n _
        exact hω n
      · intro hω n
        by_cases hn : N ≤ n
        · exact hω n hn
        · obtain ⟨m, hm, hAm⟩ := hω N le_rfl
          exact ⟨m, le_trans (le_of_not_ge hn) hm, hAm⟩
    rw [hBeq]
    refine MeasurableSet.iInter fun n ↦ ?_
    refine MeasurableSet.iInter fun hn ↦ ?_
    refine MeasurableSet.iUnion fun m ↦ ?_
    refine MeasurableSet.iUnion fun hm ↦ ?_
    exact (hSX' (le_trans hn hm)) (A_n m) (hA_n m)
  have hAB : A =ᵐ[P] B := by
    have hmem : ∀ᵐ ω ∂P, ∀ n, (ω ∈ A) = (ω ∈ A_n n) := by
      rw [ae_all_iff]
      intro n
      filter_upwards [hAeq n] with ω hω
      exact hω
    filter_upwards [hmem] with ω hω
    simp only [B, Set.mem_iInter, Set.mem_iUnion, Set.mem_Ici]
    apply propext
    constructor
    · intro hAω N
      exact ⟨N, le_rfl, Eq.mp (hω N) hAω⟩
    · intro hBω
      rcases hBω 0 with ⟨n, _, hAn⟩
      exact Eq.mpr (hω n) hAn
  exact ⟨B, hB_meas, hAB⟩

/-- If two arrays on `ℕ²` agree almost everywhere, their shell σ-fields are equal in the completion
by null sets. -/
theorem shellField_le_completionWithin_shellField_of_ae_eq {ι : Type*} {X X' : (ι → ℕ) → Ω → S}
    (hX' : ∀ k, Measurable (X' k)) (h : ∀ k, X k =ᵐ[P] X' k) :
    shellField X ≤ P.completionWithin (shellField X') (shellField_le hX') :=
  eventuallyMeasurableSet_shellField_of_ae_eq h

/-- `IsShellMeasurable` is invariant under changing the array on a null set. -/
theorem isShellMeasurable_congr_ae {X X' : ℕ → ℕ → Ω → S}
    (h : ∀ i j, X i j =ᵐ[P] X' i j) :
    IsShellMeasurable X P ↔ IsShellMeasurable X' P := by
  have hF : ∀ k : Fin 2 → ℕ, (finTwoArray X) k =ᵐ[P] (finTwoArray X') k :=
    fun k ↦ h (k 0) (k 1)
  have hle : shellField (finTwoArray X) ≤
      eventuallyMeasurableSpace (shellField (finTwoArray X')) (ae P) :=
    eventuallyMeasurableSet_shellField_of_ae_eq hF
  have hle' : shellField (finTwoArray X') ≤
      eventuallyMeasurableSpace (shellField (finTwoArray X)) (ae P) :=
    eventuallyMeasurableSet_shellField_of_ae_eq fun k ↦ (hF k).symm
  constructor
  · intro hX i j B hB
    obtain ⟨A, hA, hXA⟩ := hX i j B hB
    obtain ⟨A', hA', hAA'⟩ := hle A hA
    exact ⟨A', hA', ((h i j).preimage B).symm.trans (hXA.trans hAA')⟩
  · intro hX i j B hB
    obtain ⟨A, hA, hXA⟩ := hX i j B hB
    obtain ⟨A', hA', hAA'⟩ := hle' A hA
    exact ⟨A', hA', ((h i j).symm.preimage B).symm.trans (hXA.trans hAA')⟩

/-- Independence is unchanged when replacing two σ-fields by σ-fields almost surely included in
them. -/
private theorem indep_congr_of_le_eventuallyMeasurableSpace {M1 M2 M1' M2' : MeasurableSpace Ω}
    (h1 : M1' ≤ eventuallyMeasurableSpace M1 (ae P))
    (h2 : M2' ≤ eventuallyMeasurableSpace M2 (ae P))
    (h : Indep M1 M2 P) : Indep M1' M2' P := by
  rw [Indep_iff]
  intro A' B' hA' hB'
  rcases h1 A' hA' with ⟨A, hA, hAA'⟩
  rcases h2 B' hB' with ⟨B, hB, hBB'⟩
  have hAB : A' ∩ B' =ᵐ[P] A ∩ B := (hAA'.inter hBB')
  have hAeq : P A' = P A := Filter.EventuallyEqSet.measure_eq hAA'
  have hBeq : P B' = P B := Filter.EventuallyEqSet.measure_eq hBB'
  have hAB' : P (A ∩ B) = P A * P B := (Indep_iff M1 M2 P).1 h A B hA hB
  rw [measure_congr hAB, hAeq, hBeq]
  exact hAB'

/-- `IsDissociated` is invariant under changing the array on a null set. -/
theorem isDissociated_congr_ae {X X' : ℕ → ℕ → Ω → S}
    (h : ∀ i j, X i j =ᵐ[P] X' i j) : IsDissociated X P ↔ IsDissociated X' P := by
  have hdir : ∀ {Y Y' : ℕ → ℕ → Ω → S}, (∀ i j, Y i j =ᵐ[P] Y' i j) →
      ∀ s : Set (ℕ × ℕ),
        (⨆ t ∈ s, MeasurableSpace.comap (Y' t.1 t.2) inferInstance) ≤
          eventuallyMeasurableSpace
            (⨆ t ∈ s, MeasurableSpace.comap (Y t.1 t.2) inferInstance) (ae P) := by
    intro Y Y' hY s
    refine iSup₂_le fun t ht ↦ ?_
    refine (comap_le_eventuallyMeasurableSpace_of_ae_eq (hY t.1 t.2)).trans ?_
    exact eventuallyMeasurableSpace_mono
      (le_iSup₂ (f := fun t (_ : t ∈ s) ↦ MeasurableSpace.comap (Y t.1 t.2) inferInstance) t ht)
  constructor
  · intro hdis m n
    exact indep_congr_of_le_eventuallyMeasurableSpace (hdir h _) (hdir h _) (hdis m n)
  · intro hdis m n
    have hs : ∀ i j, X' i j =ᵐ[P] X i j := fun i j ↦ (h i j).symm
    exact indep_congr_of_le_eventuallyMeasurableSpace (hdir hs _) (hdir hs _) (hdis m n)

end AEEq

/-- If the entries of an array are conditionally independent given `𝓖`, then its shell σ-field is
almost surely contained in `𝓖`. -/
theorem shellField_le_completionWithin_of_iCondIndepField {ι : Type w} [Fintype ι]
    [IsProbabilityMeasure P] {X : (ι → ℕ) → Ω → S} (h𝓖 : 𝓖 ≤ m) (hX : ∀ k, Measurable (X k))
    (hind : iCondIndepField 𝓖 (fun k ↦ MeasurableSpace.comap (X k) inferInstance) P) :
    shellField X ≤ P.completionWithin 𝓖 h𝓖 := by
  classical
  let 𝓗 : (ι → ℕ) → MeasurableSpace Ω := fun k ↦ MeasurableSpace.comap (X k) inferInstance
  have h𝓗 : ∀ k, 𝓗 k ≤ m := fun k ↦ (hX k).comap_le
  have h𝓢 : shellField X ≤ m := shellField_le hX
  have h𝓢_full : shellField X ≤ ⨆ k : ι → ℕ, 𝓗 k := by
    refine (iInf_le (fun n ↦ ⨆ (k : ι → ℕ) (_ : ∃ i, n ≤ k i), 𝓗 k) 0).trans ?_
    refine iSup₂_le fun k _ ↦ ?_
    exact le_iSup (fun k : ι → ℕ ↦ 𝓗 k) k
  refine (Kallenberg.Internal.Conditioning.condIndepField_self_iff_le_completionWithin h𝓢 h𝓖).1 ?_
  intro A B hA hB
  have hAm : MeasurableSet A := h𝓢 A hA
  have hBfull : MeasurableSet[⨆ k : ι → ℕ, 𝓗 k] B := h𝓢_full B hB
  let Pπ : Set (Set Ω) :=
    piiUnionInter (fun k : ι → ℕ ↦ {s | MeasurableSet[𝓗 k] s}) Set.univ
  have hpi : IsPiSystem Pπ :=
    isPiSystem_piiUnionInter _ (fun k ↦ (𝓗 k).isPiSystem_measurableSet) Set.univ
  have hπm : ∀ E ∈ Pπ, MeasurableSet E := by
    rintro _ ⟨t, -, f, hf, rfl⟩
    exact t.measurableSet_biInter fun k hk ↦ h𝓗 k _ (hf k hk)
  have hgen : MeasurableSpace.generateFrom Pπ = ⨆ k : ι → ℕ, 𝓗 k := by
    calc
      MeasurableSpace.generateFrom Pπ
          = MeasurableSpace.generateFrom
              (piiUnionInter (fun k : ι → ℕ ↦ {s | MeasurableSet[𝓗 k] s}) Set.univ) := by
            simp only [Pπ]
      _ = ⨆ i ∈ (Set.univ : Set (ι → ℕ)), 𝓗 i :=
            generateFrom_piiUnionInter_measurableSet 𝓗 Set.univ
      _ = ⨆ i : ι → ℕ, 𝓗 i := by simp only [Set.mem_univ, iSup_true]
  have hbase : ∀ E ∈ Pπ, P⟦A ∩ E | 𝓖⟧ =ᵐ[P] P⟦A | 𝓖⟧ * P⟦E | 𝓖⟧ := by
    rintro E ⟨t, -, f, hf, hEq⟩
    let N : ℕ := t.sup (fun k : ι → ℕ ↦ Finset.univ.sup k) + 1
    have hN : ∀ k ∈ t, ∀ i, k i < N := by
      intro k hk i
      have h1 : k i ≤ Finset.univ.sup k := Finset.le_sup (f := k) (Finset.mem_univ i)
      have h2 : Finset.univ.sup k ≤ t.sup (fun k : ι → ℕ ↦ Finset.univ.sup k) :=
        Finset.le_sup (f := fun k : ι → ℕ ↦ Finset.univ.sup k) hk
      dsimp only [N]
      omega
    let tN : Set (ι → ℕ) := {k | ∀ i, k i < N}
    let sN : Set (ι → ℕ) := {k | ∃ i, N ≤ k i}
    have hE_cube : MeasurableSet[⨆ k ∈ tN, 𝓗 k] E := by
      rw [hEq]
      refine t.measurableSet_biInter fun k hk ↦ ?_
      exact (le_iSup₂ (f := fun k (_ : k ∈ tN) ↦ 𝓗 k) k (hN k hk)) _ (hf k hk)
    have hA_out : MeasurableSet[⨆ k ∈ sN, 𝓗 k] A := by
      have hA_SN : MeasurableSet[⨆ (k : ι → ℕ) (_ : ∃ i, N ≤ k i), 𝓗 k] A :=
        (iInf_le (fun n ↦ ⨆ (k : ι → ℕ) (_ : ∃ i, n ≤ k i), 𝓗 k) N) A hA
      simpa only [sN] using hA_SN
    have hdisj : Disjoint sN tN := by
      refine Set.disjoint_left.mpr ?_
      rintro k ⟨i, hi⟩ hk2
      exact absurd hi (not_le.mpr (hk2 i))
    exact condIndepField_iSup_of_disjoint h𝓖 h𝓗 hind hdisj A E hA_out hE_cube
  have hBgen : MeasurableSet[MeasurableSpace.generateFrom Pπ] B := by
    rwa [hgen]
  exact condExp_inter_ae_eq_of_isPiSystem h𝓖 hAm hπm hpi hbase hBgen

section Extension

/-- Preimages of a nonempty infimum of σ-fields along a surjective map commute with the infimum. -/
private theorem comap_iInf_of_surjective {α β : Type*} {f : β → α} (hf : Function.Surjective f)
    {ι : Type*} [Nonempty ι] {F : ι → MeasurableSpace α} :
    (⨅ i, F i).comap f = ⨅ i, (F i).comap f := by
  apply le_antisymm
  · intro s hs
    rw [MeasurableSpace.measurableSet_comap] at hs
    rcases hs with ⟨t, ht, rfl⟩
    rw [MeasurableSpace.measurableSet_iInf] at ht
    rw [MeasurableSpace.measurableSet_iInf]
    intro i
    exact ⟨t, ht i, rfl⟩
  · intro s hs
    rw [MeasurableSpace.measurableSet_iInf] at hs
    classical
    let i0 : ι := Classical.arbitrary ι
    rcases hs i0 with ⟨B, hB, hBfi⟩
    have hB' : ∀ i, MeasurableSet[F i] B := by
      intro i
      rcases hs i with ⟨Bi, hBi, hBieq⟩
      have hEq : Bi = B := (Set.preimage_eq_preimage hf).1 (hBieq.trans hBfi.symm)
      exact hEq ▸ hBi
    exact ⟨B, MeasurableSpace.measurableSet_iInf.2 hB', hBfi⟩

/-- The shell σ-field commutes with composition with a surjective map. -/
theorem shellField_comp_eq_comap {Ω' : Type*} {π : Ω' → Ω} (hπ : Function.Surjective π)
    {ι : Type*} {S' : Type*} [MeasurableSpace S'] (X : (ι → ℕ) → Ω → S') :
    shellField (fun k ω' ↦ X k (π ω')) = (shellField X).comap π := by
  unfold shellField
  have hinner : ∀ n : ℕ,
      (⨆ (k : ι → ℕ) (_ : ∃ i, n ≤ k i),
        MeasurableSpace.comap (fun ω' ↦ X k (π ω')) inferInstance) =
      (⨆ (k : ι → ℕ) (_ : ∃ i, n ≤ k i),
        MeasurableSpace.comap (X k) inferInstance).comap π := by
    intro n
    rw [MeasurableSpace.comap_iSup]
    refine iSup_congr fun k ↦ ?_
    rw [MeasurableSpace.comap_iSup]
    refine iSup_congr fun hk ↦ ?_
    change MeasurableSpace.comap ((X k) ∘ π) inferInstance =
      (MeasurableSpace.comap (X k) inferInstance).comap π
    rw [MeasurableSpace.comap_comp]
  calc
    (⨅ n : ℕ, ⨆ (k : ι → ℕ) (_ : ∃ i, n ≤ k i),
      MeasurableSpace.comap (fun ω' ↦ X k (π ω')) inferInstance)
        = ⨅ n : ℕ, (⨆ (k : ι → ℕ) (_ : ∃ i, n ≤ k i),
          MeasurableSpace.comap (X k) inferInstance).comap π := iInf_congr hinner
    _ = (⨅ n : ℕ, ⨆ (k : ι → ℕ) (_ : ∃ i, n ≤ k i),
          MeasurableSpace.comap (X k) inferInstance).comap π :=
        (comap_iInf_of_surjective hπ).symm

/-- `IsShellMeasurable` is unchanged by precomposition with a surjective measure-preserving map. -/
theorem isShellMeasurable_comp_iff {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) (hsurj : Function.Surjective π)
    {X : ℕ → ℕ → Ω → S} (hX : ∀ i j, Measurable (X i j)) :
    IsShellMeasurable (fun i j ω' ↦ X i j (π ω')) P' ↔ IsShellMeasurable X P := by
  have hfield : shellField (finTwoArray (fun i j ω' ↦ X i j (π ω'))) =
      (shellField (finTwoArray X)).comap π :=
    shellField_comp_eq_comap hsurj (finTwoArray X)
  constructor
  · intro hX' i j B hB
    obtain ⟨A', hA', hEq'⟩ := hX' i j B hB
    rw [hfield] at hA'
    rcases hA' with ⟨A, hA, rfl⟩
    refine ⟨A, hA, ?_⟩
    have hΔ : MeasurableSet[m] ((X i j ⁻¹' B) ∆ A) :=
      ((hX i j) hB).symmDiff (shellField_le (fun k ↦ hX (k 0) (k 1)) A hA)
    have hnull' : P' (π ⁻¹' ((X i j ⁻¹' B) ∆ A)) = 0 := by
      rw [Set.preimage_symmDiff]
      exact measure_symmDiff_eq_zero_iff.2 hEq'
    have hΔnull : P ((X i j ⁻¹' B) ∆ A) = 0 := by
      rw [← hπ.map_eq, Measure.map_apply hπ.measurable hΔ]
      exact hnull'
    exact measure_symmDiff_eq_zero_iff.1 hΔnull
  · intro hX' i j B hB
    obtain ⟨A, hA, hAEq⟩ := hX' i j B hB
    refine ⟨π ⁻¹' A, ?_, ?_⟩
    · rw [hfield]
      exact ⟨A, hA, rfl⟩
    · have hpre : (fun ω' ↦ X i j (π ω')) ⁻¹' B = π ⁻¹' (X i j ⁻¹' B) := rfl
      rw [hpre]
      exact hπ.quasiMeasurePreserving.preimage_ae_eq hAEq

/-- The two σ-fields in the definition of dissociation commute with composition with a map. -/
private lemma dissociatedField_comp_eq_comap {Ω' : Type*} {π : Ω' → Ω}
    {X : ℕ → ℕ → Ω → S} (p : ℕ × ℕ → Prop) :
    (⨆ (t : ℕ × ℕ) (_ : p t),
      MeasurableSpace.comap (fun ω' ↦ X t.1 t.2 (π ω')) inferInstance) =
    (⨆ (t : ℕ × ℕ) (_ : p t),
      MeasurableSpace.comap (X t.1 t.2) inferInstance).comap π := by
  rw [MeasurableSpace.comap_iSup]
  refine iSup_congr fun t ↦ ?_
  rw [MeasurableSpace.comap_iSup]
  refine iSup_congr fun ht ↦ ?_
  change MeasurableSpace.comap ((X t.1 t.2) ∘ π) inferInstance =
    (MeasurableSpace.comap (X t.1 t.2) inferInstance).comap π
  rw [MeasurableSpace.comap_comp]

/-- `IsDissociated` is unchanged by precomposition with a measure-preserving map. -/
theorem isDissociated_comp_iff {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P)
    {X : ℕ → ℕ → Ω → S} (hX : ∀ i j, Measurable (X i j)) :
    IsDissociated (fun i j ω' ↦ X i j (π ω')) P' ↔ IsDissociated X P := by
  constructor
  · intro h a b
    have hM1 : (⨆ (t : ℕ × ℕ) (_ : t.1 < a ∧ t.2 < b),
        MeasurableSpace.comap (X t.1 t.2) inferInstance) ≤ m :=
      iSup₂_le fun t _ ↦ (hX t.1 t.2).comap_le
    have hM2 : (⨆ (t : ℕ × ℕ) (_ : a ≤ t.1 ∧ b ≤ t.2),
        MeasurableSpace.comap (X t.1 t.2) inferInstance) ≤ m :=
      iSup₂_le fun t _ ↦ (hX t.1 t.2).comap_le
    have h' := h a b
    rw [dissociatedField_comp_eq_comap (π := π) (X := X) (fun t : ℕ × ℕ ↦ t.1 < a ∧ t.2 < b),
      dissociatedField_comp_eq_comap (π := π) (X := X) (fun t : ℕ × ℕ ↦ a ≤ t.1 ∧ b ≤ t.2)] at h'
    rw [← hπ.map_eq]
    exact (indep_comap_iff_of_map hπ.measurable hM1 hM2).1 h'
  · intro h a b
    have hM1 : (⨆ (t : ℕ × ℕ) (_ : t.1 < a ∧ t.2 < b),
        MeasurableSpace.comap (X t.1 t.2) inferInstance) ≤ m :=
      iSup₂_le fun t _ ↦ (hX t.1 t.2).comap_le
    have hM2 : (⨆ (t : ℕ × ℕ) (_ : a ≤ t.1 ∧ b ≤ t.2),
        MeasurableSpace.comap (X t.1 t.2) inferInstance) ≤ m :=
      iSup₂_le fun t _ ↦ (hX t.1 t.2).comap_le
    rw [dissociatedField_comp_eq_comap (π := π) (X := X) (fun t : ℕ × ℕ ↦ t.1 < a ∧ t.2 < b),
      dissociatedField_comp_eq_comap (π := π) (X := X) (fun t : ℕ × ℕ ↦ a ≤ t.1 ∧ b ≤ t.2)]
    exact (indep_comap_iff_of_map hπ.measurable hM1 hM2).2 (by rw [hπ.map_eq]; exact h a b)

/-- The conditional expectation given a pulled-back σ-field is the pull-back of the conditional
expectation. -/
theorem condExp_comp_ae_eq {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) (h𝓖 : 𝓖 ≤ m)
    [IsFiniteMeasure P'] {Y : Ω → ℝ} (hY : Integrable Y P) :
    P'[fun ω' ↦ Y (π ω') | 𝓖.comap π] =ᵐ[P'] fun ω' ↦ (P[Y | 𝓖]) (π ω') := by
  have hPfin : IsFiniteMeasure P :=
    hπ.map_eq ▸ (inferInstance : IsFiniteMeasure (P'.map π))
  have hle : 𝓖.comap π ≤ m' :=
    (MeasurableSpace.comap_mono h𝓖).trans hπ.measurable.comap_le
  have hf : Integrable (fun ω' ↦ Y (π ω')) P' := hπ.integrable_comp_of_integrable hY
  have hg_int : Integrable (fun ω' ↦ (P[Y | 𝓖]) (π ω')) P' :=
    hπ.integrable_comp_of_integrable (integrable_condExp (m := 𝓖))
  have hgm : AEStronglyMeasurable[𝓖.comap π] (fun ω' ↦ (P[Y | 𝓖]) (π ω')) P' := by
    have hsm : StronglyMeasurable[𝓖.comap π] (fun ω' ↦ (P[Y | 𝓖]) (π ω')) := by
      simpa only [Function.comp_def] using
        (MeasureTheory.stronglyMeasurable_condExp (m := 𝓖) (m₀ := m) (μ := P) (f := Y)).comp_measurable
          (comap_measurable (m := 𝓖) π)
    exact hsm.aestronglyMeasurable
  have hmap_int : ∀ (f : Ω → ℝ), AEStronglyMeasurable f P → ∀ A : Set Ω, MeasurableSet A →
      ∫ ω' in π ⁻¹' A, f (π ω') ∂P' = ∫ ω in A, f ω ∂P := by
    intro f hf0 A hA
    have hf' : AEStronglyMeasurable f (P'.map π) := by rwa [hπ.map_eq]
    rw [← hπ.map_eq]
    exact (setIntegral_map hA hf' hπ.measurable.aemeasurable).symm
  have hg_eq : ∀ s : Set Ω', MeasurableSet[𝓖.comap π] s → P' s < ∞ →
      ∫ ω' in s, (fun ω' ↦ (P[Y | 𝓖]) (π ω')) ω' ∂P' =
        ∫ ω' in s, (fun ω' ↦ Y (π ω')) ω' ∂P' := by
    intro s hs _
    rcases hs with ⟨A, hA, rfl⟩
    have hsm_eq : StronglyMeasurable[m] (P[Y | 𝓖]) :=
      (MeasureTheory.stronglyMeasurable_condExp (m := 𝓖) (m₀ := m) (μ := P) (f := Y)).mono h𝓖
    rw [hmap_int (P[Y | 𝓖]) hsm_eq.aestronglyMeasurable A (h𝓖 A hA),
      hmap_int Y hY.aestronglyMeasurable A (h𝓖 A hA)]
    exact setIntegral_condExp h𝓖 hY hA
  exact (ae_eq_condExp_of_forall_setIntegral_eq hle hf
    (fun _ _ _ ↦ hg_int.integrableOn) hg_eq hgm).symm

end Extension

end Kallenberg.Internal.Exchangeability
