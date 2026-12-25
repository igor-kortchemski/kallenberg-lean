/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Measure.Definitions
public import Kallenberg.Internal.Conditioning.ConditionalIndependence

/-! # Auxiliary results ([kallenberg2021], 8.9, 8.11, 8.12, 8.14)

Lemmas for the proofs of the statements of `Kallenberg.Conditioning.Basic`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace Kallenberg.Internal.Conditioning

variable {Ω : Type*} {𝓕 𝓖 𝓗 : MeasurableSpace Ω} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- [kallenberg2021], Corollary 8.11(i). -/
theorem condIndepField_iff_sup_right (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ) (h𝓗 : 𝓗 ≤ mΩ) :
    CondIndepField 𝓖 𝓕 𝓗 P ↔ CondIndepField 𝓖 𝓕 (𝓖 ⊔ 𝓗) P := by
  rw [condIndepField_comm (𝓕 := 𝓕) (𝓗 := 𝓗),
    condIndepField_comm (𝓕 := 𝓕) (𝓗 := 𝓖 ⊔ 𝓗),
    condIndepField_iff_condExp_sup_ae_eq h𝓗 h𝓖 h𝓕,
    condIndepField_iff_condExp_sup_ae_eq (sup_le h𝓖 h𝓗) h𝓖 h𝓕]
  simp only [sup_comm, sup_left_idem]

omit [IsProbabilityMeasure P] in
/-- An event whose indicator agrees with a `𝓖`-measurable conditional probability has a
`𝓖`-measurable almost-everywhere representative. -/
private theorem exists_measurableSet_ae_eq_of_indicator_ae_eq_condExp {A : Set Ω}
    (h : A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] P⟦A | 𝓖⟧) :
    ∃ B, MeasurableSet[𝓖] B ∧ A =ᵐ[P] B := by
  refine ⟨{ω | (P⟦A | 𝓖⟧) ω = 1}, stronglyMeasurable_condExp.measurable (measurableSet_singleton 1), ?_⟩
  filter_upwards [h] with ω hω
  by_cases hA : ω ∈ A
  · simp only [Set.indicator_of_mem hA] at hω
    simp [hA, ← hω]
  · simp only [Set.indicator_of_notMem hA] at hω
    simp [hA, ← hω]

/-- [kallenberg2021], Corollary 8.11(ii), with the completion by all null sets of the sample space.
-/
theorem condIndepField_self_iff_le_completionWithin (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ) :
    CondIndepField 𝓖 𝓕 𝓕 P ↔ 𝓕 ≤ P.completionWithin 𝓖 h𝓖 := by
  have hsup : 𝓕 ⊔ 𝓖 ≤ mΩ := sup_le h𝓕 h𝓖
  constructor
  · intro h A hA
    have hcond := (condIndepField_iff_condExp_sup_ae_eq h𝓕 h𝓖 h𝓕).1 h A hA
    rw [condExp_of_stronglyMeasurable hsup
      ((stronglyMeasurable_const (b := (1 : ℝ))).indicator ((le_sup_left : 𝓕 ≤ 𝓕 ⊔ 𝓖) A hA))
      (integrable_indicator_one (h𝓕 A hA))] at hcond
    exact exists_measurableSet_ae_eq_of_indicator_ae_eq_condExp hcond
  · intro h
    apply (condIndepField_iff_condExp_sup_ae_eq h𝓕 h𝓖 h𝓕).2
    intro A hA
    obtain ⟨B, hB, hAB⟩ := h A hA
    have hind : A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] B.indicator (fun _ ↦ (1 : ℝ)) :=
      indicator_ae_eq_of_ae_eq_set hAB
    rw [condExp_of_stronglyMeasurable hsup
      ((stronglyMeasurable_const (b := (1 : ℝ))).indicator ((le_sup_left : 𝓕 ≤ 𝓕 ⊔ 𝓖) A hA))
      (integrable_indicator_one (h𝓕 A hA))]
    calc
      A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] B.indicator (fun _ ↦ (1 : ℝ)) := hind
      _ = P⟦B | 𝓖⟧ := (condExp_of_stronglyMeasurable h𝓖
        ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hB)
        (integrable_indicator_one (h𝓖 B hB))).symm
      _ =ᵐ[P] P⟦A | 𝓖⟧ := (condExp_congr_ae hind).symm

omit [IsProbabilityMeasure P] in
/-- Equality of integrals on an increasing sequence of σ-fields extends to their supremum. -/
private theorem setIntegral_eq_of_forall_measurableSet_iSup {𝓑 : ℕ → MeasurableSpace Ω}
    (hmono : Monotone 𝓑) (h𝓑 : ∀ n, 𝓑 n ≤ mΩ) {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P)
    (h : ∀ n A, MeasurableSet[𝓑 n] A → ∫ ω in A, f ω ∂P = ∫ ω in A, g ω ∂P)
    {A : Set Ω} (hA : MeasurableSet[⨆ n, 𝓑 n] A) :
    ∫ ω in A, f ω ∂P = ∫ ω in A, g ω ∂P := by
  have hle : ⨆ n, 𝓑 n ≤ mΩ := iSup_le h𝓑
  have huniv : ∫ ω, f ω ∂P = ∫ ω, g ω ∂P := by
    simpa using h 0 Set.univ MeasurableSet.univ
  have hpi : IsPiSystem {A | ∃ n, MeasurableSet[𝓑 n] A} := by
    rintro A ⟨n, hn⟩ B ⟨k, hk⟩ _
    rcases le_total n k with hnk | hkn
    · exact ⟨k, (hmono hnk A hn).inter hk⟩
    · exact ⟨n, hn.inter (hmono hkn B hk)⟩
  induction A, hA using MeasurableSpace.induction_on_inter
    (MeasurableSpace.measurableSpace_iSup_eq 𝓑) hpi with
  | empty => simp
  | basic A hA =>
    obtain ⟨n, hn⟩ := hA
    exact h n A hn
  | compl A hA ih =>
    rw [setIntegral_compl (hle A hA) hf, setIntegral_compl (hle A hA) hg, ih, huniv]
  | iUnion A hd hA ih =>
    rw [integral_iUnion (fun i ↦ hle _ (hA i)) hd hf.integrableOn,
      integral_iUnion (fun i ↦ hle _ (hA i)) hd hg.integrableOn]
    exact tsum_congr ih

/-- [kallenberg2021], Theorem 8.12, the chain rule; the fields are indexed from `0`. -/
theorem condIndepField_iSup_iff {𝓐 : ℕ → MeasurableSpace Ω} (h𝓖 : 𝓖 ≤ mΩ) (h𝓗 : 𝓗 ≤ mΩ)
    (h𝓐 : ∀ n, 𝓐 n ≤ mΩ) :
    CondIndepField 𝓖 𝓗 (⨆ n, 𝓐 n) P ↔
      ∀ n, CondIndepField (𝓖 ⊔ ⨆ k < n, 𝓐 k) 𝓗 (𝓐 n) P := by
  let 𝓑 : ℕ → MeasurableSpace Ω := fun n ↦ 𝓖 ⊔ ⨆ k < n, 𝓐 k
  have h𝓑 (n : ℕ) : 𝓑 n ≤ mΩ := by
    exact sup_le h𝓖 (iSup_le fun k ↦ iSup_le fun _ ↦ h𝓐 k)
  have h𝓑_zero : 𝓑 0 = 𝓖 := by simp [𝓑]
  have h𝓑_succ (n : ℕ) : 𝓑 (n + 1) = 𝓑 n ⊔ 𝓐 n := by
    simp only [𝓑, Nat.iSup_lt_succ, sup_assoc]
  have h𝓑_mono : Monotone 𝓑 := by
    intro n m hnm
    refine sup_le le_sup_left ?_
    refine iSup_le fun k ↦ iSup_le fun hk ↦ ?_
    exact (le_iSup_of_le k (le_iSup (fun _ : k < m ↦ 𝓐 k) (hk.trans_le hnm))).trans le_sup_right
  have h𝓑_top : (⨆ n, 𝓑 n) = (⨆ n, 𝓐 n) ⊔ 𝓖 := by
    apply le_antisymm
    · refine iSup_le fun n ↦ sup_le le_sup_right ?_
      exact iSup_le fun k ↦ iSup_le fun _ ↦ (le_iSup 𝓐 k).trans le_sup_left
    · refine sup_le (iSup_le fun n ↦ ?_) ?_
      · refine le_iSup_of_le (n + 1) ?_
        rw [h𝓑_succ]
        exact le_sup_right
      · exact le_iSup_of_le 0 (by rw [h𝓑_zero])
  have h𝓑_le_top (n : ℕ) : 𝓑 n ≤ (⨆ n, 𝓐 n) ⊔ 𝓖 :=
    (le_iSup 𝓑 n).trans h𝓑_top.le
  have h𝓖_le_𝓑 (n : ℕ) : 𝓖 ≤ 𝓑 n := le_sup_left
  constructor
  · intro h
    have hglobal : ∀ E, MeasurableSet[𝓗] E →
        P⟦E | (⨆ n, 𝓐 n) ⊔ 𝓖⟧ =ᵐ[P] P⟦E | 𝓖⟧ :=
      (condIndepField_iff_condExp_sup_ae_eq (iSup_le h𝓐) h𝓖 h𝓗).1
        (condIndepField_comm.1 h)
    have hstage (n : ℕ) (E : Set Ω) (hE : MeasurableSet[𝓗] E) :
        P⟦E | 𝓑 n⟧ =ᵐ[P] P⟦E | 𝓖⟧ := by
      calc
        P⟦E | 𝓑 n⟧ =ᵐ[P] P[P⟦E | (⨆ n, 𝓐 n) ⊔ 𝓖⟧ | 𝓑 n] :=
          (condExp_condExp_of_le (h𝓑_le_top n) (sup_le (iSup_le h𝓐) h𝓖)).symm
        _ =ᵐ[P] P[P⟦E | 𝓖⟧ | 𝓑 n] := condExp_congr_ae (hglobal E hE)
        _ =ᵐ[P] P⟦E | 𝓖⟧ := condExp_of_aestronglyMeasurable' (h𝓑 n)
          (stronglyMeasurable_condExp.mono (h𝓖_le_𝓑 n)).aestronglyMeasurable integrable_condExp
    intro n
    rw [condIndepField_comm (𝓕 := 𝓗) (𝓗 := 𝓐 n)]
    apply (condIndepField_iff_condExp_sup_ae_eq (h𝓐 n) (h𝓑 n) h𝓗).2
    intro E hE
    have hsucc : 𝓐 n ⊔ 𝓑 n = 𝓑 (n + 1) := by rw [h𝓑_succ, sup_comm]
    rw [hsucc]
    exact (hstage (n + 1) E hE).trans (hstage n E hE).symm
  · intro h
    have hstep (n : ℕ) (E : Set Ω) (hE : MeasurableSet[𝓗] E) :
        P⟦E | 𝓑 (n + 1)⟧ =ᵐ[P] P⟦E | 𝓑 n⟧ := by
      have hcond := (condIndepField_iff_condExp_sup_ae_eq (h𝓐 n) (h𝓑 n) h𝓗).1
        ((condIndepField_comm (𝓕 := 𝓗) (𝓗 := 𝓐 n)).1 (h n)) E hE
      have hsucc : 𝓐 n ⊔ 𝓑 n = 𝓑 (n + 1) := by rw [h𝓑_succ, sup_comm]
      rwa [hsucc] at hcond
    have hall (n : ℕ) (E : Set Ω) (hE : MeasurableSet[𝓗] E) :
        P⟦E | 𝓑 n⟧ =ᵐ[P] P⟦E | 𝓖⟧ := by
      induction n with
      | zero => rw [h𝓑_zero]
      | succ n ih => exact (hstep n E hE).trans ih
    rw [condIndepField_comm (𝓕 := 𝓗) (𝓗 := ⨆ n, 𝓐 n)]
    apply (condIndepField_iff_condExp_sup_ae_eq (iSup_le h𝓐) h𝓖 h𝓗).2
    intro E hE
    rw [← h𝓑_top]
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq (iSup_le h𝓑)
      (integrable_indicator_one (h𝓗 E hE)) (fun _ _ _ ↦ integrable_condExp.integrableOn)
      (fun C hC _ ↦ ?_) (stronglyMeasurable_condExp.mono ?_).aestronglyMeasurable
    · exact setIntegral_eq_of_forall_measurableSet_iSup h𝓑_mono h𝓑 integrable_condExp
        (integrable_indicator_one (h𝓗 E hE)) (fun n A hA ↦ by
          calc
            ∫ ω in A, (P⟦E | 𝓖⟧) ω ∂P = ∫ ω in A, (P⟦E | 𝓑 n⟧) ω ∂P :=
              setIntegral_congr_ae (h𝓑 n A hA) ((hall n E hE).symm.mono fun ω hω _ ↦ hω)
            _ = ∫ ω in A, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂P := by
              rw [setIntegral_condExp (h𝓑 n) (integrable_indicator_one (h𝓗 E hE)) hA]
        ) hC
    · exact h𝓑_zero ▸ le_iSup 𝓑 0

/-- [kallenberg2021], Theorem 8.12, the case of two fields. -/
theorem condIndepField_sup_iff {𝓕' : MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ mΩ) (h𝓕' : 𝓕' ≤ mΩ)
    (h𝓖 : 𝓖 ≤ mΩ) (h𝓗 : 𝓗 ≤ mΩ) :
    CondIndepField 𝓖 𝓗 (𝓕 ⊔ 𝓕') P ↔
      CondIndepField 𝓖 𝓗 𝓕 P ∧ CondIndepField (𝓖 ⊔ 𝓕) 𝓗 𝓕' P := by
  have htop : (𝓕 ⊔ 𝓕') ⊔ 𝓖 ≤ mΩ := sup_le (sup_le h𝓕 h𝓕') h𝓖
  have h𝓖𝓕 : 𝓖 ⊔ 𝓕 ≤ mΩ := sup_le h𝓖 h𝓕
  have hle : 𝓖 ⊔ 𝓕 ≤ (𝓕 ⊔ 𝓕') ⊔ 𝓖 :=
    sup_le le_sup_right ((le_sup_left : 𝓕 ≤ 𝓕 ⊔ 𝓕').trans le_sup_left)
  have hfield : 𝓕' ⊔ (𝓖 ⊔ 𝓕) = (𝓕 ⊔ 𝓕') ⊔ 𝓖 := by ac_rfl
  constructor
  · intro h
    have hglobal : ∀ E, MeasurableSet[𝓗] E →
        P⟦E | (𝓕 ⊔ 𝓕') ⊔ 𝓖⟧ =ᵐ[P] P⟦E | 𝓖⟧ :=
      (condIndepField_iff_condExp_sup_ae_eq (sup_le h𝓕 h𝓕') h𝓖 h𝓗).1
        (condIndepField_comm.1 h)
    refine ⟨condIndepField_mono le_rfl le_sup_left h, ?_⟩
    rw [condIndepField_comm (𝓕 := 𝓗) (𝓗 := 𝓕')]
    apply (condIndepField_iff_condExp_sup_ae_eq h𝓕' h𝓖𝓕 h𝓗).2
    intro E hE
    have hstage : P⟦E | 𝓖 ⊔ 𝓕⟧ =ᵐ[P] P⟦E | 𝓖⟧ := by
      calc
        P⟦E | 𝓖 ⊔ 𝓕⟧ =ᵐ[P] P[P⟦E | (𝓕 ⊔ 𝓕') ⊔ 𝓖⟧ | 𝓖 ⊔ 𝓕] :=
          (condExp_condExp_of_le hle htop).symm
        _ =ᵐ[P] P[P⟦E | 𝓖⟧ | 𝓖 ⊔ 𝓕] := condExp_congr_ae (hglobal E hE)
        _ =ᵐ[P] P⟦E | 𝓖⟧ := condExp_of_aestronglyMeasurable' h𝓖𝓕
          (stronglyMeasurable_condExp.mono (le_sup_left : 𝓖 ≤ 𝓖 ⊔ 𝓕)).aestronglyMeasurable
          integrable_condExp
    rw [hfield]
    exact (hglobal E hE).trans hstage.symm
  · rintro ⟨h₁, h₂⟩
    have hstage₁ : ∀ E, MeasurableSet[𝓗] E →
        P⟦E | 𝓖 ⊔ 𝓕⟧ =ᵐ[P] P⟦E | 𝓖⟧ := by
      intro E hE
      have hcond := (condIndepField_iff_condExp_sup_ae_eq h𝓕 h𝓖 h𝓗).1
        ((condIndepField_comm (𝓕 := 𝓗) (𝓗 := 𝓕)).1 h₁) E hE
      simpa only [sup_comm] using hcond
    have hstage₂ : ∀ E, MeasurableSet[𝓗] E →
        P⟦E | 𝓕' ⊔ (𝓖 ⊔ 𝓕)⟧ =ᵐ[P] P⟦E | 𝓖 ⊔ 𝓕⟧ :=
      (condIndepField_iff_condExp_sup_ae_eq h𝓕' h𝓖𝓕 h𝓗).1
        ((condIndepField_comm (𝓕 := 𝓗) (𝓗 := 𝓕')).1 h₂)
    rw [condIndepField_comm (𝓕 := 𝓗) (𝓗 := 𝓕 ⊔ 𝓕')]
    apply (condIndepField_iff_condExp_sup_ae_eq (sup_le h𝓕 h𝓕') h𝓖 h𝓗).2
    intro E hE
    rw [← hfield]
    exact (hstage₂ E hE).trans (hstage₁ E hE)

/-- Dominated convergence for two conditioning fields when the finite-stage conditional
expectations agree almost everywhere. -/
private theorem condExp_ae_eq_of_dominated_convergence_two_fields {m₁ m₂ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) {fs : ℕ → Ω → ℝ} {Y : Ω → ℝ}
    (hfs_int : ∀ n, Integrable (fs n) P)
    (hfs : ∀ᵐ ω ∂P, Tendsto (fun n ↦ fs n ω) atTop (𝓝 (Y ω))) (bound : Ω → ℝ)
    (hbound_int : Integrable bound P) (hfs_bound : ∀ n, ∀ᵐ ω ∂P, ‖fs n ω‖ ≤ bound ω)
    (hfg : ∀ n, P[fs n | m₁] =ᵐ[P] P[fs n | m₂]) : P[Y | m₁] =ᵐ[P] P[Y | m₂] := by
  have hlim₁ : Tendsto (fun n ↦ condExpL1 hm₁ P (fs n)) atTop (𝓝 (condExpL1 hm₁ P Y)) :=
    tendsto_condExpL1_of_dominated_convergence hm₁ bound (fun n ↦ (hfs_int n).1)
      hbound_int hfs_bound hfs
  have hlim₂ : Tendsto (fun n ↦ condExpL1 hm₂ P (fs n)) atTop (𝓝 (condExpL1 hm₂ P Y)) :=
    tendsto_condExpL1_of_dominated_convergence hm₂ bound (fun n ↦ (hfs_int n).1)
      hbound_int hfs_bound hfs
  have hn : ∀ n, condExpL1 hm₁ P (fs n) = condExpL1 hm₂ P (fs n) := by
    intro n
    ext1
    exact (condExp_ae_eq_condExpL1 hm₁ (fs n)).symm.trans
      ((hfg n).trans (condExp_ae_eq_condExpL1 hm₂ (fs n)))
  refine (condExp_ae_eq_condExpL1 hm₁ Y).trans
    ((condExp_ae_eq_condExpL1 hm₂ Y).trans ?_).symm
  rw [← Lp.ext_iff]
  exact tendsto_nhds_unique_of_eventuallyEq hlim₂ hlim₁
    (Eventually.of_forall fun n ↦ (hn n).symm)

/-- Conditional expectation given `𝓕` agrees with that given `𝓕 ⊓ 𝓖` on `𝓖`-simple
functions when `𝓕` and `𝓖` are conditionally independent given their intersection. -/
private theorem condExp_inf_eq_simpleFunc (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ)
    (h : CondIndepField (𝓕 ⊓ 𝓖) 𝓕 𝓖 P) (f : @SimpleFunc Ω 𝓖 ℝ) :
    P[⇑f | 𝓕] =ᵐ[P] P[⇑f | 𝓕 ⊓ 𝓖] := by
  have h𝓚 : 𝓕 ⊓ 𝓖 ≤ mΩ := inf_le_left.trans h𝓕
  have hind {s : Set Ω} (hs : MeasurableSet[𝓖] s) :
      P⟦s | 𝓕⟧ =ᵐ[P] P⟦s | 𝓕 ⊓ 𝓖⟧ := by
    have hcond := (condIndepField_iff_condExp_sup_ae_eq h𝓕 h𝓚 h𝓖).1 h s hs
    rwa [sup_eq_left.mpr inf_le_left] at hcond
  have hint (g : @SimpleFunc Ω 𝓖 ℝ) : Integrable (⇑g) P := by
    obtain ⟨C, hC⟩ := @SimpleFunc.exists_forall_norm_le Ω ℝ 𝓖 _ g
    exact Integrable.of_bound (g.stronglyMeasurable.mono h𝓖).aestronglyMeasurable C
      (Eventually.of_forall hC)
  induction f using SimpleFunc.induction with
  | @const c s hs =>
    have h₁ := hind hs
    have h₁c : c • P⟦s | 𝓕⟧ =ᵐ[P] c • P⟦s | 𝓕 ⊓ 𝓖⟧ :=
      h₁.mono fun ω hω ↦ by simp only [Pi.smul_apply, hω]
    have heq : s.indicator (fun _ ↦ c) = c • s.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [hω]
    change P[s.indicator (fun _ ↦ c) | 𝓕] =ᵐ[P] P[s.indicator (fun _ ↦ c) | 𝓕 ⊓ 𝓖]
    rw [heq]
    exact (condExp_smul c (s.indicator fun _ ↦ (1 : ℝ)) 𝓕).trans
      (h₁c.trans (condExp_smul c (s.indicator fun _ ↦ (1 : ℝ)) (𝓕 ⊓ 𝓖)).symm)
  | @add f g hfg ihf ihg =>
    exact (condExp_add (hint f) (hint g) 𝓕).trans
      ((ihf.add ihg).trans (condExp_add (hint f) (hint g) (𝓕 ⊓ 𝓖)).symm)

/-- Conditional expectation given `𝓕` agrees with that given `𝓕 ⊓ 𝓖` on bounded
`𝓖`-measurable functions under conditional independence given the intersection. -/
private theorem condExp_inf_eq_bounded (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ)
    (h : CondIndepField (𝓕 ⊓ 𝓖) 𝓕 𝓖 P) {Y : Ω → ℝ} (hY : StronglyMeasurable[𝓖] Y)
    {c : ℝ} (hc : 0 ≤ c) (hY_bound : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ c) :
    P[Y | 𝓕] =ᵐ[P] P[Y | 𝓕 ⊓ 𝓖] := by
  let fs := hY.approxBounded c
  have hfs_int (n : ℕ) : Integrable (fs n : Ω → ℝ) P :=
    Integrable.of_bound ((fs n).stronglyMeasurable.mono h𝓖).aestronglyMeasurable c
      (Eventually.of_forall (hY.norm_approxBounded_le hc n))
  exact condExp_ae_eq_of_dominated_convergence_two_fields h𝓕 (inf_le_left.trans h𝓕)
    hfs_int (hY.tendsto_approxBounded_ae hY_bound) (fun _ ↦ c) (integrable_const c)
    (fun n ↦ Eventually.of_forall (hY.norm_approxBounded_le hc n))
    (fun n ↦ condExp_inf_eq_simpleFunc h𝓕 h𝓖 h (fs n))

/-- Conditional expectation given `𝓕` agrees with that given `𝓕 ⊓ 𝓖` on integrable
`𝓖`-measurable functions under conditional independence given the intersection. -/
private theorem condExp_inf_eq_of_stronglyMeasurable (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ)
    (h : CondIndepField (𝓕 ⊓ 𝓖) 𝓕 𝓖 P) {Y : Ω → ℝ} (hY : StronglyMeasurable[𝓖] Y)
    (hY_int : Integrable Y P) : P[Y | 𝓕] =ᵐ[P] P[Y | 𝓕 ⊓ 𝓖] := by
  let fs : ℕ → Ω → ℝ := fun n ↦ {ω | |Y ω| ≤ (n : ℝ)}.indicator Y
  have hset (n : ℕ) : MeasurableSet[𝓖] {ω | |Y ω| ≤ (n : ℝ)} := by
    change MeasurableSet[𝓖] ((fun ω ↦ |Y ω|) ⁻¹' Set.Iic (n : ℝ))
    simpa only [Real.norm_eq_abs] using hY.norm.measurable measurableSet_Iic
  have hfs_meas (n : ℕ) : StronglyMeasurable[𝓖] (fs n) := hY.indicator (hset n)
  have hfs_int (n : ℕ) : Integrable (fs n) P := hY_int.indicator (h𝓖 _ (hset n))
  have hfs_bound_nat (n : ℕ) : ∀ᵐ ω ∂P, ‖fs n ω‖ ≤ (n : ℝ) := by
    filter_upwards with ω
    by_cases hω : |Y ω| ≤ (n : ℝ) <;> simp [fs, hω, Real.norm_eq_abs, Nat.cast_nonneg n]
  have hfs_bound (n : ℕ) : ∀ᵐ ω ∂P, ‖fs n ω‖ ≤ |Y ω| := by
    filter_upwards with ω
    by_cases hω : |Y ω| ≤ (n : ℝ) <;> simp [fs, hω, Real.norm_eq_abs]
  have hfs_lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ fs n ω) atTop (𝓝 (Y ω)) := by
    filter_upwards with ω
    obtain ⟨N, hN⟩ := exists_nat_ge |Y ω|
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hnorm : |Y ω| ≤ (n : ℝ) := hN.trans (Nat.cast_le.2 hn)
    simp [fs, hnorm]
  exact condExp_ae_eq_of_dominated_convergence_two_fields h𝓕 (inf_le_left.trans h𝓕)
    hfs_int hfs_lim (fun ω ↦ |Y ω|) hY_int.abs hfs_bound (fun n ↦
      condExp_inf_eq_bounded h𝓕 h𝓖 h (hfs_meas n) (Nat.cast_nonneg n) (hfs_bound_nat n))

/-- [kallenberg2021], Corollary 8.14: both products of the conditional expectations are the
conditional expectation given `𝓕 ∩ 𝓖`, on all of `L¹`, iff `𝓕` and `𝓖` are conditionally independent
given `𝓕 ∩ 𝓖`. -/
theorem condExp_comm_iff_condIndepField_inf (h𝓕 : 𝓕 ≤ mΩ) (h𝓖 : 𝓖 ≤ mΩ) :
    (∀ ξ : Ω → ℝ, Integrable ξ P →
      P[P[ξ | 𝓖] | 𝓕] =ᵐ[P] P[ξ | 𝓕 ⊓ 𝓖] ∧ P[P[ξ | 𝓕] | 𝓖] =ᵐ[P] P[ξ | 𝓕 ⊓ 𝓖]) ↔
      CondIndepField (𝓕 ⊓ 𝓖) 𝓕 𝓖 P := by
  have h𝓚 : 𝓕 ⊓ 𝓖 ≤ mΩ := inf_le_left.trans h𝓕
  constructor
  · intro h
    apply (condIndepField_iff_condExp_sup_ae_eq h𝓕 h𝓚 h𝓖).2
    intro B hB
    rw [sup_eq_left.mpr inf_le_left]
    have hcond := (h (B.indicator fun _ ↦ (1 : ℝ))
      (integrable_indicator_one (h𝓖 B hB))).1
    rwa [condExp_of_stronglyMeasurable h𝓖
      ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hB)
      (integrable_indicator_one (h𝓖 B hB))] at hcond
  · intro h ξ hξ
    constructor
    · exact (condExp_inf_eq_of_stronglyMeasurable h𝓕 h𝓖 h stronglyMeasurable_condExp
        integrable_condExp).trans (condExp_condExp_of_le inf_le_right h𝓖)
    · have hsymm : CondIndepField (𝓖 ⊓ 𝓕) 𝓖 𝓕 P := by
        simpa only [inf_comm] using condIndepField_comm.1 h
      have hcond : P[P[ξ | 𝓕] | 𝓖] =ᵐ[P] P[ξ | 𝓖 ⊓ 𝓕] :=
        (condExp_inf_eq_of_stronglyMeasurable (𝓕 := 𝓖) (𝓖 := 𝓕) (Y := P[ξ | 𝓕]) h𝓖 h𝓕 hsymm
          stronglyMeasurable_condExp integrable_condExp).trans
            (condExp_condExp_of_le (f := ξ) (inf_le_right : 𝓖 ⊓ 𝓕 ≤ 𝓕) h𝓕)
      simpa only [inf_comm] using hcond

end Kallenberg.Internal.Conditioning
