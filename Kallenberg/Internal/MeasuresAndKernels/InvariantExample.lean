/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

import Kallenberg.Invariance.Disintegration
public import Kallenberg.Kernel.DefinitionsSectionProduct

/-! # Auxiliary results

Equivariance almost everywhere, and an invariant product whose kernel is not equivariant.

Lemmas for the proofs of the statements of `Kallenberg.Invariance.InvariantKernelProducts`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MeasureTheory.Measure ProbabilityTheory.Kernel
open scoped ENNReal

namespace Kallenberg.Internal.MeasuresAndKernels

/-- Joint invariance of the product of an invariant measure and of a kernel that is equivariant
almost everywhere. -/
theorem smulInvariantMeasure_of_isSectionProduct_of_ae_equivariant {G S T : Type*} [SMul G S] [SMul G T]
    [MeasurableSpace S] [MeasurableSpace T] [MeasurableConstSMul G S] [MeasurableConstSMul G T]
    {ν : Measure S} [SMulInvariantMeasure G S ν] {κ : Kernel S T} {P : Measure (S × T)} (hP : IsSectionProduct ν κ P)
    (h : ∀ r : G, ∀ᵐ s ∂ν, κ (r • s) = (κ s).map (r • ·)) :
    SMulInvariantMeasure G (S × T) P := by
  refine ⟨fun r C hC ↦ ?_⟩
  have hS : Measurable (fun s : S ↦ r • s) := measurable_const_smul r
  have hT : Measurable (fun s : T ↦ r • s) := measurable_const_smul r
  have hmp : MeasurePreserving (fun s : S ↦ r • s) ν ν := measurePreserving_smul r ν
  have hST : Measurable (fun x : S × T ↦ r • x) := (hS.comp measurable_fst).prodMk (hT.comp measurable_snd)
  rw [hP.apply_eq_lintegral hC, hP.apply_eq_lintegral (hST hC)]
  have ha := hP.aemeasurable hC
  calc _ = ∫⁻ s, κ (r • s) (Prod.mk (r • s) ⁻¹' C) ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [h r] with s hs
        rw [hs, Measure.map_apply hT (measurable_prodMk_left hC)]
        rfl
    _ = _ := by
        conv_rhs => rw [← hmp.map_eq]
        rw [lintegral_map' (by rw [hmp.map_eq]; exact ha) hS.aemeasurable]

namespace InvariantExample

section B

variable {S : Type} [TopologicalSpace S] [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

variable (S) in
private abbrev Y : Type := ℕ → TopologicalSpace.countableBasis S → Bool

private instance countable_countableBasis_coe : Countable (TopologicalSpace.countableBasis S) := (TopologicalSpace.countable_countableBasis S).to_subtype

variable (S) in
private def R : Set (S × Y S) := {p | ∀ n, ∃ k, p.2 n k = true ∧ p.1 ∈ k.1}

private theorem measurableSet_codeRel : MeasurableSet (R S) := by
  have : R S = ⋂ n, ⋃ k, {p : S × Y S | p.2 n k = true} ∩ Prod.fst ⁻¹' k.1 := by
    ext p; simp [R]
  rw [this]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun k ↦ ?_
  refine MeasurableSet.inter ?_ (measurable_fst (TopologicalSpace.isOpen_of_mem_countableBasis k.2).measurableSet)
  exact measurableSet_eq_fun (by fun_prop) measurable_const

omit [BorelSpace S] in
private theorem exists_code (ν : Measure S) [OuterRegular ν] {N : Set S} (hN : ν N = 0) :
    ∃ y : Y S, (∀ s ∈ N, (s, y) ∈ R S) ∧ ν {s | (s, y) ∈ R S} = 0 := by
  classical
  have h (n : ℕ) : ∃ U ⊇ N, IsOpen U ∧ ν U < ((n : ℝ≥0∞) + 1)⁻¹ := by
    refine N.exists_isOpen_lt_of_lt _ ?_
    rw [hN]; simp
  choose U hU hUo hUl using h
  refine ⟨fun n k ↦ decide (k.1 ⊆ U n), fun s hs n ↦ ?_, ?_⟩
  · obtain ⟨V, hV, hsV, hVU⟩ := (TopologicalSpace.isBasis_countableBasis S).exists_subset_of_mem_open (hU n hs) (hUo n)
    exact ⟨⟨V, hV⟩, by simpa using hVU, hsV⟩
  · refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (a := (ε : ℝ≥0∞)) (by simpa using hε.ne')
    rw [zero_add]
    refine le_trans (measure_mono ?_) ((hUl n).le.trans (le_trans ?_ hn.le))
    · intro s hs
      obtain ⟨k, hk, hsk⟩ := hs n
      exact (by simpa using hk : k.1 ⊆ U n) hsk
    · exact ENNReal.inv_le_inv.2 le_self_add

omit [TopologicalSpace S] [SecondCountableTopology S] [BorelSpace S] in
private theorem exists_wellOrder_null (ν : Measure S) (hν : ν univ ≠ 0) :
    ∃ D : Set S, ν D ≠ 0 ∧ ∀ s ∈ D, ν {t | t ∈ D ∧ WellOrderingRel t s} = 0 := by
  by_cases h : ∃ a, ν {t | WellOrderingRel t a} ≠ 0
  · obtain ⟨a, ha, hmin⟩ := (WellOrderingRel.isWellOrder (α := S)).wf.has_min {a | ν {t | WellOrderingRel t a} ≠ 0} h
    refine ⟨_, ha, fun s hs ↦ ?_⟩
    by_contra h'
    refine hmin s (fun h0 ↦ h' (measure_mono_null (fun t ht ↦ ht.2) h0)) hs
  · push Not at h
    exact ⟨univ, hν, fun s _ ↦ measure_mono_null (fun t ht ↦ ht.2) (h s)⟩

private def V (B : Set (Y S)) : Set S := {s | ∃ y ∈ B, (s, y) ∈ R S}

open Classical in
private noncomputable def codeMeasure (ν : Measure S) : Measure (Y S) :=
  Measure.ofMeasurable (fun B _ ↦ ∞ * ν (V B)) (by simp [V]) (by
    intro f _ _
    have hV : V (⋃ i, f i) = ⋃ i, V (f i) := by
      ext s; simp only [V, mem_iUnion, mem_ofPred_eq]; tauto
    rw [ENNReal.tsum_mul_left, hV]
    by_cases h : ∀ i, ν (V (f i)) = 0
    · simp [h, measure_iUnion_null h]
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [ENNReal.top_mul, ENNReal.top_mul]
      · exact fun h ↦ hi (ENNReal.tsum_eq_zero.1 h i)
      · exact fun h ↦ hi (measure_mono_null (subset_iUnion (fun i ↦ V (f i)) i) h))

omit [BorelSpace S] in
private theorem codeMeasure_apply (ν : Measure S) {B : Set (Y S)} (hB : MeasurableSet B) : codeMeasure ν B = ∞ * ν (V B) :=
  Measure.ofMeasurable_apply _ hB

private theorem ae_measure_section (ν : Measure S) [IsProbabilityMeasure ν] {E : Set (S × Y S)} (hE : MeasurableSet E) :
    NullMeasurableSet {p : S × S | p.2 ∈ V (Prod.mk p.1 ⁻¹' E)} (ν.prod ν) := by
  have hA : MeasurableSet {q : (S × S) × Y S | (q.1.1, q.2) ∈ E ∧ (q.1.2, q.2) ∈ R S} :=
    ((measurable_fst.fst.prodMk measurable_snd) hE).inter ((measurable_fst.snd.prodMk measurable_snd) measurableSet_codeRel)
  convert MeasureTheory.nullMeasurableSet_fst_image_of_standardBorelSpace hA (ν.prod ν) using 1
  ext p; simp [V]

private theorem ae_codeMeasure_eq (ν : Measure S) [IsProbabilityMeasure ν] {E : Set (S × Y S)} (hE : MeasurableSet E) :
    ∃ Q : Set (S × S), MeasurableSet Q ∧ Q =ᵐ[ν.prod ν] {p : S × S | p.2 ∈ V (Prod.mk p.1 ⁻¹' E)} ∧
      ∀ᵐ s ∂ν, ν (Prod.mk s ⁻¹' Q) = ν (V (Prod.mk s ⁻¹' E)) := by
  obtain ⟨Q, -, hQ, hQe⟩ := (ae_measure_section ν hE).exists_measurable_superset_ae_eq
  refine ⟨Q, hQ, hQe, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hQe] with s hs
  exact measure_congr hs

private theorem aemeasurable_codeMeasure (ν : Measure S) [IsProbabilityMeasure ν] {E : Set (S × Y S)} (hE : MeasurableSet E) :
    AEMeasurable (fun s ↦ codeMeasure ν (Prod.mk s ⁻¹' E)) ν := by
  obtain ⟨Q, hQ, -, h⟩ := ae_codeMeasure_eq ν hE
  refine ⟨fun s ↦ ∞ * ν (Prod.mk s ⁻¹' Q), (measurable_measure_prodMk_left hQ).const_mul _, ?_⟩
  filter_upwards [h] with s hs
  rw [codeMeasure_apply ν (measurable_prodMk_left hE), hs]

private theorem ae_forall_code (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν] {D : Set S}
    (hD : ∀ s ∈ D, ν {t | t ∈ D ∧ WellOrderingRel t s} = 0) {u : S → Y S}
    (hu : ∀ s ∈ D, ∀ t ∈ D, WellOrderingRel t s → (t, u s) ∈ R S)
    {E : Set (S × Y S)} (hE : MeasurableSet E) :
    ν {s | s ∈ D ∧ (s, u s) ∈ E ∧ codeMeasure ν (Prod.mk s ⁻¹' E) = 0} = 0 := by
  obtain ⟨Q, hQ, hQe, h⟩ := ae_codeMeasure_eq ν hE
  have hm : MeasurableSet {p : S × S | p ∈ Q ∧ ν (Prod.mk p.1 ⁻¹' Q) = 0} :=
    hQ.inter ((measurable_measure_prodMk_left hQ).comp measurable_fst (measurableSet_singleton 0))
  have h0 : ν.prod ν {p : S × S | p ∈ Q ∧ ν (Prod.mk p.1 ⁻¹' Q) = 0} = 0 := by
    rw [Measure.measure_prod_null hm]
    refine Filter.Eventually.of_forall fun s ↦ ?_
    by_cases hs : ν (Prod.mk s ⁻¹' Q) = 0
    · exact measure_mono_null (fun t ht ↦ ht.1) hs
    · convert measure_empty (μ := ν)
      ext t; simp [hs]
  have h1 : ∀ᵐ p ∂ν.prod ν, ¬ (p.2 ∈ V (Prod.mk p.1 ⁻¹' E) ∧ ν (V (Prod.mk p.1 ⁻¹' E)) = 0) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0, hQe.mem_iff, Measure.quasiMeasurePreserving_fst.ae h] with p hp hq hr
    rintro ⟨h2, h3⟩
    exact hp ⟨hq.2 h2, hr.trans h3⟩
  have h2 : ∀ᵐ t ∂ν, ∀ᵐ s ∂ν, ¬ (t ∈ V (Prod.mk s ⁻¹' E) ∧ ν (V (Prod.mk s ⁻¹' E)) = 0) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := ν) (ν := ν)).quasiMeasurePreserving.ae h1)
  by_contra hne
  obtain ⟨t, ⟨htD, -, -⟩, ht⟩ : ∃ t ∈ {s | s ∈ D ∧ (s, u s) ∈ E ∧ codeMeasure ν (Prod.mk s ⁻¹' E) = 0},
      ∀ᵐ s ∂ν, ¬ (t ∈ V (Prod.mk s ⁻¹' E) ∧ ν (V (Prod.mk s ⁻¹' E)) = 0) := by
    by_contra hcon
    push Not at hcon
    refine hne (measure_mono_null (fun t ht ↦ ?_) (ae_iff.1 h2))
    intro h3
    exact hcon t ht (by simpa using h3)
  refine hne (measure_mono_null ?_ (measure_union_null (measure_union_null (hD t htD) (measure_singleton t)) (ae_iff.1 ht)))
  rintro s ⟨hsD, hsE, hs0⟩
  rcases trichotomous_of WellOrderingRel s t with hlt | heq | hgt
  · exact Or.inl (Or.inl ⟨hsD, hlt⟩)
  · exact Or.inl (Or.inr heq)
  · refine Or.inr ?_
    simp only [not_not, mem_ofPred_eq]
    rw [codeMeasure_apply ν (measurable_prodMk_left hE)] at hs0
    exact ⟨⟨u s, hsE, hu s hsD t htD hgt⟩, by simpa using hs0⟩

variable (S) in
private abbrev T : Type := S × Y S × Bool

private noncomputable def baseRow (ν : Measure S) (s : S) : Measure (T S) :=
  (∞ : ℝ≥0∞) • (Measure.count.restrict {t : T S | t.1 ≠ s}) +
    ((codeMeasure ν).map (fun y ↦ (s, y, false)) + (codeMeasure ν).map (fun y ↦ (s, y, true)))

open Classical in
private noncomputable def row (ν : Measure S) (D : Set S) (u : S → Y S) (s : S) : Measure (T S) :=
  baseRow ν s + if s ∈ D then Measure.dirac (s, u s, false) else 0

omit [BorelSpace S] in
private theorem baseRow_eq_top (ν : Measure S) {s : S} {B : Set (T S)} (hB : MeasurableSet B) (h : ∃ t ∈ B, t.1 ≠ s) : baseRow ν s B = ∞ := by
  obtain ⟨t, ht, hts⟩ := h
  have : Measure.count.restrict {t : T S | t.1 ≠ s} B ≠ 0 := by
    rw [Measure.restrict_apply hB, Ne, Measure.count_eq_zero_iff]
    exact Set.Nonempty.ne_empty ⟨t, ht, hts⟩
  simp [baseRow, ENNReal.top_mul this]

omit [BorelSpace S] in
private theorem baseRow_eq (ν : Measure S) {s : S} {B : Set (T S)} (hB : MeasurableSet B) (h : ¬ ∃ t ∈ B, t.1 ≠ s) :
    baseRow ν s B = codeMeasure ν {y | (s, y, false) ∈ B} + codeMeasure ν {y | (s, y, true) ∈ B} := by
  have : Measure.count.restrict {t : T S | t.1 ≠ s} B = 0 := by
    rw [Measure.restrict_apply hB, Measure.count_eq_zero_iff]
    by_contra h'
    obtain ⟨t, ht⟩ := Set.nonempty_iff_ne_empty.2 h'
    exact h ⟨t, ht.1, ht.2⟩
  have h1 (b : Bool) : Measurable (fun y : Y S ↦ (s, y, b)) := by fun_prop
  simp only [baseRow, Measure.add_apply, Measure.smul_apply, this, smul_zero, zero_add]
  rw [Measure.map_apply (h1 _) hB, Measure.map_apply (h1 _) hB]
  rfl

private theorem measurable_row [T1Space S] (ν : Measure S) (D : Set S) (u : S → Y S) : Measurable (row ν D u) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
  rcases B.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · simp
  · refine Measurable.measurable_of_countable_ne (f := fun _ ↦ ∞) measurable_const ((countable_singleton t.1).mono ?_)
    intro s hs
    by_contra hst
    exact hs (by simp [row, baseRow_eq_top ν hB ⟨t, ht, fun h ↦ hst h.symm⟩])

private theorem ae_row_eq_baseRow (ν : Measure S) [IsProbabilityMeasure ν] [NullSingletonClass ν] {D : Set S}
    (hD : ∀ s ∈ D, ν {t | t ∈ D ∧ WellOrderingRel t s} = 0) {u : S → Y S}
    (hu : ∀ s ∈ D, ∀ t ∈ D, WellOrderingRel t s → (t, u s) ∈ R S)
    {C : Set (S × T S)} (hC : MeasurableSet C) :
    (fun s ↦ row ν D u s (Prod.mk s ⁻¹' C)) =ᵐ[ν] fun s ↦ baseRow ν s (Prod.mk s ⁻¹' C) := by
  have hE : MeasurableSet {p : S × Y S | (p.1, (p.1, p.2, false)) ∈ C} := by
    refine (?_ : Measurable fun p : S × Y S ↦ (p.1, (p.1, p.2, false))) hC
    fun_prop
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (ae_forall_code ν hD hu hE)] with s hs
  have hCs : MeasurableSet (Prod.mk s ⁻¹' C) := measurable_prodMk_left hC
  by_cases hsD : s ∈ D
  swap
  · simp [row, hsD]
  by_cases htop : baseRow ν s (Prod.mk s ⁻¹' C) = ∞
  · simp [row, htop]
  have hex : ¬ ∃ t ∈ Prod.mk s ⁻¹' C, t.1 ≠ s := fun h ↦ htop (baseRow_eq_top ν hCs h)
  rw [baseRow_eq ν hCs hex] at htop
  have hms : MeasurableSet {y | (s, y, false) ∈ Prod.mk s ⁻¹' C} := measurable_prodMk_left hE
  have h0 : codeMeasure ν {y | (s, y, false) ∈ Prod.mk s ⁻¹' C} = 0 := by
    by_contra h
    refine htop ?_
    rw [codeMeasure_apply ν hms] at h ⊢
    rw [ENNReal.top_mul (right_ne_zero_of_mul h)]
    simp
  have : (s, u s, false) ∉ Prod.mk s ⁻¹' C := fun h ↦ hs ⟨hsD, h, h0⟩
  simp [row, hsD, Measure.dirac_apply' _ hCs, this]

private theorem aemeasurable_baseRow (ν : Measure S) [IsProbabilityMeasure ν] [StandardBorelSpace S] {C : Set (S × T S)} (hC : MeasurableSet C) :
    AEMeasurable (fun s ↦ baseRow ν s (Prod.mk s ⁻¹' C)) ν := by
  classical
  have hE (b : Bool) : MeasurableSet {p : S × Y S | (p.1, (p.1, p.2, b)) ∈ C} := by
    refine (?_ : Measurable fun p : S × Y S ↦ (p.1, (p.1, p.2, b))) hC
    fun_prop
  have hO : MeasurableSet (C ∩ {p : S × T S | p.2.1 ≠ p.1}) :=
    hC.inter (measurableSet_eq_fun measurable_snd.fst measurable_fst).compl
  have hN := MeasureTheory.nullMeasurableSet_fst_image_of_standardBorelSpace hO ν
  have h1 : AEMeasurable ((Prod.fst '' (C ∩ {p : S × T S | p.2.1 ≠ p.1})).indicator fun _ ↦ ∞) ν :=
    aemeasurable_const.indicator₀ hN
  refine (h1.add ((aemeasurable_codeMeasure ν (hE false)).add (aemeasurable_codeMeasure ν (hE true)))).congr (Filter.Eventually.of_forall fun s ↦ ?_)
  have hCs : MeasurableSet (Prod.mk s ⁻¹' C) := measurable_prodMk_left hC
  have hiff : s ∈ Prod.fst '' (C ∩ {p : S × T S | p.2.1 ≠ p.1}) ↔ ∃ t ∈ Prod.mk s ⁻¹' C, t.1 ≠ s := by
    constructor
    · rintro ⟨⟨s', t⟩, ⟨h1, h2⟩, rfl⟩; exact ⟨t, h1, h2⟩
    · rintro ⟨t, h1, h2⟩; exact ⟨(s, t), ⟨h1, h2⟩, rfl⟩
  by_cases hs : ∃ t ∈ Prod.mk s ⁻¹' C, t.1 ≠ s
  · simp [Set.indicator_of_mem (hiff.2 hs), baseRow_eq_top ν hCs hs]
  · simp only [Pi.add_apply, Set.indicator_of_notMem (fun h ↦ hs (hiff.1 h)), baseRow_eq ν hCs hs, zero_add]
    rfl

private abbrev G := Equiv.Perm Bool

end B

end InvariantExample

open InvariantExample in
/-- An invariant product whose kernel is not equivariant: the kernel has a unit mass that the
product does not see. -/
theorem exists_isSectionProduct_smulInvariantMeasure_not_ae_equivariant :
    ∃ (G S T : Type) (_ : Group G) (_ : MeasurableSpace G) (_ : MeasurableSpace S) (_ : MeasurableSpace T)
      (_ : MulAction G S) (_ : MulAction G T) (ν : Measure S) (κ : Kernel S T) (P : Measure (S × T)),
      Nat.card G = 2 ∧ MeasurableMul₂ G ∧ MeasurableInv G ∧ StandardBorelSpace S ∧ StandardBorelSpace T ∧
      MeasurableSMul₂ G S ∧ MeasurableSMul₂ G T ∧
      IsProbabilityMeasure ν ∧ SMulInvariantMeasure G S ν ∧
      IsSectionProduct ν κ P ∧ SMulInvariantMeasure G (S × T) P ∧
      ¬ IsSFiniteKernel κ ∧
      ∃ r : G, (¬ ∀ᵐ s ∂ν, κ (r • s) = (κ s).map (r • ·)) ∧
        ∀ A : Set S, MeasurableSet A → (∀ᵐ s ∂ν.restrict A, κ (r • s) = (κ s).map (r • ·)) → ν A = 0 := by
  classical
  let S := unitInterval
  let ν₀ : Measure S := volume
  obtain ⟨D, hD0, hD⟩ := exists_wellOrder_null ν₀ (by simp [ν₀])
  let H := toMeasurable ν₀ D
  have hH : MeasurableSet H := measurableSet_toMeasurable _ _
  have hH0 : ν₀ H ≠ 0 := by rwa [measure_toMeasurable]
  let ν : Measure S := ProbabilityTheory.cond ν₀ H
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hH0
  have hac : ν ≪ ν₀ := cond_absolutelyContinuous
  have : NullSingletonClass ν := by
    constructor
    intro x
    exact hac (measure_singleton x)
  have hD' : ∀ s ∈ D, ν {t | t ∈ D ∧ WellOrderingRel t s} = 0 := fun s hs ↦ hac (hD s hs)
  have hfull : ∀ A, MeasurableSet A → ν (A ∩ D) = 0 → ν A = 0 := by
    intro A hA h
    have h1 : ν₀ (D ∩ A) = 0 := by
      rw [ProbabilityTheory.cond_apply hH] at h
      have h2 : ν₀ (H ∩ (A ∩ D)) = 0 := (mul_eq_zero.1 h).resolve_left (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
      refine measure_mono_null ?_ h2
      exact fun s hs ↦ ⟨subset_toMeasurable _ _ hs.1, hs.2, hs.1⟩
    rw [ProbabilityTheory.cond_apply hH, Measure.measure_toMeasurable_inter_of_sfinite hA, h1, mul_zero]
  have hc (s : S) : ∃ y : Y S, s ∈ D → (∀ t ∈ D, WellOrderingRel t s → (t, y) ∈ R S) ∧ ν {t | (t, y) ∈ R S} = 0 := by
    by_cases hs : s ∈ D
    · obtain ⟨y, h1, h2⟩ := exists_code ν (hD' s hs)
      exact ⟨y, fun _ ↦ ⟨fun t ht hts ↦ h1 t ⟨ht, hts⟩, h2⟩⟩
    · exact ⟨fun _ _ ↦ false, fun h ↦ absurd h hs⟩
  choose u hu using hc
  let κ : Kernel S (T S) := ⟨row ν D u, measurable_row ν D u⟩
  have hκ (s : S) : κ s = row ν D u s := rfl
  have haem : ∀ ⦃C : Set (S × T S)⦄, MeasurableSet C → AEMeasurable (fun s ↦ κ s (Prod.mk s ⁻¹' C)) ν := fun C hC ↦
    (aemeasurable_baseRow ν hC).congr (ae_row_eq_baseRow ν hD' (fun s hs ↦ (hu s hs).1) hC).symm
  let P : Measure (S × T S) := Measure.ofMeasurable (fun C _ ↦ ∫⁻ s, κ s (Prod.mk s ⁻¹' C) ∂ν) (by simp) (by
    intro f hf hd
    rw [← lintegral_tsum fun i ↦ haem (hf i)]
    refine lintegral_congr fun s ↦ ?_
    rw [preimage_iUnion, measure_iUnion]
    · exact fun i j hij ↦ (hd hij).preimage _
    · exact fun i ↦ measurable_prodMk_left (hf i))
  have hP : IsSectionProduct ν κ P := ⟨haem, fun C hC ↦ Measure.ofMeasurable_apply _ hC⟩
  let aS : MulAction G S := { smul := fun _ s ↦ s, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let aT : MulAction G (T S) :=
    { smul := fun g t ↦ (t.1, t.2.1, g t.2.2), one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  let iT : SMul G (T S) := aT.toSMul
  let mG : MeasurableSpace G := ⊤
  have : DiscreteMeasurableSpace G := ⟨fun _ ↦ trivial⟩
  have hsT (r : G) (t : T S) : r • t = (t.1, t.2.1, r t.2.2) := rfl
  have hmT (r : G) : Measurable (fun t : T S ↦ r • t) := by
    simp only [hsT]
    exact measurable_fst.prodMk (measurable_snd.fst.prodMk ((measurable_of_countable r).comp measurable_snd.snd))
  have hsS (r : G) (s : S) : r • s = s := rfl
  have hinvS : SMulInvariantMeasure G S ν := ⟨fun r A _ ↦ rfl⟩
  have hbg (r : G) {s : S} {B : Set (T S)} (hB : MeasurableSet B) : baseRow ν s ((fun t : T S ↦ r • t) ⁻¹' B) = baseRow ν s B := by
    by_cases h : ∃ t ∈ B, t.1 ≠ s
    · rw [baseRow_eq_top ν hB h]
      obtain ⟨t, ht, hts⟩ := h
      exact baseRow_eq_top ν (hmT r hB) ⟨r⁻¹ • t, by simpa using ht, hts⟩
    · have h' : ¬ ∃ t ∈ (fun t : T S ↦ r • t) ⁻¹' B, t.1 ≠ s := fun ⟨t, ht, hts⟩ ↦ h ⟨r • t, ht, hts⟩
      rw [baseRow_eq ν hB h, baseRow_eq ν (hmT r hB) h']
      simp only [mem_preimage, hsT]
      rcases hf : r false with _ | _ <;> rcases ht : r true with _ | _
      · exact absurd (r.injective (hf.trans ht.symm)) (by simp)
      · rfl
      · exact add_comm _ _
      · exact absurd (r.injective (hf.trans ht.symm)) (by simp)
  have hinvP : SMulInvariantMeasure G (S × T S) P := by
    refine ⟨fun r C hC ↦ ?_⟩
    have hrm : Measurable (fun x : S × T S ↦ r • x) := measurable_fst.prodMk ((hmT r).comp measurable_snd)
    rw [hP.apply_eq_lintegral hC, hP.apply_eq_lintegral (hrm hC)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_row_eq_baseRow ν hD' (fun s hs ↦ (hu s hs).1) hC, ae_row_eq_baseRow ν hD' (fun s hs ↦ (hu s hs).1) (hrm hC)] with s h1 h2
    rw [hκ, h1, h2]
    exact hbg r (measurable_prodMk_left hC)
  let r : G := Equiv.swap false true
  have hfail (s : S) (hs : s ∈ D) : κ (r • s) ≠ (κ s).map (r • ·) := by
    intro h
    have hm : MeasurableSet {((s, u s, false) : T S)} := measurableSet_singleton _
    have h1 := congrArg (fun m : Measure (T S) ↦ m {(s, u s, false)}) h
    simp only [hsS, hκ] at h1
    rw [Measure.map_apply (hmT r) hm] at h1
    have h3 : baseRow ν s {((s, u s, false) : T S)} = 0 := by
      rw [baseRow_eq ν hm (by simp)]
      have e1 : {y | ((s, y, false) : T S) ∈ ({(s, u s, false)} : Set (T S))} = {u s} := by ext y; simp
      have e2 : {y | ((s, y, true) : T S) ∈ ({(s, u s, false)} : Set (T S))} = ∅ := by ext y; simp
      rw [e1, e2, codeMeasure_apply ν (measurableSet_singleton _)]
      have : V {u s} = {t | (t, u s) ∈ R S} := by ext t; simp [V]
      simp [this, (hu s hs).2]
    simp only [row, hs, ite_true, Measure.add_apply, h3, hbg r hm] at h1
    rw [Measure.dirac_apply' _ hm, Measure.dirac_apply' _ (hmT r hm)] at h1
    simp [hsT, r] at h1
  have hstrong : ∀ A : Set S, MeasurableSet A → (∀ᵐ s ∂ν.restrict A, κ (r • s) = (κ s).map (r • ·)) → ν A = 0 := by
    intro A hA h
    rw [ae_restrict_iff' hA] at h
    refine hfull A hA (measure_mono_null ?_ (ae_iff.1 h))
    rintro s ⟨hsA, hsD⟩ h'
    exact hfail s hsD (h' hsA)
  have hS2 : MeasurableSMul₂ G S := ⟨measurable_snd⟩
  have hT2 : MeasurableSMul₂ G (T S) := ⟨measurable_from_prod_countable_right hmT⟩
  have hnot : ¬ ∀ᵐ s ∂ν, κ (r • s) = (κ s).map (r • ·) := fun h ↦ by
    have := hstrong univ MeasurableSet.univ (by simpa using h)
    simp at this
  refine ⟨G, S, T S, inferInstance, mG, inferInstance, inferInstance, aS, aT, ν, κ, P, ?_, inferInstance, inferInstance,
    inferInstance, inferInstance, hS2, hT2, inferInstance, hinvS, hP, hinvP, ?_, r, hnot, hstrong⟩
  · simp [Nat.card_eq_fintype_card, Fintype.card_perm]
  · intro hs
    have hPe : P = ν ⊗ₘ κ := by
      ext C hC
      rw [hP.apply_eq_lintegral hC, Measure.compProd_apply hC]
    rw [hPe] at hinvP
    exact hnot ((MeasureTheory.Measure.smulInvariantMeasure_compProd_iff ν κ).1 hinvP r)

end Kallenberg.Internal.MeasuresAndKernels
