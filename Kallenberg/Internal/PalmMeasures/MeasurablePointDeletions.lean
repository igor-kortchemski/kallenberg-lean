/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.PalmMeasures.Definitions
public import Kallenberg.Internal.PalmMeasures.PalmDeletion
public import Kallenberg.Internal.PalmMeasures.StandardBorelMeasureSpace
public import Kallenberg.Internal.PalmMeasures.DeletionEnumerationInvariance

/-! # Measurability of the deletions along a point process

The measure `Measure.finiteDeletions μ` depends measurably on `μ`, so the compound Campbell measure
of a point process is well defined and can be computed by integrals. The file proves statements of
`Kallenberg.PalmMeasures.CompoundCampbell`.

A labelled enumeration of a point measure is a family `q : κ → Unit ⊕ S`, over a countable type `κ`
of labels: the label `k` is active when `q k` is a point of `S`, and it is not used when
`q k = Sum.inl ()`. The set of the active labels can then depend on the measure, while the type of
labels does not. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.PalmMeasures

variable {S : Type*} [MeasurableSpace S]

/-! ### Labelled enumerations -/

/-- The Dirac mass at an optional point: it is `0` if there is no point. -/
noncomputable def optionDirac (x : Unit ⊕ S) : Measure S := Sum.elim (fun _ ↦ 0) Measure.dirac x

/-- The Dirac mass at an optional point depends measurably on the optional point. -/
theorem measurable_optionDirac : Measurable (optionDirac : Unit ⊕ S → Measure S) :=
  measurable_const.sumElim Measure.measurable_dirac

/-- The Dirac mass at an optional point is `0` if there is no point. -/
theorem optionDirac_of_not_isRight {x : Unit ⊕ S} (hx : ¬ x.isRight) : optionDirac x = 0 := by
  cases x with
  | inl u => rfl
  | inr s => simp at hx

/-- The Dirac mass at an optional point is the Dirac mass at this point, if there is one. -/
theorem optionDirac_of_isRight {x : Unit ⊕ S} (hx : x.isRight) : optionDirac x = Measure.dirac (x.getRight hx) := by
  cases x with
  | inl u => simp at hx
  | inr s => rfl

/-- A sum of measures can be computed along an injective map whose range contains all the indices of
nonzero terms. -/
private theorem sum_comp_of_injective {T ι κ : Type*} [MeasurableSpace T] {g : ι → κ} (hg : Function.Injective g) (f : κ → Measure T)
    (hf : ∀ k, k ∉ Set.range g → f k = 0) : Measure.sum (fun i ↦ f (g i)) = Measure.sum f := by
  ext A hA
  rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA]
  refine hg.tsum_eq (f := fun k ↦ f k A) fun k hk ↦ ?_
  by_contra h
  exact hk (by simp [hf k h])

variable [Bornology S]

/-- The deletion of the finite set `J` of labels from the labelled enumeration `q`: first the
measure of the removed points, then the measure of the remaining ones. -/
noncomputable def labelledDeletion {κ : Type*} (q : κ → Unit ⊕ S) (J : Finset κ) : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S :=
  ((∑ k ∈ J, optionDirac (q k)).boundedlyFiniteVersion,
    (Measure.sum fun k : {k // k ∉ J} ↦ optionDirac (q k)).boundedlyFiniteVersion)

/-- The deletion of a fixed finite set of labels depends measurably on the labelled enumeration. -/
theorem measurable_labelledDeletion [LocalizedSpace S] {X κ : Type*} [MeasurableSpace X] [Countable κ] {q : X → κ → Unit ⊕ S}
    (hq : ∀ k, Measurable fun x ↦ q x k) (J : Finset κ) : Measurable fun x ↦ labelledDeletion (q x) J := by
  have hval : ∀ (k : κ) {A : Set S}, MeasurableSet A → Measurable fun x ↦ optionDirac (q x k) A := fun k A hA ↦
    (Measure.measurable_coe hA).comp (measurable_optionDirac.comp (hq k))
  refine Measurable.prodMk (Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp ?_)
    (Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp ?_)
  · refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    simp_rw [Measure.finsetSum_apply]
    exact Finset.measurable_fun_sum _ fun k _ ↦ hval k hA
  · refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
    simp_rw [Measure.sum_apply _ hA]
    exact Measurable.tsum fun k ↦ hval k hA

omit [Bornology S] in
/-- The set of the parameters for which all the labels of a fixed finite set are active is
measurable. -/
theorem measurableSet_forall_isRight {X κ : Type*} [MeasurableSpace X] {q : X → κ → Unit ⊕ S}
    (hq : ∀ k, Measurable fun x ↦ q x k) (J : Finset κ) : MeasurableSet {x | ∀ k ∈ J, (q x k).isRight} := by
  have h : {x | ∀ k ∈ J, (q x k).isRight} = ⋂ k ∈ J, (fun x ↦ q x k) ⁻¹' Set.range Sum.inr := by
    ext x
    refine ⟨fun h ↦ Set.mem_iInter₂.2 fun k hk ↦ ?_, fun h k hk ↦ ?_⟩
    · obtain ⟨s, hs⟩ := Sum.isRight_iff.1 (h k hk)
      exact ⟨s, hs.symm⟩
    · obtain ⟨s, hs⟩ := Set.mem_iInter₂.1 h k hk
      exact Sum.isRight_iff.2 ⟨s, hs.symm⟩
  rw [h]
  exact Finset.measurableSet_biInter _ fun k _ ↦ hq k measurableSet_range_inr

open Classical in
/-- The deletions of the points of a labelled enumeration, as a sum over all the finite sets of
labels: the sets with a label that is not active do not contribute. -/
theorem deletionsOfAtoms_getRight {κ : Type*} (q : κ → Unit ⊕ S) :
    Measure.deletionsOfAtoms (fun k : {k // (q k).isRight} ↦ (q k).getRight k.2) =
      Measure.sum fun J : Finset κ ↦ if ∀ k ∈ J, (q k).isRight then Measure.dirac (labelledDeletion q J) else 0 := by
  let g : Finset {k // (q k).isRight} → Finset κ := Finset.map (Function.Embedding.subtype _)
  rw [← sum_comp_of_injective (g := g) (Finset.map_injective _)]
  · refine congrArg Measure.sum (funext fun J ↦ ?_)
    have hJ : ∀ k ∈ g J, (q k).isRight := by
      intro k hk
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hk
      exact i.2
    rw [ite_eq_left hJ]
    refine congrArg Measure.dirac (Prod.ext ?_ ?_)
    · refine congrArg Measure.boundedlyFiniteVersion ?_
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun i _ ↦ (optionDirac_of_isRight i.2).symm
    · refine congrArg Measure.boundedlyFiniteVersion ?_
      let e : {i // i ∉ J} → {k // k ∉ g J} := fun i ↦ ⟨i.1.1, fun h ↦ i.2 (by
        obtain ⟨j, hj, hji⟩ := Finset.mem_map.1 h
        rwa [← Subtype.ext hji])⟩
      have he : Function.Injective e := fun i j hij ↦ Subtype.ext (Subtype.ext (congrArg (fun k ↦ k.1) hij))
      rw [← sum_comp_of_injective he]
      · exact congrArg Measure.sum (funext fun i ↦ (optionDirac_of_isRight i.1.2).symm)
      · intro k hk
        refine optionDirac_of_not_isRight fun hr ↦ hk ⟨⟨⟨k.1, hr⟩, fun h ↦ k.2 ?_⟩, rfl⟩
        exact Finset.mem_map.2 ⟨_, h, rfl⟩
  · intro J hJ
    refine ite_eq_right fun h ↦ hJ ⟨J.subtype _, ?_⟩
    exact Finset.subtype_map_of_mem h

omit [Bornology S] in
/-- The sum of the Dirac masses at the active labels is the sum over all the labels. -/
theorem sum_dirac_getRight {κ : Type*} (q : κ → Unit ⊕ S) :
    (Measure.sum fun k : {k // (q k).isRight} ↦ Measure.dirac ((q k).getRight k.2)) = Measure.sum fun k ↦ optionDirac (q k) := by
  rw [← sum_comp_of_injective (g := fun k : {k // (q k).isRight} ↦ k.1) Subtype.val_injective]
  · exact congrArg Measure.sum (funext fun k ↦ (optionDirac_of_isRight k.2).symm)
  · exact fun k hk ↦ optionDirac_of_not_isRight fun h ↦ hk ⟨⟨k, h⟩, rfl⟩

open Classical in
/-- The measure `Measure.finiteDeletions` computed with a labelled enumeration, as a sum over all
the finite sets of labels. -/
theorem finiteDeletions_sum_optionDirac [LocalizedSpace S] [StandardBorelSpace S] {κ : Type*} [Countable κ] (q : κ → Unit ⊕ S)
    (hq : (Measure.sum fun k ↦ optionDirac (q k)).IsBoundedlyFinite) :
    (Measure.sum fun k ↦ optionDirac (q k)).finiteDeletions =
      Measure.sum fun J : Finset κ ↦ if ∀ k ∈ J, (q k).isRight then Measure.dirac (labelledDeletion q J) else 0 := by
  rw [← sum_dirac_getRight] at hq ⊢
  rw [finiteDeletions_sum_dirac _ hq, deletionsOfAtoms_getRight]

open Classical in
/-- The integral against `Measure.finiteDeletions`, computed with a labelled enumeration. -/
theorem lintegral_finiteDeletions_sum_optionDirac [LocalizedSpace S] [StandardBorelSpace S] {κ : Type*} [Countable κ] (q : κ → Unit ⊕ S)
    (hq : (Measure.sum fun k ↦ optionDirac (q k)).IsBoundedlyFinite)
    {F : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂(Measure.sum fun k ↦ optionDirac (q k)).finiteDeletions =
      ∑' J : Finset κ, if ∀ k ∈ J, (q k).isRight then F (labelledDeletion q J) else 0 := by
  rw [finiteDeletions_sum_optionDirac q hq, lintegral_sum_measure]
  refine tsum_congr fun J ↦ ?_
  split_ifs
  · exact lintegral_dirac' _ hF
  · exact lintegral_zero_measure _

/-! ### A measurable labelled enumeration -/

/-- The masses in an atomic decomposition of a point measure are natural numbers, and the diffuse
part is `0`. -/
private theorem diffuse_eq_zero_and_mass_eq_natCast [LocalizedSpace S] [StandardBorelSpace S] {μ : BoundedlyFiniteMeasure S}
    (hμ : (μ : Measure S).IsPointMeasure) (D : AtomicDecomposition μ) : D.diffuse.1 = 0 ∧ ∀ k, ∃ n : ℕ, D.mass k = n := by
  obtain ⟨E, hE0, hE⟩ := (isPointMeasure_iff_atomicDecomposition μ).1 hμ
  obtain ⟨hd, e, -, he⟩ := atomicDecomposition_unique D E
  refine ⟨hd ▸ hE0, fun k ↦ ?_⟩
  rw [(he k).1]
  by_cases hk : ((e k : ℕ) : ℕ∞) < E.card
  · obtain ⟨n, -, hn⟩ := hE _ hk
    exact ⟨n, hn⟩
  · exact ⟨0, by rw [E.mass_zero _ hk, Nat.cast_zero]⟩

/-- A point measure has a labelled enumeration, with labels in `ℕ × ℕ`, that depends measurably on
the measure. The measures that are not point measures have no active label. -/
theorem exists_measurable_labelledEnumeration [LocalizedSpace S] [StandardBorelSpace S] :
    ∃ q : BoundedlyFiniteMeasure S → ℕ × ℕ → Unit ⊕ S, (∀ k, Measurable fun μ ↦ q μ k) ∧
      (∀ μ : BoundedlyFiniteMeasure S, (μ : Measure S).IsPointMeasure → (Measure.sum fun k ↦ optionDirac (q μ k)) = (μ : Measure S)) ∧
      ∀ μ : BoundedlyFiniteMeasure S, ¬ (μ : Measure S).IsPointMeasure → ∀ k, q μ k = Sum.inl () := by
  classical
  obtain ⟨D, -, -, hmass, hpos⟩ := exists_measurable_atomicDecomposition (S := S)
  refine ⟨fun μ k ↦ if (μ : Measure S).IsPointMeasure ∧ (k.2 : ℝ≥0) < (D μ).mass k.1 then (D μ).position k.1 else Sum.inl (), ?_, ?_, ?_⟩
  · intro k
    refine Measurable.ite ?_ ((measurable_pi_apply k.1).comp hpos) measurable_const
    have hm : Measurable fun μ ↦ (D μ).mass k.1 := (measurable_pi_apply k.1).comp hmass
    have hlt : MeasurableSet {μ | (k.2 : ℝ≥0) < (D μ).mass k.1} := measurableSet_lt measurable_const hm
    exact measurableSet_diffuse_point_simplePoint.2.1.inter hlt
  · intro μ hμ
    obtain ⟨h0, hn⟩ := diffuse_eq_zero_and_mass_eq_natCast hμ (D μ)
    have hdec := (D μ).decompose
    rw [h0, zero_add, (D μ).atomic_eq_sum] at hdec
    refine Eq.trans ?_ hdec.symm
    ext B hB
    rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB, ENNReal.tsum_prod']
    refine tsum_congr fun k ↦ ?_
    obtain ⟨n, hn⟩ := hn k
    have hrow : ∀ j : ℕ, optionDirac (if (μ : Measure S).IsPointMeasure ∧ (j : ℝ≥0) < (D μ).mass k then (D μ).position k else Sum.inl ()) B =
        if j < n then optionDirac ((D μ).position k) B else 0 := by
      intro j
      by_cases hj : j < n
      · rw [ite_eq_left ⟨hμ, by rw [hn]; exact_mod_cast hj⟩, ite_eq_left hj]
      · rw [ite_eq_right (fun h ↦ hj (by have := h.2; rw [hn] at this; exact_mod_cast this)), ite_eq_right hj]
        simp [optionDirac]
    simp_rw [hrow]
    rw [tsum_eq_sum (s := Finset.range n) (fun j hj ↦ ite_eq_right (by simpa using hj)),
      Finset.sum_congr rfl (fun j hj ↦ ite_eq_left (Finset.mem_range.1 hj)), Finset.sum_const, Finset.card_range, hn]
    cases (D μ).position k with
    | inl u => simp [optionDirac]
    | inr s => simp [optionDirac]
  · exact fun μ hμ k ↦ ite_eq_right fun h ↦ hμ h.1

/-! ### Measurability of the deletions -/

/-- The measure `Measure.finiteDeletions μ` is `0` if `μ` is not a point measure. -/
theorem finiteDeletions_eq_zero_of_not_isPointMeasure {μ : Measure S} (hμ : ¬ μ.IsPointMeasure) : μ.finiteDeletions = 0 := by
  rw [Measure.finiteDeletions, dite_eq_right]
  rintro ⟨hb, N, σ, rfl⟩
  exact hμ (Internal.PointProcesses.isPointMeasure_sum_dirac σ hb)

/-- The measure `Measure.finiteDeletions μ` is `0` if `μ` is not finite on bounded sets. -/
theorem finiteDeletions_eq_zero_of_not_isBoundedlyFinite {μ : Measure S} (hμ : ¬ μ.IsBoundedlyFinite) : μ.finiteDeletions = 0 := by
  rw [Measure.finiteDeletions, dite_eq_right]
  exact fun h ↦ hμ h.1

/-- The measure `Measure.finiteDeletions μ` depends measurably on `μ` in `𝓜_S`. -/
theorem measurable_finiteDeletions_coe [LocalizedSpace S] [StandardBorelSpace S] :
    Measurable fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S).finiteDeletions := by
  classical
  obtain ⟨q, hq, hsum, -⟩ := exists_measurable_labelledEnumeration (S := S)
  have h : (fun μ : BoundedlyFiniteMeasure S ↦ (μ : Measure S).finiteDeletions) = fun μ : BoundedlyFiniteMeasure S ↦
      if (μ : Measure S).IsPointMeasure then
        Measure.sum fun J : Finset (ℕ × ℕ) ↦ if ∀ k ∈ J, (q μ k).isRight then Measure.dirac (labelledDeletion (q μ) J) else 0
      else 0 := by
    funext μ
    split_ifs with hμ
    · rw [← finiteDeletions_sum_optionDirac (q μ) (by rw [hsum μ hμ]; exact μ.2), hsum μ hμ]
    · exact finiteDeletions_eq_zero_of_not_isPointMeasure hμ
  rw [h]
  refine Measurable.ite measurableSet_diffuse_point_simplePoint.2.1 ?_ measurable_const
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  simp_rw [Measure.sum_apply _ hA]
  refine Measurable.tsum fun J ↦ (Measure.measurable_coe hA).comp ?_
  exact Measurable.ite (measurableSet_forall_isRight hq J) (Measure.measurable_dirac.comp (measurable_labelledDeletion hq J))
    measurable_const

/-- The measure `Measure.finiteDeletions μ` depends measurably on the measure `μ`. -/
theorem measurable_finiteDeletions [LocalizedSpace S] [StandardBorelSpace S] :
    Measurable (Measure.finiteDeletions : Measure S → Measure (BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S)) := by
  classical
  have h : (Measure.finiteDeletions : Measure S → _) = fun μ ↦
      if μ.IsBoundedlyFinite then (μ.boundedlyFiniteVersion : Measure S).finiteDeletions else 0 := by
    funext μ
    split_ifs with hμ
    · rw [Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hμ]
    · exact finiteDeletions_eq_zero_of_not_isBoundedlyFinite hμ
  rw [h]
  exact Measurable.ite BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite
    (measurable_finiteDeletions_coe.comp Internal.VagueConvergence.measurable_boundedlyFiniteVersion) measurable_const

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {ξ : Ω → Measure S}

/-- Check of `compoundCampbellMeasure`: the map `Measure.finiteDeletions` is measurable along a
point process, so the integral that defines the compound Campbell measure is not a default value. -/
theorem aemeasurable_finiteDeletions [LocalizedSpace S] [StandardBorelSpace S] (hξ : IsPointProcess ξ P) :
    AEMeasurable (fun ω ↦ (ξ ω).finiteDeletions) P :=
  (measurable_finiteDeletions.comp hξ.measurable).aemeasurable

/-! ### Integrals against the compound Campbell measure -/

/-- The integral against the compound Campbell measure is the mean of the integral against the
deletions. -/
theorem lintegral_compoundCampbellMeasure [LocalizedSpace S] [StandardBorelSpace S] (hξ : IsPointProcess ξ P)
    {F : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂(compoundCampbellMeasure ξ P) = ∫⁻ ω, ∫⁻ z, F z ∂(ξ ω).finiteDeletions ∂P :=
  Measure.lintegral_bind (aemeasurable_finiteDeletions hξ) hF.aemeasurable

open Classical in
/-- Check of `compoundCampbellMeasure`: `C F = E ∑_J F(removed_J, remaining_J)`, for any labelled
enumeration of the point process `ξ`, where the sum is over the finite sets `J` of active labels. -/
theorem lintegral_compoundCampbellMeasure_eq_lintegral_tsum [LocalizedSpace S] [StandardBorelSpace S] (hξ : IsPointProcess ξ P)
    {κ : Type*} [Countable κ] {q : Ω → κ → Unit ⊕ S} (hq : ∀ᵐ ω ∂P, (Measure.sum fun k ↦ optionDirac (q ω k)) = ξ ω)
    {F : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂(compoundCampbellMeasure ξ P) =
      ∫⁻ ω, ∑' J : Finset κ, (if ∀ k ∈ J, (q ω k).isRight then F (labelledDeletion (q ω) J) else 0) ∂P := by
  rw [lintegral_compoundCampbellMeasure hξ hF]
  refine lintegral_congr_ae ?_
  filter_upwards [hq, hξ.ae_isBoundedlyFinite] with ω hω hb
  rw [← hω] at hb ⊢
  exact lintegral_finiteDeletions_sum_optionDirac (q ω) hb hF

open Classical in
/-- Check of `compoundCampbellMeasure`: `C F = ∑_J E F(removed_J, remaining_J)`, for any measurable
labelled enumeration of the point process `ξ`, where the mean is over the event that all the labels
of `J` are active. -/
theorem lintegral_compoundCampbellMeasure_eq_tsum_lintegral [LocalizedSpace S] [StandardBorelSpace S] (hξ : IsPointProcess ξ P)
    {κ : Type*} [Countable κ] {q : Ω → κ → Unit ⊕ S} (hqm : ∀ k, Measurable fun ω ↦ q ω k)
    (hq : ∀ᵐ ω ∂P, (Measure.sum fun k ↦ optionDirac (q ω k)) = ξ ω)
    {F : BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂(compoundCampbellMeasure ξ P) =
      ∑' J : Finset κ, ∫⁻ ω, (if ∀ k ∈ J, (q ω k).isRight then F (labelledDeletion (q ω) J) else 0) ∂P := by
  rw [lintegral_compoundCampbellMeasure_eq_lintegral_tsum hξ hq hF]
  exact lintegral_tsum fun J ↦ (Measurable.ite (measurableSet_forall_isRight hqm J)
    (hF.comp (measurable_labelledDeletion hqm J)) measurable_const).aemeasurable

/-- A point process has a measurable labelled enumeration, with labels in `ℕ × ℕ`. -/
theorem exists_measurable_labelledEnumeration_of_isPointProcess [LocalizedSpace S] [StandardBorelSpace S] (hξ : IsPointProcess ξ P) :
    ∃ q : Ω → ℕ × ℕ → Unit ⊕ S, (∀ k, Measurable fun ω ↦ q ω k) ∧ ∀ᵐ ω ∂P, (Measure.sum fun k ↦ optionDirac (q ω k)) = ξ ω := by
  obtain ⟨q, hq, hsum, -⟩ := exists_measurable_labelledEnumeration (S := S)
  refine ⟨fun ω ↦ q (ξ ω).boundedlyFiniteVersion,
    fun k ↦ (hq k).comp (Internal.VagueConvergence.measurable_boundedlyFiniteVersion.comp hξ.measurable), ?_⟩
  filter_upwards [hξ.ae_isBoundedlyFinite, hξ.ae_isPointMeasure] with ω hb hp
  have hc := Internal.VagueConvergence.coe_boundedlyFiniteVersion_of_isBoundedlyFinite hb
  exact (hsum _ (by rw [hc]; exact hp)).trans hc

/-! ### The removed and the remaining points -/

/-- The removed and the remaining points add up to the measure, for each set of indices; both are
point measures, and the number of removed points is finite. -/
private theorem deletion_spec {ι : Type*} [Countable ι] (σ : ι → S)
    (hσ : (Measure.sum fun i ↦ Measure.dirac (σ i)).IsBoundedlyFinite) (J : Finset ι) :
    let z := ((∑ i ∈ J, Measure.dirac (σ i)).boundedlyFiniteVersion,
      (Measure.sum fun i : {i // i ∉ J} ↦ Measure.dirac (σ i)).boundedlyFiniteVersion)
    (z.1 : Measure S) + (z.2 : Measure S) = (Measure.sum fun i ↦ Measure.dirac (σ i)) ∧
      (z.1 : Measure S).IsPointMeasure ∧ (z.2 : Measure S).IsPointMeasure ∧ (z.1 : Measure S) Set.univ < ∞ := by
  intro z
  rw [show (z.1 : Measure S) = _ from coe_boundedlyFiniteVersion_finsetSum_dirac σ J,
    show (z.2 : Measure S) = _ from coe_boundedlyFiniteVersion_sum_dirac_notMem hσ J]
  refine ⟨finsetSum_dirac_add_sum_dirac σ J, ?_, Internal.PointProcesses.isPointMeasure_sum_dirac _ (isBoundedlyFinite_sum_dirac_notMem hσ J), ?_⟩
  · have h1 := isBoundedlyFinite_finsetSum_dirac σ J
    rw [← Measure.sum_coe_finset] at h1 ⊢
    exact Internal.PointProcesses.isPointMeasure_sum_dirac (fun i : J ↦ σ i) h1
  · rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.2 fun i _ ↦ measure_lt_top _ _

/-- For almost every deletion of points of `μ`, the removed and the remaining points add up to `μ`,
both are point measures, and the number of removed points is finite. -/
theorem ae_finiteDeletions [LocalizedSpace S] [StandardBorelSpace S] (μ : Measure S) :
    ∀ᵐ z ∂μ.finiteDeletions, (z.1 : Measure S) + (z.2 : Measure S) = μ ∧ (z.1 : Measure S).IsPointMeasure ∧
      (z.2 : Measure S).IsPointMeasure ∧ (z.1 : Measure S) Set.univ < ∞ := by
  by_cases h : μ.IsBoundedlyFinite ∧ ∃ (N : Set ℕ) (σ : N → S), μ = Measure.sum fun i ↦ Measure.dirac (σ i)
  · obtain ⟨hb, N, σ, rfl⟩ := h
    rw [finiteDeletions_sum_dirac σ hb, Measure.deletionsOfAtoms, Measure.ae_sum_iff]
    intro J
    have hborel : StandardBorelSpace (BoundedlyFiniteMeasure S) := standardBorelSpace_boundedlyFiniteMeasure
    rw [ae_dirac_eq]
    exact deletion_spec σ hb J
  · rw [Measure.finiteDeletions, dite_eq_right h]
    simp

/-- Almost everywhere for the compound Campbell measure, the removed and the remaining points are
point measures, and the number of removed points is finite. -/
theorem ae_compoundCampbellMeasure_isPointMeasure [LocalizedSpace S] [StandardBorelSpace S] (hξ : IsPointProcess ξ P) :
    ∀ᵐ z ∂(compoundCampbellMeasure ξ P), (z.1 : Measure S).IsPointMeasure ∧ (z.2 : Measure S).IsPointMeasure ∧
      (z.1 : Measure S) Set.univ < ∞ := by
  have hp := (measurableSet_diffuse_point_simplePoint (S := S)).2.1
  have hu : MeasurableSet {μ : BoundedlyFiniteMeasure S | μ.1 Set.univ < ∞} :=
    measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp BoundedlyFiniteMeasure.measurableEmbedding_val.measurable)
      measurable_const
  have hB := (measurable_fst hp).inter ((measurable_snd hp).inter (measurable_fst hu))
    (α := BoundedlyFiniteMeasure S × BoundedlyFiniteMeasure S)
  rw [ae_iff]
  refine (Measure.bind_apply hB.compl (aemeasurable_finiteDeletions hξ)).trans ?_
  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun ω ↦ ?_)
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [ae_finiteDeletions (ξ ω)] with z hz
  exact fun h ↦ h hz.2

end Kallenberg.Internal.PalmMeasures
