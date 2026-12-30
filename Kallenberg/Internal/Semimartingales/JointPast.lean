/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Semimartingales.LocalCharacteristics
public import Kallenberg.Internal.Semimartingales.PastFields
public import Kallenberg.Internal.Conditioning.ConditionalIndependence
public import Kallenberg.PointProcesses.DefinitionChecks
public import Kallenberg.Internal.PointProcesses.PoissonLaw
public import Kallenberg.StochasticCalculus.CovariationChecks
public import Kallenberg.Internal.FunctionalConvergence.EmbeddingBrownianPaths
public import Kallenberg.Internal.BrownianCalculus.StandardExtension
public import Kallenberg.Internal.BrownianCalculus.IndependentBrownianExtension
-- `import all` for the private `setIntegral_condExp_of_forall_gt`
import all Kallenberg.Internal.BrownianCalculus.IndependentBrownianExtension
-- `import all` for the private `map_restrict_poissonKernel_eq`
import all Kallenberg.Internal.VagueConvergence.LocalTotalVariation

/-! # Auxiliary results: Immersion from the conditional past

Lemmas for the proofs of the statements of `Kallenberg.Semimartingales.TangentialConstruction`.

The past of `(𝓕, ζ, B ∘ V)` at the time `t` is, up to null sets, contained in the σ-field generated
by `𝓕 t`, the past of `ζ`, and the whole path of `B`. The conditional law of the past of `ζ` given
`𝓕_∞` is measurable for `𝓕 t`, and the path of `B` is independent of everything else, so this larger
σ-field is conditionally independent of `𝓕_∞` given `𝓕 t`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.Semimartingales

namespace JointPast

/-! ### General lemmas -/

/-- A conditional distribution, as a version of the conditional probabilities given the conditioning
variable. -/
private lemma condExp_preimage_of_hasCondDistrib {Ω E F : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [MeasurableSpace E] [MeasurableSpace F] {κ : Kernel E F} [IsMarkovKernel κ] {X : Ω → E} {Y : Ω → F} (hX : Measurable X)
    (hY : Measurable Y) (h : HasCondDistrib Y X κ P) {D : Set F} (hD : MeasurableSet D) :
    P⟦Y ⁻¹' D | MeasurableSpace.comap X inferInstance⟧ =ᵐ[P] fun ω ↦ (κ (X ω) D).toReal := by
  have hκD : Measurable fun x ↦ κ x D := κ.measurable_coe hD
  have hint : Integrable (fun ω ↦ (κ (X ω) D).toReal) P := by
    refine Integrable.of_bound (hκD.comp hX).ennreal_toReal.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact measureReal_le_one
  refine (ae_eq_condExp_of_forall_setIntegral_eq hX.comap_le (Kallenberg.Internal.Conditioning.integrable_indicator_one (hY hD))
    (fun _ _ _ ↦ hint.integrableOn) ?_
    (hκD.ennreal_toReal.comp (comap_measurable X)).stronglyMeasurable.aestronglyMeasurable).symm
  rintro _ ⟨A, hA, rfl⟩ -
  have hjoint : P (X ⁻¹' A ∩ Y ⁻¹' D) = ∫⁻ ω in X ⁻¹' A, κ (X ω) D ∂P := by
    have h1 : P.map (fun ω ↦ (X ω, Y ω)) (A ×ˢ D) = (P.map X ⊗ₘ κ) (A ×ˢ D) := by rw [HasLaw.map_eq h]
    rw [Measure.map_apply (hX.prodMk hY) (hA.prod hD), Measure.compProd_apply_prod hA hD, setLIntegral_map hA hκD hX] at h1
    exact h1
  have hκX : Measurable fun ω ↦ κ (X ω) D := hκD.comp hX
  rw [integral_toReal hκX.aemeasurable (ae_of_all _ fun ω ↦ measure_lt_top _ _), ← hjoint,
    setIntegral_indicator (hY hD), setIntegral_const, smul_eq_mul, mul_one, Measure.real]

/-- A random measure on `ℝ₊ × S` is measurable for a σ-field if its restrictions to the sets
`[0, n] × S` are. -/
private lemma measurable_of_restrict {Ω S : Type*} {𝓐 : MeasurableSpace Ω} [MeasurableSpace S] {η : Ω → Measure (ℝ≥0 × S)}
    (h : ∀ n : ℕ, Measurable fun ω ↦ (η ω).restrict (Set.Iic (n : ℝ≥0) ×ˢ Set.univ)) : Measurable η := by
  refine Measure.measurable_of_measurable_coe _ fun C hC ↦ ?_
  have heq : (fun ω ↦ η ω C) = fun ω ↦ ⨆ n : ℕ, (η ω).restrict (Set.Iic (n : ℝ≥0) ×ˢ Set.univ) C := by
    funext ω
    have hU : ⋃ n : ℕ, C ∩ Set.Iic (n : ℝ≥0) ×ˢ (Set.univ : Set S) = C := by
      refine Set.Subset.antisymm (Set.iUnion_subset fun n ↦ Set.inter_subset_left) fun p hp ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_ge p.1
      exact Set.mem_iUnion.2 ⟨n, hp, hn, trivial⟩
    have hmono : Monotone fun n : ℕ ↦ C ∩ Set.Iic (n : ℝ≥0) ×ˢ (Set.univ : Set S) := fun a b hab ↦
      Set.inter_subset_inter_right _ (Set.prod_mono (Set.Iic_subset_Iic.2 (by exact_mod_cast hab)) subset_rfl)
    simp_rw [Measure.restrict_apply hC]
    rw [← hmono.measure_iUnion, hU]
  rw [heq]
  exact Measurable.iSup fun n ↦ (Measure.measurable_coe hC).comp (h n)

/-- A process with almost surely continuous paths and almost everywhere measurable values has a
measurable random continuous path. -/
private lemma exists_measurable_path {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : ∀ t, AEMeasurable (B t) P) (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ B t ω) :
    ∃ W : Ω → C(ℝ≥0, ℝ), Measurable W ∧ ∀ᵐ ω ∂P, ∀ t, B t ω = W ω t := by
  classical
  let X : Ω → C(ℝ≥0, ℝ) := fun ω ↦ if h : Continuous fun t ↦ B t ω then ⟨fun t ↦ B t ω, h⟩ else 0
  have hX : ∀ᵐ ω ∂P, ∀ t, B t ω = X ω t := by
    filter_upwards [hc] with ω hω t
    simp [X, hω]
  have hXm : AEMeasurable X P := Kallenberg.Internal.FunctionalConvergence.aemeasurable_continuousMap_of_eval fun t ↦
    (hB t).congr (hX.mono fun ω hω ↦ hω t)
  refine ⟨hXm.mk X, hXm.measurable_mk, ?_⟩
  filter_upwards [hX, hXm.ae_eq_mk] with ω h1 h2 t
  rw [h1 t, h2]

/-- A σ-field independent of the raw path of a process is independent of a version of the path in
the space of the continuous paths. -/
private lemma indep_comap_path {Ω : Type*} {𝓐 _m : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} {W : Ω → C(ℝ≥0, ℝ)}
    (hW : ∀ᵐ ω ∂P, ∀ t, B t ω = W ω t) (h : Indep (MeasurableSpace.comap (fun ω t ↦ B t ω) inferInstance) 𝓐 P) :
    Indep 𝓐 (MeasurableSpace.comap W inferInstance) P := by
  refine Indep.symm ((Indep_iff _ _ _).2 ?_)
  rintro _ C ⟨D, hD, rfl⟩ hC
  rw [← Kallenberg.Internal.FunctionalConvergence.comap_continuousMap_eval] at hD
  obtain ⟨E, hE, rfl⟩ := hD
  have hae : (W ⁻¹' ((fun (w : C(ℝ≥0, ℝ)) (t : ℝ≥0) ↦ w t) ⁻¹' E) : Set Ω) =ᵐ[P] (fun ω t ↦ B t ω) ⁻¹' E := by
    filter_upwards [hW] with ω hω
    have : (fun t ↦ B t ω) = fun t ↦ W ω t := funext hω
    change ((fun t ↦ W ω t) ∈ E) = ((fun t ↦ B t ω) ∈ E)
    rw [this]
  rw [measure_congr hae, measure_congr (ae_eq_set_inter hae (ae_eq_refl C))]
  exact (Indep_iff _ _ _).1 h _ _ ⟨E, hE, rfl⟩ hC

/-- Conditional independence passes to a σ-field whose events are almost surely equal to events of
the first σ-field. -/
private lemma condIndepField_of_le_eventuallyMeasurableSpace {Ω : Type*} {𝓐 𝓑 𝓒 𝓗 m : MeasurableSpace Ω} {P : Measure Ω}
    (h : CondIndepField 𝓐 𝓗 𝓒 P) (hle : 𝓑 ≤ @eventuallyMeasurableSpace Ω 𝓗 (ae P) inferInstance) : CondIndepField 𝓐 𝓑 𝓒 P := by
  intro A H hA hH
  obtain ⟨A', hA', hAA'⟩ := hle A hA
  have h1 : (A ∩ H).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] (A' ∩ H).indicator fun _ ↦ (1 : ℝ) :=
    indicator_ae_eq_of_ae_eq_set (ae_eq_set_inter hAA' (ae_eq_refl H))
  have h2 : A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P] A'.indicator fun _ ↦ (1 : ℝ) := indicator_ae_eq_of_ae_eq_set hAA'
  exact (condExp_congr_ae h1).trans ((h A' H hA' hH).trans ((condExp_congr_ae h2).symm.mul (ae_eq_refl _)))

/-! ### The construction -/

section Construction

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 𝓖 : Filtration ℝ≥0 m} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
  {M V B : ℝ≥0 → Ω → ℝ} {ξ η ζ : Ω → Measure (ℝ≥0 × S)}

/-- The measure of the construction is a probability measure. -/
private lemma isProbabilityMeasure (h : IsCoxBrownianConstruction 𝓕 𝓖 P M V ξ η ζ B) : IsProbabilityMeasure P :=
  h.isBrownianReal.isGaussianProcess.isProbabilityMeasure

/-- The restriction of `η` to `[0, t] × S` is measurable for `𝓕 t`. -/
private lemma measurable_restrict (h : IsCoxBrownianConstruction 𝓕 𝓖 P M V ξ η ζ B) (t : ℝ≥0) :
    Measurable[𝓕 t] fun ω ↦ (η ω).restrict (Set.Iic t ×ˢ Set.univ) :=
  measurable_iff_comap_le.2 (PastFields.le_of_adapted h.isCompensatorMeasure.isMarkedRandomMeasure
    (fun C hC hb ↦ (h.isCompensatorMeasure.isCompensator C hC hb).isIncreasingProcess.adapted) t)

/-- Given `𝓕_∞`, the Cox process `ζ` of the construction has the Poisson law with intensity `η`. -/
theorem coxLaw (h : IsCoxBrownianConstruction 𝓕 𝓖 P M V ξ η ζ B) :
    ∀ D, MeasurableSet D → P⟦ζ ⁻¹' D | ⨆ s, 𝓕 s⟧ =ᵐ[P] fun ω ↦ (poissonKernel _ (η ω) D).toReal := by
  intro D hD
  have := isProbabilityMeasure h
  have := (Kallenberg.isPoissonKernel_poissonKernel (S := ℝ≥0 × S)).1.isMarkovKernel
  have hηm : Measurable η := h.isCompensatorMeasure.isMarkedRandomMeasure.measurable
  have hζm : Measurable ζ := h.isCoxProcess.measurable
  have hηF : MeasurableSpace.comap η inferInstance ≤ ⨆ s, 𝓕 s := by
    refine measurable_iff_comap_le.1 (measurable_of_restrict fun n ↦ ?_)
    exact (measurable_restrict h n).mono (le_iSup (fun s ↦ (𝓕 s : MeasurableSpace Ω)) (n : ℝ≥0)) le_rfl
  have h1 := (Kallenberg.Internal.Conditioning.condIndepField_iff_condExp_sup_ae_eq (iSup_le 𝓕.le) hηm.comap_le hζm.comap_le).1
    (Kallenberg.Internal.Conditioning.condIndepField_comm.1 h.condIndepField) (ζ ⁻¹' D) ⟨D, hD, rfl⟩
  rw [sup_eq_left.2 hηF] at h1
  exact h1.trans (condExp_preimage_of_hasCondDistrib hηm hζm h.isCoxProcess.hasCondDistrib hD)

/-- The past of the Cox process `ζ` is conditionally independent of `𝓕_∞` given `𝓕 t`. -/
private lemma condIndepField_timePast (h : IsCoxBrownianConstruction 𝓕 𝓖 P M V ξ η ζ B) (t : ℝ≥0) :
    CondIndepField (𝓕 t) (timePast ζ t) (⨆ s, 𝓕 s) P := by
  have := isProbabilityMeasure h
  have hFle : (𝓕 t : MeasurableSpace Ω) ≤ ⨆ s, 𝓕 s := le_iSup (fun s ↦ (𝓕 s : MeasurableSpace Ω)) t
  have hFm : (⨆ s, 𝓕 s : MeasurableSpace Ω) ≤ m := iSup_le 𝓕.le
  have hA : MeasurableSet (Set.Iic t ×ˢ (Set.univ : Set S)) := measurableSet_Iic.prod MeasurableSet.univ
  have hR : Measurable fun ν : Measure (ℝ≥0 × S) ↦ ν.restrict (Set.Iic t ×ˢ Set.univ) :=
    Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure hA
  have hζt : timePast ζ t ≤ m := (hR.comp h.isCoxProcess.measurable).comap_le
  refine Kallenberg.Internal.Conditioning.condIndepField_comm.1
    ((Kallenberg.Internal.Conditioning.condIndepField_iff_condExp_sup_ae_eq hFm (𝓕.le t) hζt).2 ?_)
  rintro _ ⟨E, hE, rfl⟩
  rw [sup_eq_left.2 hFle]
  let g : Ω → ℝ := fun ω ↦ (poissonKernel (ℝ≥0 × S) ((η ω).restrict (Set.Iic t ×ˢ Set.univ)) E).toReal
  have hg : StronglyMeasurable[𝓕 t] g :=
    (((poissonKernel (ℝ≥0 × S)).measurable_coe hE).comp (measurable_restrict h t)).ennreal_toReal.stronglyMeasurable
  have h1 : P⟦(fun ω ↦ (ζ ω).restrict (Set.Iic t ×ˢ Set.univ)) ⁻¹' E | ⨆ s, 𝓕 s⟧ =ᵐ[P] g := by
    refine (coxLaw h _ (hR hE)).trans (ae_of_all _ fun ω ↦ ?_)
    change (poissonKernel (ℝ≥0 × S) (η ω) _).toReal = (poissonKernel (ℝ≥0 × S) ((η ω).restrict (Set.Iic t ×ˢ Set.univ)) E).toReal
    rw [← Kallenberg.Internal.VagueConvergence.map_restrict_poissonKernel_eq hA (h.isCompensatorMeasure.isMarkedRandomMeasure.isBoundedlyFinite ω), Measure.map_apply hR hE]
  have h2 := (condExp_condExp_of_le (μ := P) hFle hFm).symm.trans (condExp_congr_ae h1)
  rw [condExp_of_stronglyMeasurable (𝓕.le t) hg (integrable_condExp.congr h1)] at h2
  exact h1.trans h2.symm

/-- The σ-field generated by `𝓕 t`, the past of the Cox process `ζ` and the past of `B ∘ V` is
conditionally independent of `𝓕_∞` given `𝓕 t`. -/
theorem raw (h : IsCoxBrownianConstruction 𝓕 𝓖 P M V ξ η ζ B) :
    ∀ t, CondIndepField (𝓕 t) (jointPast 𝓕 ζ (clockedProcess B V) t) (⨆ s, 𝓕 s) P := by
  intro t
  have := isProbabilityMeasure h
  have hFm : (⨆ s, 𝓕 s : MeasurableSpace Ω) ≤ m := iSup_le 𝓕.le
  have hζm : Measurable ζ := h.isCoxProcess.measurable
  have hζt : timePast ζ t ≤ MeasurableSpace.comap ζ inferInstance :=
    ((Kallenberg.Internal.InfinitelyDivisible.measurable_restrict_measure (measurableSet_Iic.prod MeasurableSet.univ)).comp
      (comap_measurable ζ)).comap_le
  obtain ⟨W, hWm, hW⟩ := exists_measurable_path h.isBrownianReal.aemeasurable h.isBrownianReal.cont
  have hind := indep_comap_path hW h.indep
  have hle : 𝓕 t ⊔ timePast ζ t ≤ MeasurableSpace.comap ζ inferInstance ⊔ ⨆ s, 𝓕 s :=
    sup_le ((le_iSup (fun s ↦ (𝓕 s : MeasurableSpace Ω)) t).trans le_sup_right) (hζt.trans le_sup_left)
  have hζF : MeasurableSpace.comap ζ inferInstance ⊔ ⨆ s, 𝓕 s ≤ m := sup_le hζm.comap_le hFm
  let 𝓗 : MeasurableSpace Ω := 𝓕 t ⊔ timePast ζ t ⊔ MeasurableSpace.comap W inferInstance
  have hF𝓗 : (𝓕 t : MeasurableSpace Ω) ≤ 𝓗 := le_sup_left.trans le_sup_left
  -- the larger σ-field, with the whole path
  have hbig : CondIndepField (𝓕 t) 𝓗 (⨆ s, 𝓕 s) P := by
    refine (Kallenberg.Internal.Conditioning.condIndepField_iff_condExp_sup_ae_eq (sup_le (hle.trans hζF) hWm.comap_le) (𝓕.le t) hFm).2
      fun H hH ↦ ?_
    rw [sup_eq_left.2 hF𝓗]
    have h1 := Kallenberg.Internal.BrownianCalculus.condExp_sup_of_indep hle hζF hWm.comap_le hind
      (ξ := H.indicator fun _ ↦ (1 : ℝ)) (stronglyMeasurable_const.indicator (le_sup_right (a := MeasurableSpace.comap ζ inferInstance) H hH))
      (Kallenberg.Internal.Conditioning.integrable_indicator_one (hFm H hH))
    have h2 := (Kallenberg.Internal.Conditioning.condIndepField_iff_condExp_sup_ae_eq (hζt.trans hζm.comap_le) (𝓕.le t) hFm).1
      (condIndepField_timePast h t) H hH
    rw [sup_comm] at h2
    exact h1.trans h2
  -- the clocked process, up to null sets
  have hV := Kallenberg.stronglyAdapted_of_isCovariation h.isContinuousLocalMartingale.stronglyAdapted
    h.isContinuousLocalMartingale.stronglyAdapted h.isCovariation
  have hsub : jointPast 𝓕 ζ (clockedProcess B V) t ≤ @eventuallyMeasurableSpace Ω 𝓗 (ae P) inferInstance := by
    refine sup_le (le_sup_left.trans le_eventuallyMeasurableSpace) (iSup₂_le fun s hs ↦ ?_)
    have hVs : Measurable[𝓗] fun ω ↦ (V s ω).toNNReal :=
      ((hV s).measurable.mono ((𝓕.mono hs).trans hF𝓗) le_rfl).real_toNNReal
    have hWs : Measurable[𝓗] W := measurable_iff_comap_le.2 le_sup_right
    have hN := Kallenberg.Internal.FunctionalConvergence.measurable_eval_path hWs hVs
    refine measurable_iff_comap_le.1 (hN.eventuallyMeasurable_of_eventuallyEq (l := ae P) ?_)
    filter_upwards [hW] with ω hω
    exact hω _
  exact condIndepField_of_le_eventuallyMeasurableSpace hbig hsub

/-- [kallenberg2021], Lemma 16.21 (i): the filtration `𝓖` generated by `𝓕`, the Cox process `ζ` and
the process `B ∘ [M]` is a standard extension of `𝓕`. -/
theorem extension [𝓕.IsRightContinuous] (h : IsCoxBrownianConstruction 𝓕 𝓖 P M V ξ η ζ B) :
    IsStandardExtension 𝓕 𝓖 P := by
  have := isProbabilityMeasure h
  have hFm : (⨆ s, 𝓕 s : MeasurableSpace Ω) ≤ m := iSup_le 𝓕.le
  have hFJ (t : ℝ≥0) : (𝓕 t : MeasurableSpace Ω) ≤ jointPast 𝓕 ζ (clockedProcess B V) t := le_sup_left.trans le_sup_left
  have hJm (t : ℝ≥0) : jointPast 𝓕 ζ (clockedProcess B V) t ≤ m := (h.jointPast_le t).trans (𝓖.le t)
  have hle (t : ℝ≥0) : 𝓕 t ≤ 𝓖 t := (hFJ t).trans (h.jointPast_le t)
  refine ⟨hle, fun t ↦ (Kallenberg.Internal.Conditioning.condIndepField_iff_condExp_sup_ae_eq (𝓖.le t) (𝓕.le t) hFm).2 fun H hH ↦ ?_⟩
  rw [sup_eq_left.2 (hle t)]
  have hint : Integrable (H.indicator fun _ ↦ (1 : ℝ)) P := Kallenberg.Internal.Conditioning.integrable_indicator_one (hFm H hH)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (𝓖.le t) hint (fun _ _ _ ↦ integrable_condExp.integrableOn)
    (fun A hA _ ↦ ?_) (stronglyMeasurable_condExp.mono (hle t)).aestronglyMeasurable).symm
  refine (Kallenberg.Internal.BrownianCalculus.setIntegral_condExp_of_forall_gt hint fun u hu ↦ ?_).symm
  have hAu := h.le_jointPast t u hu A hA
  have h1 := (Kallenberg.Internal.Conditioning.condIndepField_iff_condExp_sup_ae_eq (hJm u) (𝓕.le u) hFm).1 (raw h u) H hH
  rw [sup_eq_left.2 (hFJ u)] at h1
  rw [← setIntegral_condExp (hJm u) hint hAu]
  exact setIntegral_congr_ae (hJm u A hAu) (h1.mono fun ω hω _ ↦ hω)

end Construction

end JointPast

/-- [kallenberg2021], Lemma 16.21 (i): the filtration `𝓖` generated by `𝓕`, the Cox process `ζ` and
the process `B ∘ [M]` is a standard extension of `𝓕`. -/
theorem IsCoxBrownianConstruction_isStandardExtension {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} {𝓕 𝓖 : Filtration ℝ≥0 m}
    [MeasurableSpace S] [Bornology S] [LocalizedSpace S] {M V B : ℝ≥0 → Ω → ℝ} {ξ η ζ : Ω → Measure (ℝ≥0 × S)} [𝓕.IsRightContinuous]
    (h : IsCoxBrownianConstruction 𝓕 𝓖 P M V ξ η ζ B) : IsStandardExtension 𝓕 𝓖 P :=
  JointPast.extension h

end Kallenberg.Internal.Semimartingales
