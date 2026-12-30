/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsSequence
public import Kallenberg.Internal.Exchangeability.UniformFamilyChecks
public import Kallenberg.Internal.Exchangeability.ConditionalProductLaws
public import Kallenberg.Internal.Exchangeability.MixtureMeasurability
public import Kallenberg.Internal.Exchangeability.DirectingMeasureLaw

/-! # Auxiliary results: Directing measure of a coded sequence

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.CodingFunctions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.Exchangeability

variable {Ω S : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [MeasurableSpace S]

/-- Step for [kallenberg2021], Corollary 27.3: if `f : I × I → S` is measurable and
`(α, ζ 0, ζ 1, …)` is a uniform family, then the sequence `j ↦ f (α, ζ j)` is conditionally i.i.d.
given `σ(α)`, with conditional law the image of Lebesgue measure by `x ↦ f (α, x)`. -/
theorem isConditionallyIID_map_of_isUniformFamily {f : I × I → S} (hf : Measurable f) {α : Ω → I}
    {ζ : ℕ → Ω → I} (hU : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ζ) P) :
    IsConditionallyIID (MeasurableSpace.comap α inferInstance) (fun j ω ↦ f (α ω, ζ j ω))
      (fun ω ↦ (volume : Measure I).map fun x ↦ f (α ω, x)) P := by
  classical
  obtain ⟨hα_meas, hα_law, hζU, -⟩ := isUniformFamily_option_elim_iff.mp hU
  have hP : IsProbabilityMeasure P := hα_law.isProbabilityMeasure
  let ν₀ : I → Measure S := fun a ↦ (volume : Measure I).map fun x ↦ f (a, x)
  let νζ : Measure (ℕ → I) := Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I)
  have hζ_meas : ∀ j, Measurable (ζ j) := hζU.measurable
  have hpair_law : HasLaw (fun ω ↦ (α ω, fun j ↦ ζ j ω)) (volume.prod νζ) P := hasLaw_prodMk_of_isUniformFamily hU
  have hν₀_meas : Measurable ν₀ := by
    change Measurable (fun a : I ↦ (volume : Measure I).map fun x ↦ f (a, x))
    have h1 : Measurable (fun a : I ↦ (volume : Measure I).map (Prod.mk a)) :=
      Measurable.map_prodMk_left
    have h2 : Measurable (fun μ : Measure (I × I) ↦ μ.map f) := Measure.measurable_map f hf
    have hcomp : (fun a : I ↦ (volume : Measure I).map fun x ↦ f (a, x)) =
        fun a : I ↦ ((volume : Measure I).map (Prod.mk a)).map f := by
      funext a
      rw [Measure.map_map hf measurable_prodMk_left]
      rfl
    rw [hcomp]
    exact h2.comp h1
  have hν₀_prob : ∀ a : I, IsProbabilityMeasure (ν₀ a) := fun _ ↦ inferInstance
  have hX_meas : Measurable (fun ω (i : ℕ) ↦ f (α ω, ζ i ω)) := by
    rw [measurable_pi_iff]
    intro i
    exact hf.comp (hα_meas.prodMk (hζ_meas i))
  have hcond : HasConditionalLaw (MeasurableSpace.comap α inferInstance)
      (fun ω (i : ℕ) ↦ f (α ω, ζ i ω))
      (fun ω ↦ Measure.infinitePi fun _ : ℕ ↦ ν₀ (α ω)) P := by
    refine hasConditionalLaw_infinitePi_of_integral_box hα_meas.comap_le hX_meas.aemeasurable
      (hν₀_meas.comp (comap_measurable α))
      (Filter.Eventually.of_forall fun ω ↦ hν₀_prob (α ω)) ?_
    intro s t ht G hG
    obtain ⟨A, hA, hAeq⟩ := MeasurableSpace.measurableSet_comap.1 hG
    rw [← hAeq]
    let D : Set (I × (ℕ → I)) := {p | p.1 ∈ A ∧ ∀ i ∈ s, f (p.1, p.2 i) ∈ t i}
    have hD : MeasurableSet D := by
      have hD_eq : D = (A ×ˢ Set.univ) ∩
          ⋂ i ∈ s, {p : I × (ℕ → I) | f (p.1, p.2 i) ∈ t i} := by
        ext p
        simp [D, Set.mem_iInter]
      rw [hD_eq]
      refine MeasurableSet.inter (hA.prod MeasurableSet.univ) ?_
      refine Finset.measurableSet_biInter s fun i _ ↦ ?_
      have hmi : Measurable fun p : I × (ℕ → I) ↦ f (p.1, p.2 i) :=
        hf.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
      exact hmi (ht i)
    have h1 : P.real (α ⁻¹' A ∩ ⋂ i ∈ s, (fun ω ↦ f (α ω, ζ i ω)) ⁻¹' t i) =
        (volume.prod νζ).real D := by
      have hpre : (fun ω ↦ (α ω, fun j ↦ ζ j ω)) ⁻¹' D =
          α ⁻¹' A ∩ ⋂ i ∈ s, (fun ω ↦ f (α ω, ζ i ω)) ⁻¹' t i := by
        ext ω
        simp [D, Set.mem_iInter]
      rw [← hpre]
      exact hpair_law.measureReal_eq hD
    have h2 : (volume.prod νζ) D = ∫⁻ a in A, ∏ i ∈ s, (ν₀ a) (t i) ∂volume := by
      rw [Measure.prod_apply hD]
      have hsec : ∀ a : I, νζ (Prod.mk a ⁻¹' D) =
          if a ∈ A then νζ (⋂ i ∈ s, (fun z : ℕ → I ↦ f (a, z i)) ⁻¹' t i) else 0 := by
        intro a
        by_cases ha : a ∈ A
        · have hset : Prod.mk a ⁻¹' D =
              ⋂ i ∈ s, (fun z : ℕ → I ↦ f (a, z i)) ⁻¹' t i := by
            ext z
            simp [D, ha, Set.mem_iInter]
          rw [hset]
          simp [ha]
        · have hset : Prod.mk a ⁻¹' D = ∅ := by
            ext z
            simp [D, ha]
          rw [hset]
          simp [ha]
      simp_rw [hsec]
      rw [show (∫⁻ a, if a ∈ A then
            νζ (⋂ i ∈ s, (fun z : ℕ → I ↦ f (a, z i)) ⁻¹' t i) else 0 ∂volume) =
          ∫⁻ a, A.indicator (fun a ↦ νζ (⋂ i ∈ s, (fun z : ℕ → I ↦ f (a, z i)) ⁻¹' t i)) a ∂volume
          from rfl]
      rw [lintegral_indicator hA]
      refine lintegral_congr fun a ↦ ?_
      have hprob_a : IsProbabilityMeasure (ν₀ a) := hν₀_prob a
      let F_a : (ℕ → I) → (ℕ → S) := fun z i ↦ f (a, z i)
      have hF_a : Measurable F_a := by
        rw [measurable_pi_iff]
        intro i
        exact hf.comp (measurable_const.prodMk (measurable_pi_apply i))
      have hpre_a : (⋂ i ∈ s, (fun z : ℕ → I ↦ f (a, z i)) ⁻¹' t i) =
          F_a ⁻¹' ((s : Set ℕ).pi t) := by
        ext z
        simp [F_a, Set.mem_iInter]
      rw [hpre_a, ← Measure.map_apply hF_a (MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i)]
      have hmap : νζ.map F_a = Measure.infinitePi fun _ : ℕ ↦ ν₀ a := by
        simpa [F_a, νζ, ν₀] using
          (Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ (volume : Measure I))
            (f := fun (_ : ℕ) (x : I) ↦ f (a, x))
            (fun _ ↦ hf.comp (measurable_const.prodMk measurable_id)))
      rw [hmap, Measure.infinitePi_pi (μ := fun _ : ℕ ↦ ν₀ a) (s := s) (t := t) (fun i _ ↦ ht i)]
    have hreal_eq : (∫⁻ a in A, ∏ i ∈ s, (ν₀ a) (t i) ∂volume).toReal =
        ∫ a in A, ∏ i ∈ s, (ν₀ a).real (t i) ∂volume := by
      have hfm : AEMeasurable (fun a : I ↦ ∏ i ∈ s, (ν₀ a) (t i)) (volume.restrict A) := by
        refine (Finset.measurable_prod _ fun i _ ↦ ?_).aemeasurable
        exact (Measure.measurable_coe (ht i)).comp hν₀_meas
      have hfin : ∀ᵐ a ∂(volume.restrict A), (∏ i ∈ s, (ν₀ a) (t i)) < ∞ := by
        filter_upwards with a
        have hprob_a : IsProbabilityMeasure (ν₀ a) := hν₀_prob a
        exact (Finset.prod_le_one fun i _ ↦ prob_le_one).trans_lt ENNReal.one_lt_top
      rw [← integral_toReal hfm hfin]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_prod]
      simp only [Measure.real_def]
    have h3 : ∫ a in A, ∏ i ∈ s, (ν₀ a).real (t i) ∂volume =
        ∫ ω in α ⁻¹' A, ∏ i ∈ s, (ν₀ (α ω)).real (t i) ∂P := by
      have hg_meas : Measurable fun a : I ↦ ∏ i ∈ s, (ν₀ a).real (t i) := by
        refine Finset.measurable_prod _ fun i _ ↦ ?_
        exact Measurable.ennreal_toReal ((Measure.measurable_coe (ht i)).comp hν₀_meas)
      rw [← hα_law.map_eq]
      exact setIntegral_map (μ := P) (g := α)
        (f := fun a : I ↦ ∏ i ∈ s, (ν₀ a).real (t i)) hA
        hg_meas.aestronglyMeasurable hα_meas.aemeasurable
    calc
      P.real (α ⁻¹' A ∩ ⋂ i ∈ s, (fun ω ↦ f (α ω, ζ i ω)) ⁻¹' t i)
          = (volume.prod νζ).real D := h1
      _ = ((volume.prod νζ) D).toReal := by rw [Measure.real_def]
      _ = (∫⁻ a in A, ∏ i ∈ s, (ν₀ a) (t i) ∂volume).toReal := by rw [h2]
      _ = ∫ a in A, ∏ i ∈ s, (ν₀ a).real (t i) ∂volume := hreal_eq
      _ = ∫ ω in α ⁻¹' A, ∏ i ∈ s, (ν₀ (α ω)).real (t i) ∂P := h3
  refine ⟨hα_meas.comap_le, hν₀_meas.comp (comap_measurable α), ?_, hcond⟩
  exact Filter.Eventually.of_forall fun ω ↦ hν₀_prob (α ω)

/-- Step for [kallenberg2021], Corollary 27.3: if `ξ j = f (α, ζ j)` almost surely for a uniform
family `(α, ζ 0, ζ 1, …)`, then `ξ` is conditionally i.i.d. given `σ(α)`, with conditional law the
image of Lebesgue measure by `x ↦ f (α, x)`. -/
theorem isConditionallyIID_of_isUniformFamily {ξ : ℕ → Ω → S} (hξ : ∀ k, Measurable (ξ k))
    {f : I × I → S} (hf : Measurable f) {α : Ω → I} {ζ : ℕ → Ω → I}
    (hU : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ζ) P)
    (h : ∀ᵐ ω ∂P, ∀ j, ξ j ω = f (α ω, ζ j ω)) :
    IsConditionallyIID (MeasurableSpace.comap α inferInstance) ξ
      (fun ω ↦ (volume : Measure I).map fun x ↦ f (α ω, x)) P := by
  classical
  have hP : IsProbabilityMeasure P := hU.iIndepFun.isProbabilityMeasure
  have hdirect := isConditionallyIID_map_of_isUniformFamily hf hU
  have hY_meas : Measurable (fun ω (i : ℕ) ↦ ξ i ω) := measurable_pi_iff.mpr hξ
  have hcond : HasConditionalLaw (MeasurableSpace.comap α inferInstance)
      (fun ω (i : ℕ) ↦ ξ i ω)
      (fun ω ↦ Measure.infinitePi fun _ : ℕ ↦ (volume : Measure I).map fun x ↦ f (α ω, x)) P := by
    refine ⟨hY_meas.aemeasurable, ?_⟩
    intro B hB
    have hind : (fun ω ↦ ((fun ω (i : ℕ) ↦ ξ i ω) ⁻¹' B).indicator (fun _ : Ω ↦ (1 : ℝ)) ω) =ᵐ[P]
        (fun ω ↦ ((fun ω (i : ℕ) ↦ f (α ω, ζ i ω)) ⁻¹' B).indicator
          (fun _ : Ω ↦ (1 : ℝ)) ω) := by
      filter_upwards [h] with ω hω
      have hseq : (fun i : ℕ ↦ ξ i ω) = fun i : ℕ ↦ f (α ω, ζ i ω) := funext hω
      simp only [Set.indicator]
      change (if (fun i : ℕ ↦ ξ i ω) ∈ B then (1 : ℝ) else 0) =
        (if (fun i : ℕ ↦ f (α ω, ζ i ω)) ∈ B then (1 : ℝ) else 0)
      rw [hseq]
    have hce : P⟦(fun ω (i : ℕ) ↦ ξ i ω) ⁻¹' B | MeasurableSpace.comap α inferInstance⟧ =ᵐ[P]
        P⟦(fun ω (i : ℕ) ↦ f (α ω, ζ i ω)) ⁻¹' B | MeasurableSpace.comap α inferInstance⟧ :=
      condExp_congr_ae (μ := P) hind
    exact hce.trans (hdirect.hasConditionalLaw.condExp_eq B hB)
  exact ⟨hdirect.le, hdirect.measurable, hdirect.ae_isProbabilityMeasure, hcond⟩

/-- [kallenberg2021], Corollary 27.3, last assertion: if `ξ j = f (α, ζ j)` almost surely for a
uniform family `(α, ζ 0, ζ 1, …)`, then `ξ` is directed by the random measure
`ω ↦ (volume).map (x ↦ f (α ω, x))`. -/
theorem isIIDDirectedBy_map_of_isUniformFamily {ξ : ℕ → Ω → S} (hξ : ∀ k, Measurable (ξ k))
    {f : I × I → S} (hf : Measurable f) {α : Ω → I} {ζ : ℕ → Ω → I}
    (hU : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ζ) P)
    (h : ∀ᵐ ω ∂P, ∀ j, ξ j ω = f (α ω, ζ j ω)) :
    IsIIDDirectedBy ξ (fun ω ↦ (volume : Measure I).map fun x ↦ f (α ω, x)) P := by
  have hP : IsProbabilityMeasure P := hU.iIndepFun.isProbabilityMeasure
  have hcond := isConditionallyIID_of_isUniformFamily hξ hf hU h
  let η : Ω → Measure S := fun ω ↦ (volume : Measure I).map fun x ↦ f (α ω, x)
  exact isConditionallyIID_of_le_of_measurable hcond hcond.measurable.comap_le (comap_measurable η)

/-- Pulling back a family that is directed by a random measure along a measure-preserving map
preserves the directing random measure. -/
theorem _root_.ProbabilityTheory.IsIIDDirectedBy.comp_measurePreserving {Ω Ω' S : Type*}
    [MeasurableSpace S] {m : MeasurableSpace Ω} {m' : MeasurableSpace Ω'} {P : Measure Ω}
    {P' : Measure Ω'} {ι : Type*} {ξ : ι → Ω → S} {ν : Ω → Measure S} [IsFiniteMeasure P]
    (hν : IsIIDDirectedBy ξ ν P) {π : Ω' → Ω} (hπ : MeasurePreserving π P' P) :
    IsIIDDirectedBy (fun i ω ↦ ξ i (π ω)) (fun ω ↦ ν (π ω)) P' := by
  have hP' : IsFiniteMeasure P' := by
    have hmaps : P'.map π Set.univ = P' Set.univ := by
      simpa only [Set.preimage_univ] using Measure.map_apply hπ.measurable MeasurableSet.univ
    have h1 : P' Set.univ = P Set.univ := by
      rw [← hmaps, hπ.map_eq]
    refine ⟨?_⟩
    rw [h1]
    exact measure_lt_top P Set.univ
  have hν_meas : Measurable ν := Measurable.of_comap_le hν.le
  let νπ : Ω' → Measure S := fun ω ↦ ν (π ω)
  have hνπ_meas : Measurable νπ := hν_meas.comp hπ.measurable
  let η : Ω → Measure (ι → S) := fun ω ↦ Measure.infinitePi fun _ : ι ↦ ν ω
  let ηπ : Ω' → Measure (ι → S) := fun ω ↦ Measure.infinitePi fun _ : ι ↦ νπ ω
  have hη_meas : Measurable η := measurable_infinitePi_const.comp hν_meas
  have hνπ_prob : ∀ᵐ ω ∂P', IsProbabilityMeasure (νπ ω) :=
    hπ.quasiMeasurePreserving.ae hν.ae_isProbabilityMeasure
  have hηπ_cond_meas : Measurable[MeasurableSpace.comap νπ inferInstance] ηπ :=
    measurable_infinitePi_const.comp (comap_measurable νπ)
  have hη_cond_meas : Measurable[MeasurableSpace.comap ν inferInstance] η :=
    measurable_infinitePi_const.comp hν.measurable
  have hcond : HasConditionalLaw (MeasurableSpace.comap νπ inferInstance) (fun ω (i : ι) ↦ ξ i (π ω)) ηπ P' := by
    refine (hasConditionalLaw_iff_measure_inter_eq hνπ_meas.comap_le
      (hν.hasConditionalLaw.aemeasurable.comp_quasiMeasurePreserving hπ.quasiMeasurePreserving)
      hηπ_cond_meas ?_).2 ?_
    · filter_upwards [hνπ_prob] with ω hω
      infer_instance
    intro B hB G hG
    obtain ⟨A, hA, hAeq⟩ := MeasurableSpace.measurableSet_comap.1 hG
    let G₀ : Set Ω := ν ⁻¹' A
    have hG₀_comap : MeasurableSet[MeasurableSpace.comap ν inferInstance] G₀ := ⟨A, hA, rfl⟩
    have hG₀ : MeasurableSet G₀ := hν_meas hA
    have hG_eq : G = π ⁻¹' G₀ := by
      rw [← hAeq]
      rfl
    have hYpre : (fun ω (i : ι) ↦ ξ i (π ω)) ⁻¹' B =
        π ⁻¹' ((fun ω (i : ι) ↦ ξ i ω) ⁻¹' B) := rfl
    have hS_null : NullMeasurableSet (G₀ ∩ (fun ω (i : ι) ↦ ξ i ω) ⁻¹' B) (P'.map π) := by
      rw [hπ.map_eq]
      exact hG₀.nullMeasurableSet.inter
        (hν.hasConditionalLaw.aemeasurable.nullMeasurableSet_preimage hB)
    have hLHS : P' (G ∩ (fun ω (i : ι) ↦ ξ i (π ω)) ⁻¹' B) =
        P (G₀ ∩ (fun ω (i : ι) ↦ ξ i ω) ⁻¹' B) := by
      rw [hG_eq, hYpre, ← Set.preimage_inter, ← hπ.map_eq]
      exact (Measure.map_apply₀ hπ.measurable.aemeasurable hS_null).symm
    have hRHS : ∫⁻ ω in G, ηπ ω B ∂P' = ∫⁻ ω in G₀, η ω B ∂P := by
      rw [hG_eq]
      have hf_meas : Measurable fun ω : Ω ↦ η ω B := (Measure.measurable_coe hB).comp hη_meas
      have h := setLIntegral_map (μ := P') (g := π) (f := fun ω : Ω ↦ η ω B) hG₀ hf_meas
        hπ.measurable
      rw [hπ.map_eq] at h
      exact h.symm
    have hν_cond_prob : ∀ᵐ ω ∂P, IsProbabilityMeasure (η ω) := by
      filter_upwards [hν.ae_isProbabilityMeasure] with ω hω
      infer_instance
    have hcondν := (hasConditionalLaw_iff_measure_inter_eq hν.le hν.hasConditionalLaw.aemeasurable
      hη_cond_meas hν_cond_prob).1 hν.hasConditionalLaw B hB G₀ hG₀_comap
    exact hLHS.trans (hcondν.trans hRHS.symm)
  refine ⟨hνπ_meas.comap_le, comap_measurable νπ, ?_, hcond⟩
  filter_upwards [hνπ_prob] with ω hω
  infer_instance

/-- [kallenberg2021], Corollary 27.3, last assertion, when the coding is on an extension of the
space: every directing random measure `ν` of `ξ` is almost surely the image of Lebesgue measure by
`x ↦ f (α, x)`. -/
theorem ae_eq_map_of_isIIDDirectedBy_of_isUniformFamily [MeasurableSpace.CountablyGenerated S]
    {ξ : ℕ → Ω → S} (hξ : ∀ k, Measurable (ξ k)) {ν : Ω → Measure S} (hν : IsIIDDirectedBy ξ ν P)
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {π : Ω' → Ω}
    (hπ : MeasurePreserving π P' P) {f : I × I → S} (hf : Measurable f) {α : Ω' → I}
    {ζ : ℕ → Ω' → I} (hU : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ζ) P')
    (h : ∀ᵐ ω ∂P', ∀ j, ξ j (π ω) = f (α ω, ζ j ω)) :
    ∀ᵐ ω ∂P', ν (π ω) = (volume : Measure I).map fun x ↦ f (α ω, x) := by
  have hP' : IsProbabilityMeasure P' :=
    (isUniformFamily_option_elim_iff.mp hU).2.1.isProbabilityMeasure
  have hP : IsProbabilityMeasure P := by
    rw [← hπ.map_eq]
    infer_instance
  have hξ' : ∀ k, Measurable (fun ω : Ω' ↦ ξ k (π ω)) :=
    fun k ↦ (hξ k).comp hπ.measurable
  have hν' : IsIIDDirectedBy (fun k ω ↦ ξ k (π ω))
      (fun ω ↦ (volume : Measure I).map fun x ↦ f (α ω, x)) P' :=
    isIIDDirectedBy_map_of_isUniformFamily hξ' hf hU h
  have hνπ : IsIIDDirectedBy (fun k ω ↦ ξ k (π ω)) (fun ω ↦ ν (π ω)) P' :=
    hν.comp_measurePreserving hπ
  exact (ae_eq_of_isIIDDirectedBy hν' hνπ).symm

end Kallenberg.Internal.Exchangeability
