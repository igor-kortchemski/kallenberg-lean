/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Exchangeability.Definitions
public import Kallenberg.Exchangeability.DefinitionsSequence
public import Kallenberg.Internal.Exchangeability.DeFinettiRepresentation
public import Kallenberg.Internal.Exchangeability.DirectingMeasureCoding
public import Kallenberg.Internal.Exchangeability.UniformFamilyChecks
public import Kallenberg.Internal.Exchangeability.MixtureMeasurability
public import Kallenberg.Internal.Exchangeability.ArrayRepresentationInLaw
public import Kallenberg.Internal.Measure.OrbitMeasures
public import Mathlib.Probability.Kernel.Representation
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-! # Auxiliary results: Coding of an exchangeable sequence on an extension

Lemmas for the proofs of the statements of `Kallenberg.Exchangeability.CodingFunctions`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

universe u v

namespace Kallenberg.Internal.Exchangeability

/-- If `g₁ ∘ f` and `g₂ ∘ f` have the same law, for a measure preserving map `f`, then `g₁` and `g₂`
have the same law. -/
private lemma identDistrib_of_comp_measurePreserving {Ω Ω' E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace E] {P : Measure Ω} {P' : Measure Ω'} {f : Ω' → Ω}
    (hf : MeasurePreserving f P' P) {g₁ g₂ : Ω → E}
    (hg₁ : AEMeasurable g₁ P) (hg₂ : AEMeasurable g₂ P)
    (h : IdentDistrib (fun ω' ↦ g₁ (f ω')) (fun ω' ↦ g₂ (f ω')) P' P') :
    IdentDistrib g₁ g₂ P P := by
  have hP : P'.map f = P := hf.map_eq
  have hg₁map : AEMeasurable g₁ (P'.map f) := by rwa [hP]
  have hg₂map : AEMeasurable g₂ (P'.map f) := by rwa [hP]
  refine ⟨hg₁, hg₂, ?_⟩
  calc
    P.map g₁ = (P'.map f).map g₁ := by rw [hP]
    _ = P'.map (g₁ ∘ f) := hg₁map.map_map_of_aemeasurable hf.measurable.aemeasurable
    _ = P'.map (g₂ ∘ f) := h.map_eq
    _ = (P'.map f).map g₂ := (hg₂map.map_map_of_aemeasurable hf.measurable.aemeasurable).symm
    _ = P.map g₂ := by rw [hP]

/-- The law of a sequence directed by a random probability measure `η` is the mixture `∫ η^∞ dP`. -/
private lemma map_eq_bind_infinitePi_of_isIIDDirectedBy {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → S} (hX : ∀ j, Measurable (X j))
    {η : Ω → Measure S} (hη : IsIIDDirectedBy X η P) :
    P.map (fun ω j ↦ X j ω) =
      P.bind (fun ω ↦ Measure.infinitePi fun _ : ℕ ↦ η ω) := by
  have hX_pi : Measurable (fun ω j ↦ X j ω) := measurable_pi_iff.mpr hX
  have hη_meas : Measurable η := hη.measurable.mono hη.le le_rfl
  have hν_meas : Measurable[MeasurableSpace.comap η inferInstance]
      (fun ω ↦ Measure.infinitePi fun _ : ℕ ↦ η ω) :=
    measurable_infinitePi_const.comp hη.measurable
  have hν_prob : ∀ᵐ ω ∂P, IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ η ω) := by
    filter_upwards [hη.ae_isProbabilityMeasure] with ω hω
    have : IsProbabilityMeasure (η ω) := hω
    infer_instance
  have hPin : Measurable fun μ : Measure S ↦ Measure.infinitePi fun _ : ℕ ↦ μ :=
    measurable_infinitePi_const (ι := ℕ) (S := S)
  have hν_aemeas : AEMeasurable (fun ω : Ω ↦ Measure.infinitePi fun _ : ℕ ↦ η ω) P := by
    simpa only [Function.comp_def] using (hPin.comp hη_meas).aemeasurable
  ext B hB
  rw [Measure.map_apply hX_pi hB, Measure.bind_apply hB hν_aemeas]
  have h := (hasConditionalLaw_iff_measure_inter_eq hη.le hX_pi.aemeasurable hν_meas hν_prob).1
    hη.hasConditionalLaw B hB Set.univ MeasurableSet.univ
  simpa using h

/-- [kallenberg2021], Corollary 27.3: an infinite sequence `ξ` in a Borel space is exchangeable iff,
on an extension of the probability space, `ξ j = f (α, ζ j)` almost surely for a measurable function
`f` and independent uniform variables `α, ζ 0, ζ 1, …`. The extension, which the book allows once
for all in Chapter 8, is stated here explicitly; without it the assertion fails, see
`exists_isExchangeable_not_exists_measurable_isUniformFamily_ae_eq`. -/
theorem isExchangeable_iff_exists_measurePreserving_isUniformFamily {Ω : Type u} {S : Type v} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P]
    [MeasurableSpace S] [StandardBorelSpace S] {ξ : ℕ → Ω → S} (hξ : ∀ k, Measurable (ξ k)) :
    IsExchangeable ξ P ↔
      ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (π : Ω' → Ω) (f : I × I → S) (α : Ω' → I) (ζ : ℕ → Ω' → I),
        IsProbabilityMeasure P' ∧ MeasurePreserving π P' P ∧ Function.Surjective π ∧ Measurable f ∧
          IsUniformFamily (fun o : Option ℕ ↦ o.elim α ζ) P' ∧ ∀ᵐ ω ∂P', ∀ j, ξ j (π ω) = f (α ω, ζ j ω) := by
  constructor
  · intro hEx
    have hc : IsContractable ξ P := isContractable_of_isExchangeable hEx
    obtain ⟨η, hη⟩ := exists_isIIDDirectedBy_of_isContractable hξ hc
    have hη_meas : Measurable η := hη.measurable.mono hη.le le_rfl
    obtain ⟨C, hCc, hCpi, hCgen⟩ :=
      Kallenberg.Internal.Measure.exists_countable_isPiSystem_generateFrom S
    let B : ℕ → Set S := Set.enumerateCountable hCc Set.univ
    have hCB : ∀ D ∈ C, ∃ n, B n = D := fun D hD ↦
      Set.subset_range_enumerate hCc Set.univ hD
    have hBmeas : ∀ n, MeasurableSet (B n) := by
      intro n
      have hmem : B n ∈ insert (Set.univ : Set S) C :=
        Set.range_enumerateCountable_subset hCc Set.univ (Set.mem_range_self n)
      rcases hmem with h | h
      · rw [h]
        exact MeasurableSet.univ
      · have hmeasC : ∀ D ∈ C, MeasurableSet D := fun D hD ↦ by
          rw [hCgen]
          exact MeasurableSpace.measurableSet_generateFrom hD
        exact hmeasC (B n) h
    let Y : Ω → (ℕ → ℝ) := fun ω n ↦ (η ω).real (B n)
    have hcoord_meas : ∀ n, Measurable fun ω : Ω ↦ (η ω).real (B n) := by
      intro n
      have h1 : Measurable fun μ : Measure S ↦ μ.real (B n) := by
        simpa [Measure.real_def] using (Measure.measurable_coe (hBmeas n)).ennreal_toReal
      exact h1.comp hη_meas
    have hY_meas : Measurable Y := measurable_pi_iff.mpr hcoord_meas
    have hcoor_comap : ∀ n, Measurable[MeasurableSpace.comap η inferInstance]
        (fun ω : Ω ↦ (η ω).real (B n)) := by
      intro n
      have h1 : Measurable fun μ : Measure S ↦ μ.real (B n) := by
        simpa [Measure.real_def] using (Measure.measurable_coe (hBmeas n)).ennreal_toReal
      exact h1.comp hη.measurable
    have hY_comap : Measurable[MeasurableSpace.comap η inferInstance] Y :=
      (@measurable_pi_iff Ω ℕ (fun _ ↦ ℝ) (MeasurableSpace.comap η inferInstance) _ Y).mpr hcoor_comap
    have hY_le_η : MeasurableSpace.comap Y inferInstance ≤ MeasurableSpace.comap η inferInstance :=
      hY_comap.comap_le
    have hneS : Nonempty S := (nonempty_of_isProbabilityMeasure P).map (ξ 0)
    have : Nonempty S := hneS
    let κ : Kernel (ℕ → ℝ) S := condDistrib (ξ 0) Y P
    have hη_eq_κ : (fun ω ↦ κ (Y ω)) =ᵐ[P] η := by
      have h_per_n : ∀ᵐ ω ∂P, ∀ n, κ (Y ω) (B n) = η ω (B n) := by
        rw [ae_all_iff]
        intro n
        have hcondY := condDistrib_ae_eq_condExp (μ := P) (X := Y) (Y := ξ 0) hY_meas (hξ 0) (hBmeas n)
        have h0 : HasConditionalLaw (MeasurableSpace.comap η inferInstance) (ξ 0) η P :=
          hasConditionalLaw_apply_of_infinitePi hη.ae_isProbabilityMeasure hη.hasConditionalLaw 0
        have hcondη : P⟦(ξ 0) ⁻¹' B n | MeasurableSpace.comap η inferInstance⟧ =ᵐ[P]
            fun ω ↦ (η ω).real (B n) :=
          h0.condExp_eq (B n) (hBmeas n)
        have htower :
            P[P⟦(ξ 0) ⁻¹' B n | MeasurableSpace.comap η inferInstance⟧ | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
              P⟦(ξ 0) ⁻¹' B n | MeasurableSpace.comap Y inferInstance⟧ :=
          condExp_condExp_of_le (μ := P) hY_le_η hη.le
        have hY_int : Integrable (fun ω : Ω ↦ (η ω).real (B n)) P := by
          refine Integrable.of_bound (hcoord_meas n).aestronglyMeasurable 1 ?_
          filter_upwards [hη.ae_isProbabilityMeasure] with ω hω
          have : IsProbabilityMeasure (η ω) := hω
          rw [Real.norm_of_nonneg measureReal_nonneg]
          exact measureReal_le_one
        have hY_cond :
            P[(fun ω : Ω ↦ (η ω).real (B n)) | MeasurableSpace.comap Y inferInstance] =ᵐ[P]
              fun ω ↦ (η ω).real (B n) :=
          Filter.EventuallyEq.of_eq <|
            condExp_of_stronglyMeasurable (m := MeasurableSpace.comap Y inferInstance)
              (m₀ := m) (μ := P) (hY_le_η.trans hη.le)
              ((measurable_pi_apply n).comp (comap_measurable Y)).stronglyMeasurable hY_int
        have hcondY_eq :
            P⟦(ξ 0) ⁻¹' B n | MeasurableSpace.comap Y inferInstance⟧ =ᵐ[P]
              fun ω ↦ (η ω).real (B n) := by
          refine htower.symm.trans ?_
          exact (condExp_congr_ae (μ := P) hcondη).trans hY_cond
        filter_upwards [hcondY, hcondY_eq, hη.ae_isProbabilityMeasure] with ω h1 h2 hprob
        have : IsProbabilityMeasure (η ω) := hprob
        have hreal : (κ (Y ω)).real (B n) = (η ω).real (B n) := h1.trans h2
        have hreal' : (κ (Y ω) (B n)).toReal = (η ω (B n)).toReal := by
          simpa [Measure.real_def] using hreal
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hreal'
      filter_upwards [h_per_n, hη.ae_isProbabilityMeasure] with ω hω hprob
      have : IsProbabilityMeasure (η ω) := hprob
      refine ext_of_generate_finite C hCgen hCpi (μ := κ (Y ω)) (fun D hD ↦ ?_)
        (by rw [measure_univ, measure_univ])
      obtain ⟨n, rfl⟩ := hCB D hD
      exact hω n
    have hξ_law : P.map (fun ω j ↦ ξ j ω) =
        (P.map Y).bind (fun y ↦ Measure.infinitePi fun _ : ℕ ↦ κ y) := by
      rw [map_eq_bind_infinitePi_of_isIIDDirectedBy hξ hη]
      ext B hB
      have hF_cont : Measurable fun μ : Measure S ↦ (Measure.infinitePi fun _ : ℕ ↦ μ) B :=
        (Measure.measurable_coe hB).comp (measurable_infinitePi_const (ι := ℕ) (S := S))
      have hPin : Measurable fun μ : Measure S ↦ Measure.infinitePi fun _ : ℕ ↦ μ :=
        measurable_infinitePi_const (ι := ℕ) (S := S)
      have hF_eta : AEMeasurable (fun ω : Ω ↦ Measure.infinitePi fun _ : ℕ ↦ η ω) P := by
        simpa only [Function.comp_def] using (hPin.comp hη_meas).aemeasurable
      have hF_kappaY : AEMeasurable (fun y : ℕ → ℝ ↦ Measure.infinitePi fun _ : ℕ ↦ κ y) (P.map Y) := by
        simpa only [Function.comp_def] using (hPin.comp κ.measurable).aemeasurable
      have hcomp_meas : Measurable fun y : ℕ → ℝ ↦ (Measure.infinitePi fun _ : ℕ ↦ κ y) B := by
        simpa only [Function.comp_def] using hF_cont.comp κ.measurable
      rw [Measure.bind_apply hB hF_eta, Measure.bind_apply hB hF_kappaY]
      rw [lintegral_map hcomp_meas hY_meas]
      refine lintegral_congr_ae ?_
      filter_upwards [hη_eq_κ] with ω hω
      rw [hω]
    let P₀ : Measure (Option ℕ → I) := Measure.infinitePi fun _ : Option ℕ ↦ (volume : Measure I)
    have hP₀ : IsProbabilityMeasure P₀ := inferInstance
    let α₀ : (Option ℕ → I) → I := fun u ↦ u none
    let ζ₀ : ℕ → (Option ℕ → I) → I := fun j u ↦ u (some j)
    have hU₀ : IsUniformFamily (fun (o : Option ℕ) (u : Option ℕ → I) ↦ u o) P₀ := by
      refine (isUniformFamily_iff_hasLaw_infinitePi (fun o : Option ℕ ↦ measurable_pi_apply o)).mpr ?_
      refine ⟨measurable_id.aemeasurable, ?_⟩
      have hfun : (fun (u : Option ℕ → I) (o : Option ℕ) ↦ u o) = id := by
        funext u o
        rfl
      rw [hfun, Measure.map_id]
    have hU₀' : IsUniformFamily (fun o : Option ℕ ↦ o.elim α₀ ζ₀) P₀ := by
      have hfun : (fun o : Option ℕ ↦ o.elim α₀ ζ₀) =
          fun (o : Option ℕ) (u : Option ℕ → I) ↦ u o := by
        funext o u
        cases o <;> rfl
      rw [hfun]
      exact hU₀
    have hPY_prob : IsProbabilityMeasure (P.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).2 inferInstance
    obtain ⟨g, hg_meas, hg_map⟩ := Measure.exists_measurable_map_eq (P.map Y)
    obtain ⟨h₀, hh₀_meas, hh₀_map⟩ := Kernel.exists_measurable_map_eq_unitInterval κ
    let f : I × I → S := fun p ↦ h₀ (g p.1) p.2
    have hf : Measurable f := by
      have hpair : Measurable fun p : I × I ↦ ((g p.1), p.2) :=
        (hg_meas.comp measurable_fst).prodMk measurable_snd
      have hcomp : Measurable fun p : I × I ↦ Function.uncurry h₀ (g p.1, p.2) :=
        hh₀_meas.comp hpair
      simpa [f, Function.uncurry] using hcomp
    have hf_map : ∀ a : I, (volume : Measure I).map (fun x ↦ f (a, x)) = κ (g a) := by
      intro a
      have hfun : (fun x : I ↦ f (a, x)) = h₀ (g a) := by funext x; rfl
      rw [hfun]
      exact hh₀_map (g a)
    let ξ₀ : ℕ → (Option ℕ → I) → S := fun j u ↦ f (α₀ u, ζ₀ j u)
    have hξ₀_meas : ∀ j, Measurable (ξ₀ j) := by
      intro j
      exact hf.comp ((measurable_pi_apply none).prodMk (measurable_pi_apply (some j)))
    have hdir₀ : IsIIDDirectedBy ξ₀ (fun u ↦ (volume : Measure I).map fun x ↦ f (α₀ u, x)) P₀ :=
      isIIDDirectedBy_map_of_isUniformFamily hξ₀_meas hf hU₀' (Filter.Eventually.of_forall fun _ _ ↦ rfl)
    have hν_eq : (fun u : Option ℕ → I ↦ (volume : Measure I).map fun x ↦ f (α₀ u, x)) =
        fun u ↦ κ (g (α₀ u)) := by
      funext u
      exact hf_map (α₀ u)
    rw [hν_eq] at hdir₀
    have hξ₀_law : P₀.map (fun u j ↦ ξ₀ j u) =
        (P.map Y).bind (fun y ↦ Measure.infinitePi fun _ : ℕ ↦ κ y) := by
      rw [map_eq_bind_infinitePi_of_isIIDDirectedBy hξ₀_meas hdir₀]
      let F : (ℕ → ℝ) → Measure (ℕ → S) := fun y ↦ Measure.infinitePi fun _ : ℕ ↦ κ y
      have hF_meas : Measurable F := measurable_infinitePi_const.comp κ.measurable
      have hga_meas : Measurable fun u : Option ℕ → I ↦ g (α₀ u) :=
        hg_meas.comp (measurable_pi_apply none)
      change P₀.bind (fun u ↦ F (g (α₀ u))) = (P.map Y).bind F
      rw [← Measure.bind_map hga_meas.aemeasurable hF_meas.aemeasurable]
      have hga_map : P₀.map (fun u : Option ℕ → I ↦ g (α₀ u)) = P.map Y := by
        have hcomp : (fun u : Option ℕ → I ↦ g (α₀ u)) =
            g ∘ (fun u : Option ℕ → I ↦ u none) := rfl
        rw [hcomp, ← Measure.map_map hg_meas (measurable_pi_apply none)]
        rw [Measure.infinitePi_map_eval (fun _ : Option ℕ ↦ (volume : Measure I)) none]
        exact hg_map
      rw [hga_map]
    let Fseq : ℕ → (Option ℕ → I) → S := fun j u ↦ f (u none, u (some j))
    have hFseq : ∀ j, Measurable (Fseq j) := by
      intro j
      exact hf.comp ((measurable_pi_apply none).prodMk (measurable_pi_apply (some j)))
    have hlaw : P.map (fun ω j ↦ ξ j ω) =
        (Measure.infinitePi fun _ : Option ℕ ↦ (volume : Measure I)).map
          (fun u j ↦ Fseq j u) := by
      rw [hξ_law, ← hξ₀_law]
    obtain ⟨Ω', m', P', π, ξ', hP', hπ, hsurj, hU', hae'⟩ :=
      (exists_extension_uniform_iff (ι := ℕ) (κ := Option ℕ) (X := ξ) hξ (F := Fseq) hFseq).mp hlaw
    let α : Ω' → I := fun ω ↦ ξ' none ω
    let ζ : ℕ → Ω' → I := fun j ω ↦ ξ' (some j) ω
    have hUt : IsUniformFamily (fun o : Option ℕ ↦ o.elim α ζ) P' := by
      have hfun : (fun o : Option ℕ ↦ o.elim α ζ) = ξ' := by
        funext o ω
        cases o <;> rfl
      rw [hfun]
      exact hU'
    have haet : ∀ᵐ ω ∂P', ∀ j, ξ j (π ω) = f (α ω, ζ j ω) := by
      rw [ae_all_iff]
      intro j
      filter_upwards [hae' j] with ω hω
      simpa [Fseq, α, ζ] using hω
    exact ⟨Ω', m', P', π, f, α, ζ, hP', hπ, hsurj, hf, hUt, haet⟩
  · rintro ⟨Ω', m', P', π, f, α, ζ, hP', hπ, hsurj, hf, hU, hae⟩
    have : IsProbabilityMeasure P' := hP'
    have hξ' : ∀ j, Measurable fun ω : Ω' ↦ ξ j (π ω) := fun j ↦ (hξ j).comp hπ.measurable
    have hdir : IsIIDDirectedBy (fun j ω ↦ ξ j (π ω))
        (fun ω ↦ (volume : Measure I).map fun x ↦ f (α ω, x)) P' :=
      isIIDDirectedBy_map_of_isUniformFamily hξ' hf hU hae
    have hmix : IsMixedIID (fun j ω ↦ ξ j (π ω)) P' :=
      isMixedIID_of_isConditionallyIID hdir
    have hex' : IsExchangeable (fun j ω ↦ ξ j (π ω)) P' :=
      isExchangeable_of_isMixedIID hmix
    rw [isExchangeable_iff_forall_perm]
    intro p
    rw [isExchangeable_iff_forall_perm] at hex'
    have hmeas_p : Measurable (fun ω (i : ℕ) ↦ ξ (p i) ω) :=
      measurable_pi_iff.mpr (fun i ↦ hξ (p i))
    have hmeas_id : Measurable (fun ω (i : ℕ) ↦ ξ i ω) :=
      measurable_pi_iff.mpr hξ
    exact identDistrib_of_comp_measurePreserving hπ hmeas_p.aemeasurable hmeas_id.aemeasurable (hex' p)

/-- [kallenberg2021], Corollary 27.3: the extension of the space, a standing convention of the book,
cannot be omitted: a constant sequence on a space with one point is exchangeable, but there is no
uniform variable on that space. -/
theorem exists_isExchangeable_not_exists_measurable_isUniformFamily_ae_eq :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ξ : ℕ → Ω → ℝ), IsProbabilityMeasure P ∧ (∀ k, Measurable (ξ k)) ∧
      IsExchangeable ξ P ∧ ¬ ∃ (f : I × I → ℝ) (α : Ω → I) (ζ : ℕ → Ω → I), Measurable f ∧
        IsUniformFamily (fun o : Option ℕ ↦ o.elim α ζ) P ∧ ∀ᵐ ω ∂P, ∀ j, ξ j ω = f (α ω, ζ j ω) := by
  refine ⟨Unit, inferInstance, Measure.dirac (), fun _ _ ↦ 0, inferInstance, ?_, ?_, ?_⟩
  · intro k
    exact measurable_const
  · rw [isExchangeable_iff_forall_perm]
    intro p
    exact ⟨measurable_const.aemeasurable, measurable_const.aemeasurable, rfl⟩
  · rintro ⟨_, α, _, _, hU, _⟩
    have hα_law : HasLaw α volume (Measure.dirac () : Measure Unit) :=
      (isUniformFamily_option_elim_iff.mp hU).2.1
    have hfun : α = fun _ : Unit ↦ α () := by
      funext ω
      rw [Subsingleton.elim ω ()]
    have hmap : (Measure.dirac () : Measure Unit).map α = Measure.dirac (α ()) := by
      rw [hfun, Measure.map_const]
      simp
    have hvol : (volume : Measure I) = Measure.dirac (α ()) := by
      rw [← hα_law.map_eq, hmap]
    have h3 : (Measure.dirac (α ())) {α ()} = 0 := by
      rw [← hvol]
      exact measure_singleton _
    rw [Measure.dirac_apply_of_mem (Set.mem_singleton _)] at h3
    exact one_ne_zero h3

end Kallenberg.Internal.Exchangeability
