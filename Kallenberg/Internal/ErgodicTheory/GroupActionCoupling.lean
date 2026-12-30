/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.ErgodicTheory.Base
public import Kallenberg.ErgodicTheory.DefinitionsFlows
public import Kallenberg.Internal.ErgodicTheory.MaximalMeasureCoupling
public import Kallenberg.Invariance.Groups
public import Kallenberg.Internal.Conditioning.Extension
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-! # Auxiliary results: Coupling by the action of a group

Lemmas for the proofs of the statements of `Kallenberg.ErgodicTheory.ShiftCoupling`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Pointwise Topology

universe u v

namespace Kallenberg.Internal.ErgodicTheory

/-! ### The invariant sets of a group action -/

/-- For a set invariant under the action of a group, the preimage under the action map
`(g, x) ↦ g • x` is the preimage under the second projection. -/
private lemma preimage_smul_eq_snd_preimage {G S : Type*} [Group G] [MulAction G S] {I : Set S}
    (hI : ∀ g : G, (g • · : S → S) ⁻¹' I = I) :
    (fun q : G × S => q.1 • q.2) ⁻¹' I = Prod.snd ⁻¹' I := by
  ext q
  rcases q with ⟨g, x⟩
  exact Set.ext_iff.mp (hI g) x

/-- The residuals of two measures with the same image under the action map agree on the invariant
σ-field. -/
private lemma sub_measure_eq_on_invariant {G S : Type*} [Group G] [MeasurableSpace G] [MulAction G S]
    [MeasurableSpace S] [MeasurableSMul₂ G S] {μ₁ μ₂ : Measure S} [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {ν₁ ν₂ : Measure (G × S)}
    (hmap : ν₁.map (fun q : G × S => q.1 • q.2) = ν₂.map (fun q : G × S => q.1 • q.2))
    (hν₁ : ν₁.snd ≤ μ₁) (hν₂ : ν₂.snd ≤ μ₂)
    (hμ : ∀ I, MeasurableSet[MeasurableSpace.invariantsSMul G S] I → μ₁ I = μ₂ I) {I : Set S}
    (hI : MeasurableSet[MeasurableSpace.invariantsSMul G S] I) :
    (μ₁ - ν₁.snd) I = (μ₂ - ν₂.snd) I := by
  have : IsFiniteMeasure ν₁.snd := isFiniteMeasure_of_le μ₁ hν₁
  have : IsFiniteMeasure ν₂.snd := isFiniteMeasure_of_le μ₂ hν₂
  obtain ⟨hI_meas, hI_inv⟩ := MeasurableSpace.measurableSet_invariantsSMul.mp hI
  have hp : Measurable (fun q : G × S => q.1 • q.2) := MeasurableSMul₂.measurable_smul
  have hpre : (fun q : G × S => q.1 • q.2) ⁻¹' I = Prod.snd ⁻¹' I :=
    preimage_smul_eq_snd_preimage hI_inv
  have hν : ν₁.snd I = ν₂.snd I := by
    rw [Measure.snd_apply hI_meas, ← hpre, ← Measure.map_apply hp hI_meas,
      hmap, Measure.map_apply hp hI_meas, hpre, Measure.snd_apply hI_meas]
  rw [Measure.sub_apply hI_meas hν₁, Measure.sub_apply hI_meas hν₂, hμ I hI, hν]

/-! ### The coupling theorem -/

section Coupling

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {Ω' : Type v} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']

/-- [kallenberg2021], Theorem 25.26 (Thorisson): let a locally compact, second countable Hausdorff
group `G` act measurably on a measurable space `S`, and let `ξ` and `η` be random elements of `S`.
They have the same law on the σ-field of the `G`-invariant sets iff, on an extension of the
probability space of `ξ`, there is a random element `γ` of `G` such that `γ ξ` has the law of `η`.
-/
theorem eq_on_invariantsSMul_iff_exists_extension_smul {G S : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S]
    {ξ : Ω → S} (hξ : Measurable ξ) {η : Ω' → S} (hη : Measurable η) :
    (∀ A, MeasurableSet[MeasurableSpace.invariantsSMul G S] A → P (ξ ⁻¹' A) = P' (η ⁻¹' A)) ↔
      ∃ (Ω₁ : Type u) (_ : MeasurableSpace Ω₁) (P₁ : Measure Ω₁) (π : Ω₁ → Ω) (γ : Ω₁ → G),
        IsProbabilityMeasure P₁ ∧ MeasurePreserving π P₁ P ∧ Function.Surjective π ∧ Measurable γ ∧
          IdentDistrib (fun ω ↦ γ ω • ξ (π ω)) η P₁ P' := by
  constructor
  · intro hlaw
    have : StandardBorelSpace G := MeasureTheory.standardBorelSpace_of_lcscH
    let p : G × S → S := fun q => q.1 • q.2
    have hp : Measurable p := MeasurableSMul₂.measurable_smul
    let μ₁ : Measure S := P.map ξ
    let μ₂ : Measure S := P'.map η
    have : IsFiniteMeasure μ₁ := by
      change IsFiniteMeasure (P.map ξ)
      exact Measure.isFiniteMeasure_map P ξ
    have : IsFiniteMeasure μ₂ := by
      change IsFiniteMeasure (P'.map η)
      exact Measure.isFiniteMeasure_map P' η
    obtain ⟨ν₁, ν₂, hν₁fin, hν₂fin, hmap, hν₁le, hν₂le, hmax⟩ :=
      exists_maximal_pair_map_eq hp μ₁ μ₂
    have : IsFiniteMeasure ν₁ := hν₁fin
    have : IsFiniteMeasure ν₂ := hν₂fin
    let ρ₁ : Measure S := μ₁ - ν₁.snd
    let ρ₂ : Measure S := μ₂ - ν₂.snd
    have : IsFiniteMeasure ρ₁ := isFiniteMeasure_of_le μ₁ Measure.sub_le
    have : IsFiniteMeasure ρ₂ := isFiniteMeasure_of_le μ₂ Measure.sub_le
    have hμ_inv : ∀ I, MeasurableSet[MeasurableSpace.invariantsSMul G S] I → μ₁ I = μ₂ I := by
      intro I hI
      have hI_meas := (MeasurableSpace.measurableSet_invariantsSMul.mp hI).1
      dsimp only [μ₁, μ₂]
      rw [Measure.map_apply hξ hI_meas, Measure.map_apply hη hI_meas]
      exact hlaw I hI
    have hρ_inv : ∀ I, MeasurableSet[MeasurableSpace.invariantsSMul G S] I → ρ₁ I = ρ₂ I := by
      intro I hI
      exact sub_measure_eq_on_invariant hmap hν₁le hν₂le hμ_inv hI
    let lam : Measure G := Measure.haar
    let lamf : Measure G := lam.toFinite
    have : Measure.IsHaarMeasure lam := by dsimp only [lam]; infer_instance
    have : SigmaFinite lam := by dsimp only [lam]; infer_instance
    have : NeZero lam := by dsimp only [lam]; infer_instance
    have : IsProbabilityMeasure lamf := by dsimp only [lamf]; infer_instance
    have hms : (lamf.prod ρ₁).map p ⟂ₘ (lamf.prod ρ₂).map p := by
      simpa only [p, ρ₁, ρ₂] using
        mutuallySingular_map_prod_of_maximal_pair hp hmax lamf
    obtain ⟨A, hA, hA₁, hA₂⟩ := hms
    have hfiber₁ : ∀ x : S, ((fun g : G => (g, x)) ⁻¹' (p ⁻¹' A)) = {g : G | g • x ∈ A} := by
      intro x; ext g; simp [p]
    have hfiber₂ : ∀ x : S, ((fun g : G => (g, x)) ⁻¹' (p ⁻¹' Aᶜ)) = {g : G | g • x ∉ A} := by
      intro x; ext g; simp [p]
    have hmeas_fiber₁ : Measurable fun x : S => lamf {g : G | g • x ∈ A} := by
      simpa only [hfiber₁] using (measurable_measure_prodMk_right (μ := lamf) (hp hA))
    have hmeas_fiber₂ : Measurable fun x : S => lamf {g : G | g • x ∉ A} := by
      simpa only [hfiber₂] using (measurable_measure_prodMk_right (μ := lamf) (hp hA.compl))
    have hzero₁ : (∫⁻ x, lamf {g : G | g • x ∈ A} ∂ρ₁) = 0 := by
      have h := hA₁
      rw [Measure.map_apply hp hA, Measure.prod_apply_symm (μ := lamf) (ν := ρ₁) (hp hA)] at h
      simpa only [hfiber₁] using h
    have hzero₂ : (∫⁻ x, lamf {g : G | g • x ∉ A} ∂ρ₂) = 0 := by
      have h := hA₂
      rw [Measure.map_apply hp hA.compl,
        Measure.prod_apply_symm (μ := lamf) (ν := ρ₂) (hp hA.compl)] at h
      simpa only [hfiber₂] using h
    have hae₁_lamf : ∀ᵐ x ∂ρ₁, lamf {g : G | g • x ∈ A} = 0 :=
      (lintegral_eq_zero_iff hmeas_fiber₁).mp hzero₁
    have hae₂_lamf : ∀ᵐ x ∂ρ₂, lamf {g : G | g • x ∉ A} = 0 :=
      (lintegral_eq_zero_iff hmeas_fiber₂).mp hzero₂
    let I : Set S := {x | lam {g : G | g • x ∈ A} = 0}
    have hmeas_lam : Measurable fun x : S => lam {g : G | g • x ∈ A} := by
      simpa only [hfiber₁] using (measurable_measure_prodMk_right (μ := lam) (hp hA))
    have hI_meas : MeasurableSet I := by
      dsimp only [I]
      exact measurableSet_eq_fun hmeas_lam measurable_const
    have hae₁ : ∀ᵐ x ∂ρ₁, x ∈ I := by
      filter_upwards [hae₁_lamf] with x hx
      dsimp only [I]
      have hx' : lam.toFinite {g : G | g • x ∈ A} = 0 := by simpa only [lamf] using hx
      exact MeasureTheory.toFinite_apply_eq_zero_iff.mp hx'
    have hρ₁_compl : ρ₁ Iᶜ = 0 := by
      rw [ae_iff] at hae₁
      change ρ₁ {a | a ∉ I} = 0
      exact hae₁
    have hI_inv : ∀ g : G, (g • · : S → S) ⁻¹' I = I := by
      intro g
      ext x
      change lam {h : G | h • (g • x) ∈ A} = 0 ↔ lam {h : G | h • x ∈ A} = 0
      have hset : {h : G | h • (g • x) ∈ A} = (fun h : G => h * g) ⁻¹' {h : G | h • x ∈ A} := by
        ext h
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, mul_smul]
      rw [hset, measure_mul_right_null]
    have hI_invMeas : MeasurableSet[MeasurableSpace.invariantsSMul G S] I :=
      MeasurableSpace.measurableSet_invariantsSMul.mpr ⟨hI_meas, hI_inv⟩
    have hρ₂_I : ρ₂ I = 0 := by
      have hlam_univ_ne : lam Set.univ ≠ 0 := by
        intro h0
        exact NeZero.ne lam (Measure.measure_univ_eq_zero.mp h0)
      have hae₂ : ∀ᵐ x ∂ρ₂, x ∉ I := by
        filter_upwards [hae₂_lamf] with x hx hxI
        have hx' : lam {g : G | g • x ∉ A} = 0 := by
          have h0 : lam.toFinite {g : G | g • x ∉ A} = 0 := by simpa only [lamf] using hx
          exact MeasureTheory.toFinite_apply_eq_zero_iff.mp h0
        have hxI' : lam {g : G | g • x ∈ A} = 0 := hxI
        have hunion : {g : G | g • x ∈ A} ∪ {g : G | g • x ∉ A} = Set.univ := by
          ext g
          by_cases h : g • x ∈ A <;> simp [h]
        have hzero : lam Set.univ = 0 := by
          rw [← hunion, measure_union_null_iff]
          exact ⟨hxI', hx'⟩
        exact hlam_univ_ne hzero
      have h2 : ρ₂ {a : S | a ∈ I} = 0 := by simpa only [not_not] using ae_iff.mp hae₂
      rwa [show {a : S | a ∈ I} = I from by ext a; rfl] at h2
    have hρ₁_zero : ρ₁ = 0 := by
      have hρ₁_I : ρ₁ I = 0 := (hρ_inv I hI_invMeas).trans hρ₂_I
      have hρ₁_univ : ρ₁ Set.univ = 0 := by
        have h := measure_add_measure_compl (μ := ρ₁) (s := I) hI_meas
        rw [hρ₁_I, hρ₁_compl, zero_add] at h
        exact h.symm
      exact Measure.measure_univ_eq_zero.mp hρ₁_univ
    have hρ₂_zero : ρ₂ = 0 := by
      have hρ₂_univ : ρ₂ Set.univ = 0 := by
        have huniv := hρ_inv Set.univ MeasurableSet.univ
        rw [hρ₁_zero] at huniv
        simpa using huniv.symm
      exact Measure.measure_univ_eq_zero.mp hρ₂_univ
    have hν₁snd : ν₁.snd = μ₁ := by
      have h := Measure.sub_add_cancel_of_le (μ := μ₁) (ν := ν₁.snd) hν₁le
      rw [show μ₁ - ν₁.snd = 0 from hρ₁_zero, zero_add] at h
      exact h
    have hν₂snd : ν₂.snd = μ₂ := by
      have h := Measure.sub_add_cancel_of_le (μ := μ₂) (ν := ν₂.snd) hν₂le
      rw [show μ₂ - ν₂.snd = 0 from hρ₂_zero, zero_add] at h
      exact h
    obtain ⟨Ω₂, m₂, P₂, π₂, σ, hP₂, hπ₂, hπ₂surj, hσ, hσlaw⟩ :=
      exists_extension_map_prodMk_eq (G := G) (S := S) hξ hν₁snd
    let ξ' : Ω₂ → S := fun ω => σ ω • ξ (π₂ ω)
    have hξ'_meas : Measurable ξ' :=
      MeasurableSMul₂.measurable_smul.comp (hσ.prodMk (hξ.comp hπ₂.measurable))
    have hξ'_law : P₂.map ξ' = ν₁.map p := by
      have hpair : Measurable fun ω : Ω₂ => (σ ω, ξ (π₂ ω)) :=
        hσ.prodMk (hξ.comp hπ₂.measurable)
      calc P₂.map ξ' = (P₂.map fun ω : Ω₂ => (σ ω, ξ (π₂ ω))).map p := by
            rw [Measure.map_map hp hpair]
            rfl
        _ = ν₁.map p := by rw [hσlaw]
    have : IsProbabilityMeasure ν₂ := by
      refine ⟨?_⟩
      have h : ν₂ Set.univ = μ₂ Set.univ := by rw [← Measure.snd_univ, hν₂snd]
      rw [h]
      change (P'.map η) Set.univ = 1
      rw [Measure.map_apply hη MeasurableSet.univ, Set.preimage_univ, measure_univ]
    have hξ'_law₂ : P₂.map ξ' = ν₂.map p := by rw [hξ'_law, hmap]
    have hid : IdentDistrib ξ' p P₂ ν₂ :=
      ⟨hξ'_meas.aemeasurable, hp.aemeasurable, hξ'_law₂⟩
    obtain ⟨Ω₃, m₃, P₃, π₃, τ, hP₃, hπ₃, hπ₃surj, hτ, htrans, -⟩ :=
      Kallenberg.Internal.Conditioning.exists_extension_transfer (P₀ := ν₂) (ξ := p) (η := Prod.fst) (ξ' := ξ')
        (ζ := fun _ : Ω₂ => ()) hp measurable_fst hξ'_meas measurable_const hid
    let πtotal : Ω₃ → Ω := fun ω => π₂ (π₃ ω)
    have hπtotal : MeasurePreserving πtotal P₃ P := hπ₂.comp hπ₃
    have hπtotal_surj : Function.Surjective πtotal := hπ₂surj.comp hπ₃surj
    let γ : Ω₃ → G := fun ω => (τ ω)⁻¹ * σ (π₃ ω)
    have hγ_meas : Measurable γ := (hτ.inv).mul (hσ.comp hπ₃.measurable)
    have hγ_law : P₃.map (fun ω => γ ω • ξ (πtotal ω)) = μ₂ := by
      let F : S × G → S := fun q => q.2⁻¹ • q.1
      have hF : Measurable F :=
        MeasurableSMul₂.measurable_smul.comp (measurable_snd.inv.prodMk measurable_fst)
      have htransF : IdentDistrib (F ∘ (fun ω : Ω₃ => (ξ' (π₃ ω), τ ω)))
          (F ∘ (fun q : G × S => (p q, q.1))) P₃ ν₂ := htrans.comp hF
      have hleft : (fun ω : Ω₃ => γ ω • ξ (πtotal ω)) =
          F ∘ (fun ω : Ω₃ => (ξ' (π₃ ω), τ ω)) := by
        funext ω
        simp only [Function.comp_apply, F, γ, ξ', πtotal, mul_smul]
      have hright : F ∘ (fun q : G × S => (p q, q.1)) = Prod.snd := by
        funext q
        rcases q with ⟨g, x⟩
        simp only [Function.comp_apply, F, p]
        rw [← mul_smul, inv_mul_cancel, one_smul]
      calc P₃.map (fun ω => γ ω • ξ (πtotal ω))
          = P₃.map (F ∘ (fun ω : Ω₃ => (ξ' (π₃ ω), τ ω))) := by rw [hleft]
        _ = ν₂.map (F ∘ (fun q : G × S => (p q, q.1))) := htransF.map_eq
        _ = ν₂.map Prod.snd := by rw [hright]
        _ = ν₂.snd := rfl
        _ = μ₂ := hν₂snd
    have hγ_smul_meas : Measurable fun ω : Ω₃ => γ ω • ξ (πtotal ω) :=
      MeasurableSMul₂.measurable_smul.comp
        (hγ_meas.prodMk (hξ.comp (hπ₂.measurable.comp hπ₃.measurable)))
    have hident_final : IdentDistrib (fun ω => γ ω • ξ (πtotal ω)) η P₃ P' :=
      ⟨hγ_smul_meas.aemeasurable, hη.aemeasurable, by rw [hγ_law]⟩
    exact ⟨Ω₃, m₃, P₃, πtotal, γ, hP₃, hπtotal, hπtotal_surj, hγ_meas, hident_final⟩
  · rintro ⟨Ω₁, m₁, P₁, π, γ, hP₁, hπ, hsurj, hγ, hident⟩ A hA
    obtain ⟨hA_meas, hA_inv⟩ := MeasurableSpace.measurableSet_invariantsSMul.mp hA
    have hpre : (fun ω : Ω₁ => γ ω • ξ (π ω)) ⁻¹' A = (ξ ∘ π) ⁻¹' A := by
      ext ω
      exact Set.ext_iff.mp (hA_inv (γ ω)) (ξ (π ω))
    calc P (ξ ⁻¹' A) = P₁ (π ⁻¹' (ξ ⁻¹' A)) :=
          (hπ.measure_preimage (hξ hA_meas).nullMeasurableSet).symm
      _ = P₁ ((ξ ∘ π) ⁻¹' A) := rfl
      _ = P₁ ((fun ω : Ω₁ => γ ω • ξ (π ω)) ⁻¹' A) := by rw [hpre]
      _ = P' (η ⁻¹' A) := hident.measure_mem_eq hA_meas

end Coupling

end Kallenberg.Internal.ErgodicTheory
