/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ErgodicTheory.Definitions
public import Kallenberg.Internal.ErgodicTheory.StationaryProcess
public import Kallenberg.Internal.ErgodicTheory.TwoSidedStationaryExtension
public import Kallenberg.Internal.Conditioning.Extension
import all Kallenberg.Internal.ErgodicTheory.TwoSidedStationaryExtension

/-! # Two-sided extension on the original probability space by randomization Lemmas for the proof of [kallenberg2021], Lemma 25.2.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

universe u v

namespace Kallenberg.Internal.ErgodicTheory

/-- [kallenberg2021], Lemma 25.2. A stationary sequence in a Borel space has a stationary extension
to integer indices on the same probability space, provided an independent uniform randomization
variable is available. Coercion of `n : ℕ` to `ℤ` identifies the original coordinates, which are
preserved at every sample point. -/
theorem exists_isStationaryProcess_int_of_indepFun {Ω : Type u} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Type v} [MeasurableSpace S] [StandardBorelSpace S]
    {ξ : ℕ → Ω → S} (hξ : ∀ n, Measurable (ξ n)) (h : IsStationaryProcess ξ P)
    {U : Ω → unitInterval} (hU : MeasurePreserving U P volume)
    (hi : IndepFun (fun ω n ↦ ξ n ω) U P) :
    ∃ η : ℤ → Ω → S, (∀ n, Measurable (η n)) ∧ IsStationaryProcess η P ∧
      ∀ (n : ℕ) (ω : Ω), η n ω = ξ n ω := by
  classical
  let X : Ω → (ℕ → S) := fun ω n ↦ ξ n ω
  have hX : Measurable X := Measurable.of_eval hξ
  have hXU : IndepFun X U P := hi
  obtain ⟨Ω', _, P', π, η', hP', hπ, _, hη'_meas, hη'_stat, hη'_nonneg⟩ :=
    exists_extension_isStationaryProcess_int hξ h
  have hP'_prob : IsProbabilityMeasure P' := hP'
  let pathη' : Ω' → (ℤ → S) := fun ω s ↦ η' s ω
  have hpathη'_meas : Measurable pathη' := Measurable.of_eval hη'_meas
  let rho : Measure (ℤ → S) := P'.map pathη'
  have hρr : rho.map restrictIntNat = P.map X := by
    change (P'.map pathη').map restrictIntNat = P.map X
    have hcomp : restrictIntNat ∘ pathη' = X ∘ π := by
      funext ω n
      exact hη'_nonneg n ω
    calc
      (P'.map pathη').map restrictIntNat = P'.map (restrictIntNat ∘ pathη') := by
        rw [Measure.map_map measurable_restrictIntNat hpathη'_meas]
      _ = P'.map (X ∘ π) := by rw [hcomp]
      _ = (P'.map π).map X := by
        rw [Measure.map_map hX hπ.measurable]
      _ = P.map X := by rw [hπ.map_eq]
  have hρ_inv : ∀ t : ℤ, rho.map (shiftPath t) = rho := by
    intro t
    change (P'.map pathη').map (shiftPath t) = P'.map pathη'
    calc
      (P'.map pathη').map (shiftPath t) = P'.map (shiftPath t ∘ pathη') := by
        rw [Measure.map_map (measurable_shiftPath t) hpathη'_meas]
      _ = P'.map pathη' := (hη'_stat t).map_eq
  have hΩ_nonempty : Nonempty Ω := MeasureTheory.nonempty_of_isProbabilityMeasure P
  let s₀ : S := ξ 0 (Classical.choice hΩ_nonempty)
  have hS_nonempty : Nonempty S := ⟨s₀⟩
  have hpath_nonempty : Nonempty (ℤ → S) := ⟨fun _ ↦ s₀⟩
  have hident : IdentDistrib X (restrictIntNat ∘ id) P rho := by
    refine ⟨hX.aemeasurable, (measurable_restrictIntNat.comp measurable_id).aemeasurable, ?_⟩
    simpa [Function.comp_def] using hρr.symm
  obtain ⟨r, hr, hrμ, hae⟩ :=
    Kallenberg.Internal.Conditioning.exists_randomization_eq_comp
      (S' := ℕ → S) (T' := ℤ → S) (Ωs := Ω) (Ω₀ := ℤ → S)
      (Ps := P) (P₀ := rho) hX measurable_id measurable_restrictIntNat hident
  let Y : Ω → (ℤ → S) := fun ω ↦ r (X ω, U ω)
  have hY_meas : Measurable Y := hr.comp (hX.prodMk hU.measurable)
  let A : Set ((ℕ → S) × unitInterval) := {q | q.1 = restrictIntNat (r q)}
  have hA_meas : MeasurableSet A := by
    have hpair : Measurable (fun q : (ℕ → S) × unitInterval ↦
        (q.1, restrictIntNat (r q))) :=
      measurable_fst.prodMk (measurable_restrictIntNat.comp hr)
    exact measurableSet_diagonal.preimage hpair
  let Φ : Ω × unitInterval → (ℕ → S) × unitInterval := fun p ↦ (X p.1, p.2)
  have hΦ_meas : Measurable Φ := (hX.comp measurable_fst).prodMk measurable_snd
  have hprodAe : ∀ᵐ p ∂(P.prod (volume : Measure unitInterval)), Φ p ∈ A := by
    change ∀ᵐ p ∂(P.prod (volume : Measure unitInterval)), p ∈ Φ ⁻¹' A
    rw [Measure.ae_prod_mem_iff_ae_ae_mem (hA_meas.preimage hΦ_meas)]
    filter_upwards [hae] with ω hω
    filter_upwards [hω] with u hu
    exact hu
  have hmapAe : ∀ᵐ q ∂(P.prod (volume : Measure unitInterval)).map Φ, q ∈ A :=
    (mem_ae_map_iff hΦ_meas.aemeasurable hA_meas).2 hprodAe
  have hlawΦ : (P.prod (volume : Measure unitInterval)).map Φ =
      (P.map X).prod (volume : Measure unitInterval) := by
    rw [show Φ = Prod.map X id from rfl,
      ← Measure.map_prod_map P (volume : Measure unitInterval) hX measurable_id, Measure.map_id]
  have hprodAe' : ∀ᵐ q ∂(P.map X).prod (volume : Measure unitInterval), q ∈ A := by
    rwa [hlawΦ] at hmapAe
  let Ψ : Ω → (ℕ → S) × unitInterval := fun ω ↦ (X ω, U ω)
  have hΨ_meas : Measurable Ψ := hX.prodMk hU.measurable
  have hlawΨ : P.map Ψ = (P.map X).prod (volume : Measure unitInterval) := by
    rw [hXU.map_prod_eq_prod_map_map hX.aemeasurable hU.measurable.aemeasurable, hU.map_eq]
  have hΨAe : ∀ᵐ q ∂P.map Ψ, q ∈ A := by
    rwa [hlawΨ]
  have hUAe : ∀ᵐ ω ∂P, X ω = restrictIntNat (r (X ω, U ω)) := by
    filter_upwards [(mem_ae_map_iff hΨ_meas.aemeasurable hA_meas).1 hΨAe] with ω hω
    exact hω
  let μ : Kernel (ℕ → S) (ℤ → S) := condDistrib id restrictIntNat rho
  have hY_cond : HasCondDistrib Y X μ P :=
    Kallenberg.Internal.Conditioning.hasCondDistrib_comp_of_indep_uniform_fst
      (μ := μ) hr hrμ hX hU.measurable hU.hasLaw hXU.symm
  have hρ_joint : (rho.map restrictIntNat) ⊗ₘ μ =
      rho.map (fun y : ℤ → S ↦ (restrictIntNat y, id y)) := by
    simpa [μ] using compProd_map_condDistrib (μ := rho) (X := restrictIntNat) (Y := id)
      measurable_restrictIntNat.aemeasurable measurable_id.aemeasurable
  have hY_map : P.map Y = rho := by
    calc
      P.map Y = (P.map (fun ω ↦ (X ω, Y ω))).snd := by
        rw [Measure.snd_map_prodMk₀ hX.aemeasurable hY_meas.aemeasurable]
      _ = (((P.map X) ⊗ₘ μ)).snd := by rw [hY_cond.map_eq]
      _ = (((rho.map restrictIntNat) ⊗ₘ μ)).snd := by rw [hρr]
      _ = (rho.map (fun y : ℤ → S ↦ (restrictIntNat y, id y))).snd := by rw [hρ_joint]
      _ = rho := by
        rw [Measure.snd_map_prodMk₀ measurable_restrictIntNat.aemeasurable measurable_id.aemeasurable,
          Measure.map_id]
  let η : ℤ → Ω → S := fun n ω ↦ if h : 0 ≤ n then ξ n.toNat ω else Y ω n
  have hη_meas : ∀ n : ℤ, Measurable (η n) := by
    intro n
    by_cases hn : 0 ≤ n
    · have hη_eq : η n = fun ω ↦ ξ n.toNat ω := by
        funext ω
        simp [η, hn]
      rw [hη_eq]
      exact hξ n.toNat
    · have hη_eq : η n = fun ω ↦ Y ω n := by
        funext ω
        simp [η, hn]
      rw [hη_eq]
      exact (measurable_pi_apply n).comp hY_meas
  let pathη : Ω → (ℤ → S) := fun ω s ↦ η s ω
  have hpathη_meas : Measurable pathη := Measurable.of_eval hη_meas
  have hpathη_eq_Y : pathη =ᵐ[P] Y := by
    filter_upwards [hUAe] with ω hω
    funext s
    by_cases hs : 0 ≤ s
    · have hcoord := congrFun hω s.toNat
      have hcoord' : ξ s.toNat ω = Y ω s := by
        simpa [X, Y, restrictIntNat, Int.toNat_of_nonneg hs] using hcoord
      change (if h : 0 ≤ s then ξ s.toNat ω else Y ω s) = Y ω s
      rw [dite_eq_left hs]
      exact hcoord'
    · change (if h : 0 ≤ s then ξ s.toNat ω else Y ω s) = Y ω s
      rw [dite_eq_right hs]
  have hpathη_map : P.map pathη = rho := by
    rw [Measure.map_congr hpathη_eq_Y, hY_map]
  have hη_stationary : IsStationaryProcess η P := by
    intro t
    refine ⟨((measurable_shiftPath t).comp hpathη_meas).aemeasurable,
      hpathη_meas.aemeasurable, ?_⟩
    change P.map (shiftPath t ∘ pathη) = P.map pathη
    calc
      P.map (shiftPath t ∘ pathη) = (P.map pathη).map (shiftPath t) := by
        rw [Measure.map_map (measurable_shiftPath t) hpathη_meas]
      _ = rho.map (shiftPath t) := by rw [hpathη_map]
      _ = rho := hρ_inv t
      _ = P.map pathη := by rw [hpathη_map]
  have hη_nonneg : ∀ (n : ℕ) (ω : Ω), η (n : ℤ) ω = ξ n ω := by
    intro n ω
    simp [η]
  exact ⟨η, hη_meas, hη_stationary, hη_nonneg⟩

end Kallenberg.Internal.ErgodicTheory
