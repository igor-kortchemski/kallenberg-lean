/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.Internal.BrownianCalculus.MonotoneLimit
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.DensityMartingales
public import Kallenberg.Martingale.Convergence
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.PiSystem

/-! # Auxiliary results

Uniform integrability of the density process and absolute continuity at infinity.

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.ChangeOfMeasure`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

section Helpers

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

end Helpers

section Terminal

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m} {Z : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], proof of Lemma 19.18 (ii): if `Z` is uniformly integrable for `P`, it has a
limit `ζ` in `L¹(P)`, measurable for `𝓕_∞`, with `Q = ζ · P` on `𝓕_∞` and `Z_t = E_P (ζ | 𝓕 t)`
almost surely for `P`. -/
theorem exists_terminal_of_isLocalDensity (hZ : IsLocalDensity 𝓕 P Q Z) (hUI : UniformIntegrable Z 1 P) :
    ∃ ζ : Ω → ℝ, StronglyMeasurable[⨆ t, 𝓕 t] ζ ∧ Integrable ζ P ∧ (∀ᵐ ω ∂P, 0 ≤ ζ ω) ∧
      Tendsto (fun t ↦ eLpNorm (fun ω ↦ Z t ω - ζ ω) 1 P) atTop (𝓝 0) ∧ (∀ t, Z t =ᵐ[P] P[ζ | 𝓕 t]) ∧
        ∀ A : Set Ω, MeasurableSet[⨆ t, 𝓕 t] A → Q A = ∫⁻ ω in A, ENNReal.ofReal (ζ ω) ∂P := by
  have hM : Martingale Z 𝓕 P := martingale_of_isLocalDensity hZ
  have hTF := Kallenberg.martingale_uniformIntegrable_tfae hM
  obtain ⟨ξ, hξ_int, hξ_tend⟩ := (hTF.1.out 1 3).mp hUI
  have hZ_ξ : ∀ t : ℝ≥0, Z t =ᵐ[P] P[ξ | 𝓕 t] := hTF.2 ξ hξ_int hξ_tend
  have hle : (⨆ t, 𝓕 t) ≤ m := iSup_le fun t => 𝓕.le t
  let ζ : Ω → ℝ := P[ξ | ⨆ t, 𝓕 t]
  have hζ_meas : StronglyMeasurable[⨆ t, 𝓕 t] ζ := stronglyMeasurable_condExp
  have hζ_int : Integrable ζ P := integrable_condExp
  have hξ_nn : 0 ≤ᵐ[P] ξ :=
    ae_nonneg_of_tendsto_eLpNorm_one hZ.nonneg hξ_int hξ_tend
  have hζ_nn : 0 ≤ᵐ[P] ζ := condExp_nonneg hξ_nn
  have hZ_ζ : ∀ t : ℝ≥0, Z t =ᵐ[P] P[ζ | 𝓕 t] := by
    intro t
    exact (hZ_ξ t).trans (condExp_condExp_of_le
      (le_iSup (fun s : ℝ≥0 => (𝓕 s : MeasurableSpace Ω)) t) hle).symm
  have hcond_bound : ∀ t : ℝ≥0, eLpNorm (fun ω => Z t ω - ζ ω) 1 P ≤
      eLpNorm (fun ω => Z t ω - ξ ω) 1 P := by
    intro t
    have h1 : eLpNorm (fun ω => Z t ω - ζ ω) 1 P =
        eLpNorm (fun ω => P[ζ | 𝓕 t] ω - ζ ω) 1 P :=
      eLpNorm_congr_ae ((hZ_ζ t).mono fun ω hω => by simp only [hω])
    rw [h1]
    have h2 : eLpNorm (fun ω => P[ζ | 𝓕 t] ω - ζ ω) 1 P ≤
        eLpNorm (P[ζ | 𝓕 t] - ξ) 1 P := by
      have hζt_int : Integrable (P[ζ | 𝓕 t]) P := integrable_condExp
      have hsub := condExp_sub hζt_int hξ_int (⨆ t, 𝓕 t)
      have hfix : P[P[ζ | 𝓕 t] | ⨆ t, 𝓕 t] =ᵐ[P] P[ζ | 𝓕 t] :=
        (condExp_of_stronglyMeasurable hle
          ((stronglyMeasurable_condExp (m := (𝓕 t : MeasurableSpace Ω))).mono
            (le_iSup (fun s : ℝ≥0 => (𝓕 s : MeasurableSpace Ω)) t))
          hζt_int).eventuallyEq
      have hcon : P[P[ζ | 𝓕 t] - ξ | ⨆ t, 𝓕 t] =ᵐ[P]
          fun ω => P[ζ | 𝓕 t] ω - ζ ω := by
        filter_upwards [hsub, hfix] with ω hsubω hfixω
        simp only [Pi.sub_apply] at hsubω ⊢
        rw [hsubω, hfixω]
      rw [← eLpNorm_congr_ae hcon]
      exact eLpNorm_condExp_le_eLpNorm _ le_rfl
    have h3 : eLpNorm (P[ζ | 𝓕 t] - ξ) 1 P = eLpNorm (fun ω => Z t ω - ξ ω) 1 P := by
      exact (eLpNorm_congr_ae ((hZ_ζ t).mono fun ω hω => by
        simp only [hω]
        exact (Pi.sub_apply (P[ζ | 𝓕 t]) ξ ω).symm)).symm
    exact h2.trans (le_of_eq h3)
  have hcond_tend : Tendsto (fun t : ℝ≥0 => eLpNorm (fun ω => Z t ω - ζ ω) 1 P) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hξ_tend
      (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall hcond_bound)
  have hζ_meas_enn : Measurable[⨆ t, 𝓕 t] (fun ω => ENNReal.ofReal (ζ ω)) :=
    hζ_meas.measurable.ennreal_ofReal
  have hQA_union : ∀ (t : ℝ≥0) (A : Set Ω), MeasurableSet[𝓕 t] A →
      Q A = ∫⁻ ω in A, ENNReal.ofReal (ζ ω) ∂P := by
    intro t A hA
    calc
      Q A = ∫⁻ ω in A, ENNReal.ofReal (Z t ω) ∂P := hZ.measure_eq t A hA
      _ = ∫⁻ ω in A, ENNReal.ofReal (P[ζ | 𝓕 t] ω) ∂P := by
        refine setLIntegral_congr_fun_ae (𝓕.le t A hA) ?_
        filter_upwards [hZ_ζ t] with ω hω _
        rw [hω]
      _ = ENNReal.ofReal (∫ ω in A, P[ζ | 𝓕 t] ω ∂P) := by
        exact (ofReal_integral_eq_lintegral_ofReal integrable_condExp.integrableOn
          (ae_restrict_of_ae (condExp_nonneg hζ_nn))).symm
      _ = ENNReal.ofReal (∫ ω in A, ζ ω ∂P) := by
        rw [setIntegral_condExp (𝓕.le t) hζ_int hA]
      _ = ∫⁻ ω in A, ENNReal.ofReal (ζ ω) ∂P := by
        exact ofReal_integral_eq_lintegral_ofReal hζ_int.integrableOn (ae_restrict_of_ae hζ_nn)
  let C : Set (Set Ω) := ⋃ t : ℝ≥0, {A | MeasurableSet[𝓕 t] A}
  have hgen : (⨆ t, 𝓕 t) = MeasurableSpace.generateFrom C :=
    (MeasurableSpace.generateFrom_iUnion_measurableSet
      (fun t : ℝ≥0 => (𝓕 t : MeasurableSpace Ω))).symm
  have hpi : IsPiSystem C := by
    intro s hs t ht _
    rcases Set.mem_iUnion.mp hs with ⟨a, ha⟩
    rcases Set.mem_iUnion.mp ht with ⟨b, hb⟩
    refine Set.mem_iUnion.mpr ⟨max a b, ?_⟩
    exact (𝓕.mono (le_max_left a b) s ha).inter (𝓕.mono (le_max_right a b) t hb)
  have hμν : ∀ s ∈ C, (Q.trim hle) s =
      ((P.trim hle).withDensity (fun ω => ENNReal.ofReal (ζ ω))) s := by
    intro s hs
    rcases Set.mem_iUnion.mp hs with ⟨t, ht⟩
    have hsm : MeasurableSet[⨆ t, 𝓕 t] s :=
      (le_iSup (fun k : ℝ≥0 => (𝓕 k : MeasurableSpace Ω)) t) s ht
    rw [trim_measurableSet_eq (μ := Q) hle hsm, withDensity_apply _ hsm]
    rw [setLIntegral_trim hle hζ_meas_enn hsm]
    exact hQA_union t s ht
  have h_univ : (Q.trim hle) Set.univ =
      ((P.trim hle).withDensity (fun ω => ENNReal.ofReal (ζ ω))) Set.univ :=
    hμν Set.univ (Set.mem_iUnion.mpr ⟨0, MeasurableSet.univ⟩)
  have hQ_eq : Q.trim hle = (P.trim hle).withDensity (fun ω => ENNReal.ofReal (ζ ω)) :=
    ext_of_generate_finite C hgen hpi hμν h_univ
  have hQA : ∀ A : Set Ω, MeasurableSet[⨆ t, 𝓕 t] A →
      Q A = ∫⁻ ω in A, ENNReal.ofReal (ζ ω) ∂P := by
    intro A hA
    calc
      Q A = (Q.trim hle) A := (trim_measurableSet_eq (μ := Q) hle hA).symm
      _ = ((P.trim hle).withDensity (fun ω => ENNReal.ofReal (ζ ω))) A := by rw [hQ_eq]
      _ = ∫⁻ ω in A, ENNReal.ofReal (ζ ω) ∂(P.trim hle) := withDensity_apply _ hA
      _ = ∫⁻ ω in A, ENNReal.ofReal (ζ ω) ∂P := setLIntegral_trim hle hζ_meas_enn hA
  exact ⟨ζ, hζ_meas, hζ_int, hζ_nn, hcond_tend, hZ_ζ, hQA⟩

/-- [kallenberg2021], Lemma 19.18 (ii): `Z` is uniformly integrable for `P` iff `Q ≪ P` on
`𝓕_∞ = ⨆ t, 𝓕 t`. No condition on the filtration is needed. -/
theorem uniformIntegrable_iff_of_isLocalDensity (hZ : IsLocalDensity 𝓕 P Q Z) :
    UniformIntegrable Z 1 P ↔ ∀ A : Set Ω, MeasurableSet[⨆ t, 𝓕 t] A → P A = 0 → Q A = 0 := by
  constructor
  · intro hUI A hA hPA
    obtain ⟨ζ, -, -, -, -, -, hQA⟩ := exists_terminal_of_isLocalDensity hZ hUI
    rw [hQA A hA]
    exact setLIntegral_measure_zero A (fun ω => ENNReal.ofReal (ζ ω)) hPA
  · intro hAC
    have hle : (⨆ t, 𝓕 t) ≤ m := iSup_le fun t => 𝓕.le t
    have hACtrim : Q.trim hle ≪ P.trim hle := by
      refine Measure.AbsolutelyContinuous.mk ?_
      intro A hA hPA
      have hP : P A = 0 := by
        rw [← trim_measurableSet_eq (μ := P) hle hA]
        exact hPA
      have hQ : Q A = 0 := hAC A hA hP
      rw [trim_measurableSet_eq (μ := Q) hle hA]
      exact hQ
    let f : Ω → ℝ≥0∞ := Measure.rnDeriv (Q.trim hle) (P.trim hle)
    have hf_meas : Measurable[⨆ t, 𝓕 t] f := Measure.measurable_rnDeriv _ _
    let ζ : Ω → ℝ := fun ω => (f ω).toReal
    have hζ_meas : StronglyMeasurable[⨆ t, 𝓕 t] ζ :=
      hf_meas.ennreal_toReal.stronglyMeasurable
    have hζ_nn : ∀ ω, 0 ≤ ζ ω := fun ω => ENNReal.toReal_nonneg
    have hf_eq : f =ᵐ[P.trim hle] fun ω => ENNReal.ofReal (ζ ω) := by
      filter_upwards [Measure.rnDeriv_lt_top (Q.trim hle) (P.trim hle)] with ω hω
      exact (ENNReal.ofReal_toReal hω.ne).symm
    have hwd : (P.trim hle).withDensity f = Q.trim hle :=
      Measure.withDensity_rnDeriv_eq _ _ hACtrim
    have hζ_meas_enn : Measurable[⨆ t, 𝓕 t] (fun ω => ENNReal.ofReal (ζ ω)) :=
      hζ_meas.measurable.ennreal_ofReal
    have hQA : ∀ A : Set Ω, MeasurableSet[⨆ t, 𝓕 t] A →
        Q A = ∫⁻ ω in A, ENNReal.ofReal (ζ ω) ∂P := by
      intro A hA
      calc
        Q A = (Q.trim hle) A := (trim_measurableSet_eq (μ := Q) hle hA).symm
        _ = ((P.trim hle).withDensity f) A := by rw [hwd]
        _ = ∫⁻ ω in A, f ω ∂(P.trim hle) := withDensity_apply _ hA
        _ = ∫⁻ ω in A, ENNReal.ofReal (ζ ω) ∂(P.trim hle) := by
          refine setLIntegral_congr_fun_ae hA ?_
          filter_upwards [hf_eq] with ω hω _
          exact hω
        _ = ∫⁻ ω in A, ENNReal.ofReal (ζ ω) ∂P :=
          setLIntegral_trim hle hζ_meas_enn hA
    have hlin : ∫⁻ ω, ENNReal.ofReal (ζ ω) ∂P < ∞ := by
      calc
        ∫⁻ ω, ENNReal.ofReal (ζ ω) ∂P
            = ∫⁻ ω, ENNReal.ofReal (ζ ω) ∂(P.trim hle) :=
          (lintegral_trim hle hζ_meas_enn).symm
        _ = ∫⁻ ω, f ω ∂(P.trim hle) := lintegral_congr_ae hf_eq.symm
        _ = ((P.trim hle).withDensity f) Set.univ := by
          simp
        _ = (Q.trim hle) Set.univ := by rw [hwd]
        _ < ∞ := measure_lt_top _ _
    have hζ_int : Integrable ζ P := by
      refine ⟨(hζ_meas.mono hle).aestronglyMeasurable, ?_⟩
      exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hζ_nn)).2 hlin
    have h_ae : ∀ t : ℝ≥0, Z t =ᵐ[P] P[ζ | 𝓕 t] := by
      intro t
      refine ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le t) hζ_int ?_ ?_
        (hZ.stronglyAdapted t).aestronglyMeasurable
      · intro s _ _
        exact (hZ.integrable t).1.integrableOn
      · intro s hs _
        have hs_sup : MeasurableSet[⨆ t, 𝓕 t] s :=
          (le_iSup (fun k : ℝ≥0 => (𝓕 k : MeasurableSpace Ω)) t) s hs
        have hZ_nn_s : 0 ≤ᵐ[P.restrict s] Z t := ae_restrict_of_ae (hZ.nonneg t)
        have hζ_nn_s : 0 ≤ᵐ[P.restrict s] ζ := Eventually.of_forall hζ_nn
        have h1 : ENNReal.ofReal (∫ ω in s, Z t ω ∂P) = Q s := by
          rw [ofReal_integral_eq_lintegral_ofReal (hZ.integrable t).1.integrableOn hZ_nn_s]
          exact (hZ.measure_eq t s hs).symm
        have h2 : ENNReal.ofReal (∫ ω in s, ζ ω ∂P) = Q s := by
          rw [ofReal_integral_eq_lintegral_ofReal hζ_int.integrableOn hζ_nn_s]
          exact (hQA s hs_sup).symm
        have hnn1 : 0 ≤ ∫ ω in s, Z t ω ∂P := setIntegral_nonneg_of_ae (hZ.nonneg t)
        have hnn2 : 0 ≤ ∫ ω in s, ζ ω ∂P := setIntegral_nonneg_of_ae (Eventually.of_forall hζ_nn)
        have hEq : ENNReal.ofReal (∫ ω in s, Z t ω ∂P) =
            ENNReal.ofReal (∫ ω in s, ζ ω ∂P) := h1.trans h2.symm
        exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hEq
    exact (hζ_int.uniformIntegrable_condExp (ℱ := fun t : ℝ≥0 => (𝓕 t : MeasurableSpace Ω))
      (fun t => 𝓕.le t)).ae_eq fun t => (h_ae t).symm

end Terminal

end Kallenberg.Internal.BrownianCalculus
