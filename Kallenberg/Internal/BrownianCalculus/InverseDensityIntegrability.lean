/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Internal.BrownianCalculus.Base
public import Kallenberg.BrownianCalculus.DefinitionsMeasureChange
public import Kallenberg.Internal.BrownianCalculus.PositiveDensity
public import Kallenberg.Internal.StochasticCalculus.StieltjesPathCalculus

/-! # Auxiliary results: finiteness of the integral of the inverse density

Lemmas for the proofs of the statements of `Kallenberg.BrownianCalculus.Girsanov`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Kallenberg.Internal.BrownianCalculus

section DensityPositivityBound

variable {Ω : Type*} {Z C : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0}

/-- If `f` has a strictly positive infimum on `Set.Iic t`, then the infimum is a lower bound for
every value on `Set.Iic t`. -/
private lemma ciInf_le_of_pos {f : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hpos : 0 < ⨅ s : Set.Iic t, f s) {s : ℝ≥0} (hs : s ≤ t) :
    (⨅ r : Set.Iic t, f r) ≤ f s := by
  have hbdd : BddBelow (Set.range (fun r : Set.Iic t => f r)) := by
    by_contra hnn
    have hzero : sInf (Set.range (fun r : Set.Iic t => f r)) = 0 := by
      rw [csInf_of_not_bddBelow hnn, Real.sInf_empty]
    change 0 < sInf (Set.range (fun r : Set.Iic t => f r)) at hpos
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos
  exact ciInf_le hbdd ⟨s, hs⟩

/-- If `Z` is bounded below by a positive number on `[0, t]` and `C` is continuous of locally
bounded variation, then `∫_{(0, t]} |Z⁻¹| |dC|` is finite. -/
private lemma lintegral_inv_lt_top_of_locallyBoundedVariation
    (hCc : Continuous fun s ↦ C s ω)
    (hC : LocallyBoundedVariationOn (fun s ↦ C s ω) Set.univ)
    (hpos : 0 < ⨅ s : Set.Iic t, Z s ω) :
    ∫⁻ s in Set.Ioc 0 t, ‖(Z s ω)⁻¹‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω) < ∞ := by
  have hδpos : 0 < ⨅ s : Set.Iic t, Z s ω := hpos
  have hmass : pathVariationMeasure (fun s ↦ C s ω) (Set.Ioc 0 t) < ∞ :=
    Internal.StochasticCalculus.pathVariationMeasure_Ioc_lt_top hC hCc.isRightContinuous t
  calc
    ∫⁻ s in Set.Ioc 0 t, ‖(Z s ω)⁻¹‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω)
        ≤ ∫⁻ _ in Set.Ioc 0 t,
            ENNReal.ofReal ((⨅ s : Set.Iic t, Z s ω)⁻¹) ∂pathVariationMeasure (fun s ↦ C s ω) := by
          refine setLIntegral_mono' measurableSet_Ioc ?_
          intro s hs
          have hle : (⨅ r : Set.Iic t, Z r ω) ≤ Z s ω :=
            ciInf_le_of_pos (f := fun r ↦ Z r ω) hδpos hs.2
          have hpos_s : 0 < Z s ω := lt_of_lt_of_le hδpos hle
          have hinv_le : (Z s ω)⁻¹ ≤ (⨅ r : Set.Iic t, Z r ω)⁻¹ := inv_anti₀ hδpos hle
          rw [Real.enorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hpos_s)]
          exact ENNReal.ofReal_le_ofReal hinv_le
    _ = ENNReal.ofReal ((⨅ s : Set.Iic t, Z s ω)⁻¹) *
          pathVariationMeasure (fun s ↦ C s ω) (Set.Ioc 0 t) := by
          rw [setLIntegral_const]
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmass

end DensityPositivityBound

section VariationTransfer

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω}
  {𝓕 : Filtration ℝ≥0 m} {Z C : ℝ≥0 → Ω → ℝ}

/-- If `Q = Z_t · P` on `𝓕 t` for every `t`, and `C` is adapted and continuous for every `ω`,
then local finiteness of variation of `C` transfers from `P` to `Q`. -/
theorem hasLocallyFiniteVariation_of_isLocalDensity (hZ : IsLocalDensity 𝓕 P Q Z)
    (hCa : Adapted 𝓕 C) (hCc : ∀ ω, Continuous fun t ↦ C t ω)
    (hC : HasLocallyFiniteVariation P C) : HasLocallyFiniteVariation Q C := by
  have hrc : ∀ ω, IsRightContinuous fun t ↦ C t ω := fun ω => (hCc ω).isRightContinuous
  let bad : ℕ → Set Ω := fun n =>
    {ω | ¬ BoundedVariationOn (fun t ↦ C t ω) (Set.Icc 0 (n : ℝ≥0))}
  have hbad_meas : ∀ n : ℕ, MeasurableSet[𝓕 (n : ℝ≥0)] (bad n) := by
    intro n
    have hev : Measurable[𝓕 (n : ℝ≥0)]
        fun ω ↦ eVariationOn (fun s ↦ C s ω) (Set.Icc 0 (n : ℝ≥0)) :=
      Internal.StochasticCalculus.measurable_eVariationOn_Icc hCa hrc (n : ℝ≥0)
    have hset : bad n =
        (fun ω ↦ eVariationOn (fun s ↦ C s ω) (Set.Icc 0 (n : ℝ≥0))) ⁻¹' {∞} := by
      ext ω
      simp [bad, BoundedVariationOn]
    rw [hset]
    exact hev (measurableSet_singleton ∞)
  have hbad_P : ∀ n : ℕ, P (bad n) = 0 := by
    intro n
    have hsub : bad n ⊆ {ω | ¬ LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ} := by
      intro ω hω hloc
      have hb : BoundedVariationOn (fun t ↦ C t ω) (Set.univ ∩ Set.Icc 0 (n : ℝ≥0)) :=
        hloc 0 (n : ℝ≥0) (Set.mem_univ _) (Set.mem_univ _)
      have hb' : BoundedVariationOn (fun t ↦ C t ω) (Set.Icc 0 (n : ℝ≥0)) := by
        simpa [Set.univ_inter] using hb
      exact hω hb'
    exact measure_mono_null hsub (ae_iff.mp hC)
  have hbad_Q : ∀ n : ℕ, Q (bad n) = 0 := fun n =>
    hZ.absolutelyContinuous_on (hbad_meas n) (hbad_P n)
  have hQ_union : Q (⋃ n : ℕ, bad n) = 0 := measure_iUnion_null hbad_Q
  rw [HasLocallyFiniteVariation, ae_iff]
  refine measure_mono_null ?_ hQ_union
  intro ω hω
  by_contra hnot
  simp only [Set.mem_iUnion, not_exists] at hnot
  apply hω
  intro a b _ _
  obtain ⟨n, hbn⟩ : ∃ n : ℕ, b ≤ (n : ℝ≥0) := by
    obtain ⟨n, hn⟩ := exists_nat_ge (b : ℝ)
    exact ⟨n, by rw [← NNReal.coe_le_coe]; simpa using hn⟩
  have hfin : BoundedVariationOn (fun t ↦ C t ω) (Set.Icc 0 (n : ℝ≥0)) := by
    simpa [bad, BoundedVariationOn] using hnot n
  have hmono : eVariationOn (fun t ↦ C t ω) (Set.Icc a b) ≤
      eVariationOn (fun t ↦ C t ω) (Set.Icc 0 (n : ℝ≥0)) := by
    refine eVariationOn.mono _ ?_
    intro t ht
    exact ⟨le_trans (NNReal.coe_nonneg a) ht.1, le_trans ht.2 hbn⟩
  have hfin' : BoundedVariationOn (fun t ↦ C t ω) (Set.Icc a b) := by
    simpa [BoundedVariationOn] using
      ne_top_of_le_ne_top (by simpa [BoundedVariationOn] using hfin) hmono
  simpa [Set.univ_inter] using hfin'

end VariationTransfer

section Girsanov

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {Z : ℝ≥0 → Ω → ℝ}

/-- Check of `girsanovTransform`: if `Z` is continuous and `C` is continuous of locally finite
variation, almost surely for `P`, then almost surely for `Q` the integral `∫_0^t Z⁻¹ |dC|` is finite
for every `t`. -/
theorem ae_forall_lintegral_inv_lt_top_of_isLocalDensity (h𝓕 : 𝓕.IsCompleteFor P) (hZ : IsLocalDensity 𝓕 P Q Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {C : ℝ≥0 → Ω → ℝ} (hCc : ∀ᵐ ω ∂P, Continuous fun t ↦ C t ω)
    (hC : HasLocallyFiniteVariation P C) :
    ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖(Z s ω)⁻¹‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω) < ∞ := by
  have hrcZ : ∀ᵐ ω ∂P, IsRightContinuous fun t ↦ Z t ω :=
    hZc.mono fun ω hω => hω.isRightContinuous
  have hpos : ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, 0 < ⨅ s : Set.Iic t, Z s ω :=
    ae_forall_iInf_pos_of_isLocalDensity h𝓕 hZ hrcZ
  have hCcQ : ∀ᵐ ω ∂Q, Continuous fun t ↦ C t ω := by
    have hPN : P {ω | ¬ Continuous fun t ↦ C t ω} = 0 := ae_iff.mp hCc
    have hN : MeasurableSet[𝓕 0] {ω | ¬ Continuous fun t ↦ C t ω} :=
      h𝓕.measurableSet_of_null 0 _ hPN
    exact ae_iff.mpr (hZ.absolutelyContinuous_on hN hPN)
  have hCQ : ∀ᵐ ω ∂Q, LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ := by
    have hPN : P {ω | ¬ LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ} = 0 :=
      ae_iff.mp hC
    have hN : MeasurableSet[𝓕 0] {ω | ¬ LocallyBoundedVariationOn (fun t ↦ C t ω) Set.univ} :=
      h𝓕.measurableSet_of_null 0 _ hPN
    exact ae_iff.mpr (hZ.absolutelyContinuous_on hN hPN)
  filter_upwards [hpos, hCcQ, hCQ] with ω hposω hCcω hCω t
  exact lintegral_inv_lt_top_of_locallyBoundedVariation hCcω hCω (hposω t)

/-- Check of `girsanovTransform`, with no completeness: `Z` and `C` are continuous for every `ω`,
and `C` is adapted and has locally finite variation almost surely for `P`. Then almost surely for
`Q` the integral `∫_0^t Z⁻¹ |dC|` is finite for every `t`. -/
theorem ae_forall_lintegral_inv_lt_top_of_isLocalDensity_of_continuous (hZ : IsLocalDensity 𝓕 P Q Z) (hZc : ∀ ω, Continuous fun t ↦ Z t ω)
    {C : ℝ≥0 → Ω → ℝ} (hCa : Adapted 𝓕 C) (hCc : ∀ ω, Continuous fun t ↦ C t ω) (hC : HasLocallyFiniteVariation P C) :
    ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, ∫⁻ s in Set.Ioc 0 t, ‖(Z s ω)⁻¹‖ₑ ∂pathVariationMeasure (fun s ↦ C s ω) < ∞ := by
  have hloc : HasLocallyFiniteVariation Q C :=
    hasLocallyFiniteVariation_of_isLocalDensity hZ hCa hCc hC
  have hpos : ∀ᵐ ω ∂Q, ∀ t : ℝ≥0, 0 < ⨅ s : Set.Iic t, Z s ω :=
    ae_forall_iInf_pos_of_isLocalDensity_of_isRightContinuous hZ
      (fun ω => (hZc ω).isRightContinuous)
  filter_upwards [hloc, hpos] with ω hlocω hposω t
  exact lintegral_inv_lt_top_of_locallyBoundedVariation (hCc ω) hlocω (hposω t)

end Girsanov

end Kallenberg.Internal.BrownianCalculus
