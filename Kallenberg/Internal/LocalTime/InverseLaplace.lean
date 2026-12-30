/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module
public import Kallenberg.LocalTime.DefinitionsBrownianExcursion
public import Kallenberg.Internal.LocalTime.GapOccupation
public import Kallenberg.Internal.LocalTime.LengthMeasurable
public import Kallenberg.Internal.PointProcesses.PoissonLaplaceMoments
import all Kallenberg.Internal.PointProcesses.PoissonLaplaceMoments
import Kallenberg.Internal.JumpProcess.Points
import Kallenberg.PointProcesses.PoissonIntegralChecks
import Kallenberg.Internal.PointProcesses.ExpNeg
import Kallenberg.Internal.BrownianCalculus.NNRealMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! # Auxiliary results: Laplace formula on the original space

Lemmas for the proofs of the statements of `Kallenberg.LocalTime.InverseExcursions`. -/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

@[expose] public section

universe u v

namespace Kallenberg.Internal.LocalTime

private lemma timeToENNReal_eq_id : timeToENNReal = id := by
  funext a
  cases a <;> rfl

private lemma measurable_timeToENNReal' : Measurable timeToENNReal := by
  rw [timeToENNReal_eq_id]
  exact measurable_id

private lemma inverseRate_eq_iInf_dense
    {Ω : Type*} {d : ℕ → ℝ≥0} (hd : DenseRange d)
    (L : ℝ≥0 → Ω → ℝ) (s : ℝ) (ω : Ω)
    (hcont : Continuous fun t => L t ω) :
    inverseRate L s ω =
      ⨅ n, (if s < L (d n) ω then (d n : WithTop ℝ≥0) else (⊤ : WithTop ℝ≥0)) := by
  let O : Set ℝ≥0 := {t | s < L t ω}
  let A : Set (WithTop ℝ≥0) := (fun t : ℝ≥0 => (t : WithTop ℝ≥0)) '' O
  let R : WithTop ℝ≥0 := ⨅ n, (if s < L (d n) ω then (d n : WithTop ℝ≥0) else (⊤ : WithTop ℝ≥0))
  have hinv : inverseRate L s ω = sInf A := by
    rfl
  rw [hinv]
  change sInf A = R
  refine le_antisymm ?_ ?_
  · refine le_iInf fun n => ?_
    by_cases h : s < L (d n) ω
    · have hmem : (d n : WithTop ℝ≥0) ∈ A := ⟨d n, h, rfl⟩
      have hle : sInf A ≤ (d n : WithTop ℝ≥0) := csInf_le (OrderBot.bddBelow A) hmem
      simpa [R, h] using hle
    · rw [show (if s < L (d n) ω then (d n : WithTop ℝ≥0) else (⊤ : WithTop ℝ≥0)) = ⊤ by
        rw [ite_eq_right (by simpa using h)]]
      exact le_top
  · by_cases hA : A.Nonempty
    · refine le_csInf hA ?_
      rintro a ⟨t, ht, rfl⟩
      have hcoe : (R : ℝ≥0∞) ≤ (t : ℝ≥0∞) := by
        refine ENNReal.le_of_forall_pos_le_add ?_
        intro ε hε _
        have hopen : IsOpen O := isOpen_Ioi.preimage hcont
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen t ht
        obtain ⟨n, hn⟩ := hd.exists_dist_lt t (lt_min hδ hε)
        have hdn_mem : d n ∈ O := hball (by
          rw [Metric.mem_ball]
          rw [dist_comm]
          exact lt_of_lt_of_le hn (min_le_left _ _))
        have hdn_cond : s < L (d n) ω := hdn_mem
        have hdn_lt : d n < t + ε := by
          rw [NNReal.dist_eq] at hn
          have h1 : -(ε : ℝ) < (t : ℝ) - (d n : ℝ) :=
            (abs_lt.mp (lt_of_lt_of_le hn (min_le_right _ _))).1
          rw [← NNReal.coe_lt_coe]
          change (d n : ℝ) < (t : ℝ) + (ε : ℝ)
          linarith
        have hRle : R ≤ (if s < L (d n) ω then (d n : WithTop ℝ≥0) else (⊤ : WithTop ℝ≥0)) :=
          iInf_le _ n
        have hRle' : (R : ℝ≥0∞) ≤ (d n : ℝ≥0∞) := by simpa [hdn_cond] using hRle
        have hle_t : (d n : ℝ≥0∞) ≤ (t : ℝ≥0∞) + (ε : ℝ≥0∞) := by
          rw [← ENNReal.coe_add]
          exact ENNReal.coe_le_coe.mpr hdn_lt.le
        exact hRle'.trans hle_t
      exact hcoe
    · rw [Set.not_nonempty_iff_eq_empty] at hA
      rw [hA, sInf_empty]
      exact le_top

section AeLengthMk

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S}
  {X : Ω → CadlagPath S} {ν : Measure (CadlagPath S)} {L : ℝ≥0 → Ω → ℝ}
  {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'} {π : Ω' → Ω}
  {ξ : Ω' → Measure (ℝ≥0 × CadlagPath S)}

/-- For an excursion point process `ξ` and a measurable representative `f` of the excursion length
`ν`-almost everywhere, almost surely every point of `ξ` has its second coordinate's excursion
length equal to `f`. -/
theorem InverseLaplace.ae_length_mk
    (hξ : IsExcursionPointProcess a X ν L P π ξ P')
    {f : CadlagPath S → ℝ≥0∞} (hf : Measurable f)
    (hν : CadlagPath.excursionLength a =ᵐ[ν] f) :
    ∀ᵐ ω ∂P', ∀ᵐ p ∂ξ ω, p.2.excursionLength a = f p.2 := by
  classical
  have : SigmaFinite ν := hξ.sigmaFinite
  let D : Set (CadlagPath S) := {w | w.excursionLength a ≠ f w}
  have hD0 : ν D = 0 := by
    simpa [D] using (ae_iff (μ := ν) (p := fun w => w.excursionLength a = f w)).1 hν
  have hmeasLen : AEMeasurable (CadlagPath.excursionLength a) ν :=
    aemeasurable_excursionLength (a := a) ν
  have hDnull : NullMeasurableSet D ν := by
    have hEq : NullMeasurableSet {w : CadlagPath S | w.excursionLength a = f w} ν :=
      nullMeasurableSet_eq_fun hmeasLen hf.aemeasurable
    have hcompl : NullMeasurableSet ({w : CadlagPath S | w.excursionLength a = f w}ᶜ) ν :=
      hEq.compl
    simpa only [D, Set.compl_ofPred, ne_eq] using hcompl
  let N : Set (CadlagPath S) := toMeasurable ν D
  have hNmeas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hDsub : D ⊆ N := subset_toMeasurable _ _
  have hN0 : ν N = 0 := by
    rw [measure_toMeasurable, hD0]
  let B : Set (ℝ≥0 × CadlagPath S) := Set.univ ×ˢ N
  have hBmeas : MeasurableSet B := MeasurableSet.prod MeasurableSet.univ hNmeas
  have hB0 : (lebesgueNNReal.prod ν) B = 0 := by
    rw [Measure.prod_prod, hN0, mul_zero]
  have hBae : ∀ᵐ ω ∂P', ξ ω B = 0 :=
    Kallenberg.Internal.JumpProcess.ae_apply_eq_zero_of_isPoissonProcess hξ.isPoissonProcess hBmeas hB0
  filter_upwards [hBae] with ω hω
  have hnotB : ∀ᵐ p ∂ξ ω, p ∉ B := by
    rw [ae_iff]
    simpa using hω
  filter_upwards [hnotB] with p hp
  have hpN : p.2 ∉ N := by
    intro hmem
    exact hp (Set.mk_mem_prod (Set.mem_univ p.1) hmem)
  have hpD : p.2 ∉ D := fun hD => hpN (hDsub hD)
  simpa [D] using hpD

end AeLengthMk

private lemma lintegral_expNeg_length_integral
    {Ω' : Type*} {m' : MeasurableSpace Ω'} {P' : Measure Ω'}
    {S : Type*} [TopologicalSpace S] [MeasurableSpace S] {a : S} {ν : Measure (CadlagPath S)}
    [SigmaFinite ν] {ξ : Ω' → Measure (ℝ≥0 × CadlagPath S)}
    (hξ : IsPoissonProcess ξ (lebesgueNNReal.prod ν) P')
    {f : CadlagPath S → ℝ≥0∞} (hf : Measurable f)
    (hlen : ∀ᵐ ω ∂P', ∀ᵐ p ∂ξ ω, p.2.excursionLength a = f p.2)
    (hν : CadlagPath.excursionLength a =ᵐ[ν] f)
    (u : ℝ≥0) (s : ℝ≥0) :
    ∫⁻ ω, Kallenberg.Internal.PointProcesses.expNegENN
        ((u : ℝ≥0∞) * ∫⁻ p in Set.Iic s ×ˢ Set.univ, p.2.excursionLength a ∂ξ ω) ∂P'
      = Kallenberg.Internal.PointProcesses.expNegENN
        ((s : ℝ≥0∞) *
          ∫⁻ w, ENNReal.ofReal (1 - ENNReal.expNeg ((u : ℝ≥0∞) * w.excursionLength a)) ∂ν) := by
  classical
  let B : Set (ℝ≥0 × CadlagPath S) := Set.Iic s ×ˢ Set.univ
  have hBmeas : MeasurableSet B := measurableSet_Iic.prod MeasurableSet.univ
  let g : ℝ≥0 × CadlagPath S → ℝ≥0∞ := B.indicator (fun p => (u : ℝ≥0∞) * f p.2)
  have hg_meas : Measurable g :=
    (measurable_const.mul (hf.comp measurable_snd)).indicator hBmeas
  let f1 : ℝ≥0 → ℝ≥0∞ := (Set.Iic s).indicator (1 : ℝ≥0 → ℝ≥0∞)
  let g1 : CadlagPath S → ℝ≥0∞ := fun w => ENNReal.oneSubExpNeg ((u : ℝ≥0∞) * f w)
  have hf1_meas : Measurable f1 := measurable_one.indicator measurableSet_Iic
  have hg1_meas : Measurable g1 :=
    Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp (measurable_const.mul hf)
  have hJ : ∀ ω, (u : ℝ≥0∞) * ∫⁻ p in B, f p.2 ∂ξ ω = ∫⁻ p, g p ∂ξ ω := by
    intro ω
    rw [show g = B.indicator (fun p => (u : ℝ≥0∞) * f p.2) from rfl]
    rw [lintegral_indicator hBmeas]
    rw [lintegral_const_mul'' (μ := (ξ ω).restrict B) (r := (u : ℝ≥0∞))
      (f := fun p : ℝ≥0 × CadlagPath S => f p.2) (hf.comp measurable_snd).aemeasurable]
  have hdet1 : ∫⁻ p, ENNReal.oneSubExpNeg (g p) ∂(lebesgueNNReal.prod ν) =
      ∫⁻ p, f1 p.1 * g1 p.2 ∂(lebesgueNNReal.prod ν) := by
    refine lintegral_congr_ae (Eventually.of_forall fun p => ?_)
    by_cases hp : p.1 ≤ s
    · have hpB : p ∈ B := ⟨hp, trivial⟩
      have hf1 : f1 p.1 = 1 := by simp [f1, hp]
      simp [g, g1, hf1, hpB]
    · have hpB : p ∉ B := by simp [B, hp]
      have hf1 : f1 p.1 = 0 := by simp [f1, hp]
      simp [g, g1, hf1, hpB, Kallenberg.Internal.PointProcesses.oneSubExpNeg_zero]
  have hdet2 : ∫⁻ p, f1 p.1 * g1 p.2 ∂(lebesgueNNReal.prod ν) =
      (∫⁻ x, f1 x ∂lebesgueNNReal) * ∫⁻ w, g1 w ∂ν :=
    lintegral_prod_mul (f := f1) (g := g1) hf1_meas.aemeasurable hg1_meas.aemeasurable
  have hdet2a : ∫⁻ x, f1 x ∂lebesgueNNReal = (s : ℝ≥0∞) := by
    rw [show f1 = (Set.Iic s).indicator (1 : ℝ≥0 → ℝ≥0∞) from rfl,
      lintegral_indicator_one measurableSet_Iic, Kallenberg.Internal.BrownianCalculus.lebesgueNNReal_Iic]
  have hdet2b : ∫⁻ w, g1 w ∂ν =
      ∫⁻ w, ENNReal.ofReal (1 - ENNReal.expNeg ((u : ℝ≥0∞) * w.excursionLength a)) ∂ν := by
    calc ∫⁻ w, g1 w ∂ν
        = ∫⁻ w, ENNReal.oneSubExpNeg ((u : ℝ≥0∞) * w.excursionLength a) ∂ν := by
          refine lintegral_congr_ae ?_
          filter_upwards [hν] with w hw
          simp only [g1]
          rw [← hw]
      _ = _ := by
          refine lintegral_congr_ae (Eventually.of_forall fun w => ?_)
          exact Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_ofReal _
  have hdet : ∫⁻ p, ENNReal.oneSubExpNeg (g p) ∂(lebesgueNNReal.prod ν) =
      (s : ℝ≥0∞) *
        ∫⁻ w, ENNReal.ofReal (1 - ENNReal.expNeg ((u : ℝ≥0∞) * w.excursionLength a)) ∂ν := by
    rw [hdet1, hdet2, hdet2a, hdet2b]
  have hPoisson : ∫⁻ ω, Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ p, g p ∂ξ ω) ∂P' =
      Kallenberg.Internal.PointProcesses.expNegENN
        (∫⁻ p, ENNReal.oneSubExpNeg (g p) ∂(lebesgueNNReal.prod ν)) :=
    Kallenberg.Internal.PointProcesses.lintegral_expNeg_poisson_apply hξ hg_meas
  calc ∫⁻ ω, Kallenberg.Internal.PointProcesses.expNegENN
        ((u : ℝ≥0∞) * ∫⁻ p in Set.Iic s ×ˢ Set.univ, p.2.excursionLength a ∂ξ ω) ∂P'
      = ∫⁻ ω, Kallenberg.Internal.PointProcesses.expNegENN
          ((u : ℝ≥0∞) * ∫⁻ p in B, f p.2 ∂ξ ω) ∂P' := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlen] with ω hω
        have hjeq : ∫⁻ p in Set.Iic s ×ˢ Set.univ, p.2.excursionLength a ∂ξ ω =
            ∫⁻ p in B, f p.2 ∂ξ ω := by
          rw [show Set.Iic s ×ˢ Set.univ = B from rfl]
          exact lintegral_congr_ae (ae_restrict_of_ae hω)
        rw [hjeq]
    _ = ∫⁻ ω, Kallenberg.Internal.PointProcesses.expNegENN (∫⁻ p, g p ∂ξ ω) ∂P' := by
        refine lintegral_congr_ae (Eventually.of_forall fun ω => ?_)
        dsimp only
        rw [hJ ω]
    _ = _ := hPoisson
    _ = _ := by rw [hdet]

section InverseLaplaceTarget

variable {Ω : Type u} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 m}
  {S : Type v} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {a : S} {X : Ω → CadlagPath S}
  {ν : Measure (CadlagPath S)} {c : ℝ≥0} {L : ℝ≥0 → Ω → ℝ}

/-- [kallenberg2021], Theorem 29.13: the Laplace transform of the inverse local time is
`E e^{-u T_s} = exp (-s (c u + ∫ (1 - e^{-u l}) dν))` for `u > 0`, where `e^{-∞} = 0`. -/
theorem integral_expNeg_inverseRate (h0 : ∀ᵐ ω ∂P, (X ω).1 0 = a) (hL : IsExcursionLocalTime 𝓕 P a X ν c L)
    {u : ℝ≥0} (hu : 0 < u) (s : ℝ≥0) :
    ∫ ω, ENNReal.expNeg (u * timeToENNReal (inverseRate L (s : ℝ) ω)) ∂P =
      ENNReal.expNeg (s * (c * u +
        ∫⁻ w, ENNReal.ofReal (1 - ENNReal.expNeg (u * w.excursionLength a)) ∂ν)) := by
  classical
  have _ : (0 : ℝ≥0∞) < (u : ℝ≥0∞) := by exact_mod_cast hu
  obtain ⟨Ω', m', P', π, ξ, hξ⟩ := hL.exists_isExcursionPointProcess
  have : SigmaFinite ν := hξ.sigmaFinite
  have : IsProbabilityMeasure P' := Kallenberg.isProbabilityMeasure_of_isPoissonProcess hξ.isPoissonProcess
  let d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0
  let G : Ω → WithTop ℝ≥0 := fun ω =>
    ⨅ n, (if (s : ℝ) < L (d n) ω then (d n : WithTop ℝ≥0) else (⊤ : WithTop ℝ≥0))
  have hGmeas : Measurable G := by
    refine Measurable.iInf fun n => ?_
    have hcond : MeasurableSet {ω : Ω | (s : ℝ) < L (d n) ω} :=
      measurableSet_lt measurable_const (hL.adapted.measurable (i := d n))
    exact Measurable.ite hcond measurable_const measurable_const
  have hae_inv : ∀ᵐ ω ∂P, timeToENNReal (inverseRate L (s : ℝ) ω) = timeToENNReal (G ω) := by
    filter_upwards [hL.ae_continuous] with ω hcont
    have h := inverseRate_eq_iInf_dense (d := d) (TopologicalSpace.denseRange_denseSeq ℝ≥0)
      L (s : ℝ) ω hcont
    simpa [G] using congrArg timeToENNReal h
  let F : Ω → ℝ := fun ω =>
    ENNReal.expNeg ((u : ℝ≥0∞) * timeToENNReal (inverseRate L (s : ℝ) ω))
  let H : Ω → ℝ := fun ω =>
    ENNReal.expNeg ((u : ℝ≥0∞) * timeToENNReal (G ω))
  have hHmeas : Measurable H := by
    have h1 : Measurable fun ω : Ω => (u : ℝ≥0∞) * timeToENNReal (G ω) :=
      measurable_const.mul (measurable_timeToENNReal'.comp hGmeas)
    exact Kallenberg.Internal.PointProcesses.continuous_expNeg.measurable.comp h1
  have hF_ae : F =ᵐ[P] H := by
    filter_upwards [hae_inv] with ω hω
    simp only [F, H]
    rw [hω]
  have hF_aemeas : AEMeasurable F P :=
    (aemeasurable_congr hF_ae).2 hHmeas.aemeasurable
  have hF_int : Integrable F P := by
    refine Integrable.of_bound hF_aemeas.aestronglyMeasurable 1 (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)]
    exact Kallenberg.Internal.PointProcesses.expNeg_le_one _
  have hPmap : P = P'.map π := hξ.measurePreserving.map_eq.symm
  have hF_aestrong' : AEStronglyMeasurable F (P'.map π) := by
    simpa [hPmap] using hF_aemeas.aestronglyMeasurable
  have hIntEq : ∫ ω, F ω ∂P = ∫ ω', F (π ω') ∂P' := by
    rw [hPmap]
    exact integral_map hξ.measurePreserving.measurable.aemeasurable hF_aestrong'
  have hFpi_meas : AEStronglyMeasurable (fun ω' => F (π ω')) P' :=
    hF_aemeas.aestronglyMeasurable.comp_measurePreserving hξ.measurePreserving
  have hFpi_int : Integrable (fun ω' => F (π ω')) P' := by
    refine Integrable.of_bound hFpi_meas 1 (Eventually.of_forall fun ω' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)]
    exact Kallenberg.Internal.PointProcesses.expNeg_le_one _
  have hFpi_nonneg : 0 ≤ᵐ[P'] fun ω' => F (π ω') :=
    Eventually.of_forall fun ω' => Kallenberg.Internal.PointProcesses.expNeg_nonneg _
  let hmeasLen : AEMeasurable (CadlagPath.excursionLength a) ν :=
    aemeasurable_excursionLength (a := a) ν
  let f : CadlagPath S → ℝ≥0∞ := hmeasLen.mk (CadlagPath.excursionLength a)
  have hf_meas : Measurable f := hmeasLen.measurable_mk
  have hν_ae : CadlagPath.excursionLength a =ᵐ[ν] f := hmeasLen.ae_eq_mk
  have hlen_ae : ∀ᵐ ω' ∂P', ∀ᵐ p ∂ξ ω', p.2.excursionLength a = f p.2 :=
    InverseLaplace.ae_length_mk hξ hf_meas hν_ae
  let I : ℝ≥0∞ :=
    ∫⁻ w, ENNReal.ofReal (1 - ENNReal.expNeg ((u : ℝ≥0∞) * w.excursionLength a)) ∂ν
  have hP' : ∫⁻ ω', Kallenberg.Internal.PointProcesses.expNegENN
      ((u : ℝ≥0∞) * timeToENNReal (inverseRate L (s : ℝ) (π ω'))) ∂P'
      = Kallenberg.Internal.PointProcesses.expNegENN
        ((s : ℝ≥0∞) * ((c : ℝ≥0∞) * (u : ℝ≥0∞) + I)) := by
    let J : Ω' → ℝ≥0∞ := fun ω' =>
      ∫⁻ p in Set.Iic s ×ˢ Set.univ, p.2.excursionLength a ∂ξ ω'
    have hstep1 : ∫⁻ ω', Kallenberg.Internal.PointProcesses.expNegENN
        ((u : ℝ≥0∞) * timeToENNReal (inverseRate L (s : ℝ) (π ω'))) ∂P'
        = ∫⁻ ω', Kallenberg.Internal.PointProcesses.expNegENN
            ((u : ℝ≥0∞) * ((c : ℝ≥0∞) * (s : ℝ≥0∞) + J ω')) ∂P' := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_inverseRate_eq_add_lintegral h0 hL hξ] with ω' hω'
      rw [hω' s]
    have hstep2 : ∫⁻ ω', Kallenberg.Internal.PointProcesses.expNegENN
        ((u : ℝ≥0∞) * ((c : ℝ≥0∞) * (s : ℝ≥0∞) + J ω')) ∂P'
        = Kallenberg.Internal.PointProcesses.expNegENN ((u : ℝ≥0∞) * ((c : ℝ≥0∞) * (s : ℝ≥0∞))) *
            ∫⁻ ω', Kallenberg.Internal.PointProcesses.expNegENN ((u : ℝ≥0∞) * J ω') ∂P' := by
      have hfun : (fun ω' => Kallenberg.Internal.PointProcesses.expNegENN
          ((u : ℝ≥0∞) * ((c : ℝ≥0∞) * (s : ℝ≥0∞) + J ω')))
          = fun ω' => Kallenberg.Internal.PointProcesses.expNegENN ((u : ℝ≥0∞) * ((c : ℝ≥0∞) * (s : ℝ≥0∞))) *
              Kallenberg.Internal.PointProcesses.expNegENN ((u : ℝ≥0∞) * J ω') := by
        funext ω'
        rw [mul_add, Kallenberg.Internal.PointProcesses.expNegENN_add]
      rw [hfun]
      have hne : Kallenberg.Internal.PointProcesses.expNegENN ((u : ℝ≥0∞) * ((c : ℝ≥0∞) * (s : ℝ≥0∞))) ≠ ∞ := by
        rw [Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_expNeg]
        exact ENNReal.ofReal_ne_top
      exact lintegral_const_mul' _ _ hne
    have hstep3 : ∫⁻ ω', Kallenberg.Internal.PointProcesses.expNegENN ((u : ℝ≥0∞) * J ω') ∂P'
        = Kallenberg.Internal.PointProcesses.expNegENN ((s : ℝ≥0∞) * I) :=
      lintegral_expNeg_length_integral hξ.isPoissonProcess hf_meas hlen_ae hν_ae u s
    have hstep4 : Kallenberg.Internal.PointProcesses.expNegENN ((u : ℝ≥0∞) * ((c : ℝ≥0∞) * (s : ℝ≥0∞))) *
        Kallenberg.Internal.PointProcesses.expNegENN ((s : ℝ≥0∞) * I)
        = Kallenberg.Internal.PointProcesses.expNegENN
          ((s : ℝ≥0∞) * ((c : ℝ≥0∞) * (u : ℝ≥0∞) + I)) := by
      rw [← Kallenberg.Internal.PointProcesses.expNegENN_add]
      congr 1
      rw [mul_add]
      congr 1
      ac_rfl
    rw [hstep1, hstep2, hstep3, hstep4]
  have hofReal : ENNReal.ofReal (∫ ω, F ω ∂P) =
      Kallenberg.Internal.PointProcesses.expNegENN
        ((s : ℝ≥0∞) * ((c : ℝ≥0∞) * (u : ℝ≥0∞) + I)) := by
    calc ENNReal.ofReal (∫ ω, F ω ∂P)
        = ENNReal.ofReal (∫ ω', F (π ω') ∂P') := by rw [hIntEq]
      _ = ∫⁻ ω', ENNReal.ofReal (F (π ω')) ∂P' :=
            ofReal_integral_eq_lintegral_ofReal hFpi_int hFpi_nonneg
      _ = ∫⁻ ω', Kallenberg.Internal.PointProcesses.expNegENN
            ((u : ℝ≥0∞) * timeToENNReal (inverseRate L (s : ℝ) (π ω'))) ∂P' := by
            refine lintegral_congr_ae (Eventually.of_forall fun ω' => ?_)
            exact (Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_expNeg _).symm
      _ = Kallenberg.Internal.PointProcesses.expNegENN
            ((s : ℝ≥0∞) * ((c : ℝ≥0∞) * (u : ℝ≥0∞) + I)) := hP'
  have hofReal' : ENNReal.ofReal (∫ ω, F ω ∂P) =
      ENNReal.ofReal (ENNReal.expNeg
        ((s : ℝ≥0∞) * ((c : ℝ≥0∞) * (u : ℝ≥0∞) + I))) := by
    rw [hofReal, Kallenberg.Internal.PointProcesses.expNegENN_eq_ofReal_expNeg]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg_of_ae (Eventually.of_forall fun ω => Kallenberg.Internal.PointProcesses.expNeg_nonneg _))
    (Kallenberg.Internal.PointProcesses.expNeg_nonneg _)).1 hofReal'

end InverseLaplaceTarget

end Kallenberg.Internal.LocalTime
