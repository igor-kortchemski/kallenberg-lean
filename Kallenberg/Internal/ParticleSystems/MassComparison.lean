/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.ParticleSystems.ArrayLaws
public import Kallenberg.ParticleSystems.TransformLaws
public import Kallenberg.ParticleSystems.PoissonSuperpositions
public import Kallenberg.Internal.ParticleSystems.RowLaplace
public import Kallenberg.Internal.ParticleSystems.CemeteryMarks
public import Kallenberg.Internal.ParticleSystems.SingleHits
public import Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
-- `import all` for the private `measurable_measure_sum`
import all Kallenberg.Internal.PointProcesses.AtomicMarkMeasure
import Kallenberg.PointProcesses.DefinitionChecks
import Kallenberg.PointProcesses.DoublePoissonIntegrals
import Kallenberg.Internal.PointProcesses.PoissonLaw
import Kallenberg.Internal.PointProcesses.PointMeasure
import Kallenberg.Internal.PointProcesses.ExpNeg
import Kallenberg.Internal.VagueConvergence.LaplaceConvergence
import Kallenberg.Measure.Localized
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Probability.HasCondDistrib

/-! # Auxiliary results: Uniform bounds for truncated counts

Lemmas for the proofs of the statements of `Kallenberg.ParticleSystems.DissipativeTransforms`. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology unitInterval

namespace Kallenberg.Internal.ParticleSystems.MassComparison

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]

/-- The truncated mass `∫ (t X A ∧ 1) dP` of a random measure `X` on a measurable set `A`. -/
noncomputable def trunc (P : Measure Ω) (X : Ω → Measure S) (A : Set S) (t : ℝ≥0∞) :=
  ∫⁻ ω, min (t * X ω A) 1 ∂P

variable [Bornology S] {P : Measure Ω} [IsProbabilityMeasure P] {X D : Ω → Measure S} {A : Set S} {t : ℝ≥0∞}

private lemma min_two_mul_le_two_mul_min (x : ℝ≥0∞) : min (2 * x) 1 ≤ 2 * min x 1 := by
  by_cases hx : x ≤ 1
  · rw [min_eq_left hx]
    exact min_le_left _ _
  · have hx1 : 1 ≤ x := le_of_not_ge hx
    rw [min_eq_right hx1]
    exact (min_le_right (2 * x) 1).trans (by norm_num)

private lemma trunc_le_of_mean {Z : Type*} [MeasurableSpace Z] {Q : Measure Z} [IsProbabilityMeasure Q]
    {f : Z → ℝ≥0∞} (hf : Measurable f) {t d : ℝ≥0∞} (hmean : ∫⁻ z, f z ∂Q = d) :
    ∫⁻ z, min (t * f z) 1 ∂Q ≤ min (t * d) 1 := by
  by_cases h : t * d ≤ 1
  · calc ∫⁻ z, min (t * f z) 1 ∂Q ≤ ∫⁻ z, t * f z ∂Q := lintegral_mono fun z ↦ min_le_left _ _
      _ = t * ∫⁻ z, f z ∂Q := lintegral_const_mul t hf
      _ = t * d := by rw [hmean]
      _ = min (t * d) 1 := (min_eq_left h).symm
  · rw [min_eq_right (le_of_not_ge h)]
    calc ∫⁻ z, min (t * f z) 1 ∂Q ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂Q := lintegral_mono fun z ↦ min_le_right _ _
      _ = 1 := by simp

private lemma four_mul_trunc_ge_min {Z : Type*} [MeasurableSpace Z] {Q : Measure Z}
    {f : Z → ℝ≥0∞} {t d : ℝ≥0∞} (ht : t ≤ 1)
    (hpsi : ENNReal.oneSubExpNeg (ENNReal.oneSubExpNeg t * d) ≤
      ∫⁻ z, ENNReal.oneSubExpNeg (t * f z) ∂Q) :
    min (t * d) 1 ≤ 4 * ∫⁻ z, min (t * f z) 1 ∂Q := by
  have ht' : t ≤ 2 * ENNReal.oneSubExpNeg t := by
    simpa [min_eq_left ht] using Kallenberg.Internal.PointProcesses.min_le_two_mul_oneSubExpNeg t
  have h1 : min (t * d) 1 ≤ 2 * min (ENNReal.oneSubExpNeg t * d) 1 := by
    calc min (t * d) 1 ≤ min (2 * (ENNReal.oneSubExpNeg t * d)) 1 := by
          refine min_le_min_right 1 ?_
          calc t * d ≤ (2 * ENNReal.oneSubExpNeg t) * d := by gcongr
            _ = 2 * (ENNReal.oneSubExpNeg t * d) := by rw [mul_assoc]
      _ ≤ 2 * min (ENNReal.oneSubExpNeg t * d) 1 := min_two_mul_le_two_mul_min _
  have h2 : min (ENNReal.oneSubExpNeg t * d) 1 ≤ 2 * ENNReal.oneSubExpNeg (ENNReal.oneSubExpNeg t * d) :=
    Kallenberg.Internal.PointProcesses.min_le_two_mul_oneSubExpNeg _
  calc min (t * d) 1 ≤ 2 * min (ENNReal.oneSubExpNeg t * d) 1 := h1
    _ ≤ 2 * (2 * ENNReal.oneSubExpNeg (ENNReal.oneSubExpNeg t * d)) := by gcongr
    _ = 4 * ENNReal.oneSubExpNeg (ENNReal.oneSubExpNeg t * d) := by
          rw [← mul_assoc]; norm_num
    _ ≤ 4 * ∫⁻ z, ENNReal.oneSubExpNeg (t * f z) ∂Q := by gcongr
    _ ≤ 4 * ∫⁻ z, min (t * f z) 1 ∂Q := by
          gcongr
          exact Kallenberg.Internal.PointProcesses.oneSubExpNeg_le_min_self _

private lemma poissonKernel_mean {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {μ : Measure S} (hμ : μ.IsBoundedlyFinite) {A : Set S} (ha : MeasurableSet A) :
    ∫⁻ m, m A ∂(poissonKernel S μ) = μ A := by
  have hPK := (Kallenberg.isPoissonKernel_poissonKernel (S := S)).1
  exact Kallenberg.Internal.PointProcesses.lintegral_apply_of_isPoissonProcess (hPK.isPoissonProcess μ hμ) ha

private lemma poissonKernel_oneSubExpNeg {S : Type*} [MeasurableSpace S] [Bornology S] [LocalizedSpace S]
    {μ : Measure S} (hμ : μ.IsBoundedlyFinite) {A : Set S} (ha : MeasurableSet A) (t : ℝ≥0∞) :
    ∫⁻ m, ENNReal.oneSubExpNeg (t * m A) ∂(poissonKernel S μ) =
      ENNReal.oneSubExpNeg (ENNReal.oneSubExpNeg t * μ A) := by
  have hPK := (Kallenberg.isPoissonKernel_poissonKernel (S := S)).1
  let f : S → ℝ≥0∞ := A.indicator fun _ ↦ t
  have hf : Measurable f := measurable_const.indicator ha
  have h := Kallenberg.Internal.PointProcesses.lintegral_oneSubExpNeg_poisson (hPK.isPoissonProcess μ hμ) hf
  have h1 : ∀ m : Measure S, ∫⁻ s, f s ∂m = t * m A := fun m ↦ by
    exact lintegral_indicator_const ha t
  have h2 : ∫⁻ s, ENNReal.oneSubExpNeg (f s) ∂μ = ENNReal.oneSubExpNeg t * μ A := by
    have hind : (fun s ↦ ENNReal.oneSubExpNeg (f s)) =
        A.indicator (fun _ ↦ ENNReal.oneSubExpNeg t) := by
      funext s
      by_cases hs : s ∈ A <;> simp [f, Set.indicator_of_mem, Set.indicator_of_notMem, hs, Kallenberg.Internal.PointProcesses.oneSubExpNeg_zero]
    rw [hind, lintegral_indicator_const ha]
  simp_rw [h1] at h
  rwa [h2] at h

private lemma subMarkovTransform_bounds {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Bornology T]
    [LocalizedSpace T] {S : Type*} [MeasurableSpace S] [Bornology S]
    {ν : Kernel T S} (hν : ∀ t, ν t Set.univ ≤ 1) {μ : Measure T}
    (hμ : μ.IsBoundedlyFinite ∧ μ.IsPointMeasure) {A : Set S} (ha : MeasurableSet A) (t : ℝ≥0∞) :
    ∫⁻ x, x A ∂(subMarkovTransformKernel ν μ) = (μ.bind ν) A ∧
      ENNReal.oneSubExpNeg (ENNReal.oneSubExpNeg t * (μ.bind ν) A) ≤
        ∫⁻ x, ENNReal.oneSubExpNeg (t * x A) ∂(subMarkovTransformKernel ν μ) := by
  obtain ⟨ι, hι, s, hs⟩ := Kallenberg.Internal.PointProcesses.exists_sum_dirac_of_isPointMeasure hμ.1 hμ.2
  have : Countable ι := hι
  let Q₀ := Measure.infinitePi fun j ↦ ν.withCemetery (s j)
  let X : ι → (ι → S ⊕ Unit) → Measure S := fun j y ↦ Kallenberg.Internal.ParticleSystems.CemeteryMarks.live (y j)
  let F : (ι → S ⊕ Unit) → Measure S := fun y ↦ Measure.sum fun j ↦ X j y
  obtain ⟨hQprob, hpoint, hind, hbind, h01⟩ := Kallenberg.Internal.ParticleSystems.CemeteryMarks.row hν s
  have : IsProbabilityMeasure Q₀ := hQprob
  have : IsMarkovKernel (subMarkovTransformKernel ν) :=
    Kallenberg.Internal.ParticleSystems.CemeteryMarks.markov hν
  have hF : Measurable F :=
    Kallenberg.Internal.PointProcesses.measurable_measure_sum
      (fun j ↦ Kallenberg.Internal.ParticleSystems.CemeteryMarks.measurable_live.comp (measurable_pi_apply j))
  have hlaw : subMarkovTransformKernel ν μ = Q₀.map F := by
    rw [← hs]
    exact Kallenberg.Internal.ParticleSystems.CemeteryMarks.law hν s (by simpa only [hs] using hμ.1)
  have hsum_bind : ((Measure.sum fun j ↦ Measure.dirac (s j)).bind ν) =
      Measure.sum fun j ↦ ν (s j) := by
    rw [Measure.bind_sum _ ν ν.aemeasurable]
    simp only [Measure.dirac_bind ν.measurable]
  have hd : ∑' j, (ν (s j)) A = (μ.bind ν) A := by
    calc ∑' j, (ν (s j)) A = (Measure.sum fun j ↦ ν (s j)) A :=
          (Measure.sum_apply (μ := fun j ↦ ν (s j)) ha).symm
      _ = (μ.bind ν) A := by rw [← hsum_bind, hs]
  constructor
  · calc ∫⁻ x, x A ∂(subMarkovTransformKernel ν μ)
        = ∫⁻ y, F y A ∂Q₀ := by
            rw [hlaw, lintegral_map (Measure.measurable_coe ha) hF]
      _ = ∫⁻ y, ∑' j, X j y A ∂Q₀ := by
            refine lintegral_congr fun y ↦ ?_
            exact Measure.sum_apply (μ := fun j ↦ X j y) ha
      _ = ∑' j, ∫⁻ y, X j y A ∂Q₀ := by
            rw [lintegral_tsum]
            intro j
            exact ((Measure.measurable_coe ha).comp (hpoint j).measurable).aemeasurable
      _ = ∑' j, (ν (s j)) A := by
            refine tsum_congr fun j ↦ ?_
            rw [← hbind j]
            exact (Measure.bind_apply ha (hpoint j).measurable.aemeasurable).symm
      _ = (μ.bind ν) A := hd
  · let f : S → ℝ≥0∞ := A.indicator fun _ ↦ t
    have hf : Measurable f := measurable_const.indicator ha
    have hbound := Kallenberg.Internal.ParticleSystems.RowLaplace.bound
      (P := Q₀) (X := X)
      (fun j ↦ Kallenberg.Internal.ParticleSystems.CemeteryMarks.measurable_live.comp (measurable_pi_apply j))
      hind hf
    have hf_int (y : ι → S ⊕ Unit) :
        ∫⁻ a, f a ∂(Measure.sum fun j ↦ X j y) = t * (Measure.sum fun j ↦ X j y) A :=
      lintegral_indicator_const ha t
    have hbound' : ∫ y, ENNReal.expNeg (t * (F y) A) ∂Q₀ ≤
        ENNReal.expNeg (∑' j, ∫⁻ y, ENNReal.oneSubExpNeg (∫⁻ a, f a ∂X j y) ∂Q₀) := by
      simpa only [F, hf_int] using hbound
    have hterm (j : ι) : ∫⁻ y, ENNReal.oneSubExpNeg (∫⁻ a, f a ∂X j y) ∂Q₀ =
        ENNReal.oneSubExpNeg t * (ν (s j)) A := by
      have hlin : ∀ y, ENNReal.oneSubExpNeg (∫⁻ a, f a ∂X j y) =
          ∫⁻ a, ENNReal.oneSubExpNeg (f a) ∂X j y :=
        fun y ↦ Kallenberg.Internal.ParticleSystems.SingleHits.linear (h01 j y) hf
      have hind' : (fun a ↦ ENNReal.oneSubExpNeg (f a)) =
          A.indicator (fun _ ↦ ENNReal.oneSubExpNeg t) := by
        funext a
        by_cases ha' : a ∈ A <;>
          simp [f, Set.indicator_of_mem, Set.indicator_of_notMem, ha',
            Kallenberg.Internal.PointProcesses.oneSubExpNeg_zero]
      calc ∫⁻ y, ENNReal.oneSubExpNeg (∫⁻ a, f a ∂X j y) ∂Q₀
          = ∫⁻ y, ∫⁻ a, ENNReal.oneSubExpNeg (f a) ∂X j y ∂Q₀ := by
              refine lintegral_congr fun y ↦ hlin y
        _ = ∫⁻ a, ENNReal.oneSubExpNeg (f a) ∂(Q₀.bind (X j)) := by
              exact (Measure.lintegral_bind (hpoint j).measurable.aemeasurable
                (Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp hf).aemeasurable).symm
        _ = ∫⁻ a, ENNReal.oneSubExpNeg (f a) ∂(ν (s j)) := by rw [hbind j]
        _ = ENNReal.oneSubExpNeg t * (ν (s j)) A := by
              rw [hind', lintegral_indicator_const ha]
    have hsum : ∑' j, ∫⁻ y, ENNReal.oneSubExpNeg (∫⁻ a, f a ∂X j y) ∂Q₀ =
        ENNReal.oneSubExpNeg t * (μ.bind ν) A := by
      simp_rw [hterm]
      rw [ENNReal.tsum_mul_left, hd]
    have hbound'' : ∫ y, ENNReal.expNeg (t * (F y) A) ∂Q₀ ≤
        ENNReal.expNeg (ENNReal.oneSubExpNeg t * (μ.bind ν) A) := by
      rwa [hsum] at hbound'
    have hg_arg : Measurable fun x : Measure S ↦ t * x A :=
      measurable_const.mul (Measure.measurable_coe ha)
    have hmeasY : Measurable fun y : ι → S ⊕ Unit ↦ t * (F y) A := hg_arg.comp hF
    have hg_psi : Measurable fun x : Measure S ↦ ENNReal.oneSubExpNeg (t * x A) :=
      Kallenberg.Internal.PointProcesses.measurable_oneSubExpNeg.comp hg_arg
    have hconv := Kallenberg.Internal.VagueConvergence.lintegral_oneSubExpNeg_eq_ofReal_one_sub_integral (P := Q₀) hmeasY
    have hge : ENNReal.oneSubExpNeg (ENNReal.oneSubExpNeg t * (μ.bind ν) A) ≤
        ∫⁻ y, ENNReal.oneSubExpNeg (t * (F y) A) ∂Q₀ := by
      rw [hconv, Kallenberg.Internal.PointProcesses.oneSubExpNeg_eq_ofReal]
      refine ENNReal.ofReal_le_ofReal ?_
      linarith [hbound'']
    calc ENNReal.oneSubExpNeg (ENNReal.oneSubExpNeg t * (μ.bind ν) A)
        ≤ ∫⁻ y, ENNReal.oneSubExpNeg (t * (F y) A) ∂Q₀ := hge
      _ = ∫⁻ x, ENNReal.oneSubExpNeg (t * x A) ∂(Q₀.map F) := by
            exact (lintegral_map hg_psi hF).symm
      _ = ∫⁻ x, ENNReal.oneSubExpNeg (t * x A) ∂(subMarkovTransformKernel ν μ) := by rw [hlaw]

private lemma trunc_compare {Ω T S : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S]
    [Bornology S] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → Measure S} {Y : Ω → Measure T}
    {ν : Kernel T S} {κ : Kernel (Measure T) (Measure S)} [IsMarkovKernel κ]
    (h : HasCondDistrib X Y κ P) (hX : Measurable X) (hY : Measurable Y)
    {A : Set S} (ha : MeasurableSet A) {t : ℝ≥0∞} (ht : t ≤ 1)
    (hmean : ∀ᵐ μ ∂(P.map Y), ∫⁻ x, x A ∂(κ μ) = (μ.bind ν) A)
    (hpsi : ∀ᵐ μ ∂(P.map Y), ENNReal.oneSubExpNeg (ENNReal.oneSubExpNeg t * (μ.bind ν) A) ≤
      ∫⁻ x, ENNReal.oneSubExpNeg (t * x A) ∂(κ μ)) :
    trunc P X A t ≤ trunc P (fun ω ↦ (Y ω).bind ν) A t ∧
      trunc P (fun ω ↦ (Y ω).bind ν) A t ≤ 4 * trunc P X A t := by
  have hg_x : Measurable fun x : Measure S ↦ min (t * x A) 1 :=
    (measurable_const.mul (Measure.measurable_coe ha)).min measurable_const
  have hbind_meas : Measurable fun μ : Measure T ↦ μ.bind ν := Measure.measurable_bind' ν.measurable
  have hg_y : Measurable fun μ : Measure T ↦ min (t * ((μ.bind ν) A)) 1 :=
    (measurable_const.mul ((Measure.measurable_coe ha).comp hbind_meas)).min measurable_const
  have hleft : trunc P X A t =
      ∫⁻ y, (∫⁻ x, min (t * x A) 1 ∂(κ y)) ∂(P.map Y) := by
    unfold trunc
    have hpair : Measurable fun ω ↦ (Y ω, X ω) := hY.prodMk hX
    have hg : Measurable fun z : Measure T × Measure S ↦ min (t * z.2 A) 1 :=
      (measurable_const.mul ((Measure.measurable_coe ha).comp measurable_snd)).min measurable_const
    calc ∫⁻ ω, min (t * X ω A) 1 ∂P
        = ∫⁻ z, min (t * z.2 A) 1 ∂(P.map (fun ω ↦ (Y ω, X ω))) :=
            (lintegral_map hg hpair).symm
      _ = ∫⁻ z, min (t * z.2 A) 1 ∂((P.map Y) ⊗ₘ κ) := by rw [h.map_eq]
      _ = ∫⁻ y, ∫⁻ x, min (t * x A) 1 ∂(κ y) ∂(P.map Y) :=
            Measure.lintegral_compProd hg
  have hright : trunc P (fun ω ↦ (Y ω).bind ν) A t =
      ∫⁻ y, min (t * ((y.bind ν) A)) 1 ∂(P.map Y) := by
    unfold trunc
    exact (lintegral_map hg_y hY).symm
  have hle1 : trunc P X A t ≤ trunc P (fun ω ↦ (Y ω).bind ν) A t := by
    rw [hleft, hright]
    refine lintegral_mono_ae ?_
    filter_upwards [hmean] with y hy
    exact trunc_le_of_mean (Q := κ y) (f := fun x : Measure S ↦ x A) (Measure.measurable_coe ha) hy
  have hle2 : trunc P (fun ω ↦ (Y ω).bind ν) A t ≤ 4 * trunc P X A t := by
    rw [hleft, hright]
    calc ∫⁻ y, min (t * ((y.bind ν) A)) 1 ∂(P.map Y)
        ≤ ∫⁻ y, 4 * (∫⁻ x, min (t * x A) 1 ∂(κ y)) ∂(P.map Y) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hmean, hpsi] with y hy hpsi_y
          exact four_mul_trunc_ge_min ht hpsi_y
      _ = 4 * ∫⁻ y, (∫⁻ x, min (t * x A) 1 ∂(κ y)) ∂(P.map Y) := by
          rw [lintegral_const_mul 4]
          exact Measurable.lintegral_kernel (κ := κ) hg_x
  exact ⟨hle1, hle2⟩

/-- Under a sub-Markov transform, the truncated output mass and the truncated directing mass are
comparable up to a factor `4` when `t ≤ 1`. -/
theorem scatter {T : Type*} [MeasurableSpace T] [StandardBorelSpace T] [Bornology T] [LocalizedSpace T]
    {Y : Ω → Measure T} {ν : Kernel T S} (h : IsSubMarkovTransform X Y ν P)
    (ha : MeasurableSet A) (ht : t ≤ 1) :
    trunc P X A t ≤ trunc P (fun ω ↦ (Y ω).bind ν) A t ∧
      trunc P (fun ω ↦ (Y ω).bind ν) A t ≤ 4 * trunc P X A t := by
  have : IsMarkovKernel (subMarkovTransformKernel ν) :=
    Kallenberg.Internal.ParticleSystems.CemeteryMarks.markov h.apply_univ_le_one
  have hgood : ∀ᵐ μ ∂(P.map Y), μ.IsBoundedlyFinite ∧ μ.IsPointMeasure :=
    Kallenberg.Internal.PointProcesses.ae_isBoundedlyFinite_and_isPointMeasure_map h.source
  have hmean : ∀ᵐ μ ∂(P.map Y), ∫⁻ x, x A ∂(subMarkovTransformKernel ν μ) = (μ.bind ν) A := by
    filter_upwards [hgood] with μ hμ
    exact (subMarkovTransform_bounds h.apply_univ_le_one hμ ha t).1
  have hpsi : ∀ᵐ μ ∂(P.map Y), ENNReal.oneSubExpNeg (ENNReal.oneSubExpNeg t * (μ.bind ν) A) ≤
      ∫⁻ x, ENNReal.oneSubExpNeg (t * x A) ∂(subMarkovTransformKernel ν μ) := by
    filter_upwards [hgood] with μ hμ
    exact (subMarkovTransform_bounds h.apply_univ_le_one hμ ha t).2
  exact trunc_compare h.hasCondDistrib h.target.measurable h.source.measurable ha ht hmean hpsi

/-- For a Cox process, the truncated mass of the process and that of its directing measure are
comparable up to a factor `4` when `t ≤ 1`. -/
theorem cox [LocalizedSpace S] (h : IsCoxProcess X D P) (ha : MeasurableSet A) (ht : t ≤ 1) :
    trunc P X A t ≤ trunc P D A t ∧ trunc P D A t ≤ 4 * trunc P X A t := by
  have hPK := (Kallenberg.isPoissonKernel_poissonKernel (S := S)).1
  have : IsMarkovKernel (poissonKernel S) := hPK.isMarkovKernel
  have hbf : ∀ᵐ μ ∂(P.map D), μ.IsBoundedlyFinite :=
    (ae_map_iff h.directing.measurable.aemeasurable
      BoundedlyFiniteMeasure.measurableSet_isBoundedlyFinite).2 h.directing.ae_isBoundedlyFinite
  have hmean : ∀ᵐ μ ∂(P.map D), ∫⁻ x, x A ∂(poissonKernel S μ) = (μ.bind (Kernel.id : Kernel S S)) A := by
    filter_upwards [hbf] with μ hμ
    rw [show μ.bind (Kernel.id : Kernel S S) = μ from Measure.id_comp]
    exact poissonKernel_mean hμ ha
  have hpsi : ∀ᵐ μ ∂(P.map D),
      ENNReal.oneSubExpNeg (ENNReal.oneSubExpNeg t * (μ.bind (Kernel.id : Kernel S S)) A) ≤
        ∫⁻ x, ENNReal.oneSubExpNeg (t * x A) ∂(poissonKernel S μ) := by
    filter_upwards [hbf] with μ hμ
    rw [show μ.bind (Kernel.id : Kernel S S) = μ from Measure.id_comp]
    exact (poissonKernel_oneSubExpNeg hμ ha t).ge
  have hmain := trunc_compare (ν := (Kernel.id : Kernel S S)) h.hasCondDistrib h.measurable h.directing.measurable ha ht hmean hpsi
  simpa only [Measure.id_comp] using hmain

end Kallenberg.Internal.ParticleSystems.MassComparison
