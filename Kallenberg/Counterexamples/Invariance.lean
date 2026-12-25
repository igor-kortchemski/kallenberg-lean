/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import Kallenberg.Invariance.Asymptotic
public import Kallenberg.Invariance.Groups
public import Mathlib.Algebra.Module.PUnit
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.MutuallySingular

/-! # Counterexamples on invariance

[kallenberg2021], 3.11 and 3.19.

Each counterexample concerns the reading written in Lean just before it. For Lemma 3.11 it is the
reading without any separation hypothesis on the space `S`; the example does not settle the case of
standard Borel spaces. For Theorem 3.19 it is the reading that applies the definitions given for
bounded families of measures verbatim to locally finite measures; finite measures are not concerned.
-/

@[expose] public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace Kallenberg

/-- [kallenberg2021], Lemma 3.11, singularity clause, literal reading, as a proposition: no
separation hypothesis on `S`. The measurable group and its action use Mathlib's unbundled classes,
with an explicit σ-finite nonzero left-invariant measure and a normalizing function witnessing
properness. -/
def OrbitKernelMutuallySingularWithoutSeparation : Prop :=
  ∀ (G S : Type) [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    (lam : Measure G) [SigmaFinite lam] [lam.IsMulLeftInvariant] [NeZero lam]
    [MeasurableSpace S] [MulAction G S] [MeasurableSMul₂ G S] {g : S → ℝ≥0},
    lam.IsNormalizing g → ∀ {s s' : S}, s' ∉ MulAction.orbit G s →
      lam.orbitKernel g s ⟂ₘ lam.orbitKernel g s'

private inductive IndiscretePair
  | a | b

private instance : MeasurableSpace IndiscretePair := ⊥

private instance : MeasurableSMul₂ PUnit IndiscretePair where
  measurable_smul := measurable_snd

/-- [kallenberg2021], Lemma 3.11: the trivial group acting on two points with the trivial
sigma-field has distinct orbits whose normalized measures are equal and nonzero. -/
theorem not_orbitKernelMutuallySingularWithoutSeparation : ¬ OrbitKernelMutuallySingularWithoutSeparation := by
  intro h
  let lam : Measure PUnit := Measure.dirac PUnit.unit
  let : NeZero lam := ⟨Measure.dirac_ne_zero⟩
  let : lam.IsMulLeftInvariant := ⟨fun r ↦ by
    have hr : r = 1 := Subsingleton.elim _ _
    rw [hr]
    simpa only [one_mul] using Measure.map_id (μ := lam)⟩
  have hg : lam.IsNormalizing (fun _ : IndiscretePair ↦ 1) := by
    refine ⟨measurable_const, fun _ ↦ zero_lt_one, fun _ ↦ ?_⟩
    simp [lam]
  have horbit : IndiscretePair.b ∉ MulAction.orbit PUnit IndiscretePair.a := by
    rintro ⟨r, hr⟩
    change IndiscretePair.a = IndiscretePair.b at hr
    cases hr
  have hkernel (s : IndiscretePair) :
      lam.orbitKernel (fun _ ↦ 1) s = Measure.dirac s := by
    rw [Measure.orbitKernel_apply lam hg]
    simp [lam]
  have heq : Measure.dirac IndiscretePair.a = Measure.dirac IndiscretePair.b := by
    ext A hA
    rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl <;> simp
  have hsing := h PUnit IndiscretePair lam hg horbit
  rw [hkernel, hkernel, heq, Measure.MutuallySingular.self_iff] at hsing
  exact Measure.dirac_ne_zero hsing

/-- [kallenberg2021], Theorem 3.19 (i), reading for locally finite measures, as a proposition: the
definitions of this library, with local finiteness in place of the finite-measure hypothesis. -/
def StrictLocalInvarianceIffAbsolutelyContinuousForLocallyFinite : Prop :=
  ∀ (d : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsLocallyFiniteMeasure μ],
    IsStrictlyLocallyInvariant μ ↔ μ ≪ volume

/-- Lebesgue measure in dimension one is a counterexample to the reading for locally finite
measures: the dilate at scale one has infinite total mass, contradicting the required uniform finite
bound. -/
theorem not_strictLocalInvarianceIffAbsolutelyContinuousForLocallyFinite : ¬ StrictLocalInvarianceIffAbsolutelyContinuousForLocallyFinite := by
  intro h
  have hinv := (h 1 (volume : Measure (EuclideanSpace ℝ (Fin 1)))).mpr
    Measure.AbsolutelyContinuous.rfl
  obtain ⟨⟨C, hC, hbound⟩, -⟩ := hinv
  have hmass : (volume : Measure (EuclideanSpace ℝ (Fin 1))) Set.univ ≤ C := by
    have hone := hbound 1
    simp only [one_smul] at hone
    change (volume.map id) Set.univ ≤ C at hone
    simpa only [Measure.map_id] using hone
  rw [measure_univ_of_isAddLeftInvariant] at hmass
  exact (not_lt_of_ge hmass) hC

open Filter
open scoped Topology MeasureTheory

/-- [kallenberg2021], Theorem 3.19 (ii), reading for locally finite measures, as a proposition: the
definitions of this library, with both finite-measure hypotheses replaced by local finiteness. -/
def LocalInvarianceOfAbsolutelyContinuousForLocallyFinite : Prop :=
  ∀ (d : ℕ) (μ μ' : Measure (EuclideanSpace ℝ (Fin d)))
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure μ'],
    μ' ≪ μ → IsLocallyInvariant μ → IsLocallyInvariant μ'

/-- A finite Gaussian-density measure is locally invariant and dominates volume in the
absolute-continuity order, but volume has no uniform finite bound on its dilates. -/
theorem not_localInvarianceOfAbsolutelyContinuousForLocallyFinite : ¬ LocalInvarianceOfAbsolutelyContinuousForLocallyFinite := by
  intro h
  let E := EuclideanSpace ℝ (Fin 1)
  let μ : Measure E := volume.withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)))
  have hgauss : Integrable (fun x : E ↦ Real.exp (-‖x‖ ^ 2)) := by
    simpa [Complex.norm_exp, ← Complex.ofReal_pow] using
      (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (b := (1 : ℂ)) (by simp) 0 (0 : E)).norm
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity
    ((lintegral_ofReal_ne_top_iff_integrable hgauss.aestronglyMeasurable
      (ae_of_all _ (fun x ↦ (Real.exp_pos _).le))).mpr hgauss)
  have hac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hreverse : (volume : Measure E) ≪ μ :=
    withDensity_absolutelyContinuous' (by fun_prop)
      (ae_of_all _ (fun x ↦ (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'))
  have hstrict := (MeasureTheory.Measure.isStrictlyLocallyInvariant_iff_absolutelyContinuous μ).mpr hac
  have hlocal : IsLocallyInvariant μ := by
    refine ⟨hstrict.1, fun ν hνf _ ↦ ?_⟩
    have := hνf
    refine ⟨⟨μ Set.univ * ν Set.univ,
      ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _), fun t ↦ ?_⟩,
      fun x ↦ ?_⟩
    · rw [Internal.Measure.conv_univ_eq_mul,
        Measure.map_apply (measurable_const_smul t) MeasurableSet.univ, Set.preimage_univ]
    · have hlim := ENNReal.Tendsto.const_mul
        (ENNReal.Tendsto.const_mul
          (ENNReal.Tendsto.const_mul (hstrict.2 x)
            (Or.inr (ENNReal.ofNat_ne_top (n := 2))))
          (Or.inr (measure_ne_top ν Set.univ)))
        (Or.inr (ENNReal.ofNat_ne_top (n := 2)))
      simp only [mul_zero] at hlim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ ↦ zero_le) (fun t ↦
          Internal.Measure.etvDist_conv_comm_conv_dirac_le (μ.map (t • ·)) ν x)
  obtain ⟨⟨C, hC, hbound⟩, -⟩ := h 1 μ volume hreverse hlocal
  have hmass : (volume : Measure E) Set.univ ≤ C := by
    have hone := hbound 1
    simp only [one_smul] at hone
    change (volume.map id) Set.univ ≤ C at hone
    simpa only [Measure.map_id] using hone
  rw [measure_univ_of_isAddLeftInvariant] at hmass
  exact (not_lt_of_ge hmass) hC

end Kallenberg
